import Ericksen.KillingEvaluation
import Ericksen.KillingRotationPlane
import Ericksen.MarkedKillingCharacter
import Ericksen.TranslationShear

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- Material evaluation is a linear map on pairs, prior to restriction
to the common Killing algebra. -/
def materialKillingValue (x : V) : (KillingData × KillingData) →ₗ[ℝ] V where
  toFun p := p.1.field x
  map_add' a b := by simp [KillingData.field,LinearMap.add_apply]; abel
  map_smul' a b := by simp [KillingData.field,LinearMap.smul_apply,smul_add]

/-- On the common algebra, two pairs agreeing at a single material mark
agree in both their angular matrices and their translations. -/
theorem matched_eq_of_value {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace f.chart) (hq : q∈matchedKillingSpace f.chart)
    (eq : materialKillingValue f.chart.base.coords p=materialKillingValue f.chart.base.coords q) : p=q := by
  apply sub_eq_zero.mp
  apply matched_killing_of_zero_value f pos inj ((matchedKillingSpace f.chart).sub_mem hp hq)
  change materialKillingValue _ (p-q)=0
  rw [map_sub,eq,sub_self]

/-- A matched pure source rotation with nonzero material or inverse
pressure slope commutes with every common Killing pair. The proof uses
injectivity of evaluation at simple spectrum and the pressure covector
on commutators. There is no dimension-two assumption on the algebra. -/
theorem pure_rotation_central {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (spin : s.spin≠0)
    (pure : dot s.spin s.translation=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (q : KillingData × KillingData) (hq : q∈matchedKillingSpace f.chart) :
    s.data.commutator q.1=0 ∧ t.data.commutator q.2=0 := by
  let p := (s.data,t.data)
  let comm (a b : KillingData × KillingData) := (a.1.commutator b.1,a.2.commutator b.2)
  let K := matchedKillingSpace f.chart
  let E := materialKillingValue f.chart.base.coords
  have hp : p∈K := by
    change ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (s.data.field x)=t.data.field (placed f.chart x)
    simpa only [Generator.data_field] using push
  obtain ⟨L,nonzero,ann⟩ := marked_killing_character f.chart f.inc s t push slope
  have ln : L.toLinearMap≠0 := by intro eq; apply nonzero; exact DFunLike.congr_fun eq _
  let k := comm p q
  let l := comm p k
  have hk : k∈K := matched_killing_commutator _ hp hq
  have hl : l∈K := matched_killing_commutator _ hp hk
  have lk : L (E k)=0 := ann _ _ hp hq
  have ll : L (E l)=0 := ann _ _ hp hk
  suffices zero : k=0 from ⟨congrArg Prod.fst zero,congrArg Prod.snd zero⟩
  by_contra bad
  have nk : E k≠0 := by
    intro e; apply bad; exact matched_eq_of_value f pos inj hk K.zero_mem (e.trans E.map_zero.symm)
  have actual : k.1≠0 := by
    intro eq; apply nk; change k.1.field _=0; simp [eq,KillingData.field]
  have independent (a : ℝ) : E l≠a • E k := by
    intro eq
    have rel : l=a • k := matched_eq_of_value f pos inj hl (K.smul_mem a hk) (eq.trans (E.map_smul a k).symm)
    have coef : p.1.commutator k.1=a • k.1 := congrArg Prod.fst rel
    by_cases h : a=0
    · apply actual
      exact p.1.double_commutator_zero q.1 spin (by simpa only [h,zero_smul] using coef)
    · exact actual (p.1.no_real_adjoint_eigenvalue k.1 h coef)
  have bracket := matched_killing_commutator _ hk hl
  obtain ⟨a,b,h⟩ := velocity_plane_span L.toLinearMap ln nk independent lk ll (w:=E (comm k l)) (ann _ _ hk hl)
  have spans : comm k l=a • k+b • l := matched_eq_of_value f pos inj bracket
    (K.add_mem (K.smul_mem _ hk) (K.smul_mem _ hl)) (by change E (comm k l)=E (a • k+b • l); rw [map_add,map_smul,map_smul]; exact h)
  have van := k.1.commute_of_bracket_in_span l.1 a b (congrArg Prod.fst spans)
  obtain ⟨_,perpK,perpL⟩ := p.1.transverse_commutators q.1 spin van f.chart.base.coords
  let M := (axisForm s.spin).toLinearMap
  have mn : M≠0 := by
    intro zero
    have e := DFunLike.congr_fun zero s.spin
    change axisForm s.spin s.spin=0 at e
    rw [axisForm_apply] at e; exact spin (dotProduct_self_eq_zero.mp e)
  have self : M (s.field f.chart.base.coords)=0 := by
    change dotProduct s.spin (s.field f.chart.base.coords)=0
    simp only [Generator.field,zero_smul,zero_add,s.rotation_eq_cross,dotProduct_add,dot_self_cross,zero_add]
    exact pure
  obtain ⟨u,v,decomp⟩ := velocity_plane_span M mn nk independent
    (show M (E k)=0 by exact (axisForm_apply _ _).trans perpK)
    (show M (E l)=0 by exact (axisForm_apply _ _).trans perpL) self
  exact nonzero (by rw [decomp,map_add,map_smul,map_smul,lk,ll,smul_zero,smul_zero,add_zero])

end
end Ericksen.Plane
