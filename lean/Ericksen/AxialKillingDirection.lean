import Ericksen.PureRotationCentralizer
import Ericksen.IndependentKillingDirections

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- The centralizer of a nonzero rotation consists of its own field and
constant translations along its angular axis. The formula also permits
a generator with nonzero pitch. -/
theorem commuting_axis_decomposition (p q : KillingData) (spin : p.1≠0) (comm : p.commutator q=0) :
    ∃ a b : ℝ,∀ x : V,q.field x=a • p.field x+b • p.1 := by
  have parallel {v : V} (ker : crossProduct p.1 v=0) : ∃ a : ℝ,v=a • p.1 := by
    by_contra! no
    have li := (LinearIndependent.pair_iff' spin).2 (fun a e => no a e.symm)
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr li) ker
  have angular : crossProduct q.1 p.1=0 := congrArg Prod.fst comm
  obtain ⟨a,ha⟩ := parallel (v:=q.1) (by rw [←cross_anticomm q.1 p.1,angular,neg_zero])
  have drift : crossProduct q.1 p.2-crossProduct p.1 q.2=0 := congrArg Prod.snd comm
  rw [ha,map_smul,LinearMap.smul_apply] at drift
  obtain ⟨b,hb⟩ := parallel (v:=q.2-a • p.2) (by rw [map_sub,map_smul,←sub_eq_zero.mp drift,sub_self])
  refine ⟨a,b,fun x => ?_⟩
  rw [←hb]
  simp [KillingData.field,ha,LinearMap.smul_apply,smul_add]

/-- An independent measured kernel pair supplies a physical axial
translation in the source. In the target its image is the sum of a
fixed multiple of the original rotation and a nonzero axial translation. -/
theorem axial_direction_of_second_kernel {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (pure : dot s.spin s.translation=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    {v w : V} (nv : v≠0) (ind : ∀ a : ℝ,w≠a • v)
    (kv : motionColumns d f.state (Fin.snoc v 0)=0) (kw : motionColumns d f.state (Fin.snoc w 0)=0) :
    ∃ a b : ℝ,b≠0 ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x s.spin=a • t.field (placed f.chart x)+b • t.spin := by
  obtain ⟨g,h,i,j,law,_,_,hn,ji,_,_⟩ := independent_kernel_pairs f pos inj nv ind kv kw
  have choose : ∃ g' h' : Generator 0,(∀ a : ℝ,h'.field f.point≠a • t.field f.point) ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (g'.field x)=h'.field (placed f.chart x) := by
    by_cases hcol : ∃ a : ℝ,h.field f.point=a • t.field f.point
    · obtain ⟨a,ha⟩ := hcol
      have an : a≠0 := by intro az; exact hn (by simpa [az] using ha)
      refine ⟨i,j,fun b hb => ji (b/a) ?_,law.mono fun _ e => e.2⟩
      rw [hb,ha,smul_smul,div_mul_cancel₀ _ an]
    · exact ⟨g,h,not_exists.mp hcol,law.mono fun _ e => e.1⟩
  obtain ⟨m,n,indep,other⟩ := choose
  have mem : (m.data,n.data)∈matchedKillingSpace f.chart := by
    change ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (m.data.field x)=n.data.field (placed f.chart x)
    simpa only [Generator.data_field] using other
  obtain ⟨source,target⟩ := pure_rotation_central f pos inj s t ns pure push slope _ mem
  obtain ⟨c,e,mat⟩ := commuting_axis_decomposition s.data m.data ns source
  obtain ⟨h,k,sp⟩ := commuting_axis_decomposition t.data n.data nt target
  simp only [Generator.data_field] at mat sp
  have kn : k≠0 := by intro z; exact indep h (by simpa [z] using sp f.point)
  have eq : ∀ᶠ x in 𝓝 f.chart.base.coords,c • t.field (placed f.chart x)+e • fderiv ℝ (placed f.chart) x s.spin=
        h • t.field (placed f.chart x)+k • t.spin := by
    filter_upwards [push,other] with x fst snd
    rw [mat,map_add,map_smul,map_smul,fst,sp] at snd; exact snd
  have en : e≠0 := by
    intro z; apply indep c
    have ce := other.self_of_nhds
    change fderiv ℝ (placed f.chart) f.chart.base.coords _=n.field f.point at ce
    rw [mat,z,zero_smul,add_zero,map_smul,push.self_of_nhds] at ce; exact ce.symm
  refine ⟨e⁻¹*(h-c),e⁻¹*k,mul_ne_zero (inv_ne_zero en) kn,?_⟩
  filter_upwards [eq] with x hx
  let Y := t.field (placed f.chart x)
  let W := fderiv ℝ (placed f.chart) x s.spin
  have scaled : e • W=(h-c) • Y+k • t.spin := by
    change c • Y+e • W=h • Y+k • t.spin at hx
    rw [sub_smul]; abel_nf at hx ⊢; linear_combination (norm := abel) hx
  change W=_
  rw [←smul_smul,←smul_smul,←smul_add,←scaled,smul_smul,inv_mul_cancel₀ en,one_smul]

end
end Ericksen.Plane
