import Ericksen.KillingAlgebra
import Ericksen.OrbitPlacement

namespace Ericksen.Plane
noncomputable section
open Local Frame Phase Compatibility Filter Topology

/-- The vector space of source/target Killing pairs intertwined on a
neighborhood of the marked material point. -/
def matchedKillingSpace (c : Chart) : Submodule ℝ (KillingData × KillingData) where
  carrier := {p | ∀ᶠ x in 𝓝 c.base.coords,
    fderiv ℝ (placed c) x (p.1.field x)=p.2.field (placed c x)}
  zero_mem' := by simp [KillingData.field]
  add_mem' := by
    intro p q hp hq
    filter_upwards [hp,hq] with x hx hy
    have add (a b : KillingData) (x : V) : (a+b).field x=a.field x+b.field x := by
      simp [KillingData.field,LinearMap.add_apply]; abel
    rw [show (p+q).1=p.1+q.1 from rfl,show (p+q).2=p.2+q.2 from rfl,add,add,map_add,hx,hy]
  smul_mem' := by
    intro k p hp
    filter_upwards [hp] with x h
    have smul (a : KillingData) (x : V) : (k • a).field x=k • a.field x := by
      simp [KillingData.field,LinearMap.smul_apply,smul_add]
    rw [show (k • p).1=k • p.1 from rfl,show (k • p).2=k • p.2 from rfl,smul,smul,map_smul,h]

/-- Differentiating the actual matching identity gives a Hessian term
and the two angular derivatives, at any point where matching is a germ. -/
theorem matched_killing_jet {f : V → V} {x : V} (reg : ContDiffAt ℝ 2 f x) (p q : KillingData)
    (law : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (p.field y)=q.field (f y)) (v : V) :
    fderiv ℝ (fderiv ℝ f) x v (p.field x)+fderiv ℝ f x (crossProduct p.1 v)=
      crossProduct q.1 (fderiv ℝ f x v) := by
  have J := (reg.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have lhs := J.hasFDerivAt.clm_apply (p.field_derivative x)
  have rhs := (q.field_derivative (f x)).comp x (reg.differentiableAt (by norm_num)).hasFDerivAt
  have eq : (fun y => fderiv ℝ f y (p.field y)) =ᶠ[𝓝 x] q.field ∘ f := law
  have e := (lhs.fderiv.symm.trans (eq.fderiv_eq.trans rhs.fderiv))
  have ev := DFunLike.congr_fun e v
  change fderiv ℝ f x (crossProduct p.1 v)+fderiv ℝ (fderiv ℝ f) x v (p.field x)=_ at ev
  rwa [add_comm] at ev

/-- The common Killing pairs on an actual chart are closed under the
Cartesian Lie bracket. The Hessian terms cancel by symmetry. -/
theorem matched_killing_commutator (c : Chart) {p q : KillingData × KillingData}
    (hp : p∈matchedKillingSpace c) (hq : q∈matchedKillingSpace c) :
    (p.1.commutator q.1,p.2.commutator q.2)∈matchedKillingSpace c := by
  change ∀ᶠ x in 𝓝 c.base.coords,_ at hp hq ⊢
  filter_upwards [eventually_eventually_nhds.mpr hp,eventually_eventually_nhds.mpr hq,
    c.openSource.mem_nhds c.hasBase] with x px qx mem
  have reg : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds mem)).of_le (by decide)
  have a := matched_killing_jet reg p.1 p.2 px (q.1.field x)
  have b := matched_killing_jet reg q.1 q.2 qx (p.1.field x)
  rw [px.self_of_nhds] at b
  rw [qx.self_of_nhds] at a
  rw [reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (q.1.field x) (p.1.field x)] at a
  simp only [KillingData.commutator_field,bracket,map_sub,KillingData.field_derivative _ _ |>.fderiv,
    LinearMap.coe_toContinuousLinearMap']
  rw [←b,←a]; abel

end
end Ericksen.Plane
