import Ericksen.MatchedKillingSpace
import Ericksen.ReciprocalEquilibrium

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility
open scoped ContDiff

/-- A local pressure for a smooth Cartesian Gram stress annihilates the
bracket of any two matched Killing fields at the mark. The individual
pressure readings may both be nonzero. -/
theorem force_annihilates_commutator {F : V → V} {x : V} (reg : ContDiffAt ℝ ∞ F x)
    {P : V → ℝ} (bal : pressureBalances (pullMetric F) P x)
    (a b c d : KillingData)
    (ac : ∀ᶠ y in 𝓝 x, fderiv ℝ F y (a.field y)=c.field (F y))
    (bd : ∀ᶠ y in 𝓝 x, fderiv ℝ F y (b.field y)=d.field (F y)) :
    forceForm (pullMetric F) x ((a.commutator b).field x)=0 := by
  have pd {f : V → ℝ} (hf : ContDiffAt ℝ ∞ f x) (j : Fin 3) :
      ContDiffAt ℝ ∞ (partialD j f) x := (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have jac (i j : Fin 3) := pd (contDiffAt_pi.mp reg i) j
  have metric (i j : Fin 3) : ContDiffAt ℝ ∞ (fun z => pullMetric F z i j) x :=
    ContDiffAt.sum (s:=Finset.univ) fun k _ => (jac k i).mul (jac k j)
  have force : ContDiffAt ℝ ∞ (forceForm (pullMetric F)) x := by
    unfold forceForm; apply ContDiffAt.sum; intro i _
    exact (ContDiffAt.sum (fun j _ => pd (metric i j) j)).smul contDiffAt_const
  have prim := (pressure_iff_primitive _ _ _).mp bal
  have smooth : ContDiffAt ℝ 2 P x := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,prim,fun _ h => h⟩,force.of_le (by decide)⟩
  have df : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ F z := ((show ContDiffAt ℝ 2 F x from reg.of_le (by decide)).eventually (by norm_num)).mono
    (fun _ h => h.differentiableAt (by simp))
  have constant (p q : KillingData)
      (law : ∀ᶠ z in 𝓝 x, fderiv ℝ F z (p.field z)=q.field (F z)) :
      along p.field P =ᶠ[𝓝 x] fun _ => forceSlope F p.generator x := by
    have law' : ∀ᶠ z in 𝓝 x, fderiv ℝ F z (p.generator.field z)=q.generator.field (F z) := by
      simpa only [KillingData.generator_field] using law
    filter_upwards [forceSlope_germ _ _ _ (reg.of_le (by decide)) (df.and law') bal,prim] with y eq pr
    rw [along,pr.fderiv,forceForm_eval,←eq]; simp [forceSlope,p.generator_field]
  have zero (p q : KillingData) (law : ∀ᶠ z in 𝓝 x, fderiv ℝ F z (p.field z)=q.field (F z)) :
      fderiv ℝ (along p.field P) x=0 := by rw [(constant p q law).fderiv_eq,fderiv_const]; rfl
  have diff := commutes_on_scalar a.field b.field P x smooth (a.field_derivative _).differentiableAt
    (b.field_derivative _).differentiableAt
  unfold along at diff
  change fderiv ℝ (along b.field P) x _-fderiv ℝ (along a.field P) x _=_ at diff
  rw [zero _ _ bd,zero _ _ ac,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,sub_self,
    prim.self_of_nhds.fderiv,←KillingData.commutator_field] at diff
  exact diff.symm

end
end Ericksen.Plane
