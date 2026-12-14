import Ericksen.SimpleInvariantDifferentials
import Ericksen.LevelSpectralRoots

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Vanishing of the two-by-two differential minors of two smooth
invariants makes the second a smooth one-variable profile wherever the
first is regular. The result also holds with the invariants interchanged. -/
theorem regular_invariant_rank_profile {u t:V→ℝ} {z:V} (su:ContDiffAt ℝ ∞ u z) (st:ContDiffAt ℝ ∞ t z)
    (reg:invariantGradient u z≠0) (rank:∀ᶠ y in 𝓝 z,∀ v w:V,
      fderiv ℝ u y v*fderiv ℝ t y w=fderiv ℝ u y w*fderiv ℝ t y v) :
    ∃ A:ℝ→ℝ,ContDiffAt ℝ ∞ A (u z) ∧ ∀ᶠ y in 𝓝 z,t y=A (u y) := by
  obtain ⟨i,live⟩:∃ i:Fin 3,pd i u z≠0:=by by_contra! h;exact reg (funext h)
  have ct:ContinuousAt (pd i u) z:=((su.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=basisVector i))).continuousAt
  apply regular_scalar_factor su reg st
  filter_upwards [rank,ct.eventually_ne live] with y test nz
  intro v hv
  have eq:=test (basisVector i) v;rw [hv,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left nz

/-- A measured principal eigenvalue with nonzero eigenvector satisfies
the cubic with the two actual strain invariants as coefficients. -/
theorem principal_reading_cubic {B:Mat} {a:ℝ} {n:V} (nz:n≠0) (vol:B.det=1) (eig:B.mulVec n=a • n) :
    a^3-B.trace*a^2+B.adjugate.trace*a-1=0 := by
  rw [←vol,←strain_characteristic_readings]
  by_contra det
  have ker:(a • (1:Mat)-B).mulVec n=0:=by rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,eig,sub_self]
  exact nz ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))) (ker.trans (mulVec_zero _).symm))

/-- On a regular isochoric variable-invariant patch, a smooth principal
reading depends smoothly on the chosen invariant. Rank at most one, the
eigenvector equation, and unit determinant suffice. No derivative of the
eigenvector and no locally fixed eigenvalue multiplicity are required. -/
theorem principal_profile_from_invariant_rank {B:V→Mat} {u t a:V→ℝ} {n:V→V} {z:V}
    (su:ContDiffAt ℝ ∞ u z) (st:ContDiffAt ℝ ∞ t z) (sa:ContDiffAt ℝ ∞ a z)
    (reg:invariantGradient u z≠0)
    (rank:∀ᶠ y in 𝓝 z,∀ v w:V,fderiv ℝ u y v*fderiv ℝ t y w=fderiv ℝ u y w*fderiv ℝ t y v)
    (order:(∀ᶠ y in 𝓝 z,(B y).trace=u y ∧ (B y).adjugate.trace=t y) ∨
      (∀ᶠ y in 𝓝 z,(B y).trace=t y ∧ (B y).adjugate.trace=u y))
    (eig:∀ᶠ y in 𝓝 z,n y≠0 ∧ (B y).det=1 ∧ (B y).mulVec (n y)=a y • n y) :
    ∃ A:ℝ→ℝ,ContDiffAt ℝ ∞ A (u z) ∧ ∀ᶠ y in 𝓝 z,a y=A (u y) := by
  obtain ⟨T,_,fixed⟩:=regular_invariant_rank_profile su st reg rank
  have cubic:=eig.mono fun y e=>principal_reading_cubic e.1 e.2.1 e.2.2
  rcases order with ord|ord
  · apply spectral_root_profile (s:=id) (t:=T) su sa reg
    filter_upwards [cubic,ord,fixed] with y c o f;simpa only [id_eq,o.1,o.2,f] using c
  · apply spectral_root_profile (s:=T) (t:=id) su sa reg
    filter_upwards [cubic,ord,fixed] with y c o f;simpa only [id_eq,o.1,o.2,f] using c
end
end Ericksen.Variable
