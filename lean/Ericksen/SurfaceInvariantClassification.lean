import Ericksen.SurfacePositionMeasurements

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The image of a based parametrization is locally a relatively open
piece of the indicated scalar level. Every parameter neighborhood covers
a neighborhood at the marked image in the level. -/
def surfaceLevelPatch (X : P→V) (z : P) (L : V→ℝ) (s : ℝ) : Prop :=
  (∀ᶠ t in 𝓝 z,L (X t)=s) ∧ ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),L y=s → ∃ u∈U,X u=y

/-- The ordered real curvature roots sum to twice the signed mean
curvature and multiply to the Gaussian curvature. -/
theorem surface_root_sum_product {H K : ℝ} (pos : 0≤H^2-K) :
    let k:=surfaceCurvatureRoots H K
    k 0+k 1=2*H ∧ k 0*k 1=K := by
  intro k
  change (H-Real.sqrt (H^2-K))+(H+Real.sqrt (H^2-K))=_ ∧
    (H-Real.sqrt (H^2-K))*(H+Real.sqrt (H^2-K))=_
  exact ⟨by ring,by nlinarith [Real.sq_sqrt pos]⟩

/-- Constant mean and Gaussian curvature of a smooth immersed position
give a relatively open plane, sphere, or circular cylinder. The normal
and principal directions are constructed. The radius is 1/|H| for the
sphere and 1/(2|H|) for the cylinder. -/
theorem constant_surface_invariants_classification {X : P→V} {z : P} {H K : ℝ}
    (sx : ContDiffAt ℝ ∞ X z) (rank : Function.Injective (fderiv ℝ X z))
    (data : ∀ᶠ y in 𝓝 z,SurfaceCurvatureInvariants (surfaceFirstForm X y) (surfaceSecondForm X y) H K) :
    (H=0 ∧ K=0 ∧ ∃ n : V,dot n n=1 ∧ surfaceLevelPatch X z (dot n) (dot n (X z))) ∨
    (H≠0 ∧ K=H^2 ∧ ∃ C : V,surfaceLevelPatch X z (surfaceRadiusSquared C 0) (H⁻¹^2)) ∨
    (H≠0 ∧ K=0 ∧ ∃ C T : V,dot T T=1 ∧ surfaceLevelPatch X z (surfaceRadiusSquared C T) ((2*H)⁻¹^2)) := by
  let N:=surfaceUnitNormal X
  let k:=surfaceCurvatureRoots H K
  obtain ⟨pos,read⟩:=position_curvature_germ (contDiffAt_infty.mp sx 2) rank data
  obtain ⟨sum,prod⟩:=surface_root_sum_product pos
  change k 0+k 1=2*H at sum
  change k 0*k 1=K at prod
  obtain ⟨sn,norm⟩:=surface_unit_normal_regular (m:=∞) (by simpa using sx) rank
  by_cases equal : k 0=k 1
  · have atH : k 0=H := by linarith
    have gauss : K=H^2:=by rw [←prod,←equal,atH];ring
    obtain ⟨plane,sphere⟩:=pointwise_curvatures_umbilic_image (contDiffAt_infty.mp sx 1)
      (contDiffAt_infty.mp sn 1) equal read
    by_cases zero : H=0
    · exact Or.inl ⟨zero,by simp [gauss,zero],N z,norm.self_of_nhds.1,plane (atH.trans zero)⟩
    · obtain ⟨C,h⟩:=sphere (atH ▸ zero)
      exact Or.inr (Or.inl ⟨zero,gauss,C,atH ▸ h⟩)
  · obtain ⟨i,j,hi,hj,C,T,unit,hit,cover⟩:=pointwise_curvatures_open_cylinder sx sn equal read
    have nz : i≠j:=fun eq=>hi (eq ▸ hj)
    have pair : k i=2*H ∧ K=0 := by
      fin_cases i <;> fin_cases j <;> first | exact (nz rfl).elim | constructor <;> simp_all
    have nH : H≠0:=fun h=>hi (by simp [pair.1,h])
    exact Or.inr (Or.inr ⟨nH,pair.2,C,T,unit,by simpa only [←pair.1] using And.intro hit cover⟩)

end
end Ericksen.Variable
