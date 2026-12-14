import Ericksen.PrincipalImmersionNet
import Ericksen.SurfaceRelativeImage

namespace Ericksen.Variable
open Set Metric Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Orthonormal tangent readings imply that the actual surface differential
is injective, without any separate immersion assumption. -/
theorem measured_surface_immersion {X e v k z} (p : PrincipalDirectionGerm X e v k z) :
    Function.Injective (fderiv ℝ X z) := by
  let R : V→L[ℝ]P := ContinuousLinearMap.pi (fun j=>axisForm (e j.castSucc z))
  let D:=fderiv ℝ X z
  have cols (i : Fin 2) : R.comp D (v i z)=basisVector i := by
    funext j
    change axisForm (e j.castSucc z) (D (v i z))=basisVector i j
    rw [show D (v i z)=_ from (p.measured.self_of_nhds i).1,axisForm_apply]
    simpa [basisVector,eq_comm] using p.unit.self_of_nhds j.castSucc i.castSucc
  obtain ⟨A,eq⟩:=planar_dual_equiv (R.comp D) (fun i=>v i z) cols
  intro x y same
  apply A.injective
  change (A : P→L[ℝ]P) x=(A : P→L[ℝ]P) y
  rw [eq];exact congrArg R same

/-- The squared Cartesian distance to the line through C with unit
direction T. The formula also specializes to the squared distance to C
when T is zero. -/
def surfaceRadiusSquared (C T x : V) : ℝ :=
  dot (x-C) (x-C)-(dot T (x-C))^2

/-- Smoothness of the plane-normalized quadratic defining the sphere
or circular cylinder. -/
theorem surface_radius_smooth (C T : V) : ContDiff ℝ ∞ (surfaceRadiusSquared C T) := by
  let d (x : V) := x-C
  have sd : ContDiff ℝ ∞ d := contDiff_id.sub contDiff_const
  exact ((lower.contDiff.comp sd).clm_apply sd).sub (((axisForm T).contDiff.comp sd).pow 2)

/-- A transverse normal of unit length gives the exact derivative 2r on
the cylinder of signed radius r, at every axial coordinate. -/
theorem surface_radius_reading {C T n : V} {a r : ℝ} (tt : dot T T=1) (tn : dot T n=0) (nn : dot n n=1) :
    let x:=C+a • T+r • n
    surfaceRadiusSquared C T x=r^2 ∧ fderiv ℝ (surfaceRadiusSquared C T) x n=2*r := by
  intro x
  have nt : dot n T=0 := (dotProduct_comm ..).trans tn
  have law (s : ℝ) : surfaceRadiusSquared C T (C+a • T+s • n)=s^2 := by
    unfold surfaceRadiusSquared
    rw [show C+a • T+s • n-C=a • T+s • n by abel]
    change dotProduct _ _-(dotProduct _ _)^2=_
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    change a*(a*dot T T+s*dot n T)+s*(a*dot T n+s*dot n n)-(a*dot T T+s*dot T n)^2=s^2
    rw [tt,tn,nt,nn];ring
  have line : HasDerivAt (fun s : ℝ=>C+a • T+s • n) n r := by
    simpa using (hasDerivAt_const r (C+a • T)).add ((hasDerivAt_id r).smul_const n)
  have dr:=((surface_radius_smooth C T).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt r line
  have eq : surfaceRadiusSquared C T ∘ (fun s : ℝ=>C+a • T+s • n)=fun s=>s^2 := funext law
  rw [eq] at dr
  exact ⟨law r,dr.unique (by simpa using (hasDerivAt_id r).pow 2)⟩

/-- For distinct constant principal curvatures, the original immersion
covers a relatively open patch of the very same fixed cylinder on which
the proof places it. Every sufficiently small parameter restriction still
covers a neighborhood in the cylinder at the marked image. -/
theorem principal_immersion_open_cylinder {X e v k z} (p : PrincipalDirectionGerm X e v k z) (ne : k 0≠k 1) :
    ∃ i j : Fin 2,k i≠0 ∧ k j=0 ∧ ∃ C T : V,dot T T=1 ∧
      (∀ᶠ u in 𝓝 z,surfaceRadiusSquared C T (X u)=(k i)⁻¹^2) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),surfaceRadiusSquared C T y=(k i)⁻¹^2 → ∃ u∈U,X u=y := by
  obtain ⟨i,j,hi,hj,C,T,unit,loc⟩:=principal_immersion_cylinder p ne
  have readings : ∀ᶠ u in 𝓝 z,surfaceRadiusSquared C T (X u)=(k i)⁻¹^2 ∧
      fderiv ℝ (surfaceRadiusSquared C T) (X u) (e 2 u)=2*(-(k i)⁻¹) := by
    filter_upwards [loc,p.unit] with u spec fr
    obtain ⟨a,perp,all⟩:=spec
    have x : X u=C+a • T+(-(k i)⁻¹) • e 2 u := by simpa using (all 0).1
    have nn : dot (e 2 u) (e 2 u)=1 := by simpa using fr 2 2
    simpa only [x,neg_sq] using surface_radius_reading (C:=C) (a:=a) (r:= -(k i)⁻¹) unit perp nn
  have hit:=readings.self_of_nhds
  have live : fderiv ℝ (surfaceRadiusSquared C T) (X z) (e 2 z)≠0 := by rw [hit.2];exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (inv_ne_zero hi))
  have law : (surfaceRadiusSquared C T ∘ X) =ᶠ[𝓝 z] fun _=>surfaceRadiusSquared C T (X z) :=
    readings.mono fun _ h=>h.1.trans hit.1.symm
  refine ⟨i,j,hi,hj,C,T,unit,readings.mono (fun _ h=>h.1),fun U hu=>?_⟩
  simpa only [hit.1] using surface_fills_regular_level (contDiffAt_infty.mp p.position 1)
    (contDiffAt_infty.mp (surface_radius_smooth C T).contDiffAt 1) (measured_surface_immersion p) live law hu

end
end Ericksen.Variable
