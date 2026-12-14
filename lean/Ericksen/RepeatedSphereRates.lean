import Ericksen.Compatibility
namespace Ericksen.Repeated
open Filter Topology Ericksen.Local
open scoped ContDiff
noncomputable section
/-- Two real coordinates on a local angular chart. -/
abbrev SurfacePoint := Fin 2 → ℝ

/-- Directional derivative in coordinates on the angular section of the cone. -/
def surfaceRate (X : SurfacePoint → SurfacePoint) (f : SurfacePoint → ℝ) (p : SurfacePoint) : ℝ :=
  fderiv ℝ f p (X p)

/-- Coordinate expression for the Lie bracket on the two-dimensional section. -/
def surfaceBracket (X Y : SurfacePoint → SurfacePoint) (p : SurfacePoint) : SurfacePoint :=
  fderiv ℝ Y p (X p)-fderiv ℝ X p (Y p)

/-- The frame commutator acts on a scalar by its actual Cartesian derivative. -/
theorem surface_commutator {X Y : SurfacePoint → SurfacePoint} {f : SurfacePoint → ℝ} {p : SurfacePoint}
    (hf : ContDiffAt ℝ 2 f p) (hx : DifferentiableAt ℝ X p) (hy : DifferentiableAt ℝ Y p) :
    surfaceRate X (surfaceRate Y f) p-surfaceRate Y (surfaceRate X f) p=fderiv ℝ f p (surfaceBracket X Y p) := by
  have df:=(hf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have sym:=hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (X p) (Y p)
  unfold surfaceRate surfaceBracket
  simp only [fderiv_clm_apply df hy,fderiv_clm_apply df hx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [sym];abel

/-- Read the commutator in a frame satisfying [v,m] = K v − B m. -/
theorem surface_frame_commutator {v m : SurfacePoint → SurfacePoint} {f : SurfacePoint → ℝ} {p : SurfacePoint}
    {K B : ℝ} (hf : ContDiffAt ℝ 2 f p) (hv : DifferentiableAt ℝ v p) (hm : DifferentiableAt ℝ m p)
    (br : surfaceBracket v m p=K • v p-B • m p) :
    surfaceRate v (surfaceRate m f) p-surfaceRate m (surfaceRate v f) p=
      K*surfaceRate v f p-B*surfaceRate m f p := by
  rw [surface_commutator hf hv hm,br,map_sub,map_smul,map_smul];rfl

/-- A nontrivial positive stretching ratio separates the two curvature equations on the unit section. -/
theorem separate_spherical_curvatures {t K B vB mK : ℝ} (pt : 0<t) (nt : t≠1)
    (original : 1= -(vB+B^2)-(mK+K^2)) (stretched : 1= -(vB+B^2)-(mK+K^2)/t^2) :
    mK= -K^2 ∧ vB= -1-B^2 := by
  have h : (t^2-1)*(mK+K^2)=0 := by
    field_simp [pt.ne'] at stretched
    linear_combination t^2*original-stretched
  have nz : t^2-1≠0 :=by intro e; apply nt;nlinarith [mul_ne_zero (sub_ne_zero.mpr nt) (show t+1≠0 by positivity)]
  have k:=(mul_eq_zero.mp h).resolve_left nz
  constructor <;> linarith
end
end Ericksen.Repeated
