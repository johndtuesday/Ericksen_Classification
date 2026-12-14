import Ericksen.MovingScrewTangent
import Ericksen.MeridianLimits

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix

/-- In normalized target coordinates the axis point may move to zero.
Only radial bounds and convergence of that point are used, allowing
unbounded axial labels. -/
structure MovingRadialBand (t : MovingMotion) (p : ℕ → V) where
  center : ℕ → V
  shrinks : Tendsto center atTop (𝓝 0)
  centered : AngularBand t.nominal (fun n=>p n-center n)
  origin : centered.center=0

def MovingRadialBand.subsequence {t p} (b : MovingRadialBand t p) (φ : ℕ → ℕ) (mono : StrictMono φ) :
    MovingRadialBand (t.subsequence φ mono) (p ∘ φ) :=
  ⟨b.center ∘ φ,b.shrinks.comp mono.tendsto_atTop,b.centered.subsequence mono,b.origin⟩

/-- Translating both the axis point and the mark leaves the based zoom
of a meridian arclength circle exactly unchanged. -/
theorem moving_circle_zoom (t : MovingMotion) (n : ℕ) (o x : V) (R θ δ : ℝ) :
    curveZoom (markedMeridianCircle (t.motion n) o x R θ) δ=
      curveZoom (markedMeridianCircle t.nominal 0 (x-o) R θ) δ := by
  funext y
  simp only [curveZoom,markedMeridianCircle,meridianCircle,meridianRadial,sub_zero,
    show (t.motion n).spin=t.nominal.spin from rfl]
  congr 1; abel

/-- An actual moving-axis circle straightens after the bracket zoom to
a nonzero direction transverse to the limiting translation. -/
theorem moving_circle_straight {t p} (b : MovingRadialBand t p) {v : V}
    (cv : Tendsto (fun n=>t.nominal.field (p n)) atTop (𝓝 v)) (R : ℝ) (pr : 0<R)
    (θ δ : ℕ → ℝ) (nd : ∀ n,δ n≠0) (small : Tendsto δ atTop (𝓝 0)) :
    let X:=fun n=>curveZoom (markedMeridianCircle (t.motion n) (b.center n) (p n) R (θ n)) (δ n)
    (∀ n,X n 0=0 ∧ ContDiff ℝ 2 (X n)) ∧ ∃ ψ : ℕ → ℕ,StrictMono ψ ∧
      ∃ w : V,dot w w=1 ∧ (∀ a : ℝ,w≠a • v) ∧
        Tendsto (fun n=>deriv (X (ψ n)) 0) atTop (𝓝 w) ∧
        Tendsto (fun n=>deriv (deriv (X (ψ n))) 0) atTop (𝓝 0) := by
  have c : Tendsto (fun n=>t.nominal.field (p n-b.center n)) atTop (𝓝 v):=by
    have eq (n) : t.nominal.field (p n-b.center n)=t.nominal.field (p n)-t.nominal.rotation (b.center n):=by
      simp only [Generator.field,zero_smul,zero_add,map_sub]; abel
    simpa only [eq,map_zero,sub_zero,Function.comp_def] using cv.sub (t.nominal.rotation.continuous.continuousAt.tendsto.comp b.shrinks)
  simpa only [b.origin,moving_circle_zoom] using b.centered.zoomed_meridian_subsequence c R pr θ δ nd small

end
end Ericksen.Plane.ScrewExterior
