import Ericksen.OrbitQuotientIsometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Phase
noncomputable section

/-- Second derivative of the measured physical length f(r) along two quotient
coordinates, including the radial coordinate's own second derivative. -/
theorem orbit_partial_comp_second {r : P → ℝ} {f : ℝ → ℝ} {x : P}
    (hr : ContDiffAt ℝ 2 r x) (hf : ContDiffAt ℝ 2 f (r x)) (i j : Fin 2) :
    partial₂ i (partial₂ j (f ∘ r)) x = deriv (deriv f) (r x)*partial₂ i r x*partial₂ j r x+
      deriv f (r x)*partial₂ i (partial₂ j r) x := by
  have dr := hr.differentiableAt (by norm_num)
  have df : DifferentiableAt ℝ (deriv f) (r x) := ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
  have near : partial₂ j (f ∘ r) =ᶠ[𝓝 x] fun y => (deriv f ∘ r) y * partial₂ j r y := by
    filter_upwards [hr.eventually (by norm_num),hr.continuousAt.eventually (hf.eventually (by norm_num))] with y h k
    exact orbit_partial_comp (k.differentiableAt (by norm_num)).hasDerivAt (h.differentiableAt (by norm_num)) j
  rw [partial_germ near,partial_product (df.comp x dr) (partial_differentiable hr j),orbit_partial_comp df.hasDerivAt dr]
  rfl

/-- A radial Hessian f″ = λ, w′ f′ = 2λw pulls back through an actual C²
measurement of the metric dr²+w(r)dη² in orthogonal labels. The three
Christoffel terms follow from differentiating the metric agreement. -/
theorem orbit_hessian_pullback {r η E F : P → ℝ} {w f : ℝ → ℝ} {x : P} {lam : ℝ}
    (hr : ContDiffAt ℝ 2 r x) (he : ContDiffAt ℝ 2 η x) (hf : ContDiffAt ℝ 2 f (r x))
    (dw : DifferentiableAt ℝ w (r x)) (nzE : E x≠0) (nzF : F x≠0)
    (tt : orbitGram r η w 0 0 =ᶠ[𝓝 x] E) (xx : orbitGram r η w 1 1 =ᶠ[𝓝 x] F)
    (cross : orbitGram r η w 0 1 =ᶠ[𝓝 x] fun _ => 0)
    (rad : deriv (deriv f) (r x)=lam) (ang : deriv w (r x)/2*deriv f (r x)=lam*w (r x)) :
    orthogonalOrbitHessian E F (f ∘ r) x lam := by
  obtain ⟨t,l,m⟩:=orbit_radial_connection hr he dw.hasDerivAt nzE nzF tt xx cross
  have grad (i) := orbit_partial_comp (hf.differentiableAt (by norm_num)).hasDerivAt
    (hr.differentiableAt (by norm_num)) i
  have gt:=tt.self_of_nhds;have gx:=xx.self_of_nhds;have gm:=cross.self_of_nhds
  dsimp only [orbitGram] at gt gx gm
  simp only [orthogonalOrbitHessian,orbit_partial_comp_second hr hf,grad,rad]
  constructor
  · linear_combination deriv f (r x)/2*t + lam*gt + (partial₂ 0 η x)^2*ang
  constructor
  · linear_combination deriv f (r x)/2*l + lam*gx + (partial₂ 1 η x)^2*ang
  · linear_combination deriv f (r x)/2*m + lam*gm + (partial₂ 0 η x*partial₂ 1 η x)*ang

/-- Replacing the length by a function agreeing on the neighborhood preserves
all three coordinate Hessian entries. Equality at a single point is insufficient. -/
theorem orbit_hessian_germ {E F f g : P → ℝ} {x : P} {lam : ℝ} (eq : f =ᶠ[𝓝 x] g)
    (hf : orthogonalOrbitHessian E F f x lam) : orthogonalOrbitHessian E F g x lam := by
  have first (i) := partial_germ eq i
  have second (i j : Fin 2) := partial_germ ((eventually_eventually_nhds.mpr eq).mono fun _ e => partial_germ e j) i
  simpa only [orthogonalOrbitHessian,←first,←second] using hf

/-- A local C² pair of screw labels, together with actual orbit-length and
quotient metric agreement, suffices for the three Hessian laws in leaf labels.
The angular speed is nonzero and the marked radius positive; pitch may vanish. -/
theorem measured_screw_hessian {r η E F b : P → ℝ} {x : P} {ω τ : ℝ}
    (hr : ContDiffAt ℝ 2 r x) (he : ContDiffAt ℝ 2 η x) (ho : ω≠0) (rp : 0<r x)
    (nzE : E x≠0) (nzF : F x≠0)
    (tt : orbitGram r η (screwTransverse ω τ) 0 0 =ᶠ[𝓝 x] E)
    (xx : orbitGram r η (screwTransverse ω τ) 1 1 =ᶠ[𝓝 x] F)
    (cross : orbitGram r η (screwTransverse ω τ) 0 1 =ᶠ[𝓝 x] fun _ => 0)
    (value : screwLength ω τ ∘ r =ᶠ[𝓝 x] b) :
    orthogonalOrbitHessian E F b x ((2*ω*τ)^2/(4*(b x)^3)) := by
  have pos : 0<ω^2*(r x)^2+τ^2 := add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ho) (by positivity)) (sq_nonneg _)
  have sn : ContDiffAt ℝ 2 (fun t : ℝ => ω^2*t^2) (r x) := contDiffAt_const.mul (contDiffAt_id.pow 2)
  have sd := sn.add (contDiffAt_const (c:=τ^2))
  have smooth : ContDiffAt ℝ 2 (screwLength ω τ) (r x) := sd.sqrt pos.ne'
  have dw : DifferentiableAt ℝ (screwTransverse ω τ) (r x) := (sn.differentiableAt (by norm_num)).div (sd.differentiableAt (by norm_num)) pos.ne'
  have h:=screw_length_hessian (τ:=τ) ho rp
  have law:=orbit_hessian_pullback hr he smooth dw nzE nzF tt xx cross h.1 h.2
  have atMark : screwLength ω τ (r x)=b x := value.self_of_nhds
  rw [atMark] at law
  exact orbit_hessian_germ value law

end
end Ericksen.OneTwist
