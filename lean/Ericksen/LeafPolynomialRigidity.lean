import Ericksen.MixedLapseNonvanishing
import Mathlib.Algebra.Polynomial.Roots
namespace Ericksen.OneTwist
open Filter Topology Set Polynomial
noncomputable section

/-- A continuous real germ taking values in the roots of one nonzero
polynomial is locally constant. This also covers a multiple root. -/
theorem locally_constant_of_polynomial {L : ℝ → ℝ} {x : ℝ} (P : ℝ[X]) (nz : P≠0)
    (ct : ContinuousAt L x) (zero : ∀ᶠ t in 𝓝 x,P.eval (L t)=0) :
    L =ᶠ[𝓝 x] fun _=>L x := by
  let other:=P.roots.toFinset.erase (L x)
  have outside : L x∈(↑other : Set ℝ)ᶜ := by simp [other]
  have near:=ct.tendsto.eventually (other.finite_toSet.isClosed.isOpen_compl.mem_nhds outside)
  filter_upwards [near,zero] with t ht h
  by_contra ne
  exact ht (Finset.mem_erase.mpr ⟨ne,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr h)⟩)

/-- The tangential Gauss equation cannot sustain a nonzero drift of
a positive length satisfying L'=k/L⁵. Multiplication by L¹² gives a
polynomial with nonzero constant term −5ck² when k is nonzero. -/
theorem gauss_inverse_fifth_rigidity {L : ℝ → ℝ} {x k c h a b : ℝ} (hc : c≠0)
    (reg : ∀ᶠ t in 𝓝 x,DifferentiableAt ℝ L t ∧ 0<L t)
    (speed : ∀ᶠ t in 𝓝 x,deriv L t=k/L t^5)
    (gauss : ∀ᶠ t in 𝓝 x,c*deriv (deriv L) t/L t+h/L t^2=a+b/L t^4) : k=0 := by
  by_contra nk
  let P : ℝ[X] := C (-5*c*k^2)+C h*X^10-C a*X^12-C b*X^8
  have nonzero : P≠0 := by
    intro eq
    have ev:=congrArg (Polynomial.eval 0) eq
    simp [P] at ev
    rcases ev with h|h <;> contradiction
  have poly : ∀ᶠ t in 𝓝 x,P.eval (L t)=0 := by
    filter_upwards [reg,eventually_eventually_nhds.mpr speed,gauss] with t r s g
    have nz:=r.2.ne'
    have derivLaw := (hasDerivAt_const t k).div (r.1.hasDerivAt.pow 5) (pow_ne_zero _ nz)
    have acc:= (derivLaw.congr_of_eventuallyEq s).deriv
    change deriv (deriv L) t=(0*L t^5-k*(5*L t^(5-1)*deriv L t))/(L t^5)^2 at acc
    rw [s.self_of_nhds] at acc
    rw [acc] at g
    simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination (norm := (field_simp [nz];ring)) (L t)^12*g
  have fixed:=locally_constant_of_polynomial P nonzero reg.self_of_nhds.1.continuousAt poly
  have dy : deriv L x=0:=((hasDerivAt_const x (L x)).congr_of_eventuallyEq fixed).deriv
  exact (div_ne_zero nk (pow_ne_zero _ reg.self_of_nhds.2.ne')) (speed.self_of_nhds.symm.trans dy)

/-- If L² is affine in the shift T on a fixed line and L⁴T' is
constant, the Gauss equation forces the length derivative to vanish.
The affine slope is allowed to be zero. -/
theorem affine_shift_gauss_rigidity {L T : ℝ → ℝ} {x α β g c h a b : ℝ} (hc : c≠0)
    (reg : ∀ᶠ t in 𝓝 x,DifferentiableAt ℝ L t ∧ 0<L t ∧ HasDerivAt T (g/L t^4) t)
    (affine : ∀ᶠ t in 𝓝 x,L t^2=α+β*T t)
    (gauss : ∀ᶠ t in 𝓝 x,c*deriv (deriv L) t/L t+h/L t^2=a+b/L t^4) : deriv L x=0 := by
  have speed : ∀ᶠ t in 𝓝 x,deriv L t=(β*g/2)/L t^5 := by
    filter_upwards [reg,eventually_eventually_nhds.mpr affine] with t r eq
    have d:= (r.1.hasDerivAt.pow 2).unique (((r.2.2.const_mul β).const_add α).congr_of_eventuallyEq eq)
    change 2*L t^(2-1)*deriv L t=β*(g/L t^4) at d
    linear_combination (norm := (field_simp [r.2.1.ne'];ring)) d/(2*L t)
  have k:=gauss_inverse_fifth_rigidity hc (reg.mono fun _ r=>⟨r.1,r.2.1⟩) speed gauss
  simpa only [k,zero_div] using speed.self_of_nhds
end
end Ericksen.OneTwist
