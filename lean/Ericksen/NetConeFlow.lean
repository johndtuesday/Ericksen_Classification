import Ericksen.NetConeTransport
import Mathlib.Analysis.Complex.TaylorSeries
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Along a complex integral curve, the parameter derivative of any polynomial
observable is evaluation of its polynomial Lie derivative. -/
theorem net_curve_polynomial_derivative {g : ℂ → Fin 9 → ℂ} {i : Fin 3} {z : ℂ}
    (ode : ∀ j, HasDerivAt (fun t => g t j) (eval (g z) (netComplexField i j)) z)
    (p : MvPolynomial (Fin 9) ℂ) :
    HasDerivAt (fun t => eval (g t) p) (eval (g z) (mkDerivation ℂ (netComplexField i) p)) z := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const z c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp =>
    simpa [Derivation.leibniz,smul_eq_mul,add_comm,mul_comm] using hp.mul (ode j)

/-- Every time jet on an open complex time domain equals the corresponding
repeated field derivative evaluated on the trajectory. -/
theorem net_curve_jets {D : Set ℂ} (op : IsOpen D) {g : ℂ → Fin 9 → ℂ} {i : Fin 3}
    (ode : ∀ z ∈ D, ∀ j, HasDerivAt (fun t => g t j) (eval (g z) (netComplexField i j)) z)
    (p : MvPolynomial (Fin 9) ℂ) (n : ℕ) :
    ∀ z ∈ D, iteratedDeriv n (fun t => eval (g t) p) z = eval (g z) (netFieldWord (List.replicate n i) p) := by
  induction n with
  | zero => simp [netFieldWord]
  | succ n ih =>
    intro z hz
    have eq : iteratedDeriv n (fun t => eval (g t) p) =ᶠ[𝓝 z]
        fun t => eval (g t) (netFieldWord (List.replicate n i) p) :=
      Filter.mem_of_superset (op.mem_nhds hz) fun t ht => ih t ht
    rw [iteratedDeriv_succ,eq.deriv_eq,List.replicate_succ]
    exact (net_curve_polynomial_derivative (ode z hz) _).deriv

/-- On any connected open complex time domain, every integral curve of a
determined field starting on the patch cone stays there. This includes
singular starting states and uses only the coordinate differential equations. -/
theorem net_cone_flow_preserves {U : Set V} (opu : IsOpen U) {S : V → Vec 9} {e : Fin 3 → V → V}
    (reg : ∀ y ∈ U, ∀ j, DifferentiableAt ℝ (fun z => S z j) y) (h : follows U S e netEvolutionFields)
    {D : Set ℂ} (op : IsOpen D) (conn : IsPreconnected D) {g : ℂ → Fin 9 → ℂ} {i : Fin 3}
    (ode : ∀ z ∈ D, ∀ j, HasDerivAt (fun t => g t j) (eval (g z) (netComplexField i j)) z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (start : g z₀ ∈ netPatchCone U S) :
    ∀ z ∈ D, g z ∈ netPatchCone U S := by
  intro z hz p hp
  have member : p ∈ vanishingIdeal (netPatchCone U S) := (net_patch_ideal U S).symm ▸ hp
  let f := fun t => eval (g t) p
  have diff : DifferentiableOn ℂ f D := fun t ht =>
    (net_curve_polynomial_derivative (ode t ht) p).differentiableAt.differentiableWithinAt
  have jets (n : ℕ) : iteratedDeriv n f z₀ = 0 :=
    (net_curve_jets op ode p n z₀ hz₀).trans (net_patch_words_vanish opu reg h member _ _ start)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz₀)
  have germ : f =ᶠ[𝓝 z₀] 0 := Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hr) fun t ht => by
    change f t = 0
    rw [←Complex.taylorSeries_eq_on_ball (diff.mono sub) ht]
    simp [jets]
  exact (diff.analyticOnNhd op).eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hz₀ germ hz
end
end Ericksen.OneTwist
