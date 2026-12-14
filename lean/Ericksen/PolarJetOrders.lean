import Ericksen.PolarJetAlgebra

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame
variable {T : Type*} {r : T → ℝ} {x : T → V} {F G : T → V → ℝ} {p q : ℕ}

/-- Uniform scaled two-jet of order p on any family of marked germs. All choices
of the lifted longitude can belong to the same index set. -/
def PoleJetOrder {T : Type*} (r : T → ℝ) (x : T → V) (p : ℕ) (F : T → V → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t, PoleScalarJet (r t) (x t) (F t) (A*(r t)^p)

/-- A germ identity on every chart preserves a common order and constant. -/
theorem pole_order_congr (h : PoleJetOrder r x p F) (eq : ∀ t, F t =ᶠ[𝓝 (x t)] G t) :
    PoleJetOrder r x p G := by
  obtain ⟨A,hA,h⟩ := h; exact ⟨A,hA,fun t => pole_jet_congr (eq t) (h t)⟩

/-- A bounded family of chartwise constant coefficients has order zero. -/
theorem pole_order_coeff (r : T → ℝ) (x : T → V) (c : T → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ t, |c t| ≤ A) : PoleJetOrder r x 0 (fun t _ => c t) := by
  exact ⟨A,hA,fun t => by simpa using pole_jet_mono (pole_jet_const (r t) (x t) (c t)) (h t)⟩

/-- Products add the orders of vanishing of two scaled derivative bounds. -/
theorem pole_order_mul (h : PoleJetOrder r x p F) (k : PoleJetOrder r x q G) :
    PoleJetOrder r x (p+q) (fun t y => F t y*G t y) := by
  obtain ⟨A,hA,h⟩ := h; obtain ⟨B,hB,k⟩ := k
  refine ⟨4*(A*B),by positivity,fun t => ?_⟩
  convert pole_jet_mul (h t) (k t) using 1
  rw [pow_add]; ring

/-- Two terms of the same order have a common bound for their sum. -/
theorem pole_order_add (h : PoleJetOrder r x p F) (k : PoleJetOrder r x p G) :
    PoleJetOrder r x p (fun t y => F t y+G t y) := by
  obtain ⟨A,hA,h⟩ := h; obtain ⟨B,hB,k⟩ := k
  exact ⟨A+B,add_nonneg hA hB,fun t => by simpa only [add_mul] using pole_jet_add (h t) (k t)⟩

/-- Division by a uniformly separated order-zero denominator preserves the numerator order. -/
theorem pole_order_div (h : PoleJetOrder r x p F) (k : PoleJetOrder r x 0 G)
    (floor : ∀ t, 1/2 ≤ G t (x t)) : PoleJetOrder r x p (fun t y => F t y/G t y) := by
  obtain ⟨A,hA,k⟩ := k
  have hi : PoleJetOrder r x 0 (fun t y => (G t y)⁻¹) := by
    refine ⟨2+4*A+16*A^2,by positivity,fun t => ?_⟩
    simpa using pole_jet_inv (by simpa using k t : PoleScalarJet _ _ _ A) (floor t)
  simpa only [Nat.add_zero,div_eq_mul_inv] using pole_order_mul h hi

/-- A higher order implies any lower order on a positive subcap of radius at most one. -/
theorem pole_order_lower (h : PoleJetOrder r x p F) (pq : q ≤ p) (r0 : ∀ t, 0≤r t) (r1 : ∀ t,r t≤1) :
    PoleJetOrder r x q F := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A,hA,fun t => pole_jet_mono (h t)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (r0 t) (r1 t) pq) hA)⟩

end
end Ericksen.Plane.Dilation
