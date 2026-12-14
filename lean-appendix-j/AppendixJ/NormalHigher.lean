import AppendixJ.NormalIteration

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℝ} {a : ℂ}

def inverse {s u a : ℂ} (c : Chart s u a) := Classical.choose (inverse_exists c)

theorem is_inverse {s u a : ℂ} (c : Chart s u a) : IsInverse s u a (inverse c) :=
  Classical.choose_spec (inverse_exists c)

def graph (c : Chart s u a) := improve s u a (inverse c) (tangent s u a)

theorem approximation (c : Chart s u a) : Approx s u a (graph c) :=
  corrected_graph c (is_inverse c)

theorem near_graph (c : Chart s u a) {Z : Fin 17 → Poly 7} (h : Approx s u a Z) (i) :
    Z i - graph c i ∈ Section.vars 7^3 := by
  obtain ⟨G,gt⟩ := solved c (K:=pivotIdeal s u a) le_rfl
  simpa only [sub_sub_sub_cancel_right] using (Section.vars 7^3).sub_mem
    (h.precision G gt i) ((approximation c).precision G gt i)

theorem transfer_check (c : Chart s u a) {Z : Fin 17 → Poly 7} (h : Approx s u a Z)
    {p g} (test : agrees Z p 3 g) : agrees (graph c) p 3 g := by
  have e := quadratic_gain h.center (approximation c).center (near_graph c h) test.1
  rw [aeval_eq_bind₁,aeval_eq_bind₁] at e
  refine ⟨test.1,test.2.1,?_⟩
  simpa only [sub_sub_sub_cancel_left] using (Section.vars 7^4).sub_mem test.2.2 e

/-- The cubic is compared on the graph constructed from the equations.
The remaining tests require no first-order data or choice of lift. -/
def Higher (s u : ℝ) (a : ℂ) : Prop :=
  ∃ w q, Quadratics s u a w q ∧ ∀ c : Chart s u a, ∃ (b : Fin 6 → ℂ) (l n : ℂ) (g : Poly 7),
    agrees (graph c) (combine (corrected s u a w) b l n) 3 g ∧
    ∀ x t, eval (collisionPlane a x t) g = t^2*(x+Angle.slope s u (a^2)*t)

theorem higher_iff (c : Chart s u a) : Higher s u a ↔ Coefficients s u a := by
  constructor
  · rintro ⟨w,q,qu,cb⟩
    obtain ⟨b,l,n,g,test,plane⟩ := cb c
    exact ⟨remaining c.spec,w,q,qu,graph c,b,l,n,g,approximation c,test,plane⟩
  · rintro ⟨_,w,q,qu,Z,b,l,n,g,h,test,plane⟩
    exact ⟨w,q,qu,fun d => ⟨b,l,n,g,transfer_check d h test,plane⟩⟩

end
end Ericksen.AppendixJ.Normal
