import Ericksen.EllipticBalls

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- Essential interval enclosure of a representative on an open ball. -/
def ballRange (u : Space → ℝ) (c : Space) (R a b : ℝ) : Prop :=
  ∀ᵐ x : Space, x ∈ ellipticBall c R → u x ∈ Icc a b

/-- Essential Harnack inequality for nonnegative shifts on a ball. The
half-ball admits a single nonnegative lower bound m and upper bound Hm. -/
def shiftHarnack (u : Space → ℝ) (H : ℝ) : Prop :=
  ∀ c : Space, ∀ R a : ℝ, 0 < R →
    (∀ᵐ x : Space, x ∈ ellipticBall c R → a ≤ u x) →
    ∃ m : ℝ, 0 ≤ m ∧ ballRange u c (R/2) (a+m) (a+H*m)

/-- One Harnack application contracts the width of a known interval on
halving the radius. The new endpoints can be chosen in the old interval. -/
theorem harnack_half_range {u : Space → ℝ} {H : ℝ} (hH : 1 ≤ H) (har : shiftHarnack u H)
    {c : Space} {R a b : ℝ} (hR : 0 < R) (ab : a ≤ b) (old : ballRange u c R a b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      b'-a' ≤ (H/(H+1))*(b-a) ∧ ballRange u c (R/2) a' b' := by
  obtain ⟨m,hm,small⟩ := har c R a hR (old.mono fun _ h hx => (h hx).1)
  let δ := (b-a)/(H+1)
  have denom : 0 < H+1 := by linarith
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr ab) denom.le
  have step : (H+1)*δ = b-a := by dsimp [δ]; field_simp
  have ratio : H/(H+1)*(b-a) = H*δ := by dsimp [δ]; ring
  by_cases h : m ≤ δ
  · refine ⟨a,a+H*δ,le_rfl,by nlinarith [mul_nonneg (by linarith : 0 ≤ H) hd],by linarith,by rw [ratio]; linarith,?_⟩
    filter_upwards [small] with x hx hxball
    exact ⟨by linarith [(hx hxball).1],by linarith [(hx hxball).2,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ H)]⟩
  · refine ⟨a+δ,b,by linarith,by nlinarith [mul_nonneg (by linarith : 0 ≤ H) hd],le_rfl,by rw [ratio]; linarith,?_⟩
    filter_upwards [small,old] with x hx ho hxball
    have hx' : x ∈ ellipticBall c R := lt_trans hxball (by linarith : R/2 < R)
    exact ⟨by linarith [(hx hxball).1,lt_of_not_ge h],(ho hx').2⟩

/-- A pointwise oscillation bound at each dyadic scale, valid for the
continuity points of any representative satisfying the essential Harnack inequality. -/
theorem harnack_dyadic_difference {u : Space → ℝ} {H : ℝ} (hH : 1 ≤ H) (har : shiftHarnack u H)
    {c : Space} {R a b : ℝ} (hR : 0 < R) (ab : a ≤ b) (old : ballRange u c R a b)
    (n : ℕ) {p q : Space} (hp : p ∈ ellipticBall c (R*(1/2:ℝ)^n))
    (hq : q ∈ ellipticBall c (R*(1/2:ℝ)^n)) (cp : ContinuousAt u p) (cq : ContinuousAt u q) :
    |u p-u q| ≤ (H/(H+1))^n*(b-a) := by
  have enc (j : ℕ) : ∃ a' b' : ℝ, a' ≤ b' ∧ b'-a' ≤ (H/(H+1))^j*(b-a) ∧
      ballRange u c (R*(1/2:ℝ)^j) a' b' := by
    induction j with
    | zero => exact ⟨a,b,ab,by simp,by simpa using old⟩
    | succ j ih =>
      obtain ⟨s,t,st,width,range⟩ := ih
      obtain ⟨s',t',_,ineq,_,bound,smaller⟩ := harnack_half_range hH har (by positivity) st range
      refine ⟨s',t',ineq,?_,?_⟩
      · apply bound.trans
        rw [pow_succ]
        have nonneg : 0 ≤ H/(H+1) := div_nonneg (by linarith) (by linarith)
        linarith only [mul_le_mul_of_nonneg_left width nonneg, mul_left_comm (H/(H+1)) ((H/(H+1))^j) (b-a), mul_assoc ((H/(H+1))^j) (H/(H+1)) (b-a)]
      · rw [show R*(1/2:ℝ)^(j+1) = (R*(1/2:ℝ)^j)/2 by rw [pow_succ]; ring]
        exact smaller
  obtain ⟨s,t,_,width,range⟩ := enc n
  have hp' := interval_at_continuity range hp cp
  have hq' := interval_at_continuity range hq cq
  exact (abs_le.mpr ⟨by linarith [hp'.1,hq'.2],by linarith [hp'.2,hq'.1]⟩).trans width

end
end Ericksen.Plane.RadialLift
