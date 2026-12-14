import AppendixJ.FlashAccurate

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Read the quadratic form on the seven free directions, but read
the cubic restriction only after passing to the collision plane. -/
variable {s u : ℝ} {a : ℂ}

theorem comparison {z : Axial.Path} {x : Fin 17 → Coeffs} {y : Axial.Y}
    (h : Regular a) (hz : ∀ i, Represents a (freeVars y) (x i) (shift a z i))
    (h0 : z 0 = 0) (h1 : z 1 = 0) (h4 : z 4 = 0)
    (r : Axial.Source) (n : ℕ) (v : Axial.Terms)
    (ok : (((extract x (corrected r.index) n).scale ⟨r.scale,0⟩).add (target v)).check = true) :
    r.scale.read a 0 * (aeval z (difference a r.index)).coeff n =
      Axial.read a (Axial.monomial y) v := by
  have startEq := extract_eq h hz (corrected r.index) n
  have endEq : Bag.Gives a (freeVars y) (target v) (-Axial.read a (Axial.monomial y) v) :=
    fun _ => target_read a y v
  have e := Bag.Gives.zero h ((startEq.scale ⟨r.scale,0⟩).add endEq) ok
  rw [at_cut a z h0 h1 h4]
  simpa only [Ratio.read,pow_zero,div_one,← sub_eq_add_neg,sub_eq_zero] using e

theorem plane_value (a x t : ℂ) (w : Form) :
    Axial.read a (Axial.monomial (pt x t)) [(137438953473,.mul (.mul (.c 2) .h) w)] =
    2*a*w.read a 0*(x^2*t) := by
  norm_num [Axial.read,Form.read,Axial.monomial,pt,Minus.Sparse.mon,Fin.ofNat']
  exact Or.inl (mul_comm _ _)

def Sound (r : Axial.Source) :=
  noLinear r = true ∧ onTwo r = true ∧ onThree r = true

def Low (a : ℂ) (r : Axial.Source) (p : Axial.Q) :=
  (∀ y, Polar.sample 2 y p = Axial.read a (Axial.monomial y) r.quadratic) ∧
  (∀ x t, Polar.sample 3 (collisionPlane a x t) p =
    2*a*r.planeCoeff.read a 0*(x^2*t))

theorem sampled (b : Place s u a) (p : Ready) (H : Axial.PivotGraph s u a)
    (r : Axial.Source) (ok : Sound r) :
    Low a r (Axial.pull (Axial.extend H) r (difference a r.index)) := by
  have hi := order_two b r ok.1
  constructor
  · intro y
    obtain ⟨c,d,e⟩ := line_cuts a y
    rw [Axial.pull,Polar.sample_scale,Axial.coefficient H (by decide) (line_works b p y) hi]
    exact comparison b.toRegular (line_ok a y) c d e r 2 r.quadratic ok.2.1
  · intro x t
    obtain ⟨c,d,e⟩ := lifted_cuts a x t
    rw [Axial.pull,Polar.sample_scale,Axial.coefficient H (by decide) (plane_works b p x t) hi,
      ← plane_value a x t]
    exact comparison b.toRegular (plane_ok a x t) c d e r 3 _ ok.2.2

end
end Ericksen.AppendixJ.Collision
