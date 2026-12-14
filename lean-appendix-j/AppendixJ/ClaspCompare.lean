import AppendixJ.ClaspSteps
import AppendixJ.ArcsFinish

namespace Ericksen.AppendixJ.Contact
open MvPolynomial Jet Section Radix Collision ArcJet
noncomputable section
set_option maxHeartbeats 60000000
set_option maxRecDepth 45000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Source PivotGraph pull)

/-- The markers govern collection of like terms. They have no effect
on the polynomial or on its Taylor coefficients. -/
def unmark : Expr → Expr :=
  Expr.rec (motive := fun _ => Expr) Expr.x .zero
    (fun _ _ p q => .add p q) (fun _ _ p q => .mul p q)
    (fun c _ p => .scale c p) (fun _ p => p)

theorem unmark_eq (e : Expr) : (unmark e).realize a = e.realize a := by
  induction e <;> simp_all only [unmark,Expr.realize]

def matchesRow (p : Step) (e : Expr) := same (unmark p.expr) (unmark e)
def matchesTerms (p : Step) (r : Source) (d : ℕ) (v : Axial.Terms) :=
  cleared (((p.coeff d).scale ⟨r.scale,0⟩).add (target v))

theorem read_on_curve (b : Place s u a) (p : Step) (r : Source)
    (sameRow : matchesRow p (corrected r.index) = true)
    (d : ℕ) (v : Axial.Terms) (ok : matchesTerms p r d v = true) (y : Axial.Y) :
    r.scale.read a 0 * (aeval (curvePath a y) (difference a r.index)).coeff d =
      Axial.read a (Axial.monomial y) v := by
  obtain ⟨h0,h1,h4⟩ := curve_cuts a y
  have eq : p.expr.realize a = (corrected r.index).realize a := by
    rw [← unmark_eq p.expr,same_ok _ _ sameRow,unmark_eq]
  have startEq := p.valid b.toRegular (curve_ok a y) d
  have endEq : Bag.Gives a (freeVars y) (target v) (-Axial.read a (Axial.monomial y) v) :=
    fun _ => target_read a y v
  have e := Bag.Gives.zero b.toRegular ((startEq.scale ⟨r.scale,0⟩).add endEq) (cleared_check ok)
  rw [at_cut a _ h0 h1 h4,← eq]
  simpa only [Ratio.read,pow_zero,div_one,← sub_eq_add_neg,sub_eq_zero] using e

def VerifiedAt (r : Source) (n : ℕ) (v : Axial.Terms) : Prop :=
  ∃ p, matchesRow p (corrected r.index) = true ∧ matchesTerms p r n v = true

theorem cubic (b : Place s u a) (H : PivotGraph s u a) (r : Source) (z : flat r = true)
    (t : VerifiedAt r 3 r.cubic) : CubicValue H r := by
  obtain ⟨p,h,k⟩ := t
  intro y
  rw [ArcJet.row,pull,Polar.sample_scale,Axial.coefficient H (by decide) (curve_works b pivots_checked y)
    (vanishes_twice b r z)]
  exact read_on_curve b p r h 3 _ k y

theorem quadratic (b : Place s u a) (H : PivotGraph s u a) (r : Source) (z : flat r = true)
    (t : VerifiedAt r 2 r.quadratic) : QuadValue H r := by
  obtain ⟨p,h,k⟩ := t
  intro y
  have path := curve_works b pivots_checked y
  have low : Axial.Approx s u a 2 y (curvePath a y) :=
    ⟨path.centered,path.coordinates,path.vanish.trans
      (Ideal.comap_mono (Ideal.pow_le_pow_right (by decide : 2 ≤ 3)))⟩
  rw [ArcJet.row,pull,Polar.sample_scale,Axial.coefficient H (by decide) low (vanishes_twice b r z)]
  exact read_on_curve b p r h 2 _ k y

end
end Ericksen.AppendixJ.Contact
