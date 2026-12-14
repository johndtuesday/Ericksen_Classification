import AppendixJ.SweepFixed

open Ericksen.AppendixJ MvPolynomial
namespace Stage33Checks

variable {s u : ℝ} {a : ℂ}

-- Actual polynomial identities, including arguments at singular pivots.
example (x : ℝ) : (Balance.matrixOn x).det =
    -103079215104*x^12*(x+1)^16*Jet.shifted (x-1) := Sweep.progression x

example : (Balance.matrixOn 0).det = 0 := by rw [Sweep.progression]; norm_num
example : (Balance.matrixOn (-1)).det = 0 := by rw [Sweep.progression]; norm_num

example (h : 1 < u) : (Balance.matrixOn u).det < 0 :=
  Sweep.progression_negative h

example (hs : 0 < s) (lo : s < 1) (hi : 1 < u) {v w : ℂ}
    (on : s*u = 1) (h : jointNullCenter (s:ℂ) u ![1,v,w])
    (j : Balance.Jacobian s u v w) :
    Jet.progression s u v w ≠ 0 := Sweep.on_nonzero hs lo hi h j on

-- Exact section, actual angle, and the alternate order of the six powers.
example (x : ℂ) : (Sweep.layout x).slots = (ordinarySection x).slots := rfl
example (x : ℂ) : (Sweep.layout x).readings = ordinaryReadings x ∘ Sweep.order := rfl
example : Function.Bijective Sweep.order := Sweep.permutation

example (c : Pivot.Chart s u a) : Section.Relative s u a (Sweep.layout a) :=
  Sweep.ordinary c

-- In particular the ordinary test has no extra E₄ denominator.
example (c : Pivot.Chart s u a) (_ : (Angle.E4 s u).eval (a^2) = 0) :
    Section.Relative s u a (Sweep.layout a) := Sweep.ordinary c

-- Choose H b = u - 1, where the first printed certificate has a pole.
example (c : Pivot.Chart s u a) (_ : ((s:ℂ)-u)*a^2 = u-1) :
    Section.Relative s u a (Sweep.layout a) := Sweep.ordinary c

example (spec : Angle.Simple s u) (nz : a ≠ 0) (ha : a^2 = Third.rankValue s u) :
    ¬Pivot.Chart s u a :=
  fun c => (Sweep.chart_iff spec nz).mp c (.inr ha)

example (spec : Angle.Simple s u) (nz : a ≠ 0) (ha : a^2 = -Third.rankValue s u) :
    ¬Pivot.Chart s u a :=
  fun c => (Sweep.chart_iff spec nz).mp c (.inl ha)

example (spec : Angle.Simple s u) : (Sweep.possible s u).card = 6 := Sweep.size spec

example (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (m : Fin 3) :
    (Sweep.axisSet ![(s:ℂ),1,(u:ℂ)] m).card = 6 := Sweep.axis_size hs hu lo m

example (spec : Angle.Simple s u) (I : Ideal (Section.Poly 17)) [I.IsPrime]
    (inc : Jet.finiteIdeal (Jet.ascending s u) ≤ I)
    (nz : a ≠ 0) (hit : cylinderPoint a ∈ zeroLocus I)
    (off : a^2 ≠ -Third.rankValue s u) (other : a^2 ≠ Third.rankValue s u) :
    Algebra.trdeg ℂ (Section.Poly 17 ⧸ I) ≤ 3 :=
  Sweep.component_bound spec inc nz (not_or.mpr ⟨off,other⟩) hit

example (off : u*s ≠ 1) (h : Sweep.sixOrders Sweep.Generic s u) :
    Sweep.Required s u := (Sweep.off_required off).mpr h

example (on : u*s = 1) (h : Sweep.Required s u) :
    Sweep.Special (u/s) (1/s) ∧ Sweep.Special (s/u) (1/u) :=
  ((Sweep.on_required on).mp h).2

example (h : Sweep.Tests) : Jet.finiteTests := Sweep.finite h
example (h : Third.AllChecks) : Sweep.Tests := Sweep.tests_of_old h

-- Both E₄ and (s-u)a²-(u-1) vanish at this ordinary angle.
example :
    (Angle.E4 5 3).eval ((1:ℂ)^2) = 0 ∧
    ((5:ℂ)-3)*1^2 = 3-1 ∧
    Section.Relative (5:ℝ) (3:ℝ) 1 (Sweep.layout 1) := by
  refine ⟨?_,by norm_num,Sweep.ordinary ?_⟩
  · norm_num [Angle.E4,Angle.step,Angle.H,Polynomial.eval_add,Polynomial.eval_mul]
  · refine ⟨Angle.of_real (by norm_num : (0:ℝ)<5) (by norm_num : (0:ℝ)<3)
      (by norm_num) (by norm_num) (by norm_num),by norm_num,?_,?_⟩ <;>
      norm_num [Pivot.ratio,Pivot.gap]

-- The G₊ collision on E₄ must stay outside this chart.
example :
    (Angle.E4 16 4).eval ((Complex.I/2)^2) = 0 ∧
    ¬ Pivot.Chart 16 4 (Complex.I/2) := by
  have h : (Complex.I/2)^2 = -1/4 := by norm_num [div_pow]
  refine ⟨?_,fun c => c.plus ?_⟩
  · rw [h]
    norm_num [Angle.E4,Angle.step,Angle.H,Polynomial.eval_add,Polynomial.eval_mul]
  · rw [h]
    norm_num [Pivot.ratio,Pivot.gap]

#print axioms Ericksen.AppendixJ.Sweep.progression
#print axioms Ericksen.AppendixJ.Sweep.ordinary
#print axioms Ericksen.AppendixJ.Sweep.contact
#print axioms Ericksen.AppendixJ.Sweep.through_point
#print axioms Ericksen.AppendixJ.Sweep.one_spectrum
#print axioms Ericksen.AppendixJ.Sweep.finite

end Stage33Checks
