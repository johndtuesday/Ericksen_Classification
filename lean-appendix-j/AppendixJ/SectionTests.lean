import AppendixJ.RelativeTransfer

namespace Ericksen.AppendixJ.Section
open MvPolynomial Jet
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 210000

def Relative (s u : ℝ) (a : ℂ) {n m : ℕ} (c : NormalSection n m) :=
  RelativeData (movingIdeal a (firstList (ascending s u)) c) c

theorem Relative.rows {s u : ℝ} {a : ℂ} {n m : ℕ} {c : NormalSection n m}
    {I : Ideal (Poly 17)} (inc : finiteIdeal (ascending s u) ≤ I)
    (hit : cylinderPoint a ∈ zeroLocus I) (data : Relative s u a c) :
    RowsAtSection c (sectionCoordinates I a hit) :=
  relative_section _ a c (section_point_generators I a hit) (short_zero inc hit) data

structure Moving (s u : ℝ) (a b : ℂ) : Prop where
  ordinary : (s : ℂ)*(u-1)*b + (s-u) ≠ 0 → (s : ℂ)*(u-1)*b - (s-u) ≠ 0 →
      b ≠ 0 → (((s : ℂ)-u)*b - (u-1) ≠ 0 ∨
        ((s : ℂ)*(u-1)*b + 5*(s-u) ≠ 0 ∧ 9*((s : ℂ)-u)*b + 41*(u-1) ≠ 0)) →
      Relative s u a (ordinarySection a)
  plus : (s : ℂ)*(u-1)*b + (s-u) = 0 → b-1 ≠ 0 → (s : ℂ)*b-1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → 122*((s : ℂ)*b^2)^2 + 161*((s : ℂ)*b^2) + 6 ≠ 0 →
      Relative s u a plusSection
  minus : (s : ℂ)*(u-1)*b - (s-u) = 0 → b+1 ≠ 0 → (s : ℂ)*b+1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → s+1 ≠ 0 → Relative s u a minusSection
  negative : s = u^2 → (u : ℂ)*b = 1 → b+1 ≠ 0 → b ≠ 11 →
      Relative s u a minusCollisionSection

structure Endpoint (s u : ℝ) (d : Fin 3 → ℝ) : Prop where
  elim : EndpointElimination s u d
  first : d 0 ≠ 0 → Relative s u 0 endpointFirst
  second : d 1 ≠ 0 → Relative s u 0 endpointSecond
  third : d 2 ≠ 0 → Relative s u 0 endpointThird
  gap : s = 2*u-1 → 17447*u-4688 ≠ 0 → Relative s u 0 endpointGap

/-- A sufficient set of polynomial tests, independent of a choice of
prime. Each test uses only the indicated part of the ambient list. -/
structure Polynomials (s u : ℝ) (h : Angle.Simple s u) : Prop where
  fixed : ∀ a : ℂ, a ≠ 0 → Angle.regular s u (a^2) → (Angle.alt s u).eval (a^2) ≠ 0 →
    CubicData (shortSystem s u a) (Angle.input h) a
  quartics : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → collisionDenominator a ≠ 0 →
    QuarticData (fullSystem s u a) a
  poles : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 →
    9*a^4+26*a^2+9 = 0 ∨ a^4+6*a^2+1 = 0 → PoleData (fullSystem s u a)
  endpoint : ∃ d, Endpoint s u d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → Moving s u a (a^2)

theorem Polynomials.chart {s u : ℝ} {h : Angle.Simple s u}
    (data : Polynomials s u h) {I : Ideal (Poly 17)}
    (inc : finiteIdeal (ascending s u) ≤ I) : ChartRows I s u := by
  refine ⟨fixed_data inc h data.fixed,?_,?_⟩
  · intro hit
    obtain ⟨d,e⟩ := data.endpoint
    exact ⟨d,e.elim,fun x => (e.first x).rows inc hit,fun x => (e.second x).rows inc hit,
      fun x => (e.third x).rows inc hit,fun x y => (e.gap x y).rows inc hit⟩
  · intro a ha good hit
    have m := data.moving a ha good
    refine ⟨fun w x y z => (m.ordinary w x y z).rows inc hit,
      fun v w x y z => (m.plus v w x y z).rows inc hit,
      fun v w x y z => (m.minus v w x y z).rows inc hit,
      fun x y z => collision_section inc hit (data.quartics a x y z),?_,
      fun w x y z => (m.negative w x y z).rows inc hit⟩
    intro eq ua pole
    apply pole_section inc hit
    apply data.poles a eq ua
    rcases pole with p | p
    · left
      simpa using (collision_quartic_zero ua 9 26 9).mpr p
    · right
      simpa using (collision_quartic_zero ua 1 6 1).mpr (by simpa using p)

def AllSpectra : Prop :=
  ∀ s u : ℝ, ∀ (pos : 0 < s) (up : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u),
    Polynomials s u (Angle.of_real pos up s1 u1 su)

theorem finite_tests (data : AllSpectra) : Jet.finiteTests := by
  intro s u pos up s1 u1 su I minI _ _
  exact (data s u pos up s1 u1 su).chart minI.1.2

end
end Ericksen.AppendixJ.Section
