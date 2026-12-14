import AppendixJ.ExactComparison
import AppendixJ.MinusTasks

/-! The negative rank locus, for either pair of measurements. -/
namespace Ericksen.AppendixJ.Exact
open Section Sweep
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000

/-- The endpoint sections are required in all planar orders. The fixed
positive section is required only at a collision. -/
structure Remaining (s u : ℝ) : Prop where
  endpoint : Radix.Gap.Sections s u
  collision : ∀ a : ℂ, s = u^2 → (u:ℂ)*a^2 = -1 → Plus.Collision s u a

def Tasks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Remaining s u

def AtSpectrum (s u : ℝ) := sixOrders Remaining s u

def Middle (s u : ℝ) := Radix.Gap.Sections s u ∧
  ∀ a : ℂ, (u:ℂ)*a^2 = -1 → Plus.Collision s u a

variable {s u : ℝ} {a : ℂ}

theorem negative (spec : Angle.Simple s u) (pos : 0 < s) (off : s ≠ u^2)
    (e : a^2 = Third.rankValue s u) : Relative s u a minusSection :=
  Minus.open_section spec pos off e (comparison (Minus.domain spec e))

theorem negative_progression (spec : Angle.Simple s u) (on : s = u^2)
    (e : a^2 = Third.rankValue s u) (good : a^2 ≠ 11) :
    Relative s u a minusCollisionSection :=
  Minus.progression_section spec on e good (comparison (Minus.domain spec e))

theorem complete (spec : Angle.Simple s u) (p : Remaining s u) : Minus.Remaining s u :=
  ⟨p.endpoint,fun _ _ e => residual (Minus.domain spec e),p.collision⟩

theorem reduce (p : Tasks) : Minus.Tasks :=
  fun _ _ h k f g t => complete (Angle.of_real h k f g t) (p _ _ h k f g t)

theorem finite (p : Tasks) : Jet.finiteTests := Minus.finite (reduce p)

theorem outer (off : s ≠ u^2) (p : Radix.Gap.Sections s u) : Remaining s u :=
  ⟨p,fun _ e => (off e).elim⟩

theorem middle_data (p : Middle s u) : Remaining s u :=
  ⟨p.1,fun a _ => p.2 a⟩

theorem away_orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (off : u*s ≠ 1) (p : sixOrders Radix.Gap.Sections s u) : AtSpectrum s u := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  obtain ⟨i,j,k,l⟩ := extreme hs hu lo
  exact ⟨outer i a,outer j b,outer k c,outer l d,
    outer (mt (middle (zero_lt_one.trans hs)).mp off) e,
    outer (mt (middle hu).mp (fun h => off ((mul_comm u s).trans h))) f⟩

theorem middle_orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (p : Radix.Gap.Sections s u ∧ Radix.Gap.Sections (1/s) (u/s) ∧
      Radix.Gap.Sections u s ∧ Radix.Gap.Sections (1/u) (s/u))
    (q : Middle (u/s) (1/s) ∧ Middle (s/u) (1/u)) : AtSpectrum s u := by
  obtain ⟨i,j,k,l⟩ := extreme hs hu lo
  exact ⟨outer i p.1,outer j p.2.1,outer k p.2.2.1,outer l p.2.2.2,
    middle_data q.1,middle_data q.2⟩

theorem orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : AtSpectrum s u) :
    Minus.AtSpectrum s u := by
  have sp := zero_lt_one.trans hs
  have us := lo.trans hs
  have i : 1/s ≠ 1 := mt (div_eq_one_iff_eq sp.ne').mp hs.ne
  have j : u/s ≠ 1 := mt (div_eq_one_iff_eq sp.ne').mp us.ne
  have k : 1/u ≠ 1 := mt (div_eq_one_iff_eq hu.ne').mp lo.ne'
  have l : s/u ≠ 1 := mt (div_eq_one_iff_eq hu.ne').mp us.ne'
  have b : 1/s ≠ u/s := (div_lt_div_of_pos_right lo sp).ne'
  have d : 1/u ≠ s/u := (div_lt_div_of_pos_right hs hu).ne
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := p
  exact ⟨complete (Angle.of_real sp hu hs.ne' lo.ne us.ne') p₀,
    complete (Angle.of_real (by positivity) (by positivity) i j b) p₁,
    complete (Angle.of_real hu sp lo.ne hs.ne' us.ne) p₂,
    complete (Angle.of_real (by positivity) (by positivity) k l d) p₃,
    complete (Angle.of_real (by positivity) (by positivity) j i b.symm) p₄,
    complete (Angle.of_real (by positivity) (by positivity) l k d.symm) p₅⟩

theorem fixed_bound {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (F : LabelFrame A) (full : F.full) (d : F.d = ![(s:ℂ),1,(u:ℂ)])
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : AtSpectrum s u)
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    Algebra.trdeg ℂ A ≤ 3 :=
  Minus.fixed_bound F full d hs hu lo (orders hs hu lo p) nz cyl

end
end Ericksen.AppendixJ.Exact
