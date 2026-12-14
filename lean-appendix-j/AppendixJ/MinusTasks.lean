import AppendixJ.MinusRequirements
import AppendixJ.PlusFixed

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Section Sweep
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Four endpoint sections, a pointwise comparison of second variations
on G₋, and the exceptional fixed section on G₊. The comparison has no
ideal-membership hypotheses and serves both choices of the cuts. -/
structure Remaining (s u : ℝ) : Prop where
  endpoint : Radix.Gap.Sections s u
  coefficients : ∀ a : ℂ, a^2 ≠ 11 → a^2 = Third.rankValue s u → Residual s u a
  collision : ∀ a : ℂ, s = u^2 → (u : ℂ)*a^2 = -1 → Plus.Collision s u a

def Tasks : Prop :=
  ∀ s u : ℝ, 0 < s → 0 < u → s ≠ 1 → u ≠ 1 → s ≠ u → Remaining s u

def Outer (s u : ℝ) := Radix.Gap.Sections s u ∧
  ∀ a : ℂ, a^2 ≠ 11 → a^2 = Third.rankValue s u → Residual s u a

def Middle (s u : ℝ) := Outer s u ∧
  ∀ a : ℂ, (u : ℂ)*a^2 = -1 → Plus.Collision s u a

def AtSpectrum (s u : ℝ) := sixOrders Remaining s u

variable {s u : ℝ}

theorem complete (spec : Angle.Simple s u) (pos : 0 < s) (d : Remaining s u) :
    Plus.Remaining s u := by
  refine ⟨d.endpoint,?_,?_,d.collision⟩
  · intro a good off e
    exact open_section spec pos off e (sufficient (domain spec e) (d.coefficients a good e))
  · intro a good h e
    exact progression_section spec h e good (sufficient (domain spec e) (d.coefficients a good e))

theorem reduce (p : Tasks) : Plus.Tasks :=
  fun _ _ h k f g t => complete (Angle.of_real h k f g t) h (p _ _ h k f g t)

theorem finite (p : Tasks) : Jet.finiteTests := Plus.finite (reduce p)

theorem outer (off : s ≠ u^2) (p : Outer s u) : Remaining s u :=
  ⟨p.1,p.2,fun _ e => (off e).elim⟩

theorem middle_data (p : Middle s u) : Remaining s u :=
  ⟨p.1.1,p.1.2,fun a _ => p.2 a⟩

theorem away_orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (off : u*s ≠ 1) (p : sixOrders Outer s u) : AtSpectrum s u := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  obtain ⟨i,j,k,l⟩ := extreme hs hu lo
  exact ⟨outer i a,outer j b,outer k c,outer l d,
    outer (mt (middle (zero_lt_one.trans hs)).mp off) e,
    outer (mt (middle hu).mp (fun h => off ((mul_comm u s).trans h))) f⟩

theorem middle_orders (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
    (p : Outer s u ∧ Outer (1/s) (u/s) ∧ Outer u s ∧ Outer (1/u) (s/u))
    (q : Middle (u/s) (1/s) ∧ Middle (s/u) (1/u)) : AtSpectrum s u := by
  obtain ⟨i,j,k,l⟩ := extreme hs hu lo
  exact ⟨outer i p.1,outer j p.2.1,outer k p.2.2.1,outer l p.2.2.2,
    middle_data q.1,middle_data q.2⟩

theorem fixed_bound {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (F : LabelFrame A) (full : F.full) (d : F.d = ![(s:ℂ),1,(u:ℂ)])
    (hs : 1 < s) (hu : 0 < u) (_lo : u < 1) (p : AtSpectrum s u)
    {m : Fin 3} {a b : ℂ} (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) :
    Algebra.trdeg ℂ A ≤ 3 := by
  have pos : F.positive := by
    intro i
    rw [d]
    fin_cases i
    · exact ⟨s,zero_lt_one.trans hs,rfl⟩
    · exact ⟨1,by norm_num,(Complex.ofReal_one).symm⟩
    · exact ⟨u,hu,rfl⟩
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  obtain ⟨x,y,l,r,hx,hy,x1,y1,xy⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq]
  by_contra! large
  have data := orders d rel l r p
  have spec := Angle.of_real hx hy x1 y1 xy
  have rows := Plus.chart_rows (Angle.of_real hx hy x1 y1 xy) (Jet.normalized_le G l r) large (complete spec hx data)
  exact (not_le_of_gt large) (rows.bound hx hy x1 y1 xy good hit)

end
end Ericksen.AppendixJ.Minus
