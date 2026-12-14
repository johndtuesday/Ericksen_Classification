import AppendixJ.PlusTasks
import AppendixJ.SweepFixed

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Sweep
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Away from the progression one moving rank test remains.
The endpoint can be met in either planar order. -/
structure OuterData (s u : ℝ) : Prop where
  endpoint : Radix.Gap.Sections s u
  minus : ∀ a : ℂ, a^2 ≠ 11 → a^2 = Third.rankValue s u → Relative s u a minusSection

/-- When the axial value is the geometric mean, the two signs are
treated by different tests. -/
structure MiddleData (s u : ℝ) : Prop where
  endpoint : Radix.Gap.Sections s u
  negative : ∀ a : ℂ, a^2 ≠ 11 → (u:ℂ)*a^2 = 1 → Relative s u a minusCollisionSection
  collision : ∀ a : ℂ, (u:ℂ)*a^2 = -1 → Collision s u a

def OuterTests (s u : ℝ) :=
  OuterData s u ∧ OuterData (1/s) (u/s) ∧ OuterData u s ∧ OuterData (1/u) (s/u)

/-- The geometric progression affects only the middle axis. -/
def AtSpectrum (s u : ℝ) :=
  OuterTests s u ∧
    (u*s ≠ 1 → OuterData (u/s) (1/s) ∧ OuterData (s/u) (1/u)) ∧
    (u*s = 1 → MiddleData (u/s) (1/s) ∧ MiddleData (s/u) (1/u))

variable {s u : ℝ}

theorem off_iff (off : u*s ≠ 1) : AtSpectrum s u ↔ sixOrders OuterData s u := by
  simp only [AtSpectrum,OuterTests,sixOrders,ne_eq,off,not_false_eq_true,true_implies,false_implies,
    and_true,and_assoc]

theorem on_iff (on : u*s = 1) :
    AtSpectrum s u ↔ OuterTests s u ∧ MiddleData (u/s) (1/s) ∧ MiddleData (s/u) (1/u) := by
  simp [AtSpectrum,on]

theorem off_data (h : s ≠ u^2) (p : OuterData s u) : Remaining s u :=
  ⟨p.endpoint,fun a ok _ => p.minus a ok,
    fun _ _ e => (h e).elim,fun _ e => (h e).elim⟩

theorem on_data (h : s = u^2) (p : MiddleData s u) (un : u ≠ 0) (one : u ≠ 1) :
    Remaining s u := by
  refine ⟨p.endpoint,fun _ _ ne => (ne h).elim,
    ?_,fun a _ => p.collision a⟩
  intro a ok _ e
  apply p.negative a ok
  have n : (u:ℂ) ≠ 0 := by exact_mod_cast un
  have v : (u:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast one)
  rw [e,Third.rankValue,h,Complex.ofReal_pow]
  field_simp
  ring

theorem orders_needed (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : AtSpectrum s u) :
    sixOrders Remaining s u := by
  obtain ⟨⟨a,b,c,d⟩,g,k⟩ := p
  obtain ⟨e,f,x,y⟩ := extreme hs hu lo
  refine ⟨off_data e a,off_data f b,off_data x c,off_data y d,?_⟩
  have sp := zero_lt_one.trans hs
  by_cases on : u*s = 1
  · exact ⟨on_data ((middle sp).mpr on) (k on).1 (by positivity)
      (mt (div_eq_one_iff_eq sp.ne').mp hs.ne),
      on_data ((middle hu).mpr ((mul_comm s u).trans on)) (k on).2 (by positivity)
        (mt (div_eq_one_iff_eq hu.ne').mp lo.ne')⟩
  · exact ⟨off_data (mt (middle sp).mp on) (g on).1,
      off_data (mt (middle hu).mp (fun e => on ((mul_comm u s).trans e))) (g on).2⟩

theorem fixed_bound {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    (F : LabelFrame A) (full : F.full) (d : F.d = ![(s:ℂ),1,(u:ℂ)])
    (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (p : AtSpectrum s u)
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
  have data := orders d rel l r (orders_needed hs hu lo p)
  have rows := chart_rows (Angle.of_real hx hy x1 y1 xy) (Jet.normalized_le G l r) large data
  exact (not_le_of_gt large) (rows.bound hx hy x1 y1 xy good hit)

end
end Ericksen.AppendixJ.Plus
