import AppendixJ.MixingChart
import AppendixJ.ChartRows

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1400000

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

def LabelFrame.positive : Prop := ∀ i, ∃ x : ℝ, 0 < x ∧ F.d i = x

theorem LabelFrame.positive_change (rev : Bool) (pos : F.positive) :
    (F.change rev).positive := fun i => pos (changeAxis rev i)

theorem LabelFrame.chart_positive {G : LabelFrame A} (pos : F.positive) (h : F.charts G) :
    G.positive := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    repeat' first | exact pos | apply LabelFrame.positive_change

theorem LabelFrame.normalize (pos : F.positive) :
    ∃ s u : ℝ, F.d 0 / F.d 1 = s ∧ F.d 2 / F.d 1 = u ∧
      0 < s ∧ 0 < u ∧ s ≠ 1 ∧ u ≠ 1 ∧ s ≠ u := by
  obtain ⟨x,hx,ex⟩ := pos 0
  obtain ⟨y,hy,ey⟩ := pos 1
  obtain ⟨z,hz,ez⟩ := pos 2
  have xy : x ≠ y := fun h => F.simple.ab (by rw [ex,ey,h])
  have zy : z ≠ y := fun h => F.simple.bc (by rw [ez,ey,h])
  have xz : x ≠ z := fun h => F.simple.ca (by rw [ez,ex,h])
  exact ⟨x/y,z/y,by rw [ex,ey,Complex.ofReal_div],by rw [ez,ey,Complex.ofReal_div],
    div_pos hx hy,div_pos hz hy,mt (div_eq_one_iff_eq hy.ne').mp xy,
    mt (div_eq_one_iff_eq hy.ne').mp zy,mt (div_left_inj' hy.ne').mp xz⟩

/-- The labels and both normalized ratios are pinned. The input
contains local equations rather than a local or global dimension bound. -/
def LabelFrame.localRows : Prop :=
  ∀ G : LabelFrame A, F.charts G → ∀ s u : ℝ,
    G.d 0 / G.d 1 = s → G.d 2 / G.d 1 = u → ChartRows G.relations s u

theorem LabelFrame.cylinder_bound [IsDomain A] (full : F.full) (pos : F.positive)
    (rows : F.localRows) {m : Fin 3} {a b : ℂ}
    (nz : a ≠ 0 ∨ b ≠ 0) (cyl : F.cyl m a b) : Algebra.trdeg ℂ A ≤ 3 := by
  obtain ⟨G,t,rel,good,hit⟩ := F.choose_chart m nz cyl
  obtain ⟨s,u,p,q,hs,hu,s1,u1,su⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq]
  exact (rows G rel s u p q).bound hs hu s1 u1 su good hit

end Ericksen.AppendixJ
