import AppendixJ.ArcsPolarize
import AppendixJ.ArcsFurther

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Q Y Source PivotGraph extend pull)
open Polar (sample)

abbrev Grouping := Fin 7 → Fin 4
def piece (g : Grouping) (j : Fin 4) (y : Y) : Y := fun i => if g i = j then y i else 0
def removeGroup (g : Grouping) (j : Fin 4) : Mask := fun i => !(g i == j)

theorem all_pieces (g : Grouping) (y : Y) :
    piece g 0 y + piece g 1 y + piece g 2 y + piece g 3 y = y := by
  funext i
  have hi : g i = 0 ∨ g i = 1 ∨ g i = 2 ∨ g i = 3 := by omega
  rcases hi with h|h|h|h <;> simp [piece,h]

theorem recover_zero (g : Grouping) (p : Q)
    (v : ∀ j y, sample 3 (restrictTo (removeGroup g j) y) p = 0)
    (y : Y) : sample 3 y p = 0 := by
  have van (j : Fin 4) (x : Y) (hx : ∀ i, g i = j → x i = 0) : sample 3 x p = 0 := by
    have e : restrictTo (removeGroup g j) x = x := by
      funext i
      by_cases eq : g i = j
      · simp [restrictTo,removeGroup,eq,hx i eq]
      · simp [restrictTo,removeGroup,eq]
    simpa only [e] using v j x
  rw [← all_pieces g y,four_parts]
  have z0 := van 0
  have z1 := van 1
  have z2 := van 2
  have z3 := van 3
  rw [z3 (piece g 0 y + piece g 1 y + piece g 2 y) (by intro i e; simp [piece,e])]
  rw [z2 (piece g 0 y + piece g 1 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z1 (piece g 0 y + piece g 2 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 1 y + piece g 2 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z2 (piece g 0 y + piece g 1 y) (by intro i e; simp [piece,e])]
  rw [z1 (piece g 0 y + piece g 2 y) (by intro i e; simp [piece,e])]
  rw [z1 (piece g 0 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 1 y + piece g 2 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 1 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 2 y + piece g 3 y) (by intro i e; simp [piece,e])]
  rw [z1 (piece g 0 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 1 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 2 y) (by intro i e; simp [piece,e])]
  rw [z0 (piece g 3 y) (by intro i e; simp [piece,e])]
  ring

def panel (r : Source) (m : Mask) (e : Expr) :=
  quick (clipped m onCurve) 3 e r (cutTerms m r.cubic)

def Panels (r : Source) := ∃ g : Grouping, ∀ j, panel r (removeGroup g j) (corrected r.index) = true

theorem all_cubic (i : Fin 21) : homogeneous (Axial.source i).cubic = true := by
  fin_cases i <;> decide +kernel

theorem pieces_value (b : Place s u a) (p : PivotChecks) (H : PivotGraph s u a)
    (r : Source) (z : flat r = true) (hc : homogeneous r.cubic = true)
    (hp : Panels r) (y : Y) :
    sample 3 y (row H r) = Axial.read a (Axial.monomial y) r.cubic := by
  obtain ⟨g,h⟩ := hp
  obtain ⟨q,hq⟩ := as_cubic a r.cubic hc
  rw [← hq,← sub_eq_zero,← Polar.sample_sub]
  refine recover_zero g _ ?_ y
  intro j v
  let m := removeGroup g j
  let w := restrictTo m v
  obtain ⟨c,d,e⟩ := curve_cuts a w
  rw [Polar.sample_sub,hq,sub_eq_zero,row,pull,Polar.sample_scale,
    Axial.coefficient H (by decide) (curve_works b p w) (vanishes_twice b r z),← cut_read]
  exact compare_test b.toRegular (clip_ok m a v) c d e r 3 _ (quick_ok (h j))

end
end Ericksen.AppendixJ.ArcJet
