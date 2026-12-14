import AppendixJ.FlashCorrections
import AppendixJ.FlashEquations
import AppendixJ.FlashInputs

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! A corrected row may differ from the original ambient equation by
the seven chosen pivots and the three cuts. This is certified in the
polynomial ring before any Taylor coefficient is used. -/
variable {s u : ℝ} {a : ℂ}

def difference (a : ℂ) (i : Fin 700) :=
  bind₁ Sweep.cut (translated a ((corrected i).realize a))

theorem shifted (a : ℂ) (z : Axial.Path) (p : P) :
    aeval z (translated a p) = aeval (shift a z) p := by
  rw [translated,aeval_bind₁]
  simp only [map_add,aeval_X,aeval_C,shift]
  rfl

theorem at_cut (a : ℂ) (z : Axial.Path) (h0 : z 0 = 0) (h1 : z 1 = 0) (h4 : z 4 = 0)
    (i : Fin 700) :
    aeval z (difference a i) = aeval (shift a z) ((corrected i).realize a) := by
  rw [difference,aeval_bind₁,← shifted]
  have e : (fun j => aeval z (Sweep.cut j)) = z := by
    funext j
    unfold Sweep.cut
    split_ifs with b
    · rcases b with rfl|rfl|rfl <;> simp [h0,h1,h4]
    · rw [aeval_X]
  rw [e]

theorem initial_cut (a : ℂ) (z : Vector) (i : Fin 700) :
    Polar.ray z (difference a i) = aeval (shift a (ray z)) ((corrected i).realize a) := by
  rw [Polar.ray,difference,aeval_bind₁,← shifted]
  have e : (fun j => aeval (R:=ℂ) (fun k => Polynomial.C (z k)*Polynomial.X) (Sweep.cut j)) =
      ray z := by
    funext j
    simp only [Sweep.cut,ray,cutValue]
    split_ifs <;> simp
  rw [e]

variable (b : Place s u a)
include b

theorem field_eq (i : Fin 7) :
    translated a ((field i).realize a) = Pivot.raw s u a (Plus.seven i) :=
  congrArg (translated a) (congrFun (short_eq b) (Plus.seven i))

theorem adjust_mem (w : List (Fin 7 × Ratio)) :
    translated a ((adjust w).realize a) ∈ Axial.pivots s u a := by
  induction w with
  | nil => rw [adjust,Expr.realize,translated,map_zero]; exact Ideal.zero_mem _
  | cons z w ih =>
    rcases z with ⟨i,k⟩
    have m := field_eq b i
    rw [adjust,Expr.realize,Expr.realize,translated,map_add,map_smul]
    apply Ideal.add_mem _ _ ih
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_left
    rw [← translated,m]
    exact (show Ideal.span (Set.range (Pivot.raw s u a ∘ Plus.seven)) ≤ Axial.pivots s u a
      from le_sup_right) (Ideal.subset_span (Set.mem_range_self i))

theorem differs (i : Fin 700) :
    Axial.ambientRow s u a i - difference a i ∈ Axial.pivots s u a := by
  have h := (show Pivot.cuts ≤ Axial.pivots s u a from le_sup_left)
    (Axial.cut_diff (translated a ((corrected i).realize a)))
  have g := Ideal.add_mem _ h (adjust_mem b (corrections i.val))
  have eq : (equation i).realize a = ambient (ascending s u) i := congrFun (equation_eq b) i
  rw [← difference,corrected,Expr.sub_realize,eq,translated,map_sub,sub_right_comm] at g
  unfold translated at g
  rw [sub_add_cancel] at g
  exact g

theorem order_two (r : Axial.Source) (ok : noLinear r = true) :
    difference a r.index ∈ vars 17^2 := by
  have j (n : ℕ) (hn : (extract start (corrected r.index) n).check = true) (z : Vector) :
      Polar.sample n z (difference a r.index) = 0 := by
    rw [Polar.sample,initial_cut]
    exact Bag.Gives.zero b.toRegular (extract_eq b.toRegular (start_ok a z) _ n) hn
  simp only [noLinear,Bool.and_eq_true] at ok
  have h := j 0 ok.1 0
  rw [Polar.degree_zero] at h
  have l : difference a r.index ∈ vars 17^1 := by
    simpa only [h,map_zero,sub_zero,pow_one] using Polar.at_origin (difference a r.index)
  exact (Polar.advance l).mpr (j 1 ok.2)

end
end Ericksen.AppendixJ.Collision
