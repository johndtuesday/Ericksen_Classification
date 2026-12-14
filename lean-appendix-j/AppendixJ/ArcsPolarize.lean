import AppendixJ.ArcsMask

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

open Axial (Y Q key monomial)
open Minus.Sparse (mon_add small)
open Polar (sample sample_X sample_add sample_sub degree_zero)

theorem four_parts (p : Q) (u v w z : Y) :
    sample 3 (u+v+w+z) p =
      sample 3 (u+v+w) p + sample 3 (u+v+z) p + sample 3 (u+w+z) p + sample 3 (v+w+z) p
      - sample 3 (u+v) p - sample 3 (u+w) p - sample 3 (u+z) p
      - sample 3 (v+w) p - sample 3 (v+z) p - sample 3 (w+z) p
      + sample 3 u p + sample 3 v p + sample 3 w p + sample 3 z p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [Polar.sample,Polar.ray]
  | add p q hp hq => simp only [sample_add,hp,hq]; ring
  | mul_X p i _ =>
    simp only [sample_X,Pi.add_apply]
    rw [rebuild p (u+v) w z,rebuild p u v w,rebuild p u v z,rebuild p u w z,rebuild p v w z]
    ring

def digits (k : ℕ) : List (Fin 7) :=
  (List.finRange 7).flatMap fun i => List.replicate ((k / key i) % 64) i

def triple (k : ℕ) : Bool :=
  match digits k with
  | [i,j,l] => decide (key i + key j + key l = k) && small 7 (key i + key j)
  | _ => false

theorem as_product (k : ℕ) (h : triple k = true) (c : ℂ) :
    ∃ p : Q, ∀ y : Y, sample 3 y p = c * monomial y k := by
  unfold triple at h
  split at h
  · rename_i i j l _
    obtain ⟨e,s⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨C c * X i * X j * X l, ?_⟩
    intro y
    rw [← of_decide_eq_true e]
    have eq : monomial y (key i + key j + key l) = y i * y j * y l := by
      unfold Axial.monomial
      rw [mon_add _ _ _ _ s (Axial.key_small l),
        mon_add _ _ _ _ (Axial.key_small i) (Axial.key_small j)]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (Axial.single y i) (Axial.single y j))
        (Axial.single y l)
    simp only [sample_X,degree_zero,eval_C,eq]
    ring
  · contradiction

def homogeneous (v : Axial.Terms) := v.all fun z => triple z.1

theorem as_cubic (a : ℂ) (v : Axial.Terms) (h : homogeneous v = true) :
    ∃ p : Q, ∀ y : Y, sample 3 y p = Axial.read a (monomial y) v := by
  induction v with
  | nil => exact ⟨0,by intro y; simp [sample,Axial.read]⟩
  | cons z t ih =>
    rcases z with ⟨k,f⟩
    simp only [homogeneous,List.all_cons,Bool.and_eq_true] at h
    obtain ⟨p,hp⟩ := as_product k h.1 (f.read a 0)
    obtain ⟨q,hq⟩ := ih h.2
    exact ⟨p+q,by intro y; rw [sample_add,hp,hq]; rfl⟩

end
end Ericksen.AppendixJ.ArcJet
