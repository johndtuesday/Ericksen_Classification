import AppendixJ.FlashFinish
import AppendixJ.FlashTest32_0
import AppendixJ.FlashTest32_1
import AppendixJ.FlashTest32_2
import AppendixJ.FlashTest53_0
import AppendixJ.FlashTest53_1
import AppendixJ.FlashTest53_2
import AppendixJ.FlashTest113_0
import AppendixJ.FlashJoin113
import AppendixJ.FlashTest113_2

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 260000
variable {s u : ℝ} {a : ℂ}

/-! The other rows which enter only after multiplication by a free
coordinate. Keep the higher readings of the two common rows separate. -/
open Axial
variable {s u : ℝ} {a : ℂ}

theorem multiplied_entry (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (plain : (source i).direct = false) (h : Checked a (extend H) (source i)) :
    Entry (extend H) i := by
  obtain ⟨two,three⟩ := h.2
  refine ⟨difference a (source i).index,order_two b (source i) h.1,differs b (source i).index,
    two,?_,three,?_⟩ <;> intro e <;> rw [plain] at e <;> contradiction

def additional (i : Fin 21) : Prop := i = 3 ∨ i = 6 ∨ i = 11
instance (i : Fin 21) : Decidable (additional i) := by unfold additional; infer_instance

theorem additional_entries (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (h : additional i) : Entry (extend H) i := by
  rcases h with rfl | rfl | rfl
  · exact multiplied_entry b H 3 rfl (checked_source b H source32 ⟨noLinear32,onTwo32,onThree32⟩)
  · exact multiplied_entry b H 6 rfl (checked_source b H source53 ⟨noLinear53,onTwo53,onThree53⟩)
  · exact multiplied_entry b H 11 rfl (read_row113 b H)

def needed (i : Fin 21) : Prop := ¬ core i ∧ ¬ additional i
instance (i : Fin 21) : Decidable (needed i) := by unfold needed; infer_instance

theorem remaining_indices :
    (((List.finRange 21).filter fun i => decide (needed i)).map fun i => (source i).index) =
      [13, 24, 41, 44, 56, 57, 97, 130, 178, 181, 182, 592, 677, 681] := by decide +kernel

theorem multiplied_indices :
    (((List.finRange 21).filter fun i => !(source i).direct).map fun i => (source i).index) =
      [32, 53, 80, 113, 298] := by decide +kernel

theorem all_multiplied (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (h : (source i).direct = false) : Entry (extend H) i := by
  have cover : ∀ j : Fin 21, (source j).direct = false → core j ∨ additional j := by
    decide +kernel
  rcases cover i h with c | d
  · exact multiplied_entry b H i h (four b H i c)
  · exact additional_entries b H i d

structure Pending (H : PivotGraph s u a) : Prop where
  row3 : Upper H 0
  row156 : Upper H 13
  rest : ∀ i, needed i → Entry (extend H) i

theorem remaining (b : Place s u a) (H : PivotGraph s u a) (m : Pending H) : Remaining H := by
  refine ⟨m.row3,m.row156,?_⟩
  intro i h
  by_cases k : additional i
  · exact additional_entries b H i k
  · exact m.rest i ⟨h,k⟩

theorem collision_bound (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2)
    (ua : (u:ℂ)*a^2 = -1) (H : PivotGraph s u a) (e : H.tangent = Pivot.tangent s u a)
    (m : Pending H)
    {I : Ideal (Poly 17)} [I.IsPrime]
    (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3 :=
  bound spec hu eq ua ⟨H,e,remaining (position spec hu eq ua) H m⟩ inc hit

end
end Ericksen.AppendixJ.Collision
