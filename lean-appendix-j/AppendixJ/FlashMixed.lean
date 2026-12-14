import AppendixJ.FlashSampling

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! The first quartic needs no fourth coefficient of any individual
coframe equation. Every term contains one free coordinate. -/
open Axial
variable {s u : ℝ} {a : ℂ}

def Checked (a : ℂ) (G : Axial.Graph s u a) (r : Source) :=
  noLinear r = true ∧ Low a r (pull G r (difference a r.index))

theorem multiple (b : Place s u a) (H : PivotGraph s u a)
    (i : Fin 21) (ok : Checked a (extend H) (source i)) (j : Fin 7) (use : j = 1 ∨ j = 2 ∨ j = 3) :
    Matches ((extend H).jet 3) a Axial.plane (Axial.multiple (source i) j) := by
  let r := source i
  let f := pull (extend H) r (difference a r.index)
  obtain ⟨hf,h2⟩ := pull_mem (extend H) r (order_two b _ ok.1) (differs b r.index)
  obtain ⟨two,three⟩ := ok.2
  refine ⟨f*X j,Ideal.mul_mem_right _ _ hf,Ideal.mul_mem_right _ _ h2,?_,?_,?_⟩
  · intro y
    rw [Polar.sample_X,Polar.invisible h2,mul_zero]
    rfl
  · intro y
    rw [Polar.sample_X,two,← Axial.shifted a y j (Axial.small i)]
    rfl
  · intro x t _
    rw [Polar.sample_X,three,restriction b.nz _ _ _ j (Or.inr use)]
    by_cases e : j = 2 <;> simp [Axial.multiple,e,Axial.read,binary,r]

def Four (H : PivotGraph s u a) := ∀ i : Fin 21, core i → Checked a (extend H) (source i)

theorem matching (b : Place s u a) (H : PivotGraph s u a) (q : Four H) :
    ∀ z ∈ mixed, Matches ((extend H).jet 3) a Axial.plane z.2 := by
  intro z hz
  obtain ⟨⟨k,i,j⟩,mem,rfl⟩ := List.mem_map.mp hz
  have hi : core i := of_decide_eq_true (List.all_eq_true.mp uses_four _ mem)
  have ok := List.all_eq_true.mp mixed_allowed _ mem
  cases j with
  | none => simp [allowed] at ok
  | some j => exact multiple b H i (q i hi) j (by simpa [allowed] using ok)

theorem mixed_value (b : Place s u a) (H : PivotGraph s u a) (q : Four H) :
    ∃ f ∈ Plus.quartics (extend H), ∀ x t : ℂ,
      eval (collisionPlane a x t) f = 768*a^6*(a^2-1)*(x^2*t^2) := by
  simpa only [mixed_factor] using mixed_equation (extend H) (matching b H q)

theorem mixed_zero (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) (b : Place s u a)
    (H : PivotGraph s u a) (q : Four H) (x t : ℂ)
    (zero : ∀ f ∈ Plus.quartics (extend H), eval (collisionPlane a x t) f = 0) : x*t = 0 := by
  obtain ⟨f,hf,val⟩ := mixed_equation (extend H) (matching b H q)
  have z := zero f hf
  rw [val,← mul_pow] at z
  exact pow_eq_zero ((mul_eq_zero.mp z).resolve_left (mixed_nonzero hu ua))

end
end Ericksen.AppendixJ.Collision
