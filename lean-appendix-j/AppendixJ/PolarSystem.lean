import AppendixJ.PolarSeparation

namespace Ericksen.AppendixJ.Polar
noncomputable section
set_option maxHeartbeats 2500000
local notation "W" => Fin 6 → ℂ
local notation "F" => Fin 7 → ℂ

/-- The second and third readings of each corrected equation.
The latter need only be evaluated at four points of a plane. -/
structure Readings where
  square : (F) → W
  cube : ℂ → ℂ → W

def Readings.binary (R : Readings) (i : Fin 6) :=
  interpolate fun x t => R.cube x t i

def Readings.total (R : Readings) (b : W) :=
  interpolate fun x t => pairing b (R.cube x t)

def Readings.signal (R : Readings) (B D : ℂ) : W :=
  fun i => (R.binary i).amplitude B D

def Readings.error (R : Readings) (B D k : ℂ) : W :=
  fun i => (R.binary i).last B D - k*R.signal B D i

def Readings.constraints (R : Readings) (B D k : ℂ) : Set (W) :=
  insert (R.error B D k) {y | ∃ i j : Fin 7, i ≤ j ∧ y = R.square (probe i j)}

/-- A single test of membership in a subspace of dimension at most six. -/
def Readings.succeeds (R : Readings) (B D k : ℂ) : Prop :=
  R.signal B D ∉ Submodule.span ℂ (R.constraints B D k)

theorem distribute (f : (W) →ₗ[ℂ] ℂ) (R : Readings) (B D : ℂ) :
    f (R.signal B D) = (interpolate (fun x t => f (R.cube x t))).amplitude B D ∧
    f (fun i => (R.binary i).last B D) =
        (interpolate (fun x t => f (R.cube x t))).last B D := by
  have add (v w : W) : f (fun i => v i+w i) = f v + f w := map_add f v w
  have sub (v w : W) : f (fun i => v i-w i) = f v - f w := map_sub f v w
  have mul (a : ℂ) (v : W) : f (fun i => a*v i) = a*f v := map_smul f a v
  have div (v : W) : f (fun i => v i/2) = f v/2 := by
    simp only [div_eq_inv_mul,mul]
  unfold Readings.signal
  simp only [Readings.binary,Binary.amplitude,Binary.last,Binary.second,
    interpolate,add,sub,mul,div,and_self]

theorem pairs (R : Readings) (B D k : ℂ) (b : W) :
    pairing b (R.signal B D) = (R.total b).amplitude B D ∧
    pairing b (R.error B D k) = (R.total b).last B D - k*(R.total b).amplitude B D := by
  obtain ⟨sig,last⟩ := distribute (pairing b) R B D
  refine ⟨sig,?_⟩
  change pairing b ((fun i => (R.binary i).last B D) - k • R.signal B D) = _
  rw [map_sub,map_smul,smul_eq_mul,sig,last]
  rfl

theorem succeeds_iff (R : Readings) (B D k : ℂ) :
    R.succeeds B D k ↔ ∃ b, (∀ i j, i ≤ j → pairing b (R.square (probe i j)) = 0) ∧
      (R.total b).usable B D k := by
  rw [Readings.succeeds,separation_iff]
  apply exists_congr
  intro b
  rw [(pairs R B D k b).1]
  constructor
  · rintro ⟨h,hz⟩
    have e := h _ (Set.mem_insert (R.error B D k) _)
    rw [(pairs R B D k b).2,sub_eq_zero] at e
    exact ⟨fun i j hij => h _ (Or.inr ⟨i,j,hij,rfl⟩),hz,e⟩
  · rintro ⟨h,hz,e⟩
    refine ⟨?_,hz⟩
    rintro y (rfl|⟨i,j,hij,rfl⟩)
    · rw [(pairs R B D k b).2,e,sub_self]
    · exact h i j hij

end
end Ericksen.AppendixJ.Polar
