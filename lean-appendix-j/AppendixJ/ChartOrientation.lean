import AppendixJ.ScaleCharts

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

variable {S : ScaleAtlas K X m} {C : ScaleCharts S}

/-- Add consecutive differences up to row n. -/
noncomputable def chartStair (g : J → W) (n : ℕ) : Matrix I I K :=
  (fun i => if i.val < n then g i.succ - g 0 else g i.succ - g i.castSucc)

theorem chartStair_step (g : J → W) (n : ℕ) (hn : n < m) :
    (chartStair g (n+1)).det = (chartStair g n).det := by
  let k : I := ⟨n,hn⟩
  have same (i : I) (hi : i ≠ k) : chartStair g (n+1) i = chartStair g n i := by
    have ne : i.val ≠ n := fun e => hi (Fin.ext e)
    have h : i.val < n + 1 ↔ i.val < n := by omega
    simp [chartStair,h]
  have row : chartStair g (n+1) k = g k.succ - g 0 := by simp [chartStair,k]
  have old : chartStair g n k = g k.succ - g k.castSucc := by simp [chartStair,k]
  by_cases zero : n = 0
  · have e : k.castSucc = 0 := Fin.ext zero
    apply congrArg Matrix.det
    funext i
    by_cases hi : i = k
    · subst i
      rw [row,old,e]
    · exact same i hi
  let l : I := ⟨n-1,by omega⟩
  have kl : k ≠ l := by
    intro h
    have eq : n = n-1 := congrArg Fin.val h
    omega
  have succ : l.succ = k.castSucc := Fin.ext (Nat.sub_add_cancel (by omega))
  have prev : chartStair g n l = g k.castSucc - g 0 := by
    have lt : l.val < n := by dsimp [l]; omega
    simp [chartStair,lt,succ]
  have e : chartStair g (n+1) = (chartStair g n).updateRow k
      (chartStair g n k + (1 : K) • chartStair g n l) := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [updateRow_apply,row,old,prev]
    · simp [updateRow_apply,hi,same i hi]
  rw [e,det_updateRow_add_smul_self _ kl]

theorem chartStair_det (g : J → W) (n : ℕ) (hn : n ≤ m) :
    (chartStair g n).det = (chartStair g 0).det := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chartStair_step g n hn,ih (by omega)]

/-- In the section-over-frame convention, γ₀ − γᵢ is d log tᵢ. -/
noncomputable def ScaleCharts.logVolume (C : ScaleCharts S) : K :=
  (Matrix.of (fun i : I => C.γ 0 - C.γ i.succ)).det

theorem ScaleCharts.orientation (C : ScaleCharts S) :
    C.volume = (-1 : K) ^ m * C.logVolume := by
  have zero : chartStair C.γ 0 = mixedCup (fun _ => C.γ) id := by
    funext i
    simp [chartStair]
    rfl
  have last : chartStair C.γ m = -(Matrix.of (fun i : I => C.γ 0 - C.γ i.succ)) := by
    ext i j
    simp [chartStair,i.isLt]
  unfold ScaleCharts.volume ScaleCharts.logVolume
  rw [← zero,← chartStair_det C.γ m le_rfl,last,det_neg,Fintype.card_fin]

end Ericksen.AppendixJ
