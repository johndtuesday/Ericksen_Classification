import AppendixJ.ThirdAxes
import AppendixJ.SweepCount
import AppendixJ.SweepLabels
import AppendixJ.RadixRepresentatives

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

open Third
open scoped Classical

def surviving (s u b : ℂ) :=
  b = Third.rankValue s u ∨ (s = u^2 ∧ b = -Third.rankValue s u)

def directions (s u : ℂ) : Finset (Option ℂ) :=
  if s = u^2 then Sweep.possible s u
  else exceptionalAngles (Polynomial.X - Polynomial.C (Third.rankValue s u))

theorem membership (s u a : ℂ) :
    some a ∈ directions s u ↔ a = 0 ∨ surviving s u (a^2) := by
  unfold directions surviving
  split
  · rename_i h
    rw [Sweep.member,rankLoss]
    simp only [h,true_and]
    tauto
  · rename_i h
    rw [mem_exceptionalAngles _ (Polynomial.X_sub_C_ne_zero _)]
    simp [h,sub_eq_zero]

theorem infinity (s u : ℂ) : none ∈ directions s u := by
  unfold directions
  split <;> simp [possible,exceptionalAngles]

theorem sublist (s u : ℂ) : directions s u ⊆ Sweep.possible s u := by
  rintro (_|a) ha
  · simp [possible,exceptionalAngles]
  rw [membership,surviving] at ha
  rw [Sweep.member,rankLoss]
  tauto

theorem four {s u : ℂ} (spec : Angle.Simple s u) (off : s ≠ u^2) :
    (directions s u).card = 4 := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (Third.rankValue s u) (by decide : 0 < 2)
  have nz : b ≠ 0 := fun e => Third.rank_ne spec (by rw [← hb,e]; norm_num)
  have ne : b ≠ -b := fun h => nz (by linear_combination h / 2)
  have eq : directions s u = {none,some 0,some b,some (-b)} := by
    ext k
    cases k with
    | none => simp [infinity]
    | some t =>
      rw [membership,surviving,← hb]
      simp [off,sq_eq_sq_iff_eq_or_eq_neg]
  rw [eq]
  simp [Finset.card_insert_of_not_mem,ne,nz,Ne.symm nz,Ne.symm (neg_ne_zero.mpr nz)]

def lineSet (d : Fin 3 → ℂ) := directions (d 0/d 1) (d 2/d 1)

def axes (d : Fin 3 → ℂ) (m : Fin 3) : Finset (Option ℂ) :=
  ![lineSet (d ∘ reverseAxes),lineSet (d ∘ planarAxes ∘ reverseAxes),lineSet d] m

def samples (d : Fin 3 → ℂ) := Radix.samples (axes d)

variable {s u : ℝ} (hs : 1 < s) (hu : 0 < u) (lo : u < 1)
include hs hu lo

theorem axis_counts :
    (axes ![(s:ℂ),1,(u:ℂ)] 0).card = 4 ∧
    (axes ![(s:ℂ),1,(u:ℂ)] 1).card = (if u*s = 1 then 6 else 4) ∧
    (axes ![(s:ℂ),1,(u:ℂ)] 2).card = 4 := by
  have sp : 0 < s := zero_lt_one.trans hs
  have us := lo.trans hs
  obtain ⟨f,_,g,_⟩ := extreme hs hu lo
  refine ⟨?_,?_,?_⟩
  · change (directions ((u:ℂ)/1) ((s:ℂ)/1)).card = 4
    rw [div_one,div_one]
    exact four (Angle.of_real hu sp lo.ne hs.ne' us.ne) (by exact_mod_cast g)
  · change (directions ((u:ℂ)/s) (1/(s:ℂ))).card = _
    rw [← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_div]
    have z := Angle.of_real (div_pos hu sp) (div_pos zero_lt_one sp)
      (mt (div_eq_one_iff_eq sp.ne').mp us.ne) (mt (div_eq_one_iff_eq sp.ne').mp hs.ne)
      (mt (div_left_inj' sp.ne').mp lo.ne)
    split
    · rename_i h
      have e : ((u/s:ℝ):ℂ) = ((1/s:ℝ):ℂ)^2 := by exact_mod_cast (Sweep.middle sp).mpr h
      rw [directions,if_pos e]
      exact size z
    · rename_i h
      exact four z (by exact_mod_cast (mt (Sweep.middle sp).mp h))
  · change (directions ((s:ℂ)/1) ((u:ℂ)/1)).card = 4
    rw [div_one,div_one]
    exact four (Angle.of_real sp hu hs.ne' lo.ne us.ne') (by exact_mod_cast f)

theorem exact_count :
    (samples ![(s:ℂ),1,(u:ℂ)]).card = if u*s = 1 then 14 else 12 := by
  obtain ⟨h,k,l⟩ := axis_counts hs hu lo
  simp only [samples,Radix.samples,Radix.choices,Finset.card_map,Finset.card_sigma,
    Fin.sum_univ_three,h,k,l]
  split <;> rfl

end
end Ericksen.AppendixJ.Plus
