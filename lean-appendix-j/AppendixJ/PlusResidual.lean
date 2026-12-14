import AppendixJ.PlusCombinations

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {s u : ℝ} {a : ℂ}

def residual (s u : ℝ) (a : ℂ) : P :=
  let p := ratio s u
  C p*(C (p+1)*F s u a 40 - F s u a 44) +
    C (4*(p+1)*(p*a^2+1))*deficit p a

theorem cut_small {f : P} (h : f ∈ cuts ⊔ vars 17^2) : bind₁ cut f ∈ vars 17^2 := by
  have le : cuts ⊔ vars 17^2 ≤ Ideal.comap (bind₁ cut) (vars 17^2) := by
    refine sup_le (Ideal.span_le.mpr ?_) ?_
    · rintro _ (rfl|rfl|rfl) <;> simp [Ideal.mem_comap,cut]
    · intro p hp
      rw [Ideal.mem_comap,← aeval_eq_bind₁]
      exact order_eval (fun i => transverse_le (cut_mem i)) hp
  exact le h

theorem residual_small (c : Domain s u a) (t : Trace s u a) :
    residual s u a ∈ vars 17^2 := by
  have h := cut_small (t 3)
  have g := cut_small (t 4)
  have eq : (u:ℂ)*Pivot.scale s u*gap s u = ratio s u+1 := by
    have b := c.data
    rw [b.eh]
    calc
      _ = (u:ℂ)*(gap s u+1) := by field_simp [b.hm]
      _ = _ := (eq_div_iff b.jm).mp b.eu
  change bind₁ cut (C (ratio s u)*raw s u a 40 - _) ∈ _ at h
  change bind₁ cut (C (ratio s u)*raw s u a 44 - _) ∈ _ at g
  have t := (Section.vars 17^2).sub_mem ((Section.vars 17^2).mul_mem_left (C (ratio s u+1)) h) g
  convert t using 1
  simp [residual,F,deficit,profile,cut,map_ofNat]
  have h : (C (u:ℂ) : P)*C (Pivot.scale s u)*C (gap s u) = C (ratio s u)+1 := by
    simpa only [map_mul,map_add,map_one] using congrArg (fun z : ℂ => (C z : P)) eq
  linear_combination 2*(C (ratio s u)*C a*C (Pivot.scale s u)*X 13+
    C (ratio s u)*C a*(C (ratio s u)*C a^2-1)*X 8+(C (ratio s u)*C a^2-1)*X 5)*h

theorem identity (s u : ℝ) (a : ℂ) :
    C (r s u a+1)*repair s u a =
    C (ratio s u)*endRow s u a -
      C (gap s u*numerator (r s u a))*residual s u a := by
  simp only [r,repair,endRow,residual,weightB,numerator,map_add,map_mul,map_pow,
    map_sub,map_one,map_ofNat]
  ring

end
end Ericksen.AppendixJ.Plus
