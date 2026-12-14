import AppendixJ.PolarConic
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u : ℝ} {a : ℂ}

/-- Construct the homogeneous cubic on the entire graph, including
the necessary scale and linear multiple of row 55. -/
theorem realize (d : (Angle.D s u).eval (a^2) ≠ 0) (h : Test s u a) :
    Pencil.Cubic s u a := by
  refine ⟨w s u a,fun c => ?_⟩
  obtain ⟨b,hb⟩ := (readings_iff c _ _ _).mp (h c)
  obtain ⟨r,l,n,q,hq,err,e⟩ := Polar.normalize (section_order c b) (conic_order c)
    (mul_ne_zero (lead_ne c) (head_ne c d)) (conic_reading c d) hb
  refine ⟨fun i => r*b i,l,n,q,?_,e⟩
  change agrees (graph c) (combine (correctedBlock _ _ _ _) _ _ _) 3 q
  rw [decompose,relation_scale]
  refine ⟨(Section.vars 17 ^ 2).sub_mem
    (Ideal.mul_mem_left _ _ (relation_order (six_order c) b))
    (Ideal.pow_le_pow_right (show 2 ≤ 3 by decide) (higher_multiple (ambient_conic c) l n 2 15)),
    hq,?_⟩
  rw [pull,map_mul,bind₁_C_right]
  exact err

/-- Conversely, even if the original comparison used arbitrary
corrections, the finite test with the displayed corrections must pass. -/
theorem recover_test (d : (Angle.D s u).eval (a^2) ≠ 0) (h : Pencil.Cubic s u a) :
    Test s u a := by
  obtain ⟨v,check⟩ := h
  intro c
  obtain ⟨b,l,n,q,agree,plane⟩ := check c
  apply (readings_iff c _ _ _).mpr
  refine ⟨b,necessary (section_order c b) (conic_order c) (conic_reading c d)
    (l:=l) (n:=n) ⟨q,agree.2.1,?_,plane⟩⟩
  have t := agree.2.2
  change bind₁ (graph c) (combine (correctedBlock s u a v) b l n) - q ∈ Section.vars 7^4 at t
  rw [replace_corrections c v b l n agree.1,pull] at t
  exact t

theorem cubic_iff (d : (Angle.D s u).eval (a^2) ≠ 0) :
    Pencil.Cubic s u a ↔ Test s u a := ⟨recover_test d,realize d⟩

theorem complete (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0)
    (h : Test s u a) : Normal.Higher s u a :=
  Pencil.complete c (realize d h)

end
end Ericksen.AppendixJ.Polar
