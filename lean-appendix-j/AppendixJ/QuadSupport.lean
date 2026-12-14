import AppendixJ.QuadConsequences

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℝ} {a : ℂ}

/-- Recover the quadratic part on each line by reading its second coefficient. -/
theorem unique_form {Z : Fin 17 → Poly 7} {p : P} {f g : Poly 7}
    (h : agrees Z p 2 f) (k : agrees Z p 2 g) : f = g := by
  have d : f-g ∈ Section.vars 7 ^ 3 := by
    simpa using (Section.vars 7 ^ 3).sub_mem k.2.2 h.2.2
  apply MvPolynomial.funext
  intro y
  let v := Polynomial.C ∘ y
  have near (i : Fin 7) : Polynomial.X * v i ∈ Ideal.span {Polynomial.X} :=
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have r := order_eval near d
  change eval₂Hom Polynomial.C (fun i => Polynomial.X * v i) (f-g) ∈ _ at r
  rw [homogeneous_row_scale _ (h.2.1.sub k.2.1),Ideal.span_singleton_pow] at r
  obtain ⟨b,eq⟩ := Ideal.mem_span_singleton.mp r
  have ep : eval₂Hom Polynomial.C v = Polynomial.C.comp (eval y) := by ext <;> simp [v]
  rw [ep,RingHom.comp_apply] at eq
  have hh := congrArg (fun t : Polynomial ℂ => t.coeff 2) eq
  simp [Polynomial.coeff_X_pow_mul'] at hh
  exact sub_eq_zero.mp hh

theorem middle_vanish {y : Fin 7 → ℂ} (hy : y 1 = 0) (hw : y 2 + y 4 = 0)
    (i : Fin 5) : eval y (C (multiples a i)*middle a (gap s u) i) = 0 := by
  rw [eval_target]
  fin_cases i <;> simp [target,block,hw,hy]

/-- Exactly the common directions left by the six equations. Further
equations of the section may still cut down this linear space. -/
theorem support_iff (c : Chart s u a) (y : Fin 7 → ℂ) :
    y ∈ zeroLocus (secondIdeal s u a) ↔ y 5 = 0 ∧ y 1 = 0 ∧ y 2 + y 4 = 0 := by
  constructor
  · intro h
    have f := h _ (relations c).1
    have g := h _ (fourth c).1
    have b := h _ (fourth c).2
    simpa [W] using And.intro f (And.intro g b)
  · rintro ⟨hx,hy,hw⟩
    change secondIdeal s u a ≤ RingHom.ker (eval y)
    apply Ideal.span_le.mpr
    rintro p ⟨i,hi,e⟩
    change eval y p = 0
    rcases hi with rfl|⟨j,rfl⟩
    · rw [unique_form e (row156 c)]
      simp [hx]
    obtain ⟨g,b,r⟩ := entries c j
    rw [unique_form e b]
    have inc : Ideal.span {X 5} ≤ RingHom.ker (eval y) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by simp [hx])
    have er := inc r
    rwa [RingHom.mem_ker,map_sub,middle_vanish hy hw,sub_zero] at er


end
end Ericksen.AppendixJ.Quadratic
