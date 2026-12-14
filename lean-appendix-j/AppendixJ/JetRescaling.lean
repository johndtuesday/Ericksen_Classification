import AppendixJ.LabelFrame

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000
variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem ratio_scale (d : Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) :
    labelRatio (fun i => c*d i) = labelRatio d := by
  simp only [labelRatio,← mul_sub]
  exact mul_div_mul_left _ _ hc

theorem part_scale (d : Fin 3 → ℂ) (sp : SimpleRuler (d 0) (d 1) (d 2)) {c : ℂ} (hc : c ≠ 0) (b : Fin 9 → A) (k : Fin 27) :
    labelPart (fun i => c*d i) b k = labelPart d b k := by
  fin_cases k <;> dsimp [labelPart]
  all_goals
    match_scalars <;> simp only [← mul_sub,mul_inv_rev] <;>
    field_simp (config := {maxDischargeDepth := 32}) [hc,sp.a,sp.b,sp.c,sub_ne_zero.mpr sp.ab,sub_ne_zero.mpr sp.bc,sub_ne_zero.mpr sp.ca.symm] <;> ring

theorem jet_scale (d : Fin 3 → ℂ) (sp : SimpleRuler (d 0) (d 1) (d 2)) {c : ℂ} (hc : c ≠ 0) (b : Fin 9 → A) (q : Fin 6 → A) :
    labelJet (fun i => c*d i) b q = labelJet d b q := by
  funext i j
  rw [labelJet,ratio_scale _ hc,part_scale _ sp hc,labelJet]

/-- Changing the common unit of squared stretch preserves the frame
and every reading, including the two terminal measurements. -/
def rescale (F : LabelFrame A) {c : ℂ} (hc : c ≠ 0) : LabelFrame A where
  d := fun i => c*F.d i
  simple := ⟨mul_ne_zero hc F.simple.a,mul_ne_zero hc F.simple.b,mul_ne_zero hc F.simple.c,
    mt (mul_left_cancel₀ hc) F.simple.ab,mt (mul_left_cancel₀ hc) F.simple.bc,
    mt (mul_left_cancel₀ hc) F.simple.ca⟩
  D := F.D
  b := F.b
  first := by
    intro i j
    rw [jet_scale _ F.simple hc,F.first]
  bracket := F.bracket

theorem rescale_relations (F : LabelFrame A) {c : ℂ} (hc : c ≠ 0) :
    (rescale F hc).relations = F.relations := rfl

theorem rescale_ruler (F : LabelFrame A) :
    (rescale F (inv_ne_zero F.simple.b)).d = ![F.d 0/F.d 1,1,F.d 2/F.d 1] := by
  funext i
  fin_cases i <;> simp [rescale,F.simple.b,div_eq_mul_inv,mul_comm]

end
end Ericksen.AppendixJ.Jet
