import AppendixJ.LabelRegular
import AppendixJ.LabelSymbol

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 2000000
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem LabelFrame.second_modulo {M : Type} [AddCommGroup M] [Module ℂ M]
    (L : A →ₗ[ℂ] M) (van : ∀ x ∈ F.read.range, L x = 0) (i j k) :
    L (F.D j (F.D i (F.b k))) =
      labelSymbol (labelRatio F.d) (labelIndex i k) (fun t => L (F.D j (F.q t))) := by
  have part (n) : F.D j (labelPart F.d F.b n) ∈ F.read.range :=
    (show labelPart F.d F.b n ∈ readRegular F.read.range (F.D j) from
      labelPart_mem (readRegular F.read.range (F.D j)) F.d (b := F.b) (fun l => ⟨F.b_mem l,F.db_mem j l⟩) n).2
  rw [F.first,labelJet,map_add,map_add,van _ (part _),zero_add]
  exact labelSymbol_linear (L.comp (F.D j).toLinearMap) _ F.q _

/-- The module quotient by the algebra of readings kills the particular
solution and the commutator. It need not carry a ring structure. -/
theorem LabelFrame.dq_mem (i j) : F.D i (F.q j) ∈ F.read.range := by
  let S := F.read.range.toSubmodule
  let L := S.mkQ
  let E := fun i j => L (F.D i (F.q j))
  have van (x) (h : x ∈ F.read.range) : L x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr h
  have curl (k l n) : symbolCurl (labelRatio F.d) E k l n = 0 := by
    unfold symbolCurl E
    rw [← F.second_modulo L van,← F.second_modulo L van,← map_sub,F.bracket]
    apply van
    exact F.read.range.sum_mem fun m _ => F.read.range.mul_mem (F.coeff_mem _ _ _) (F.db_mem _ _)
  have u : E 2 0 = 0 := van _ (F.slot_mem 15)
  have v : E 2 4 = 0 := van _ (F.slot_mem 16)
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (symbol_unique F.simple_ratio.1 F.simple_ratio.2 E curl u v i j)

theorem LabelFrame.ddb_mem (i j k) : F.D i (F.D j (F.b k)) ∈ F.read.range := by
  rw [F.first,labelJet]
  let S := readRegular F.read.range (F.D i)
  have h := S.add_mem (labelPart_mem S F.d (b := F.b) (fun l => ⟨F.b_mem l,F.db_mem i l⟩)
    (labelIndex j k)) (labelSymbol_mem S (labelRatio F.d) (q := F.q)
    (fun l => ⟨F.q_mem l,F.dq_mem i l⟩) (labelIndex j k))
  exact h.2

end
end Ericksen.AppendixJ
