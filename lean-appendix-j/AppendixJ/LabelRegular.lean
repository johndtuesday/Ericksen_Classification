import AppendixJ.LabelFrame

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Elements whose derivative is still in the algebra of readings. -/
def readRegular (S : Subalgebra ℂ A) (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {x | x ∈ S ∧ D x ∈ S}
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨S.mul_mem a c,by rw [D.leibniz]; exact S.add_mem (S.mul_mem a d) (S.mul_mem c b)⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨S.add_mem a c,by rw [map_add]; exact S.add_mem b d⟩
  algebraMap_mem' := fun c => ⟨S.algebraMap_mem c,by rw [D.map_algebraMap]; exact S.zero_mem⟩
  zero_mem' := ⟨S.zero_mem,by rw [map_zero]; exact S.zero_mem⟩
  one_mem' := ⟨S.one_mem,by rw [D.map_one_eq_zero]; exact S.zero_mem⟩

theorem labelPart_mem (S : Subalgebra ℂ A) (d : Fin 3 → ℂ) {b : Fin 9 → A}
    (hb : ∀ j, b j ∈ S) (n : Fin 27) : labelPart d b n ∈ S := by
  fin_cases n <;> dsimp only [labelPart]
  all_goals repeat' first | apply S.add_mem | apply S.smul_mem | apply S.mul_mem | apply hb | exact S.zero_mem

theorem labelSymbol_mem (S : Subalgebra ℂ A) (r : ℂ) {q : Fin 6 → A}
    (hq : ∀ j, q j ∈ S) (n : Fin 27) : labelSymbol r n q ∈ S := by
  fin_cases n <;> dsimp only [labelSymbol]
  all_goals repeat' first | apply S.add_mem | apply S.smul_mem | apply hq | exact S.zero_mem

theorem labelSymbol_linear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] (L : M →ₗ[ℂ] N) (r : ℂ) (q : Fin 6 → M) (n : Fin 27) :
    L (labelSymbol r n q) = labelSymbol r n (L ∘ q) := by
  fin_cases n <;> simp [labelSymbol]

variable (F : LabelFrame A)

theorem LabelFrame.slot_mem (k) : F.slots k ∈ F.read.range :=
  ⟨MvPolynomial.X k,MvPolynomial.aeval_X _ _⟩

theorem LabelFrame.b_mem (k) : F.b k ∈ F.read.range := by
  simpa only [slots,Fin.append_left] using F.slot_mem (Fin.castAdd 2 (Fin.castAdd 6 k))

theorem LabelFrame.q_mem (k) : F.q k ∈ F.read.range := by
  simpa only [slots,Fin.append_left,Fin.append_right] using
    F.slot_mem (Fin.castAdd 2 (Fin.natAdd 9 k))

theorem LabelFrame.db_mem (i j) : F.D i (F.b j) ∈ F.read.range := by
  rw [F.first,labelJet]
  exact F.read.range.add_mem (labelPart_mem _ _ F.b_mem _) (labelSymbol_mem _ _ F.q_mem _)

theorem LabelFrame.coeff_mem (i j k) : labelCoeff F.b i j k ∈ F.read.range := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact F.b_mem _ | exact F.read.range.neg_mem (F.b_mem _) | exact F.read.range.zero_mem

end
end Ericksen.AppendixJ
