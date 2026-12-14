import Ericksen.FrameClosure
import AppendixJ.SpatialZero

set_option maxHeartbeats 1000000
namespace Ericksen.AppendixJ.Integration
open Frame Compatibility
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

theorem transport_row {n : ℕ} (L : M →ₗ[ℝ] N) (a : Row n) (v : Fin n → M) :
    L (row a v) = row a (L ∘ v) := by
  induction a with
  | nil => simp [row]
  | cons h t ih => rcases h with ⟨j,w⟩; simp [row,ih]

/-- Keep all six free coordinates, giving a square reading map. -/
def readingMap (d : Vec 3) : Vec 27 →ₗ[ℝ] Vec 21 × Vec 6 where
  toFun v := (firstRows d v,fun j => v (qSlot j))
  map_add' v w := by
    refine Prod.ext (funext fun j => ?_) rfl
    change row (aRow d j) (v+w) = row (aRow d j) v + row (aRow d j) w
    induction aRow d j with
    | nil => simp [row]
    | cons h t ih =>
      rcases h with ⟨i,c⟩
      simp only [row,Pi.add_apply,smul_add,ih]
      abel
  map_smul' c v := by
    refine Prod.ext (funext fun j => ?_) rfl
    change row (aRow d j) (c • v) = c • row (aRow d j) v
    induction aRow d j with
    | nil => simp [row]
    | cons h t ih =>
      rcases h with ⟨i,w⟩
      simp only [row,Pi.smul_apply,smul_add,ih,smul_comm w c]

/-- Recovery on actual readings implies solvability for arbitrary right
sides. The two real spaces have dimension 27. -/
theorem reading_solve (d : Vec 3) (spec : Spectrum d) (r : Vec 21) (q : Vec 6) :
    readingMap d (firstSolve d r q) = (r,q) := by
  have left : Function.LeftInverse (fun z => firstSolve d z.1 z.2) (readingMap d) :=
    first_recovery d spec
  have onto : Function.Surjective (readingMap d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod,Module.finrank_pi])).mp left.injective
  obtain ⟨v,h⟩ := onto (r,q)
  have e := left v
  rw [h] at e
  exact (congrArg (readingMap d) e).trans h

def jetRows (d : Vec 3) (v : Fin 27 → M) : Fin 21 → M :=
  let der := fun (i : Fin 3) (j : Fin 9) => v (idx i j)
  orderRows d (fun l => coeff (der 0) 1 2 l + coeff (der 1) 2 0 l + coeff (der 2) 0 1 l)
    (fun w i j k l => gamma w (der i) j k l - gamma w (der j) i k l)
    (fun a i j => force (der i) a j - force (der j) a i)

theorem transport_coeff (L : M →ₗ[ℝ] N) (v : Fin 9 → M) (i j k : Fin 3) :
    L (coeff v i j k) = coeff (L ∘ v) i j k := by
  fin_cases i <;> fin_cases j <;> simp [coeff]

theorem transport_gamma (L : M →ₗ[ℝ] N) (w : Vec 3) (v : Fin 9 → M) (i j k : Fin 3) :
    L (gamma w v i j k) = gamma w (L ∘ v) i j k := by
  simp only [gamma,map_smul,map_sub,map_add,transport_coeff]

theorem transport_force (L : M →ₗ[ℝ] N) (v : Fin 9 → M) (a : Fin 2) (i : Fin 3) :
    L (force v a i) = force (L ∘ v) a i := by
  fin_cases a <;> fin_cases i <;> simp [force]

theorem transport_order {α β : Type*} (L : α → β) (d : Vec 3) (J : Fin 3 → α)
    (R : Vec 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → α) (C : Fin 2 → Fin 3 → Fin 3 → α) :
    L ∘ orderRows d J R C = orderRows d (L ∘ J)
      (fun w i j k l => L (R w i j k l)) (fun a i j => L (C a i j)) := by
  funext s
  induction s using Fin.addCases (m := 3) (n := 18) with
  | left i => simp only [Function.comp_apply,orderRows,Fin.append_left]
  | right i =>
    induction i using Fin.addCases (m := 6) (n := 12) with
    | left j => simp only [Function.comp_apply,orderRows,Fin.append_left,Fin.append_right]
    | right j =>
      induction j using Fin.addCases (m := 6) (n := 6) <;>
        simp only [Function.comp_apply,orderRows,Fin.append_left,Fin.append_right]

theorem transport_jet (L : ℂ →ₗ[ℝ] ℝ) (d : Vec 3) (v : Fin 27 → ℂ) :
    L ∘ jetRows d v = principal d (L ∘ v) := by
  unfold jetRows principal
  rw [transport_order]
  simp only [Function.comp_def,map_add,map_sub,
    transport_coeff,transport_gamma,transport_force]

/-- Complex states need not come from a real patch. Real linearity passes
both projections through the circuit and its geometric principal part. -/
theorem complex_reading_solve (d : Vec 3) (spec : Spectrum d) (r : Fin 21 → ℂ) (q : Fin 6 → ℂ) :
    jetRows d (firstSolve d r q) = r ∧ (∀ j, firstSolve d r q (qSlot j) = q j) := by
  have aux (L : ℂ →ₗ[ℝ] ℝ) :
      L ∘ jetRows d (firstSolve d r q) = L ∘ r ∧
      ∀ j, L (firstSolve d r q (qSlot j)) = L (q j) := by
    have h : L ∘ firstSolve d r q = firstSolve d (L ∘ r) (L ∘ q) := by
      funext j
      simp only [Function.comp_apply,firstSolve,map_add,transport_row]
    rw [transport_jet,principal_eq d spec]
    have e : readingMap d (L ∘ firstSolve d r q) = (L ∘ r,L ∘ q) :=
      h.symm ▸ reading_solve d spec _ _
    exact ⟨congrArg Prod.fst e,fun j => congrFun (congrArg Prod.snd e) j⟩
  exact ⟨funext fun j => Complex.ext (congrFun (aux Complex.reLm).1 j)
    (congrFun (aux Complex.imLm).1 j),fun j => Complex.ext
      ((aux Complex.reLm).2 j) ((aux Complex.imLm).2 j)⟩

end
end Ericksen.AppendixJ.Integration
