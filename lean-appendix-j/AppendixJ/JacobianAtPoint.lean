import AppendixJ.JacobianDimension
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option synthInstance.maxHeartbeats 180000

namespace Ericksen.AppendixJ
open MvPolynomial Algebra
open scoped BigOperators

/-- The fractions of a prime affine quotient are generated as a field by
the original coordinate functions. -/
theorem component_field_generated {ι : Type} (P : Ideal (MvPolynomial ι ℂ)) [P.IsPrime] :
    let A := MvPolynomial ι ℂ ⧸ P
    let L := FractionRing A
    let q := (IsScalarTower.toAlgHom ℂ A L).comp (Ideal.Quotient.mkₐ ℂ P)
    IntermediateField.adjoin ℂ (Set.range fun i => q (X i)) = ⊤ := by
  dsimp only
  let A := MvPolynomial ι ℂ ⧸ P
  let L := FractionRing A
  let q := (IsScalarTower.toAlgHom ℂ A L).comp (Ideal.Quotient.mkₐ ℂ P)
  let E := IntermediateField.adjoin ℂ (Set.range fun i => q (X i))
  have poly (p : MvPolynomial ι ℂ) : q p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C c => exact E.algebraMap_mem c
    | add p t hp ht => simpa only [map_add] using E.add_mem hp ht
    | mul_X p i hp =>
      rw [map_mul]
      exact E.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  have image (a : A) : algebraMap A L a ∈ E := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact poly p
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact E.div_mem (image a) (image b)

/-- A nonzero value at a component point survives in its function field.
This also permits equations cleared by factors which are units at the point. -/
theorem clear_relation_at_point {ι : Type} (P : Ideal (MvPolynomial ι ℂ)) [P.IsPrime]
    (b : ι → ℂ) (point : P ≤ RingHom.ker (eval b))
    {t f : MvPolynomial ι ℂ} (unitAt : eval b t ≠ 0) (relation : t * f ∈ P) : f ∈ P := by
  exact (Ideal.IsPrime.mem_or_mem inferInstance relation).resolve_left (fun ht => unitAt (point ht))

/-- The Jacobian block is kept as one expression when specializing a
symbolic row family to a fourteen-row paper minor. -/
noncomputable def jacobianBlockValue {ι : Type} {r n : ℕ} (order : Fin r ⊕ Fin n ≃ ι)
    (b : ι → ℂ) (p : Fin r → MvPolynomial ι ℂ) : ℂ :=
  (Matrix.of (fun i j => eval b (pderiv (order (.inl j)) (p i)))).det

/-- A minor nonzero at one closed complex point controls the transcendence
degree on its whole prime component. No smooth-point assumption enters. -/
theorem component_trdeg_of_point_minor {ι : Type} [Fintype ι] {r n : ℕ}
    (order : Fin r ⊕ Fin n ≃ ι) (P : Ideal (MvPolynomial ι ℂ)) [P.IsPrime]
    (b : ι → ℂ) (point : P ≤ RingHom.ker (eval b))
    (p : Fin r → MvPolynomial ι ℂ) (necessary : ∀ i, p i ∈ P)
    (minor : jacobianBlockValue order b p ≠ 0) :
    trdeg ℂ (MvPolynomial ι ℂ ⧸ P) ≤ n := by
  classical
  unfold jacobianBlockValue at minor
  let A := MvPolynomial ι ℂ ⧸ P
  let L := FractionRing A
  let g := Ideal.Quotient.mkₐ ℂ P
  let f := IsScalarTower.toAlgHom ℂ A L
  let q := f.comp g
  let x (i : ι) := q (X i)
  have evalx : aeval x = q := by ext i; simp [x]
  have rel (i) : aeval x (p i) = 0 := by
    rw [evalx]
    exact (show f (g (p i)) = 0 by rw [show g (p i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (necessary i),map_zero])
  let H := Matrix.of (fun i j => pderiv (order (.inl j)) (p i))
  have regular : q H.det ≠ 0 := by
    intro zero
    have bad : H.det ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective A L) (show f (g H.det) = f 0 from (map_zero f).symm ▸ zero))
    apply minor
    exact ((eval b).map_det H).symm.trans (point bad)
  apply (trdeg_le_of_injective f (IsFractionRing.injective A L)).trans
  apply trdeg_of_jacobian_block order x (component_field_generated P) p rel
  rw [evalx]
  exact fun zero => regular ((q.toRingHom.map_det H).trans zero)

end Ericksen.AppendixJ
