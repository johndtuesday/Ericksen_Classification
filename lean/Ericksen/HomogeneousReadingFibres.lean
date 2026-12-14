import Ericksen.MeasurementSpecialization
namespace Ericksen.OneTwist
noncomputable section
open MvPolynomial Set

/-- A finite list of positive-degree homogeneous complex readings with only the
origin in its common zero set takes any prescribed list of values at finitely
many points. No degree, smoothness, or reducedness assumption on the fibre. -/
theorem finite_homogeneous_readings {n : ℕ} {ι : Type} [Fintype ι]
    (m : ι → MvPolynomial (Fin n) ℂ) (w : ι → ℕ) (pos : ∀ j, 0 < w j)
    (grade : ∀ j, IsWeightedHomogeneous (fun _ => 1 : Fin n → ℕ) (m j) (w j))
    (vertex : ∀ x, (∀ j, eval x (m j) = 0) → x = 0) (v : ι → ℂ) :
    {x | ∀ j, eval x (m j) = v j}.Finite := by
  classical
  let I : Ideal (MvPolynomial (Fin n) ℂ) := ⊥
  let J := Ideal.span (range fun j => m j - C (v j))
  have incl : I ≤ J := bot_le
  have fm := Plane.weighted_vertex_finite (fun _ => 1 : Fin n → ℕ) I
    (by intro p hp k; have h : p = 0 := hp; simp [h, I]) m w pos grade
    (fun x _ hx => vertex x hx)
  let q : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ J) :=
    ⟨Ideal.Quotient.factor incl, fun _ => rfl⟩
  letI := Plane.finite_measurement_specialization _ fm q (Ideal.Quotient.factor_surjective incl)
    (by intro j; refine ⟨v j, ?_⟩
        change Ideal.Quotient.mk J _ = Ideal.Quotient.mk J (C (v j))
        apply sub_eq_zero.mp; rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (mem_range_self j))
  let char (x : {x | ∀ j, eval x (m j) = v j}) :
      (MvPolynomial (Fin n) ℂ ⧸ J) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ J (aeval x.val) (by
      change J ≤ RingHom.ker (aeval x.val).toRingHom
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change eval x.val (m j - C (v j)) = 0
      simp [x.property j])
  have inj : Function.Injective char := by
    intro x y eq; apply Subtype.ext; funext i
    simpa [char] using DFunLike.congr_fun eq (Ideal.Quotient.mk J (X i))
  exact Finite.of_injective char inj

end
end Ericksen.OneTwist
