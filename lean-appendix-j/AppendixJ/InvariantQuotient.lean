import AppendixJ.InvariantPrimes

namespace Ericksen.AppendixJ
variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]
  {D : ι → Derivation K R R} {I : Ideal R}

/-- The quotient action is induced by the given field, without choosing
representatives of coordinate functions. -/
noncomputable def PreservesEquations.induced (h : PreservesEquations D I) (i : ι) :
    Derivation K (R ⧸ I) (R ⧸ I) := by
  let π := Ideal.Quotient.mkₐ K I
  let L := π.toLinearMap.comp (D i).toLinearMap
  have incl : I.restrictScalars K ≤ LinearMap.ker L :=
    fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h i x hx)
  let F : (R ⧸ I) →ₗ[K] (R ⧸ I) := (I.restrictScalars K).liftQ L incl
  refine Derivation.mk' F ?_
  intro a b
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  change π (D i (x*y)) = π x * π (D i y) + π y * π (D i x)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]

theorem PreservesEquations.induced_mk (h : PreservesEquations D I) (i : ι) (x : R) :
    h.induced i (Ideal.Quotient.mkₐ K I x) = Ideal.Quotient.mkₐ K I (D i x) := rfl

theorem PreservesEquations.induced_bracket (h : PreservesEquations D I) (i j : ι) (x : R) :
    ⁅h.induced i,h.induced j⁆ (Ideal.Quotient.mkₐ K I x) =
      Ideal.Quotient.mkₐ K I (⁅D i,D j⁆ x) := by
  rw [Derivation.commutator_apply,Derivation.commutator_apply,map_sub]
  rfl

theorem PreservesEquations.preimage (h : PreservesEquations D I) {J : Ideal (R ⧸ I)}
    (stable : PreservesEquations h.induced J) :
    PreservesEquations D (J.comap (Ideal.Quotient.mk I)) :=
  fun i _ hx => stable i _ hx

end Ericksen.AppendixJ
