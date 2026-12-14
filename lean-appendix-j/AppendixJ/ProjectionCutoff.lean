import AppendixJ.ProjectionGrades

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

variable {f : Fin n → P} {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R]
  [Algebra ℂ T] [Algebra T R] [IsScalarTower ℂ T R]

/-- The Nullstellensatz turns detection of the vertex into a
simultaneous power bound for all seventeen readings. -/
theorem BracketSystem.powers (sys : BracketSystem Z f) (i : Fin 17) :
    ∃ k : ℕ, X i ^ k ∈ Z ⊔ Ideal.span (Set.range f) := by
  let I := Z ⊔ Ideal.span (Set.range f)
  have mem : X i ∈ vanishingIdeal (zeroLocus I) := by
    intro x hx
    have hit : x ∈ zeroLocus Z := zeroLocus_anti_mono (show Z ≤ I from le_sup_left) hx
    have eq : x = 0 := sys.detects x hit (fun j => hx _
      (show f j ∈ I from le_sup_right (b := Ideal.span (Set.range f))
        (Ideal.subset_span (Set.mem_range_self j))))
    simp [eq]
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  exact mem

theorem BracketSystem.cutoff (sys : BracketSystem Z f) :
    ∃ N : ℕ, ∀ k > N, ∀ p : P, IsWeightedHomogeneous cylinderWeight p k →
      p ∈ Z ⊔ Ideal.span (Set.range f) := by
  choose a ha using sys.powers
  exact ⟨∑ i, a i * cylinderWeight i,fun _ hk _ hp => high_grade_in_ideal _ a ha hk hp⟩

theorem BracketSystem.survives (sys : BracketSystem Z f) (G : GenericSlice K Z) :
    ∃ i, G.φ (f i) ≠ 0 := by
  by_contra! zero
  have le : Z ⊔ Ideal.span (Set.range f) ≤ RingHom.ker G.φ.toRingHom := by
    refine sup_le G.point.hit (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact zero j
  obtain ⟨k,hk⟩ := sys.powers G.p
  have a : G.φ (X G.p ^ k) = 0 := le hk
  rw [map_pow,show G.φ (X G.p) = 1 from G.point.one,one_pow] at a
  exact one_ne_zero a

theorem BracketSystem.first {g : Fin (m+1) → P} (sys : BracketSystem Z g)
    (G : GenericSlice K Z) :
    ∃ h : Fin (m+1) → P, BracketSystem Z h ∧ G.φ (h 0) ≠ 0 := by
  obtain ⟨i,hi⟩ := sys.survives G
  exact ⟨_,sys.reindex (Equiv.swap 0 i),by simpa using hi⟩

/-- All graded pieces through N use finitely many monomials.
Keep their values in the target ring, with coefficients in T. -/
def lowMonomials (φ : P →ₐ[ℂ] R) (N : ℕ) : Set R :=
  (fun d => φ (monomial d 1)) '' {d | Finsupp.weight cylinderWeight d ≤ N}

theorem lowMonomials_finite (φ : P →ₐ[ℂ] R) (N : ℕ) : (lowMonomials φ N).Finite := by
  have pos : ∀ i, cylinderWeight i ≠ 0 := by intro i; fin_cases i <;> decide
  exact (Finsupp.finite_of_nat_weight_le cylinderWeight pos N).image _

theorem lowMonomials_span (φ : P →ₐ[ℂ] R) {p : P} {k N : ℕ} (hk : k ≤ N)
    (hp : IsWeightedHomogeneous cylinderWeight p k) :
    φ p ∈ Submodule.span T (lowMonomials φ N) := by
  classical
  rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro d hd
  have h : φ (monomial d 1) ∈ Submodule.span T (lowMonomials φ N) :=
    Submodule.subset_span ⟨d,(hp (mem_support_iff.mp hd)).le.trans hk,rfl⟩
  have mem := (Submodule.span T (lowMonomials φ N)).smul_of_tower_mem (coeff d p) h
  rw [Algebra.smul_def,← φ.commutes,MvPolynomial.algebraMap_eq,← map_mul,
    C_mul_monomial,mul_one] at mem
  exact mem

end Ericksen.AppendixJ
