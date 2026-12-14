import AppendixJ.SectionDimension

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

namespace Ericksen.AppendixJ
open IsLocalRing MvPolynomial
attribute [local instance] RingHom.ker_isPrime

local notation "R" => MvPolynomial (Fin 17) ℂ
variable (I : Ideal R) (a : ℂ) (h : cylinderPoint a ∈ zeroLocus I)

/-- Evaluation on a seventeen-coordinate component meeting the cylinder line. -/
noncomputable def sectionEvaluation : (R ⧸ I) →ₐ[ℂ] ℂ :=
  ⟨Ideal.Quotient.lift I (eval (cylinderPoint a)) (fun p hp => h p hp), fun z => by
    change eval (cylinderPoint a) (C z) = z
    simp⟩

local notation "G" => Localization.AtPrime (RingHom.ker (sectionEvaluation I a h))

/-- Localize at the closed point before imposing scale and the two cuts. -/
noncomputable def sectionCoordinates (i : Fin 17) : G :=
  algebraMap (R ⧸ I) G (Ideal.Quotient.mk I (X i))

theorem section_point_generators :
    maximalIdeal G = Ideal.span (Set.range fun i => sectionCoordinates I a h i -
      algebraMap ℂ G (cylinderPoint a i)) := by
  let g := Ideal.Quotient.mkₐ ℂ I
  let e := sectionEvaluation I a h
  have comp : e.toRingHom.comp g.toRingHom = eval (cylinderPoint a) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [e,g,sectionEvaluation]
  have eq := localized_point_generators g (Ideal.Quotient.mkₐ_surjective ℂ I)
    e.toRingHom _ comp
  convert eq using 2
  apply congrArg Set.range
  funext i
  rw [map_sub]
  rfl

theorem section_equations_vanish (p : R) (hp : p ∈ I) :
    aeval (sectionCoordinates I a h) p = 0 := by
  let f := (algebraMap (R ⧸ I) G).comp (Ideal.Quotient.mk I)
  have eq : (aeval (sectionCoordinates I a h)).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f]; rfl
    · intro i; simp [f,sectionCoordinates]
  change (aeval (sectionCoordinates I a h)).toRingHom p = 0
  rw [eq]
  simp [f,Ideal.Quotient.eq_zero_iff_mem.mpr hp]

/-- The local dimension bound uses no primeness assumption on I. -/
theorem section_closed_point_bound {s n : ℕ} (c : NormalSection s n)
    (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I)
    (rows : RowsAtSection c (sectionCoordinates I a h)) :
    ringKrullDim G ≤ 3 := by
  haveI : IsNoetherianRing G := IsLocalization.isNoetherianRing
    (RingHom.ker (sectionEvaluation I a h)).primeCompl _ inferInstance
  exact section_local_dimension c _ a (section_point_generators I a h) I
    (section_equations_vanish I a h) outside rows

/-- For a prime component this gives the global transcendence-degree
bound used in the classification, including at a singular point. -/
theorem section_component_bound [I.IsPrime] {s n : ℕ} (c : NormalSection s n)
    (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I)
    (rows : RowsAtSection c (sectionCoordinates I a h)) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  have localBound := section_closed_point_bound I a h c outside rows
  simpa using affine_trdeg_of_closed_point (sectionEvaluation I a h) 3 (by simpa using localBound)

/-- If every component meeting this point and missing some point of the
line carries one of the verified sections, any oversized component there
must contain the entire line. The section may depend on the component. -/
theorem oversized_forces_line [I.IsPrime] (large : 3 < Algebra.trdeg ℂ (R ⧸ I))
    (data : (∃ b : ℂ, cylinderPoint b ∉ zeroLocus I) →
      ∃ s n, ∃ c : NormalSection s n, RowsAtSection c (sectionCoordinates I a h)) :
    ∀ b, cylinderPoint b ∈ zeroLocus I := by
  intro b
  by_contra miss
  obtain ⟨s,n,c,rows⟩ := data ⟨b,miss⟩
  exact (not_le_of_gt large) (section_component_bound I a h c ⟨b,miss⟩ rows)

end Ericksen.AppendixJ
