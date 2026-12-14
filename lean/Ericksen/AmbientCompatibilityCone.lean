import Ericksen.GradedCompatibilitySeeds
import Ericksen.WeightedPolynomialEvaluation
import Ericksen.WeightedConeDimension
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

namespace Ericksen.Plane
noncomputable section
open Set MvPolynomial Frame Local Compatibility

/-- The ordinary ideal of every complexified determining word before taking
the radical specified by the paper. -/
def prolongedPaperIdeal (d : V) : Ideal (MvPolynomial (Fin 17) ℂ) :=
  Ideal.span {q | ∃ p∈paperSeeds d,∃ s : List (Fin 3),
    q=MvPolynomial.map Complex.ofRealHom (word (circuit d (geometricRhs d)) s p)}

/-- The exact Appendix G ideal is the radical of the graded prolonged ideal. -/
theorem paper_ideal_radical (d : V) : paperIdeal d=(prolongedPaperIdeal d).radical := rfl

/-- The weighted scale acts on all seventeen entries over a commutative semiring. -/
def scaleState {A : Type*} [CommSemiring A] (t : A) (x : Fin 17 → A) (i : Fin 17) := t^(Frame.weight i)*x i

/-- Scaling a common zero of the differentiated equations preserves every
equation in their span, over arbitrary coefficient semirings and at scale zero. -/
theorem prolonged_ideal_scale {A : Type*} [CommSemiring A] (g : ℂ →+* A)
    (d : V) (x : Fin 17 → A) (t : A)
    (h : prolongedPaperIdeal d≤RingHom.ker (eval₂Hom g x)) :
    prolongedPaperIdeal d≤RingHom.ker (eval₂Hom g (scaleState t x)) := by
  apply Ideal.span_le.mpr
  rintro q ⟨p,hp,s,rfl⟩
  let Q := MvPolynomial.map Complex.ofRealHom (word (circuit d (geometricRhs d)) s p)
  have init : eval₂ g x Q=0 := h (Ideal.subset_span ⟨p,hp,s,rfl⟩)
  obtain ⟨k,_,_,grade⟩ := paper_word_grade d hp s
  unfold Q at init
  rw [eval₂_map] at init
  change eval₂ g _ _=0
  rw [eval₂_map]; unfold scaleState
  rw [weighted_evaluation_law _ Frame.weight grade x t,init,mul_zero]

/-- The actual radical equations are preserved at every scale for points
valued in any reduced commutative complex algebra. -/
theorem paper_ideal_scale {A : Type*} [CommRing A] [IsReduced A] (g : ℂ →+* A)
    (d : V) (x : Fin 17 → A) (t : A) (h : paperIdeal d≤RingHom.ker (eval₂Hom g x)) :
    paperIdeal d≤RingHom.ker (eval₂Hom g (scaleState t x)) := by
  have base := prolonged_ideal_scale g d x t (Ideal.le_radical.trans h)
  rintro q ⟨k,hk⟩
  have pow : eval₂Hom g (scaleState t x) (q^k)=0 := base hk
  rw [map_pow] at pow
  exact IsNilpotent.eq_zero ⟨k,pow⟩

/-- Every abstract complex zero stays compatible on its whole weighted line,
for the actual fixed-coefficient paper ideal and without a realizability hypothesis. -/
theorem ambient_compatible_scale (d : V) {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) (t : ℂ) :
    scaleState t x∈zeroLocus (paperIdeal d) :=
  fun _ h => paper_ideal_scale (RingHom.id ℂ) d x t (fun _ h => hx _ h) h

/-- The ambient cone equals the full ordinary zero set for every coefficient
triple. Physical use specializes this identity to a positive simple isochoric spectrum. -/
theorem fixed_spectrum_cone_invariance (d : V) : compatibleStateCone d=zeroLocus (paperIdeal d) :=
  Set.Subset.antisymm (compatible_state_cone_subset d) (fun _ hx t => ambient_compatible_scale d hx t)

/-- Every differentiated generator vanishes at the vertex, so the paper
zero set is nonempty, even without first exhibiting a nonzero state. -/
theorem paper_cone_vertex (d : V) : (0 : Fin 17 → ℂ)∈zeroLocus (paperIdeal d) := by
  have h : prolongedPaperIdeal d≤RingHom.ker (eval (0 : Fin 17 → ℂ)) := by
    apply Ideal.span_le.mpr
    rintro q ⟨p,hp,s,rfl⟩
    obtain ⟨k,lo,_,grade⟩ := paper_word_grade d hp s
    have law := weighted_evaluation_law Complex.ofRealHom Frame.weight grade (0 : Fin 17 → ℂ) 0
    have nz : k+s.length≠0 := by omega
    simp only [Pi.zero_apply,mul_zero,zero_pow nz] at law
    change eval _ _=0
    rw [eval_map]
    simpa only [zero_mul] using law
  rintro q ⟨k,hk⟩
  have z : eval (0 : Fin 17 → ℂ) (q^k)=0 := h hk
  rw [map_pow] at z; exact pow_eq_zero z

end
end Ericksen.Plane
