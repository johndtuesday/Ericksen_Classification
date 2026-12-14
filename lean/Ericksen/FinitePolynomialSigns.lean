import Ericksen.CompactPlanePower

namespace Ericksen.Plane.Dilation
noncomputable section
open Set MvPolynomial SignType

/-- A quantifier-free real sign description. Membership is constant on every
sign pattern of a single finite family of polynomial tests. Arbitrary Boolean
combinations and vanishing atoms are allowed. -/
def finiteSignDescription {ι : Type} (K : Set (ι→ℝ)) : Prop :=
  ∃ T : Finset (MvPolynomial ι ℝ),∀ x y,(∀ p∈T,sign (eval x p)=sign (eval y p)) → (x∈K ↔ y∈K)

/-- Polynomial preimages preserve finite sign descriptions without any
restriction on the polynomial substitution. -/
theorem finite_sign_preimage {ι κ : Type} (f : ι→MvPolynomial κ ℝ) {K : Set (ι→ℝ)}
    (h : finiteSignDescription K) :
    finiteSignDescription {x : κ→ℝ | (fun i=>eval x (f i))∈K} := by
  classical
  obtain ⟨T,hT⟩:=h
  refine ⟨T.image (bind₁ f),fun x y tests=>hT _ _ (fun p hp=>?_)⟩
  have e:=tests _ (Finset.mem_image_of_mem (bind₁ f) hp)
  change sign (aeval x (bind₁ f p))=sign (aeval y (bind₁ f p)) at e
  simpa only [aeval_bind₁] using e

/-- Equalities and one weak inequality have a finite sign description, even
with an empty list of equations or identically zero polynomials. -/
theorem basic_closed_finite_signs {ι : Type} (eqs : Finset (MvPolynomial ι ℝ)) (g : MvPolynomial ι ℝ) :
    finiteSignDescription {x | (∀ p∈eqs,eval x p=0) ∧ 0≤eval x g} := by
  classical
  refine ⟨insert g eqs,fun x y tests=>?_⟩
  have eqs' (p) (hp : p∈eqs) : eval x p=0 ↔ eval y p=0:=by
    rw [←sign_eq_zero_iff,tests _ (Finset.mem_insert_of_mem hp),sign_eq_zero_iff]
  have ge : 0≤eval x g ↔ 0≤eval y g:=by
    rw [←not_lt,←not_lt (a:=eval y g),←sign_eq_neg_one_iff,tests _ (Finset.mem_insert_self ..),sign_eq_neg_one_iff]
  exact and_congr (forall_congr' fun p=>forall_congr' fun hp=>eqs' p hp) ge

/-- Finite intersections allow the polynomial graph equations to be adjoined
to any sign description. -/
theorem finite_sign_inter {ι : Type} {K L : Set (ι→ℝ)}
    (hk : finiteSignDescription K) (hl : finiteSignDescription L) : finiteSignDescription (K∩L) := by
  classical
  obtain ⟨F,hF⟩:=hk;obtain ⟨G,hG⟩:=hl
  refine ⟨F∪G,fun x y h=>and_congr (hF x y (fun p hp=>h p (Finset.mem_union_left _ hp)))
    (hG x y (fun p hp=>h p (Finset.mem_union_right _ hp)))⟩

/-- A sign predicate can be transported across pointwise identical set descriptions. -/
theorem finite_sign_congr {ι : Type} {K L : Set (ι→ℝ)}
    (eq : ∀ x,x∈K ↔ x∈L) (h : finiteSignDescription K) : finiteSignDescription L := by
  rwa [←Set.ext eq]

end
end Ericksen.Plane.Dilation
