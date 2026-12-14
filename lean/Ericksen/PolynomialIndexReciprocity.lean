import Ericksen.PolynomialSignTelescoping

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set SignType

/-- The doubled local index of numerator over denominator. A removable
zero contributes zero. A genuine pole contributes the signed side difference. -/
def localRationalIndex (p q : Polynomial ℝ) (a : ℝ) : ℤ :=
  if q≠0 ∧ q.rootMultiplicity a<p.rootMultiplicity a then
    polyRightSign p a*polyRightSign q a-polyLeftSign p a*polyLeftSign q a else 0

/-- A local index is supported on real roots of its denominator. -/
theorem local_index_off_denominator {p q : Polynomial ℝ} {a : ℝ} (h : p.eval a≠0) : localRationalIndex p q a=0 := by
  simp [localRationalIndex,rootMultiplicity_eq_zero h]

/-- At each real point the two reciprocal local indices add to the signed
jump of the product. Equal orders at a common root give zero on both sides. -/
theorem local_index_reciprocity {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0) (a : ℝ) :
    localRationalIndex p q a+localRationalIndex q p a=polyRightSign (p*q) a-polyLeftSign (p*q) a := by
  obtain ⟨right,left⟩:=polynomial_product_signs hp hq a
  rw [right,left]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with lt|eq|gt
  · simp [localRationalIndex,hp,hq,lt,lt.asymm,mul_comm]
  · simp only [localRationalIndex,hp,hq,eq,lt_self_iff_false,and_false,if_false,zero_add,polyLeftSign]
    have e : ((-1:ℤ)^q.rootMultiplicity a)*((-1:ℤ)^q.rootMultiplicity a)=1:=by rw [←mul_pow];norm_num
    linear_combination (polyRightSign p a*polyRightSign q a)*e
  · simp [localRationalIndex,hp,hq,gt,gt.asymm]

/-- The whole-line doubled index is the sum over distinct real
denominator roots. The zero denominator convention gives zero. -/
def wholeRationalIndex (p q : Polynomial ℝ) : ℤ := ∑ t∈p.roots.toFinset,localRationalIndex p q t

/-- Reciprocal indices add to the endpoint sign difference on the whole
real line, even when the polynomials have common factors. -/
theorem whole_index_reciprocity {p q : Polynomial ℝ} (hp : p≠0) (hq : q≠0) :
    wholeRationalIndex p q+wholeRationalIndex q p=indexEndpoint p q := by
  classical
  let S:=(p*q).roots.toFinset
  have union : S=p.roots.toFinset∪q.roots.toFinset:=by simp [S,Polynomial.roots_mul (mul_ne_zero hp hq)]
  have widen (f g : Polynomial ℝ) (nf : f≠0) (hu : f.roots.toFinset⊆S) :
      wholeRationalIndex f g=∑ t∈S,localRationalIndex f g t:=by
    apply Finset.sum_subset hu
    intro t _ ht
    exact local_index_off_denominator (fun z=>ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nf).mpr z)))
  rw [widen p q hp (union ▸ Finset.subset_union_left),widen q p hq (union ▸ Finset.subset_union_right),←Finset.sum_add_distrib]
  simp only [local_index_reciprocity hp hq,S]
  rw [real_root_jump_sum (mul_ne_zero hp hq)]
  simp only [indexEndpoint,leadingCoeff_mul,natDegree_mul hp hq,sign_mul,SignType.coe_mul]
  ring

end
end Ericksen.Plane.Dilation
