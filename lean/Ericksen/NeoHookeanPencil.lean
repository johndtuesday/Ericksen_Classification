import Ericksen.NeoHookeanSymbol
import Mathlib.Algebra.Polynomial.Roots

namespace Ericksen.Repeated
open Matrix Polynomial Ericksen.Local Ericksen.Frame
noncomputable section

/-- Each component of the complexified real covector pencil x + z y. -/
def covectorPencil (x y : V) (i : Fin 3) : ℂ[X] := C (x i : ℂ)+C (y i : ℂ)*X

/-- The bilinear squared length polynomial. No complex conjugation is
inserted when the real principal symbol is complexified. -/
def normPencil (x y : V) : ℂ[X] := dotProduct (covectorPencil x y) (covectorPencil x y)

private theorem pencil_expand (x y : V) : normPencil x y=C ((dotProduct x x : ℝ) : ℂ)+
    2*C ((dotProduct x y : ℝ) : ℂ)*X+C ((dotProduct y y : ℝ) : ℂ)*X^2 := by
  simp [normPencil,covectorPencil,dotProduct,Fin.sum_univ_three]
  ring

/-- The roots of the squared length along an independent real pair
are exactly one upper and one lower root, counted with multiplicity. -/
theorem covector_pencil_roots {x y : V} (ny : y≠0) (ind : ∀ k : ℝ,x≠k • y) :
    ∃ u v : ℂ,0<u.im ∧ v.im<0 ∧ normPencil x y≠0 ∧ (normPencil x y).roots={u}+{v} := by
  let a:=dotProduct x x;let b:=dotProduct x y;let c:=dotProduct y y
  let d:=Real.sqrt (a*c-b^2)
  have gap : 0<a*c-b^2:=covector_gram_gap ny ind
  have pc : 0<c:=lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg (y i)) (fun z=>ny (dotProduct_self_eq_zero.mp z.symm))
  have pd : 0<d:=Real.sqrt_pos.mpr gap
  have sq : d^2=a*c-b^2:=Real.sq_sqrt gap.le
  let u : ℂ:=⟨-b/c,d/c⟩;let v : ℂ:=⟨-b/c,-d/c⟩
  have cs : (c:ℂ)≠0:=by exact_mod_cast pc.ne'
  have f1 : -(u+v)*(c:ℂ)=2*(b:ℂ):=by
    apply Complex.ext <;> simp [u,v,Complex.mul_re,Complex.mul_im] <;> field_simp
    ring
  have f2 : u*v*(c:ℂ)=(a:ℂ):=by
    apply Complex.ext <;> simp [u,v,Complex.mul_re,Complex.mul_im] <;> field_simp
    · linear_combination c*sq
    · left;ring
  have factor : normPencil x y=C (c:ℂ)*((X-C u)*(X-C v)):=by
    rw [pencil_expand];change C (a:ℂ)+2*C (b:ℂ)*X+C (c:ℂ)*X^2=_
    have e1:=congrArg (C : ℂ→ℂ[X]) f1
    have e2:=congrArg (C : ℂ→ℂ[X]) f2
    simp only [map_mul,map_neg,map_add,map_ofNat] at e1 e2
    linear_combination -X*e1-e2
  have nz : (X-C u)*(X-C v)≠0:=mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  refine ⟨u,v,div_pos pd pc,div_neg_of_neg_of_pos (neg_neg_of_pos pd) pc,?_,?_⟩
  · rw [factor];exact mul_ne_zero (C_ne_zero.mpr cs) nz
  · rw [factor,roots_C_mul _ cs,roots_mul nz,roots_X_sub_C,roots_X_sub_C]

/-- Proper ellipticity of the physical B.18 pencil. For every independent
pair, the determinant of the complexified four-by-four symbol has exactly
three roots in each open half-plane, with multiplicities including overlaps. -/
theorem neo_hookean_pencil_split {J : Mat} (vol : J.det=1) {x y : V}
    (ny : y≠0) (ind : ∀ k : ℝ,x≠k • y) :
    let A:=J.adjugate.transpose
    let L:=mixedSymbol (normPencil x y) (covectorPencil (A.mulVec x) (A.mulVec y))
    (L.det.roots.filter (fun z=>0<z.im)).card=3 ∧ (L.det.roots.filter (fun z=>z.im<0)).card=3 := by
  intro A L
  have inj:=physical_cofactor_injective vol
  have ni : A.mulVec y≠0:=fun h=>ny (inj (h.trans (mulVec_zero _).symm))
  have indep (k : ℝ) : A.mulVec x≠k • A.mulVec y:=by intro h;apply ind k;apply inj;simpa only [mulVec_smul] using h
  obtain ⟨u,v,pu,nv,d,h⟩:=covector_pencil_roots ny ind
  obtain ⟨j,k,pj,nk,e,g⟩:=covector_pencil_roots ni indep
  have de : L.det=(normPencil x y)^2*normPencil (A.mulVec x) (A.mulVec y):=mixed_symbol_det _ _
  rw [de,pow_two,roots_mul (mul_ne_zero (mul_ne_zero d d) e),roots_mul (mul_ne_zero d d),h,g]
  simp [Multiset.filter_singleton, Multiset.filter_add,pu,nv,pj,nk,not_lt_of_gt pu,not_lt_of_gt nv,not_lt_of_gt pj,not_lt_of_gt nk]

end
end Ericksen.Repeated
