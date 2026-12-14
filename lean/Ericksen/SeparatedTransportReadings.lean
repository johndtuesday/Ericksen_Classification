import Ericksen.DirectionalShearLaws
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A cross weight has square-root magnitude A²√|pq| after multiplication
by the opposite shift derivative. This identity respects either shear sign. -/
theorem cross_weight_root {A : ℝ} (p q : ℝ) :
    Real.sqrt |(A^4*p)*q|=A^2*Real.sqrt |p*q| := by
  rw [mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤A^4),Real.sqrt_mul (by positivity)]
  rw [show A^4=(A^2)^2 by ring,Real.sqrt_sq (sq_nonneg A)]

/-- Dividing the physical mixed drift comparison by the positive
common length factor yields the normalized transport equation of p. 86.
The two divisions use the measured absolute products |Fq| and |Gp|. -/
theorem normalized_shear_transport {i j : Fin 3} {a b S T : V → ℝ} {d₁ d₂ d₃ : ℝ} {z : V}
    (h : directionalShearLaws i j a b S T d₁ d₂ d₃ z) (p : pd j S z≠0) (q : pd i T z≠0) :
    let f:=crossWeight a S j
    let g:=crossWeight b T i
    let U:=Real.sqrt |f z*pd i T z|
    let V₂:=Real.sqrt |g z*pd j S z|
    (d₃-d₁)*(pd 0 f z/U-S z*(pd i f z/U))+(d₃-d₂)*(pd 0 g z/V₂-T z*(pd j g z/V₂))=0 := by
  intro f g U V₂
  have row:=h.2.2.1
  dsimp only at row;rw [h.1,h.2.1] at row
  let A:=Real.exp (a z)
  let B:=Real.exp (b z)
  let root:=Real.sqrt |pd j S z*pd i T z|
  have un : U=A^2*root:=cross_weight_root _ _
  have vn : V₂=B^2*root:=by simpa only [root,mul_comm (pd i T z) (pd j S z)] using (cross_weight_root (A:=B) (pd i T z) (pd j S z))
  have rn : root≠0:=(Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero p q))).ne'
  have an : A≠0:=Real.exp_ne_zero _
  have bn : B≠0:=Real.exp_ne_zero _
  rw [un,vn]
  linear_combination (norm := (field_simp [an,bn,rn];ring)) row/(A^2*B^2*root)

/-- On a Cartesian product, the separated transport identity and two
distinct values of each shift force all four affine forms on p. 87.
Four-point subtraction gives one set of constants for the whole product. -/
theorem separated_transport_affines {X Y : Type*} {P v₀ v₁ : Y → ℝ} {Q u₀ u₁ : X → ℝ}
    {a b : ℝ} (na : a≠0) (nb : b≠0) {x₀ x₁ : X} {y₀ y₁ : Y}
    (qx : Q x₁≠Q x₀) (py : P y₁≠P y₀)
    (eq : ∀ x y,a*(u₀ x-P y*u₁ x)+b*(v₀ y-Q x*v₁ y)=0) :
    ∃ a₀ a₁ b₀ b₁ : ℝ,(∀ x,u₀ x=a₀+a₁*Q x ∧ u₁ x=b₀+b₁*Q x) ∧
      ∀ y,v₀ y=a/b*(-a₀+b₀*P y) ∧ v₁ y=a/b*(a₁-b₁*P y) := by
  let den:=a*(P y₁-P y₀)
  have dn : den≠0:=mul_ne_zero na (sub_ne_zero.mpr py)
  let b₀:=b*(v₀ y₁-v₀ y₀)/den
  let b₁:= -b*(v₁ y₁-v₁ y₀)/den
  let a₀:=P y₀*b₀-b/a*v₀ y₀
  let a₁:=P y₀*b₁+b/a*v₁ y₀
  have first (x : X) : u₀ x=a₀+a₁*Q x ∧ u₁ x=b₀+b₁*Q x := by
    have h : u₁ x=b₀+b₁*Q x := by
      dsimp only [b₀,b₁]
      linear_combination (norm := (field_simp [dn];dsimp only [den];ring)) (eq x y₀-eq x y₁)/den
    refine ⟨?_,h⟩
    dsimp only [a₀,a₁]
    linear_combination (norm := (field_simp [na];ring)) eq x y₀/a+P y₀*h
  refine ⟨a₀,a₁,b₀,b₁,first,fun y=>?_⟩
  have atX (x : X):=eq x y
  simp_rw [(first _).1,(first _).2] at atX
  have v : v₁ y=a/b*(a₁-b₁*P y) := by
    have dn':=sub_ne_zero.mpr qx
    linear_combination (norm := (field_simp [dn',nb];ring)) (atX x₀-atX x₁)/(b*(Q x₁-Q x₀))
  refine ⟨?_,v⟩
  linear_combination (norm := (field_simp [nb];ring)) atX x₀/b+Q x₀*v
end
end Ericksen.OneTwist
