import Ericksen.ProperLeafContraction
namespace Ericksen.OneTwist
open Set Filter Topology
noncomputable section

/-- The three independent entries of the scaled homogeneous shape.
Its determinant and its contractions with (1,x) hold for every real profile. -/
theorem proper_leaf_shape_contractions (α x f fp : ℝ) :
    (α+x^2*f)*f-(-x*f)^2=α*f ∧
    (α+x^2*f)+2*x*(-x*f)+x^2*f=α ∧
    (2*x*f+x^2*fp)+2*x*(-f-x*fp)+x^2*fp=0 := by
  exact ⟨by ring,by ring,by ring⟩

/-- For a diagonal signature and a nonscalar shape, commutation and trace
determine the pencil in the span of the metric and the shape. The off-diagonal
pivot is the shape entry −xf; it can be used at every nonzero slope with f≠0. -/
theorem proper_leaf_commuting_pencil {ex ez A B C P R U σ : ℝ}
    (sx : ex^2=1) (sz : ez^2=1) (pivot : B≠0)
    (trace : ex*P+ez*U=σ) (commute : (ex*A-ez*C)*R=B*(ex*P-ez*U)) :
    let T:=ex*A+ez*C
    let l:=R/B
    P=σ/2*ex+l*(A-T/2*ex) ∧ R=l*B ∧ U=σ/2*ez+l*(C-T/2*ez) := by
  intro T l
  have center : l*B=R := div_mul_cancel₀ _ pivot
  have sep : l*(ex*A-ez*C)=ex*P-ez*U := by
    apply mul_left_cancel₀ pivot
    calc
      _ = (ex*A-ez*C)*(l*B) := by ring
      _ = _ := by rw [center,commute]
  dsimp only [T]
  rcases sq_eq_one_iff.mp sx with x|x <;> rcases sq_eq_one_iff.mp sz with z|z <;>
    rw [x,z] at trace sep ⊢ <;> exact ⟨by linarith only [trace,sep],center.symm,by linarith only [trace,sep]⟩

/-- For a commuting pencil of fixed eigenvalues, its squared eigenvalue gap
is the square of the proportionality factor times the shape discriminant. -/
theorem proper_leaf_pencil_gap {ex ez A B C P R U σ l δ : ℝ}
    (sx : ex^2=1) (sz : ez^2=1) (det : ex*ez*(P*U-R^2)=δ) :
    let T:=ex*A+ez*C
    P=σ/2*ex+l*(A-T/2*ex) → R=l*B → U=σ/2*ez+l*(C-T/2*ez) →
    l^2*(T^2-4*ex*ez*(A*C-B^2))=σ^2-4*δ := by
  intro T hP hR hU
  rw [←det,hP,hR,hU]
  dsimp [T]
  rcases sq_eq_one_iff.mp sx with x|x <;> rcases sq_eq_one_iff.mp sz with z|z <;> rw [x,z] <;> ring

/-- Differentiating the three spectral entries gives (N9) for the
contraction of M′. This is a fixed-time real calculation in either signature. -/
theorem proper_leaf_spectral_contraction {α ex ez x m c : ℝ} {F D P R U : ℝ → ℝ}
    (df : DifferentiableAt ℝ F x) (dd : DifferentiableAt ℝ D x) (nz : D x≠0) :
    let T:=properLeafTrace α ex ez F
    (∀ᶠ t in 𝓝 x,P t=c*ex+m/D t*(α+t^2*F t-T t/2*ex) ∧
      R t=m/D t*(-t*F t) ∧ U t=c*ez+m/D t*(F t-T t/2*ez)) →
    deriv P x+2*x*deriv R x+x^2*deriv U x =
      m*(-α*deriv D x/(D x)^2-(ex+ez*x^2)/2*deriv (fun t=>T t/D t) x) := by
  intro T data
  have t':=proper_leaf_trace_jet (α:=α) (ex:=ex) (ez:=ez) df.hasDerivAt
  have div:=(hasDerivAt_const x m).div dd.hasDerivAt nz
  have sq:=((hasDerivAt_id x).pow 2).mul df.hasDerivAt
  have cross:=(hasDerivAt_id x).neg.mul df.hasDerivAt
  have dx:=(((div.mul ((sq.const_add α).sub ((t'.div_const 2).mul_const ex))).const_add (c*ex)).congr_of_eventuallyEq
    (data.mono fun _ h=>h.1)).deriv
  have dz:=((div.mul cross).congr_of_eventuallyEq (data.mono fun _ h=>h.2.1)).deriv
  have du:=(((div.mul (df.hasDerivAt.sub ((t'.div_const 2).mul_const ez))).const_add (c*ez)).congr_of_eventuallyEq
    (data.mono fun _ h=>h.2.2)).deriv
  rw [dx,dz,du,(t'.div dd.hasDerivAt nz).deriv]
  dsimp only [T,properLeafTrace,id_eq]
  field_simp [nz]
  ring
end
end Ericksen.OneTwist
