import Ericksen.PairedLeafCurvatureRows
namespace Ericksen.OneTwist
noncomputable section

/-- Paired Codazzi equations expressed in logarithmic length variables.
The first row isolates the x derivative of B⁴Qₓ and the second isolates
the y derivative of A⁴Pᵧ. Only the tangential weights must differ. -/
theorem paired_codazzi_separation {N C B d₁ d₂ d₃ : ℝ} {u v p q : LeafJet}
    (hc : C≠0) (hb : B≠0) (hd : d₁≠d₂)
    (a : PairedFlatRows N C B u v p q) (b : PairedFlatRows (d₃*N) (d₁*C) (d₂*B) u v p q) :
    p.hess 2 2-4*(u.grad 2+v.grad 2)*p.grad 2=0 ∧ q.hess 1 1+4*v.grad 1*q.grad 1=0 := by
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hd) hc) (b:=_) (c:=0)
    linear_combination -2*b.codazziY + 2*d₂*a.codazziY
  · apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hd.symm) hb) (b:=_) (c:=0)
    linear_combination 2*b.codazziX - 2*d₁*a.codazziX

/-- Subtraction of the two tangential Gauss rows cancels both the
mixed shear product and the lapse-time terms. The volume factor is kept
explicit until the physical metric normalization is inserted. -/
theorem paired_gauss_comparison {N C B d₁ d₂ d₃ : ℝ} {u v p q : LeafJet}
    (hn : N≠0) (hc : C≠0) (hb : B≠0) (h1 : d₁≠0) (h2 : d₂≠0) (h3 : d₃≠0)
    (a : PairedFlatRows N C B u v p q) (b : PairedFlatRows (d₃*N) (d₁*C) (d₂*B) u v p q) :
    (d₃/d₁-1)*(-(v.hess 1 1+v.grad 1*(u.grad 1+2*v.grad 1))/C)+(d₃/d₂-1)*((u.hess 2 2+v.hess 2 2-(u.grad 2+v.grad 2)*(u.grad 2+2*v.grad 2))/B)=
      -(d₁-d₂)/(4*(N*C*B))*(C^2*p.grad 2^2/d₂-B^2*q.grad 1^2/d₁) := by
  linear_combination (norm := (field_simp [hn,hc,hb,h1,h2,h3];ring))
    (d₃/(d₁*d₂*C*B))*b.gauss - a.gauss/(C*B)

/-- The two mixed normal rows recover both time transports in the
centered time direction and the common mixed lapse Hessian. -/
theorem paired_mixed_evolution {N C B d₁ d₂ d₃ : ℝ} {u v p q : LeafJet}
    (a : PairedFlatRows N C B u v p q) (b : PairedFlatRows (d₃*N) (d₁*C) (d₂*B) u v p q) :
    let H:=2*u.grad 1*u.grad 2+u.grad 1*v.grad 2+u.hess 1 2-u.grad 2*v.grad 1
    (d₁-d₂)*C*(p.hess 0 2-4*p.grad 2*(u.grad 0+v.grad 0))=2*(d₃-d₂)*N*H ∧
    (d₁-d₂)*B*(q.hess 0 1+4*q.grad 1*v.grad 0)= -2*(d₃-d₁)*N*H := by
  intro H;dsimp [H];constructor
  · linear_combination 2*b.mixed-2*d₂*a.mixed
  · linear_combination 2*d₁*a.mixed-2*b.mixed

/-- The two diagonal normal comparisons (D.2) and its exchanged form,
divided by the lapse. They retain both independent shear squares. -/
theorem paired_normal_comparison {N C B d₁ d₂ d₃ : ℝ} {u v p q : LeafJet}
    (hn : N≠0) (hc : C≠0) (hb : B≠0) (h1 : d₁≠0) (h2 : d₂≠0)
    (a : PairedFlatRows N C B u v p q) (b : PairedFlatRows (d₃*N) (d₁*C) (d₂*B) u v p q) :
    (d₃-d₁)*(u.hess 1 1+2*u.grad 1^2+u.grad 1*v.grad 1)-(d₃*d₁/d₂-d₁)*(C/B)*u.grad 2*(u.grad 2+v.grad 2)=
      (d₁-d₂)/(4*N)*(d₁/d₂*C^2/B*p.grad 2^2+3*B*q.grad 1^2) ∧
    (d₃-d₂)*(u.hess 2 2+u.grad 2^2-u.grad 2*v.grad 2)+(d₃*d₂/d₁-d₂)*(B/C)*u.grad 1*v.grad 1=
      (d₂-d₁)/(4*N)*(d₂/d₁*B^2/C*q.grad 1^2+3*C*p.grad 2^2) := by
  constructor
  · linear_combination (norm := (field_simp [hn,hc,hb,h1,h2];ring)) (d₁*a.normalX-b.normalX)/N
  · linear_combination (norm := (field_simp [hn,hc,hb,h1,h2];ring)) (d₂*a.normalY-b.normalY)/N
end
end Ericksen.OneTwist
