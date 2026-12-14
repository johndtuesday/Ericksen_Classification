import Ericksen.AdaptedMetricJets

namespace Ericksen.OneTwist
open Matrix Ericksen.Local
noncomputable section

/-- Symmetric ordered second partials of a scalar. -/
def LeafJet.symmetric (j : LeafJet) : Prop := ∀ a b,j.hess a b=j.hess b a

/-- Four independent scalar rows of the adapted flat metric in constant
coordinates centered at the value of the shift. Transverse independence
of the lapse or of the orbit length is not assumed. -/
structure LeafFlatRows (A C B : ℝ) (u v q : LeafJet) : Prop where
  first : A*(-2*u.grad 1*u.grad 2-u.grad 1*v.grad 2-u.hess 1 2+u.grad 2*v.grad 1)+
    B*(q.hess 0 1/2+2*q.grad 1*v.grad 0)=0
  second : B*(2*q.grad 1*v.grad 1+q.hess 1 1/2)+C*(2*u.grad 0*u.grad 2+u.grad 0*v.grad 2-
    u.hess 0 2+3*u.grad 2*v.grad 0+2*v.grad 0*v.grad 2-v.hess 0 2)=0
  third : q.grad 1*u.grad 2+q.grad 1*v.grad 2-u.grad 0*v.grad 1+u.grad 1*v.grad 0-
    2*v.grad 0*v.grad 1-v.hess 0 1=0
  normal : -(A*B/C)*u.grad 1*v.grad 1-A*(u.grad 2)^2+A*u.grad 2*v.grad 2-A*u.hess 2 2+
    B^2*q.grad 1^2/(4*C)+B*(q.grad 0*v.grad 2+u.grad 0*v.grad 0-v.grad 0^2-v.hess 0 0)=0

/-- Expanding the four lowered curvature entries, including the full
shift jet, gives the stated rows. All independent metric lengths may vary. -/
theorem leaf_flat_rows_of_curvature {A C B : ℝ} {u v q : LeafJet}
    (na : A≠0) (nc : C≠0) (nb : B≠0) (sq : q.symmetric)
    (qz : q.val=0) (qy : q.grad 2=0) (qhy : ∀ i,q.hess i 2=0)
    (flat : ∀ i j k l,leafCurvature (oneShearJet A C B u v q) ![A,C,B] i j k l=0) :
    LeafFlatRows A C B u v q := by
  have simplifyRow (i j k l : Fin 3) := flat i j k l
  have r₁:=simplifyRow 0 1 0 2
  have r₂:=simplifyRow 0 1 1 2
  have r₃:=simplifyRow 0 2 1 2
  have r₄:=simplifyRow 0 2 0 2
  simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,oneShearJet,LeafJet.plus,LeafJet.times,
    LeafJet.const,LeafJet.scale,LeafJet.exponential,qz,qy,qhy,
    sq 2 0,sq 2 1,sq 1 0] at r₁ r₂ r₃ r₄
  constructor
  · linear_combination (norm := (field_simp [na,nc,nb];ring)) r₁/4
  · linear_combination (norm := (field_simp [na,nc,nb];ring)) r₂/4
  · linear_combination (norm := (field_simp [na,nc,nb];ring)) r₃/(4*B)
  · linear_combination (norm := (field_simp [na,nc,nb];ring)) r₄/4

/-- Comparing the first two curvature rows of both flat rulers separates
the normal and tangential transport equations before imposing v_y=0. -/
theorem leaf_paired_transport {A C B d₁ d₂ d₃ : ℝ} {u v q : LeafJet}
    (nb : B≠0) (n₂₃ : d₂≠d₃) (n₂₁ : d₂≠d₁)
    (a : LeafFlatRows A C B u v q) (b : LeafFlatRows (d₃*A) (d₁*C) (d₂*B) u v q) :
    q.hess 0 1+4*q.grad 1*v.grad 0=0 ∧ q.hess 1 1+4*q.grad 1*v.grad 1=0 := by
  constructor
  · apply (mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr n₂₃) nb) : ((d₂-d₃)*B)*_=((d₂-d₃)*B)*_ → _)
    linear_combination 2*b.first-2*d₃*a.first
  · apply (mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr n₂₁) nb) : ((d₂-d₁)*B)*_=((d₂-d₁)*B)*_ → _)
    linear_combination 2*b.second-2*d₁*a.second

/-- After the transport equations give v_y=0, three curvature rows in the
first ruler are exactly the three mixed Ricci equations of E.1.1. -/
theorem leaf_mixed_from_rows {A C B : ℝ} {u v q : LeafJet}
    (na : A≠0) (nc : C≠0) (rows : LeafFlatRows A C B u v q)
    (vy : v.grad 2=0) (vty : v.hess 0 2=0)
    (qt : q.hess 0 1+4*q.grad 1*v.grad 0=0) (qx : q.hess 1 1+4*q.grad 1*v.grad 1=0) :
    u.hess 1 2=(-2*u.grad 1+v.grad 1)*u.grad 2 ∧
    u.hess 0 2=(2*u.grad 0+3*v.grad 0)*u.grad 2 ∧
    q.grad 1*u.grad 2-v.grad 1*u.grad 0+v.grad 0*u.grad 1-v.hess 0 1-2*v.grad 1*v.grad 0=0 := by
  obtain ⟨r,s,t,_⟩:=rows
  rw [vy] at r s t;rw [vty] at s
  refine ⟨mul_left_cancel₀ na ?_,mul_left_cancel₀ nc ?_,?_⟩
  · linear_combination -r+B/2*qt
  · linear_combination -s+B/2*qx
  · linear_combination t

/-- The 0202 curvature comparison cancels all horizontal time derivatives.
Its surviving terms are the vertical lapse jet, the product of tangential
length derivatives, and the square of the single shear. -/
theorem leaf_diagonal_from_rows {A C B d₁ d₂ d₃ : ℝ} {u v q : LeafJet}
    (na : A≠0) (nc : C≠0) (d1 : d₁≠0) (rows : LeafFlatRows A C B u v q)
    (hat : LeafFlatRows (d₃*A) (d₁*C) (d₂*B) u v q) (vy : v.grad 2=0) :
    (d₂-d₃)*(u.hess 2 2+u.grad 2^2)+d₂*(1-d₃/d₁)*(B/C)*u.grad 1*v.grad 1=
      (d₁-d₂)*d₂/(4*d₁)*(B^2/(A*C))*q.grad 1^2 := by
  have a:=rows.normal;have b:=hat.normal
  rw [vy] at a b
  linear_combination (norm := (field_simp [na,nc,d1];ring)) b/A - (d₂/A)*a
end
end Ericksen.OneTwist
