import Ericksen.PairedShearMetricJets
namespace Ericksen.OneTwist
open Matrix Ericksen.Local
noncomputable section

/-- The three tangential Gauss and Codazzi rows and the three normal
curvature rows. N,C,B denote the squared lapse and squared horizontal
lengths including the weight of this ruler. The time direction is frozen
at the mark; horizontal first and second derivatives are unchanged. -/
structure PairedFlatRows (N C B : ℝ) (u v p q : LeafJet) : Prop where
  codazziX : C*(p.grad 2*v.grad 1+2*u.grad 0*u.grad 2+u.grad 0*v.grad 2-u.hess 0 2+3*u.grad 2*v.grad 0+2*v.grad 0*v.grad 2-v.hess 0 2)+B*(2*q.grad 1*v.grad 1+q.hess 1 1/2)=0
  codazziY : C*(2*p.grad 2*u.grad 2+2*p.grad 2*v.grad 2-p.hess 2 2/2)+B*(q.grad 1*u.grad 2+q.grad 1*v.grad 2-u.grad 0*v.grad 1+u.grad 1*v.grad 0-2*v.grad 0*v.grad 1-v.hess 0 1)=0
  gauss : (C*p.grad 2+B*q.grad 1)^2/(4*N)+C*B/N*(u.grad 0*v.grad 0+v.grad 0^2)+
    C*(u.hess 2 2+v.hess 2 2-(u.grad 2+v.grad 2)*(u.grad 2+2*v.grad 2))-B*(v.hess 1 1+v.grad 1*(u.grad 1+2*v.grad 1))=0
  mixed : C*(p.hess 0 2/2-2*p.grad 2*(u.grad 0+v.grad 0))+B*(q.hess 0 1/2+2*q.grad 1*v.grad 0)+N*(-2*u.grad 1*u.grad 2-u.grad 1*v.grad 2-u.hess 1 2+u.grad 2*v.grad 1)=0
  normalX : C^2*p.grad 2^2/(4*B)-3*B*q.grad 1^2/4+C*(-p.grad 0*(u.grad 1+v.grad 1)-p.grad 2*q.grad 1/2-q.grad 0*(u.grad 2+v.grad 2)-
    2*u.grad 0^2-3*u.grad 0*v.grad 0+u.hess 0 0-v.grad 0^2+v.hess 0 0+N/B*u.grad 2*(u.grad 2+v.grad 2))+N*(-2*u.grad 1^2-u.grad 1*v.grad 1-u.hess 1 1)=0
  normalY : -3*C*p.grad 2^2/4+B^2*q.grad 1^2/(4*C)+B*(p.grad 0*v.grad 1-p.grad 2*q.grad 1/2+q.grad 0*v.grad 2+u.grad 0*v.grad 0-v.grad 0^2-v.hess 0 0-N/C*u.grad 1*v.grad 1)+
    N*(-u.grad 2^2+u.grad 2*v.grad 2-u.hess 2 2)=0

/-- The six scalar rows follow directly from the lowered curvature of
the actual two-shift metric jet. Only the complementary pure shift
directions vanish locally. Neither transverse twist is set to zero. -/
theorem paired_flat_rows_of_curvature {N C B : ℝ} {u v p q : LeafJet}
    (hn : N≠0) (hc : C≠0) (hb : B≠0)
    (sp : p.symmetric) (sq : q.symmetric)
    (p0 : p.val=0) (q0 : q.val=0) (px0 : p.grad 1=0) (qy0 : q.grad 2=0)
    (ph : ∀ i,p.hess i 1=0) (qh : ∀ i,q.hess i 2=0)
    (flat : ∀ i j k l,leafCurvature (pairedShearJet N C B u v p q) ![N,C,B] i j k l=0) :
    PairedFlatRows N C B u v p q := by
  constructor
  · have row:=flat 0 1 1 2
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
  · have row:=flat 0 2 1 2
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
  · have row:=flat 1 2 1 2
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
  · have row:=flat 0 1 0 2
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
  · have row:=flat 0 1 0 1
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
  · have row:=flat 0 2 0 2
    simp [leafCurvature,leafFirstKind,leafFirstRate,Fin.sum_univ_three,pairedShearJet,LeafJet.plus,LeafJet.times,
      LeafJet.const,LeafJet.scale,LeafJet.exponential,p0,q0,px0,qy0,ph,qh,
      sp 1 0,sp 1 2,sp 2 0,sq 2 0,sq 2 1,sq 1 0] at row
    linear_combination (norm := (field_simp [hn,hc,hb];ring)) row/4
end
end Ericksen.OneTwist
