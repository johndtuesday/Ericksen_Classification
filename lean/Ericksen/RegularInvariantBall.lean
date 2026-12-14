import Ericksen.CenteredEnergyNormal

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian
open scoped ContDiff
noncomputable section

/-- Discriminant of the incompressible characteristic cubic
X³ − s X² + t X − 1 in its two measured invariant coordinates. -/
def strainDiscriminant (s t : ℝ) := s^2*t^2-4*t^3-4*s^3-27+18*s*t

/-- At any three real principal squared stretches of product one the
discriminant is the product of their three squared gaps. -/
theorem strain_discriminant_gaps {a b c : ℝ} (vol : a*b*c=1) :
    strainDiscriminant (a+b+c) (a*b+a*c+b*c)=(a-b)^2*(a-c)^2*(b-c)^2 := by
  unfold strainDiscriminant
  linear_combination (4*(a+b+c)^3+27*(a*b*c+1)-18*(a+b+c)*(a*b+a*c+b*c))*vol

/-- A physical spatial invariant pair that is nonconstant on a connected
open set has a smaller ball with one fixed regular invariant, away from
(3,3), and with discriminant identically zero or nowhere zero. -/
theorem physical_regular_invariant_ball (c : Chart) {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (sub : U⊆c.target) {a b : V} (ha : a∈U) (hb : b∈U)
    (different : tracePair (spatialB c a)≠tracePair (spatialB c b)) :
    let I:=fun x=>tracePair (spatialB c x)
    ∃ (j : Fin 2) (x : V) (r : ℝ),0<r ∧ Metric.ball x r⊆U ∧
      (∀ y∈Metric.ball x r,fderiv ℝ (fun z=>I z j) y≠0 ∧ I y j≠3) ∧
      ((∀ y∈Metric.ball x r,strainDiscriminant (I y 0) (I y 1)=0) ∨
       ∀ y∈Metric.ball x r,strainDiscriminant (I y 0) (I y 1)≠0) := by
  intro I
  obtain ⟨j,diff⟩:=Function.ne_iff.mp different
  let f:=fun z=>I z j
  have sm (k : Fin 2) {x} (hx : x∈U) : ContDiffAt ℝ ∞ (fun z=>I z k) x:=(contDiffAt_pi.mp (tracePair_smooth c x (sub hx))) k
  have first : ∃ x∈U,fderiv ℝ f x≠0:=by
    by_contra! all
    exact diff (op.is_const_of_fderiv_eq_zero conn (fun x hx=>(sm j hx).differentiableAt (by simp) |>.differentiableWithinAt) (fun x hx=>all x hx) ha hb)
  obtain ⟨p,hp,np⟩:=first
  have active : ∀ᶠ y in 𝓝 p,fderiv ℝ f y≠0:=((sm j hp).fderiv_right (m:=∞) (by simp)).continuousAt.eventually (isOpen_ne.mem_nhds np)
  obtain ⟨r,pr,inside⟩:=Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hp) active)
  have second : ∃ z∈Metric.ball p r,f z≠3:=by
    by_contra! all
    have eq : f =ᶠ[𝓝 p] fun _=>3:=Filter.mem_of_superset (Metric.ball_mem_nhds p pr) all
    exact np (eq.fderiv_eq.trans (by simp))
  obtain ⟨v,hv,nv⟩:=second
  have sep : ∀ᶠ y in 𝓝 v,f y≠3:=(sm j (inside hv).1).continuousAt.eventually (isOpen_ne.mem_nhds nv)
  obtain ⟨s,ps,safe⟩:=Metric.mem_nhds_iff.mp (inter_mem (Metric.isOpen_ball.mem_nhds hv) sep)
  let D:=fun z=>strainDiscriminant (I z 0) (I z 1)
  have good {z} (hz : z∈Metric.ball v s) : z∈U ∧ fderiv ℝ f z≠0 ∧ f z≠3:=
    ⟨(inside (safe hz).1).1,(inside (safe hz).1).2,(safe hz).2⟩
  by_cases dead : ∀ z∈Metric.ball v s,D z=0
  · exact ⟨j,v,s,ps,fun _ h=>(good h).1,fun _ h=>(good h).2,Or.inl dead⟩
  push_neg at dead
  obtain ⟨z,hz,nz⟩:=dead
  have ct : ContinuousAt D z:=by
    have p:=(sm 0 (good hz).1).continuousAt;have q:=(sm 1 (good hz).1).continuousAt
    unfold D strainDiscriminant;fun_prop
  obtain ⟨t,pt,small⟩:=Metric.mem_nhds_iff.mp (inter_mem (Metric.isOpen_ball.mem_nhds hz) (ct.eventually (isOpen_ne.mem_nhds nz)))
  exact ⟨j,z,t,pt,fun _ h=>(good (small h).1).1,fun _ h=>(good (small h).1).2,Or.inr fun _ h=>(small h).2⟩

end
end Ericksen.Variable
