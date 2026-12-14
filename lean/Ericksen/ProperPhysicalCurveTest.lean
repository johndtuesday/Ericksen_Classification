import Ericksen.ProperCartesianLifts
import Ericksen.PhysicalCircleTest

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow
open private Ericksen.Phase.KillingFlow.deriv_at_of_two from Ericksen.BasedFlowJets

/-- Scaling both physical arclength and Cartesian displacement by the
same nonzero length preserves the based velocity and scales acceleration. -/
theorem proper_curve_zoom_jets (C : ℝ → V) (δ : ℝ) (nd : δ≠0) (reg : ContDiffAt ℝ 2 C 0) :
    let X:=curveZoom C δ
    X 0=0 ∧ ContDiffAt ℝ 2 X 0 ∧ deriv X 0=deriv C 0 ∧ deriv (deriv X) 0=δ • deriv (deriv C) 0 := by
  let X:=curveZoom C δ
  have lin : ContDiff ℝ 2 (fun t : ℝ=>δ*t):=contDiff_const.mul contDiff_id
  have d (t : ℝ) : HasDerivAt (fun r : ℝ=>δ*r) δ t:=by simpa using (hasDerivAt_id t).const_mul δ
  have near : deriv X =ᶠ[𝓝 0] fun t=>deriv C (δ*t):=by
    have ct : Tendsto (fun r : ℝ=>δ*r) (𝓝 0) (𝓝 0):=by simpa using (d 0).continuousAt.tendsto
    filter_upwards [ct.eventually (reg.eventually (by norm_num))] with t st
    have dx:=((((st.differentiableAt (by norm_num)).hasDerivAt.scomp t (d t)).sub_const (C 0)).const_smul δ⁻¹).deriv
    simpa only [Function.comp_apply,smul_smul,inv_mul_cancel₀ nd,one_smul] using dx
  refine ⟨by simp [curveZoom],contDiffAt_const.smul (((by simpa using reg : ContDiffAt ℝ 2 C (δ*(0:ℝ))).comp 0 lin.contDiffAt).sub contDiffAt_const),
    by simpa using near.self_of_nhds,?_⟩
  rw [near.deriv_eq];simpa using (((Ericksen.Phase.KillingFlow.deriv_at_of_two reg).hasDerivAt.scomp_of_eq 0 (d 0) (mul_zero _).symm).deriv)

/-- The physical reciprocal and its zoom-weighted square have their
measured limits at the mark. On the same subsequence every based C²
Cartesian curve family with a transverse limiting velocity and vanishing
zoomed acceleration satisfies the stationary sign in physical arclength. -/
theorem proper_physical_curve_test {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder)
    (Y D : Generator 1) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (push : ∀ n,let f:=g (Q.index n)
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (rad : properRadialPhaseLimit Q m Y D) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧
      let f:=fun n=>g (Q.index (φ n));let R:=fun n=>properCartesianReciprocal (inverseCoord (f n).chart) D Y
      Tendsto (fun n=>R n (f n).point) atTop atTop ∧
      Tendsto (fun n=>(f n).scale*(R n (f n).point)^2) atTop (𝓝 0) ∧
      ∀ (C : ℕ → ℝ → V) (v : V),(∀ n,C n 0=(f n).point) → (∀ n,ContDiffAt ℝ 2 (C n) 0) →
      (∀ a : ℝ,v≠a • Q.v) → Tendsto (fun n=>deriv (C n) 0) atTop (𝓝 v) →
      Tendsto (fun n=>(f n).scale • deriv (deriv (C n)) 0) atTop (𝓝 0) →
      (∀ᶠ n in atTop,deriv (R n ∘ C n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (R n ∘ C n)) 0 := by
  obtain ⟨r,pr,φ,mi,e,ne,null,_,_,_,_,_,large,rate,k,pk,_,_,law⟩:=rad
  let f n:=g (Q.index (φ n));let T n:=targetOrbitSlice Q m.toMarkedCylinder (φ n)
  let R n:=properCartesianReciprocal (inverseCoord (f n).chart) D Y
  let P₀:=properDiskReciprocal Q m.toMarkedCylinder Y D
  let η n:=properJetAmplitude Q m.toMarkedCylinder Y D (φ n)
  obtain ⟨q,cen,_,_⟩:=D.unique_center one_ne_zero
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have germ:=mi.tendsto_atTop.eventually (proper_reciprocal_germ m B Y D q cen nz small cu cv push)
  have based n : (T n).position m.label=0:=(finite_slice_germ Q m.toMarkedCylinder (φ n) (nz _)).2.1
  have val : ∀ᶠ n in atTop,P₀ (φ n) m.label=R n (f n).point:=by
    filter_upwards [germ] with n eq
    have at0:=eq.self_of_nhds
    change R n (undilate (T n).origin (T n).scale (properSectionFlow (T n) D q (sliceMap m.label)))=P₀ (φ n) (orbitProjection (sliceMap m.label)) at at0
    simpa only [proper_flow_slice (T n) D q m.label (nd n),labels_slice,based,undilate,smul_zero,add_zero] using at0.symm
  refine ⟨φ,mi,large.congr' val,rate.congr' (val.mono fun n hn=>congrArg (fun z=>(f n).scale*z^2) hn),?_⟩
  intro C v bp reg tran vel acc crit
  let X n:=curveZoom (C n) (f n).scale
  have jets n:=proper_curve_zoom_jets (C n) (f n).scale (nd n) (reg n)
  have lifts:=mi.tendsto_atTop.eventually (proper_target_lifts m B D q cen nz small cv)
  let admiss (n : ℕ) (h : ℝ → V):=h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧ properSectionFlow (T n) D q ∘ h =ᶠ[𝓝 0] X n
  classical
  let h (n : ℕ) := if ok : ∃ z,admiss n z then ok.choose else fun _=>sliceMap m.label
  have ok : ∀ᶠ n in atTop,∃ z,admiss n z:=lifts.mono fun n hn=>hn (X n) (jets n).1 (jets n).2.1
  have good (n) : h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0:=by
    dsimp only [h];split
    · rename_i H;exact ⟨H.choose_spec.1,H.choose_spec.2.1⟩
    · exact ⟨rfl,contDiffAt_const⟩
  have eqs:=ok.mono fun n hn=>show properSectionFlow (T n) D q ∘ h n =ᶠ[𝓝 0] X n by simpa only [h,dif_pos hn] using hn.choose_spec.2.2
  obtain ⟨w,nw,dw,ddw⟩:=proper_developed_lift_jets m B φ mi D q cen nz cv small X h v
    (fun n=>⟨(jets n).1,(good n).1⟩) (Eventually.of_forall fun n=>(good n).2) eqs tran
    (vel.congr fun n=>(jets n).2.2.1.symm) (acc.congr fun n=>(jets n).2.2.2.symm)
  let γ n:=orbitProjection ∘ h n
  let A n:=fun x=>η n*P₀ (φ n) x
  let F n:=R n ∘ C n
  have changeTime : ∀ᶠ n in atTop,A n ∘ γ n =ᶠ[𝓝 0] fun t=>η n*F n ((f n).scale*t):=by
    filter_upwards [germ,eqs] with n eg eq
    have ct:Tendsto (h n) (𝓝 0) (𝓝 (sliceMap m.label)):=(good n).1 ▸ (good n).2.continuousAt.tendsto
    filter_upwards [ct.eventually eg,eq] with t ht he
    change properSectionFlow (T n) D q (h n t)=X n t at he
    change R n (undilate (f n).point (f n).scale (properSectionFlow (T n) D q (h n t)))=P₀ (φ n) (γ n t) at ht
    rw [he,show undilate (f n).point (f n).scale (X n t)=C n ((f n).scale*t) by simp only [undilate,X,curveZoom,smul_smul,mul_inv_cancel₀ (nd n),one_smul,bp];change (f n).point+(_-(f n).point)=_;abel] at ht
    exact congrArg (fun y=>η n*y) ht.symm
  have scal := changeTime.mono fun n hn=>arclength_dilation_jets (fun t=>η n*F n t) (A n ∘ γ n) (f n).scale (nd n) hn
  have d₁ n : deriv (fun t=>η n*F n t)=fun t=>η n*deriv (F n) t:=funext fun _=>deriv_const_mul_field ..
  have d₂ n : deriv (deriv (fun t=>η n*F n t)) 0=η n*deriv (deriv (F n)) 0:=by rw [d₁,deriv_const_mul_field]
  have cr:=scal.and crit |>.mono fun n hs=>show deriv (A n ∘ γ n) 0=0 by rw [hs.1.1,d₁];change (f n).scale*(η n*deriv (F n) 0)=0;rw [show deriv (F n) 0=0 from hs.2,mul_zero,mul_zero]
  have sign:=law γ (fun n=>by simp [γ,(good n).1,labels_slice]) (fun n=>orbitProjection.contDiff.contDiffAt.comp 0 (good n).2)
    w nw dw ddw cr
  filter_upwards [sign.2,scal] with n hp hsc
  change 0<deriv (deriv (A n ∘ γ n)) 0 at hp
  rw [hsc.2,d₂] at hp
  have pη:=proper_amplitude_positive Q m.toMarkedCylinder Y D (φ n) (nz _)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (sq_nonneg _)) (pη.1.le.trans pη.2)

end
end Ericksen.Plane.Dilation
