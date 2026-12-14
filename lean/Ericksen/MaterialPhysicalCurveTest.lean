import Ericksen.MaterialDevelopedAcceleration

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The spatial reciprocal pulled back to the material curve and its zoom-weighted square have their
measured limits at the mark. On the same subsequence every based C²
material curve family with a transverse limiting velocity and vanishing
zoomed acceleration satisfies the stationary sign in physical arclength. -/
theorem material_physical_curve_test {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder)
    (Y D : Generator 1) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (push : ∀ n,let f:=g (Q.index n)
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (rad : properRadialPhaseLimit Q m Y D) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧
      let f:=fun n=>g (Q.index (φ n));let R:=fun n=>(properCartesianReciprocal (inverseCoord (f n).chart) D Y) ∘ placed (f n).chart
      Tendsto (fun n=>R n (inverseCoord (f n).chart (f n).point)) atTop atTop ∧
      Tendsto (fun n=>(f n).scale*(R n (inverseCoord (f n).chart (f n).point))^2) atTop (𝓝 0) ∧
      ∀ (C : ℕ → ℝ → V) (v : V),(∀ n,C n 0=(inverseCoord (f n).chart (f n).point)) → (∀ n,ContDiffAt ℝ 2 (C n) 0) →
      (∀ a : ℝ,v≠a • Q.u) → Tendsto (fun n=>deriv (C n) 0) atTop (𝓝 v) →
      Tendsto (fun n=>(f n).scale • deriv (deriv (C n)) 0) atTop (𝓝 0) →
      (∀ᶠ n in atTop,deriv (R n ∘ C n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (R n ∘ C n)) 0 := by
  obtain ⟨r,pr,φ,mi,e,ne,null,_,_,_,_,_,large,rate,k,pk,_,law,_⟩:=rad
  let f n:=g (Q.index (φ n));let T n:=sourceOrbitSlice Q m.toMarkedCylinder (φ n)
  let R n:=(properCartesianReciprocal (inverseCoord (f n).chart) D Y) ∘ placed (f n).chart
  let P₀:=properDiskReciprocal Q m.toMarkedCylinder Y D
  let η n:=properJetAmplitude Q m.toMarkedCylinder Y D (φ n)
  obtain ⟨q,cen,_,_⟩:=Y.unique_center one_ne_zero
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have germ:=mi.tendsto_atTop.eventually (proper_material_reciprocal_germ m B Y D q cen nz small cu cv push)
  have based n : (T n).position m.label=0:=(finite_slice_germ Q m.toMarkedCylinder (φ n) (nz _)).1
  have val : ∀ᶠ n in atTop,P₀ (φ n) m.label=R n (inverseCoord (f n).chart (f n).point):=by
    filter_upwards [germ] with n eq
    have at0:=eq.self_of_nhds
    change R n (undilate (T n).origin (T n).scale (properSectionFlow (T n) Y q (sliceMap m.label)))=P₀ (φ n) (orbitProjection (sliceMap m.label)) at at0
    simpa only [Function.comp_apply,proper_flow_slice (T n) Y q m.label (nd n),labels_slice,based,undilate,smul_zero,add_zero] using at0.symm
  refine ⟨φ,mi,large.congr' val,rate.congr' (val.mono fun n hn=>congrArg (fun z=>(f n).scale*z^2) hn),?_⟩
  intro C v bp reg tran vel acc crit
  let X n:=curveZoom (C n) (f n).scale
  have jets n:=proper_curve_zoom_jets (C n) (f n).scale (nd n) (reg n)
  have lifts:=mi.tendsto_atTop.eventually (proper_material_lifts m B Y q cen nz small cu)
  let admiss (n : ℕ) (h : ℝ → V):=h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧ properSectionFlow (T n) Y q ∘ h =ᶠ[𝓝 0] X n
  classical
  let h (n : ℕ) := if ok : ∃ z,admiss n z then ok.choose else fun _=>sliceMap m.label
  have ok : ∀ᶠ n in atTop,∃ z,admiss n z:=lifts.mono fun n hn=>hn (X n) (jets n).1 (jets n).2.1
  have good (n) : h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0:=by
    dsimp only [h];split
    · rename_i H;exact ⟨H.choose_spec.1,H.choose_spec.2.1⟩
    · exact ⟨rfl,contDiffAt_const⟩
  have eqs:=ok.mono fun n hn=>show properSectionFlow (T n) Y q ∘ h n =ᶠ[𝓝 0] X n by simpa only [h,dif_pos hn] using hn.choose_spec.2.2
  have velocity:=vel.congr fun n=>(jets n).2.2.1.symm
  have acceleration:=acc.congr fun n=>(jets n).2.2.2.symm
  obtain ⟨_,_,w,nw,dw⟩:=proper_material_lift_velocity m B Y q cen nz small cu φ mi X h v
    (fun n=>(good n).1) (fun n=>(good n).2) eqs tran velocity
  have ddw:=material_developed_acceleration m B Y q cen nz small cu φ mi X h v
    (fun n=>(good n).1) (fun n=>(good n).2) eqs tran velocity acceleration
  let γ n:=orbitProjection ∘ h n
  let A n:=fun x=>η n*P₀ (φ n) x
  let F n:=R n ∘ C n
  have changeTime : ∀ᶠ n in atTop,A n ∘ γ n =ᶠ[𝓝 0] fun t=>η n*F n ((f n).scale*t):=by
    filter_upwards [germ,eqs] with n eg eq
    have ct:Tendsto (h n) (𝓝 0) (𝓝 (sliceMap m.label)):=(good n).1 ▸ (good n).2.continuousAt.tendsto
    filter_upwards [ct.eventually eg,eq] with t ht he
    change properSectionFlow (T n) Y q (h n t)=X n t at he
    change R n (undilate (inverseCoord (f n).chart (f n).point) (f n).scale (properSectionFlow (T n) Y q (h n t)))=P₀ (φ n) (γ n t) at ht
    rw [he,show undilate (inverseCoord (f n).chart (f n).point) (f n).scale (X n t)=C n ((f n).scale*t) by simp only [undilate,X,curveZoom,smul_smul,mul_inv_cancel₀ (nd n),one_smul,bp];change (inverseCoord (f n).chart (f n).point)+(_-(inverseCoord (f n).chart (f n).point))=_;abel] at ht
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
