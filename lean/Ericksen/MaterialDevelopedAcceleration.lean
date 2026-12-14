import Ericksen.MaterialAccelerationLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Plane.applied_limit from Ericksen.MovingCurveJets
open private Ericksen.Plane.offset_jets from Ericksen.DevelopedLiftJets
open private Ericksen.Plane.planar_smooth from Ericksen.TangentSections

/-- For an actual material lift with transverse limiting physical velocity,
vanishing observed acceleration forces its developed planar acceleration
to vanish in the limit on that same sequence. -/
theorem material_developed_acceleration {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y : Generator 1)
    (p : V) (cen : Y.field p=0) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (φ : ℕ → ℕ) (mono : StrictMono φ) (X h : ℕ → ℝ → V) (v : V)
    (based : ∀ n,h n 0=sliceMap m.label) (reg : ∀ n,ContDiffAt ℝ 2 (h n) 0)
    (agree : ∀ᶠ n in atTop,properSectionFlow (sourceOrbitSlice Q m.toMarkedCylinder (φ n)) Y p ∘ h n =ᶠ[𝓝 0] X n)
    (trans : ∀ a : ℝ,v≠a • Q.u) (vel : Tendsto (fun n=>deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n=>deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    Tendsto (fun n=>deriv (deriv (planar 1 0 ∘ orbitProjection ∘ h n)) 0) atTop (𝓝 0) := by
  obtain ⟨w,lw,_⟩:=proper_material_lift_velocity m B Y p cen nz small cu φ mono X h v based reg agree trans vel
  obtain ⟨a,la,eq⟩:=material_lift_acceleration_limit m B Y p cen nz small cu φ mono X h w v based reg agree lw vel acc
  let γ n:=orbitProjection ∘ h n
  let T:=planar 1 0
  let E:=(sourceSectionDevelopment m B 0 0 nz).plane
  let dev:=sourceSectionDevelopment m B 0 0 nz
  let b:=orbitProjection w;let c:=orbitProjection a
  have bg n : γ n 0=m.label:=by simp only [γ,Function.comp_apply,based,labels_slice]
  have sg n : ContDiffAt ℝ 2 (γ n) 0:=orbitProjection.contDiff.contDiffAt.comp 0 (reg n)
  have jl n:=material_linear_curve_jets orbitProjection (h n) (reg n)
  have vb : Tendsto (fun n=>deriv (γ n) 0) atTop (𝓝 b):=(orbitProjection.continuous.continuousAt.tendsto.comp lw).congr fun n=>(jl n).1.symm
  have ac : Tendsto (fun n=>deriv (deriv (γ n)) 0) atTop (𝓝 c):=(orbitProjection.continuous.continuousAt.tendsto.comp la).congr fun n=>(jl n).2.symm
  have st : ContDiffAt ℝ 2 T m.label:=((Ericksen.Plane.planar_smooth 1 0).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt
  have so : ContDiffAt ℝ 2 m.sourceOffset m.label:=(m.offsets_smooth.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt
  have g:= (moving_curve_jets (fun _=>T) γ bg (Eventually.of_forall fun _=>st) sg tendsto_const_nhds tendsto_const_nhds vb ac).2
  have o:= (moving_curve_jets (fun _=>m.sourceOffset) γ bg (Eventually.of_forall fun _=>so) sg tendsto_const_nhds tendsto_const_nhds vb ac).2
  let e:=fderiv ℝ (fderiv ℝ T) m.label b b+fderiv ℝ T m.label c
  have eg : Tendsto (fun n=>deriv (deriv (m.sourceOffset ∘ γ n)) 0) atTop (𝓝 (E e)):=by
    apply (E.continuous.continuousAt.tendsto.comp g).congr;intro n
    exact (Ericksen.Plane.offset_jets E (T ∘ γ n) (T m.label) (((bg n).symm ▸ st).comp 0 (sg n))).2.symm
  have iden:=tendsto_nhds_unique o eg
  change _+_=E e at iden
  rw [iden] at eq
  have ort : dot Q.u (E e)=0:=dev.normal e
  have f:=congrArg (axisForm Q.u) eq
  simp only [map_add,map_smul,map_zero,axisForm_apply,ort,zero_add,smul_eq_mul] at f
  have t0 : a 2=0:=(mul_eq_zero.mp f).resolve_right (fun he=>Q.material_nonzero (dotProduct_self_eq_zero.mp he))
  rw [t0,zero_smul,add_zero] at eq
  have z:=dev.inner e e
  change dot (E e) (E e)=dev.factor*(e 0*e 0+e 1*e 1) at z
  rw [eq] at z
  have zz : dotProduct e e=0:=by
    rw [dotProduct,Fin.sum_univ_two]
    exact (mul_eq_zero.mp (z.symm.trans (by simp [dot]))).resolve_left dev.positive.ne'
  have ze : e=0:=dotProduct_self_eq_zero.mp zz
  exact ze ▸ g

end
end Ericksen.Plane.Dilation
