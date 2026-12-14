import Ericksen.SphericalSectionGerm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Cartesian

/-- The derivative of the spherical parametrization along its radial
Euler field is the actual Cartesian position. -/
theorem spherical_euler_column {q : V} (hu : q 2∈Ioo (-1:ℝ) 1) :
    fderiv ℝ angularSphere q (q 0 • basisVector 0)=angularSphere q := by
  let path := fun t : ℝ => (![t*q 0,q 1,q 2] : V)
  have d : HasDerivAt path (q 0 • basisVector 0) 1 := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · simpa [path,basisVector] using (hasDerivAt_id' (1:ℝ)).mul_const (q 0)
    · simpa [path,basisVector] using hasDerivAt_const (1:ℝ) (q 1)
    · simpa [path,basisVector] using hasDerivAt_const (1:ℝ) (q 2)
  have atq : path 1=q := by ext i; fin_cases i <;> simp [path]
  have line : angularSphere ∘ path=fun t : ℝ => t • angularSphere q := by
    ext t i; fin_cases i <;> simp [path,angularSphere,cyl,Function.comp_def] <;> ring
  have dp : DifferentiableAt ℝ angularSphere (path 1) := atq.symm ▸ (angular_sphere_smooth hu).differentiableAt (by norm_num)
  have comp := dp.hasFDerivAt.comp_hasDerivAt 1 d
  rw [atq] at comp
  have dc := (hasDerivAt_id' (1:ℝ)).smul_const (angularSphere q)
  rw [line] at comp
  simpa using comp.unique dc

private theorem sphere_inj {q : V} (hp : 0<q 0) (hu : q 2∈Ioo (-1:ℝ) 1) :
    Function.Injective (fderiv ℝ angularSphere q) := by
  have det : (jac angularSphere q).det≠0 := by rw [angular_sphere_determinant hu]; exact pow_ne_zero _ hp.ne'
  have mat : (jac angularSphere q).mulVec=fderiv ℝ angularSphere q := funext (mat_action _ _)
  rw [←mat]
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))

/-- Differential matching of the physical Euler and rotation fields
gives both parameter columns in any regular target spherical lift. -/
theorem spherical_lift_columns {f F : V → V} {p : V} {η κ : ℝ}
    (hu : p 2∈Ioo (-1:ℝ) 1) (hr : 0<F p 0) (ht : F p 2∈Ioo (-1:ℝ) 1)
    (df : DifferentiableAt ℝ f (angularSphere p)) (dF : DifferentiableAt ℝ F p)
    (eq : f ∘ angularSphere =ᶠ[𝓝 p] angularSphere ∘ F)
    (rot : fderiv ℝ f (angularSphere p) ((Meridian.axisRotation 1).field (angularSphere p))=
      (Meridian.axisRotation κ).field (f (angularSphere p)))
    (dil : fderiv ℝ f (angularSphere p) (angularSphere p)=
      f (angularSphere p)+η • (Meridian.axisRotation κ).field (f (angularSphere p))) :
    fderiv ℝ F p (p 0 • basisVector 0)=F p 0 • basisVector 0+(η*κ) • basisVector 1 ∧
      fderiv ℝ F p (basisVector 1)=κ • basisVector 1 := by
  have chain := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p df ((angular_sphere_smooth hu).differentiableAt (by norm_num)),
    fderiv_comp p ((angular_sphere_smooth ht).differentiableAt (by norm_num)) dF] at chain
  have ch (v : V) := DFunLike.congr_fun chain v
  have hp : f (angularSphere p)=angularSphere (F p) := eq.self_of_nhds
  have unit := spherical_longitude_column hu 1
  rw [one_smul] at unit
  constructor
  · apply sphere_inj hr ht
    have h := ch (p 0 • basisVector 0)
    simp only [ContinuousLinearMap.comp_apply,spherical_euler_column hu,dil,hp] at h
    rw [map_add,spherical_euler_column ht,←smul_smul,ContinuousLinearMap.map_smul_of_tower _ η,spherical_longitude_column ht]
    exact h.symm
  · apply sphere_inj hr ht
    have h := ch (basisVector 1)
    simpa only [ContinuousLinearMap.comp_apply,unit,rot,hp,spherical_longitude_column ht] using h.symm

/-- Starting only from the normalized differential matches, turn a
regular target spherical point into a local homogeneous quotient germ.
The longitude is a local lift and requires no choice of global branch. -/
theorem local_spherical_quotient_from_motions (f : V → V) (u κ η : ℝ) (v : V)
    (hu : u∈Ioo (-1:ℝ) 1) (hr : 0<v 0) (ht : v 2∈Ioo (-1:ℝ) 1)
    (hv : f (angularSphere (angularSection u))=angularSphere v)
    (sm : ContDiffAt ℝ 2 f (angularSphere (angularSection u)))
    (rot : ∀ᶠ z in 𝓝 (angularSphere (angularSection u)),fderiv ℝ f z ((Meridian.axisRotation 1).field z)=(Meridian.axisRotation κ).field (f z))
    (dil : ∀ᶠ z in 𝓝 (angularSphere (angularSection u)),fderiv ℝ f z z=f z+η • (Meridian.axisRotation κ).field (f z)) :
    ∃ (N y : ℝ → ℝ) (φ : V → ℝ), ContDiffAt ℝ 2 N u ∧ ContDiffAt ℝ 2 y u ∧
      DifferentiableAt ℝ φ (angularSection u) ∧ 0<N u ∧ y u=v 2 ∧
      f ∘ angularSphere =ᶠ[𝓝 (angularSection u)] angularSphere ∘ angularTransfer N y φ := by
  let q := angularSection u
  have src := angular_sphere_smooth (q:=q) hu
  obtain ⟨e,coe,mem,inv⟩ := regular_parameters (angular_sphere_smooth ht)
    (show (jac angularSphere v).det≠0 by rw [angular_sphere_determinant ht]; exact pow_ne_zero _ hr.ne')
  have back : e.symm (angularSphere v)=v := coe ▸ e.left_inv mem
  have tgt : angularSphere v∈e.target := coe ▸ e.map_source mem
  let F := e.symm ∘ f ∘ angularSphere
  have atq : F q=v := by change e.symm (f (angularSphere q))=v; rw [hv,back]
  have cf := sm.comp q src
  have inv' : ContDiffAt ℝ 2 e.symm ((f ∘ angularSphere) q) := by change ContDiffAt ℝ 2 e.symm (f (angularSphere q)); rw [hv]; exact inv
  have sf : ContDiffAt ℝ 2 F q := inv'.comp q cf
  have mark : (f ∘ angularSphere) q∈e.target := by change f (angularSphere q)∈e.target; rw [hv]; exact tgt
  have agree : f ∘ angularSphere =ᶠ[𝓝 q] angularSphere ∘ F := by
    filter_upwards [cf.continuousAt.eventually (e.open_target.mem_nhds mark)] with p hp
    change f (angularSphere p)=angularSphere (e.symm (f (angularSphere p)))
    exact ((congrFun coe (e.symm (f (angularSphere p)))).symm.trans (e.right_inv hp)).symm
  have c (i : Fin 3) : ContinuousAt (fun p => F p i) q :=
    (continuous_apply i).continuousAt.comp (f:=F) sf.continuousAt
  have cols : ∀ᶠ p in 𝓝 q,fderiv ℝ F p (p 0 • basisVector 0)=F p 0 • basisVector 0+(η*κ) • basisVector 1 ∧
      fderiv ℝ F p (basisVector 1)=κ • basisVector 1 := by
    filter_upwards [(continuousAt_apply (π:=fun _ : Fin 3 => ℝ) (x:=q) (i:=2)).eventually (isOpen_Ioo.mem_nhds hu),
      (c 0).eventually (lt_mem_nhds (show 0<F q 0 by rw [atq]; exact hr)),
      (c 2).eventually (isOpen_Ioo.mem_nhds (show F q 2∈Ioo (-1:ℝ) 1 by rw [atq]; exact ht)),
      src.continuousAt.eventually (sm.eventually (by norm_num)),sf.eventually (by norm_num),
      eventually_eventually_nhds.mpr agree,src.continuousAt.eventually rot,src.continuousAt.eventually dil] with p h1 h2 h3 hf hg eq r d
    exact spherical_lift_columns h1 h2 h3 (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)) eq r d
  obtain ⟨N,y,φ,dN,dy,dφ,pos,base,h⟩ := spherical_parameter_profiles F κ (η*κ) sf (atq.symm ▸ hr)
    (cols.mono fun p h => h.1) (cols.mono fun p h => h.2)
  exact ⟨N,y,φ,dN,dy,dφ,pos,base.trans (congrFun atq 2),agree.trans (h.mono fun p he => congrArg angularSphere he)⟩

end
end Ericksen.Plane
