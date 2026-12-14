import Ericksen.PhysicalLevelCylinder
import Ericksen.PolarTensorKinematics
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Resolve a cylinder tangent directly in the axial translation and
rotation generators. The angular coefficient divides the angular momentum
by the squared distance to the axis. -/
theorem cylindrical_generator_reading {x C Z N v : V} {t r : ℝ} (unit : dot Z Z=1)
    (nn : dot N N=1) (zn : dot Z N=0) (per : dot v N=0) (nr : r≠0)
    (line : x=C+t • Z+r • N) :
    let W:=crossProduct Z (x-C)
    dot W N=0 ∧ v=dot v Z • Z+(dot v W/r^2) • W := by
  intro W
  let T:=crossProduct Z N
  have nz : N≠0:=by intro e;rw [e] at nn;simp [dot] at nn
  have nz' : Z≠0:=by intro e;rw [e] at unit;simp [dot] at unit
  have eq : W=r • T := by
    change crossProduct Z (x-C)=_
    rw [line,show C+t • Z+r • N-C=t • Z+r • N by abel,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]
  have sw (a b : V) : dot a b=dot b a:=dotProduct_comm ..
  obtain ⟨tn,_,tt,_⟩:=director_frame_metric (m:=N) (g:=Z) nn ((sw N Z).trans zn)
  have de:=director_frame_resolve nz' nn ((sw N Z).trans zn) v
  change v=dot N v • N+(dot T v/dot Z Z) • T+(dot Z v/dot Z Z) • Z at de
  rw [unit,div_one,div_one,sw N v,per,zero_smul,zero_add,sw Z v,sw T v,add_comm] at de
  rw [eq]
  refine ⟨by change dotProduct (_ • _) _=_;rw [smul_dotProduct];change r*dot T N=0;rw [sw T N,tn,mul_zero],?_⟩
  have pair : dot v (r • T)=r*dot v T:=dotProduct_smul ..
  rw [pair,smul_smul,show r*dot v T/r^2*r=dot v T by field_simp [nr] <;> ring]
  exact de

/-- On a common physical neighborhood, each director trajectory has
constant axial and angular rates about the same fixed axis. This is the
Cartesian screw equation of a circular helix, including circles and lines. -/
theorem physical_director_helices {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (U : Set V),dot Z Z=1 ∧ U∈𝓝 z ∧ ∀ (I : Set ℝ),IsOpen I → IsPreconnected I →
      ∀ (s : ℝ),s∈I → ∀ γ : ℝ → V,(∀ t∈I,γ t∈U ∧ HasDerivAt γ (m (γ t)) t) →
        ∃ a spin : ℝ,∀ t∈I,u (γ t)=u (γ s) ∧
          HasDerivAt γ (a • Z+spin • crossProduct Z (γ t-C)) t := by
  obtain ⟨Z,C,k,R,zz,_,_,_,cyl⟩:=physical_coaxial_levels patch
  let W:=fun x : V=>crossProduct Z (x-C)
  let N:=increasingLevelNormal u
  let g:=invariantGradient u
  let G:=fun x=>Real.sqrt (dot (g x) (g x))
  let r:=fun x=>R (u x)-k⁻¹
  have data : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ m x ∧ dot (g x) (m x)=0 ∧
      dot Z (fderiv ℝ m x (m x))=0 ∧ dot (W x) (fderiv ℝ m x (m x))=0 ∧
      m x=dot (m x) Z • Z+(dot (m x) (W x)/(r x)^2) • W x := by
    filter_upwards [cyl,repeated_patch_director_law patch,(patch.2.1.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      (patch.2.2.1.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x cy force du dm
    obtain ⟨zn,nn,nr,t,line⟩:=cy
    have ndef : N x=(G x)⁻¹ • g x:=rfl
    have ng : G x≠0:=by intro eq;change dot (N x) (N x)=1 at nn;rw [ndef,eq,_root_.inv_zero,zero_smul] at nn;simp [dot] at nn
    have gdef : g x=G x • N x:=by rw [ndef,smul_smul,mul_inv_cancel₀ ng,one_smul]
    have per : dot (m x) (N x)=0:=by change dotProduct _ (_ • _)=_;rw [dotProduct_smul];change _*dot _ _=_;rw [force.2.1,mul_zero]
    obtain ⟨wn,dec⟩:=cylindrical_generator_reading zz nn zn per nr line
    have acc : ∀ Y : V,dot Y (N x)=0 → dot Y (fderiv ℝ m x (m x))=0:=by
      intro Y ort;rw [force.2.2.2];change dotProduct Y (_ • g x)=_
      rw [gdef,smul_smul,dotProduct_smul];change _*dot Y (N x)=_;rw [ort,mul_zero]
    exact ⟨du.differentiableAt (by decide),dm.differentiableAt (by decide),(dotProduct_comm ..).trans force.2.1,
      acc _ zn,acc _ wn,dec⟩
  obtain ⟨U,sub,op,hz⟩:=_root_.mem_nhds_iff.mp data
  refine ⟨Z,C,U,zz,op.mem_nhds hz,?_⟩
  intro I oi ci s hs γ traj
  have jets (t : ℝ) (ht : t∈I) :
      HasDerivAt (u ∘ γ) 0 t ∧ HasDerivAt (fun v=>dot (m (γ v)) Z) 0 t ∧
      HasDerivAt (fun v=>dot (m (γ v)) (W (γ v))) 0 t := by
    obtain ⟨mem,der⟩:=traj t ht
    obtain ⟨du,dm,tan,ax,mom,dec⟩:=sub mem
    have dvel:=dm.hasFDerivAt.comp_hasDerivAt t der
    have rot : HasDerivAt (fun v=>W (γ v)) (crossProduct Z (m (γ t))) t := by
      let L : V →L[ℝ] V:=(crossProduct Z).toContinuousLinearMap
      exact L.hasFDerivAt.comp_hasDerivAt t (der.sub_const C)
    have h1:=Dilation.polar_dot_rate dvel (hasDerivAt_const t Z)
    have h2:=Dilation.polar_dot_rate dvel rot
    refine ⟨(du.hasFDerivAt.comp_hasDerivAt t der).congr_deriv ((invariant_differential _ _ _).trans tan),?_,?_⟩
    · apply h1.congr_deriv
      change dot _ Z+dotProduct _ 0=0;rw [dotProduct_zero,add_zero];exact (dotProduct_comm ..).trans ax
    · apply h2.congr_deriv
      change dot _ (W (γ t))+dotProduct (m (γ t)) (crossProduct Z (m (γ t)))=0
      rw [dot_cross_self,add_zero];exact (dotProduct_comm ..).trans mom
  have fixed {f : ℝ → ℝ} (d : ∀ t∈I,HasDerivAt f 0 t) {t : ℝ} (ht : t∈I) : f t=f s :=
    oi.is_const_of_deriv_eq_zero ci (fun k hk=>(d k hk).differentiableAt.differentiableWithinAt) (fun k hk=>(d k hk).deriv) ht hs
  refine ⟨dot (m (γ s)) Z,dot (m (γ s)) (W (γ s))/(r (γ s))^2,?_⟩
  intro t ht
  have Uval : u (γ t)=u (γ s):=fixed (f:=u ∘ γ) (fun v h=>(jets v h).1) ht
  have ax:=fixed (f:=fun v=>dot (m (γ v)) Z) (fun v h=>(jets v h).2.1) ht
  have rot:=fixed (f:=fun v=>dot (m (γ v)) (W (γ v))) (fun v h=>(jets v h).2.2) ht
  refine ⟨Uval,(traj t ht).2.congr_deriv ?_⟩
  have dec:=(sub (traj t ht).1).2.2.2.2.2
  dsimp only at ax rot
  rw [ax,rot,show r (γ t)=r (γ s) from congrArg (fun a=>R a-k⁻¹) Uval] at dec
  exact dec
end
end Ericksen.Variable
