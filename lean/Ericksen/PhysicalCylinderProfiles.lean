import Ericksen.DirectorLayerTransport
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The scalar triple product of three tangents to a common physical plane
vanishes, with arbitrary unit director and unit normal. -/
theorem director_tangent_triple {M N Z v : V} (unit : dot M M=1) (nn : dot N N=1)
    (mn : dot M N=0) (zn : dot Z N=0) (vn : dot v N=0) : dot M (crossProduct Z v)=0 := by
  have nz : N≠0:=by intro e;rw [e] at nn;simp [dot] at nn
  have dec:=director_frame_resolve nz unit mn Z
  have orth : dot N Z=0:=(dotProduct_comm ..).trans zn
  dsimp only at dec
  simp only [nn,orth,zero_div,div_one,zero_smul,add_zero] at dec
  have triple:=(director_frame_metric unit mn).2.2.2
  change dotProduct _ _=_
  rw [←triple_product_permutation v M Z]
  conv_lhs => arg 2;arg 2;rw [dec]
  rw [map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,triple,dotProduct_smul]
  change _*dot v N=0;rw [vn,mul_zero]

/-- The entire regular physical foliation has a single axial and angular
director profile. Thus all trajectories on the same invariant level have
the same signed screw rates in the fixed Cartesian axis convention. -/
theorem physical_cylinder_director_profiles {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (a ωr ρ : ℝ → ℝ),dot Z Z=1 ∧ ∀ᶠ x in 𝓝 z,
      let N:=increasingLevelNormal u x
      ρ (u x)≠0 ∧ dot Z N=0 ∧ dot N N=1 ∧ (∃ t : ℝ,x=C+t • Z+ρ (u x) • N) ∧
      m x=a (u x) • Z+ωr (u x) • crossProduct Z (x-C) := by
  obtain ⟨Z,C,k,R,zz,_,_,_,cyl⟩:=physical_coaxial_levels patch
  obtain ⟨D,_,sD,_,field⟩:=physical_repeated_distance patch
  let N:=invariantGradient (D ∘ u)
  let W:=fun x : V=>crossProduct Z (x-C)
  let G:=fun x=>Real.sqrt (dot (invariantGradient u x) (invariantGradient u x))
  let ρ:=fun s=>R s-k⁻¹
  let A:=fun x=>dot (m x) Z
  let B:=fun x=>dot (m x) (W x)
  have nd : ContDiffAt ℝ ∞ N z:=contDiffAt_pi.mpr fun i=>pd_smooth (sD.comp z patch.2.1) i
  have geometry : ∀ᶠ x in 𝓝 z,N x=increasingLevelNormal u x ∧ dot (m x) (m x)=1 ∧ dot (m x) (N x)=0 ∧
      dot (N x) (N x)=1 ∧ fderiv ℝ N x (N x)=0 ∧ invariantGradient u x=G x • N x := by
    filter_upwards [field,repeated_patch_director_law patch] with x f phys
    have eq : N x=(G x)⁻¹ • invariantGradient u x:=f.1
    have ng : G x≠0:=by
      intro fail
      have norm : dot (N x) (N x)=1:=f.2.1
      rw [eq,fail,_root_.inv_zero,zero_smul] at norm;simp [dot] at norm
    refine ⟨f.1,phys.1,?_,f.2.1,f.2.2,?_⟩
    · rw [eq];change dotProduct _ (_ • _)=_;rw [dotProduct_smul];change _*dot _ _=_;rw [phys.2.1,mul_zero]
    · rw [eq,smul_smul,mul_inv_cancel₀ ng,one_smul]
  have Wjet (x : V) : HasFDerivAt W ((crossProduct Z).toContinuousLinearMap) x := by
    exact (((crossProduct Z).toContinuousLinearMap.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const C)).congr_fderiv (by ext;simp)
  have readings : ∀ᶠ x in 𝓝 z,(DifferentiableAt ℝ A x ∧ ∀ v : V,dot v (invariantGradient u x)=0 → fderiv ℝ A x v=0) ∧
      (DifferentiableAt ℝ B x ∧ ∀ v : V,dot v (invariantGradient u x)=0 → fderiv ℝ B x v=0) := by
    filter_upwards [cyl,eventually_eventually_nhds.mpr geometry,repeated_patch_director_law patch,
      (patch.2.2.1.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      (nd.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x cy near force mreg nreg
    obtain ⟨nx,mu,mn,nn,straight,grad⟩:=near.self_of_nhds
    obtain ⟨zn,_,nr,t,line⟩:=cy
    rw [←nx] at zn line
    obtain ⟨wn,_⟩:=cylindrical_generator_reading zz nn zn mn nr line
    have acc:=force.2.2.2;rw [grad,smul_smul] at acc
    have dm:=mreg.differentiableAt (by decide)
    have par:=tangent_director_parallel dm (nreg.differentiableAt (by decide))
      (near.mono fun _ h=>⟨h.2.1,h.2.2.1⟩) nn straight force.2.2.1 acc
    have tan (v : V) (h : dot v (invariantGradient u x)=0) : dot v (N x)=0:=by
      rw [nx];change dotProduct _ (_ • _)=_;rw [dotProduct_smul];change _*dot _ _=_;rw [h,mul_zero]
    have da : DifferentiableAt ℝ A x:=((lower.differentiableAt.comp x dm).clm_apply (differentiableAt_const Z))
    have db : DifferentiableAt ℝ B x:=((lower.differentiableAt.comp x dm).clm_apply (Wjet x).differentiableAt)
    refine ⟨⟨da,?_⟩,db,?_⟩ <;> intro v h
    · obtain ⟨s,rate⟩:=par v (tan v h)
      have jet:=Ericksen.Tilt.dot_derivative (fun _=>v) m (fun _=>Z) dm (differentiableAt_const Z)
      change fderiv ℝ A x v=dot (fderiv ℝ m x v) Z+dot (m x) (fderiv ℝ (fun _:V=>Z) x v) at jet
      rw [jet,rate,fderiv_const];change dotProduct (_ • _) _+dotProduct _ 0=_
      rw [smul_dotProduct,dotProduct_zero,add_zero];change _*dot _ _=_;rw [show dot (N x) Z=0 from (dotProduct_comm ..).trans zn,mul_zero]
    · obtain ⟨s,rate⟩:=par v (tan v h)
      have jet:=Ericksen.Tilt.dot_derivative (fun _=>v) m W dm (Wjet x).differentiableAt
      change fderiv ℝ B x v=dot (fderiv ℝ m x v) (W x)+dot (m x) (fderiv ℝ W x v) at jet
      rw [jet,rate,(Wjet x).fderiv];change dotProduct (_ • _) _+dot (m x) (crossProduct Z v)=0
      rw [smul_dotProduct,director_tangent_triple mu nn mn zn (tan v h),add_zero]
      change _*dot (N x) (W x)=0;rw [show dot (N x) (W x)=0 from (dotProduct_comm ..).trans wn,mul_zero]
  obtain ⟨a,aval⟩:=physical_tangent_profile patch (readings.mono fun _ h=>h.1)
  obtain ⟨b,bval⟩:=physical_tangent_profile patch (readings.mono fun _ h=>h.2)
  refine ⟨Z,C,a,fun s=>b s/(ρ s)^2,ρ,zz,?_⟩
  filter_upwards [cyl,geometry,aval,bval] with x cy h aa bb
  obtain ⟨zn,nn,nr,t,line⟩:=cy
  have mn : dot (m x) (increasingLevelNormal u x)=0:=h.1 ▸ h.2.2.1
  have dec := (cylindrical_generator_reading zz nn zn mn nr line).2
  change m x=A x • Z+(B x/(ρ (u x))^2) • W x at dec
  exact ⟨nr,zn,nn,⟨t,line⟩,aa ▸ bb ▸ dec⟩
end
end Ericksen.Variable
