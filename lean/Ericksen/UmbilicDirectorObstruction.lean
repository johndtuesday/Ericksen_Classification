import Ericksen.SimpleNormalSpectralDistance
import Ericksen.SphereCurvature
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation Ericksen.Repeated Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The normal force of a unit tangent projector gives both zero director
divergence and the complete normal acceleration, with its measured coefficient. -/
theorem tangent_projector_balance {m n : V → V} {x : V} {a : ℝ} (dm : DifferentiableAt ℝ m x)
    (unit : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1) (mn : dot (m x) (n x)=0)
    (force : divergence (fun y=>axialTensor 0 1 (m y)) x=a • n x) :
    (jac m x).trace=0 ∧ fderiv ℝ m x (m x)=a • n x := by
  have div:=axial_tensor_divergence (a:=fun _=>0) (b:=fun _=>1) (differentiableAt_const 0) (differentiableAt_const 1) dm
  have zero : invariantGradient (fun _=>(0:ℝ)) x=0:=by ext i;simp [invariantGradient,pd]
  rw [div,zero,fderiv_const] at force
  simp only [Pi.zero_apply,ContinuousLinearMap.zero_apply,one_mul,zero_add,one_smul] at force
  have e:=congrArg (dotProduct (m x)) force
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show dotProduct (m x) (m x)=1 from unit.self_of_nhds,mul_one,
    show dotProduct (m x) (fderiv ℝ m x (m x))=0 from director_acceleration_perp dm unit,
    show dotProduct (m x) (n x)=0 from mn,add_zero,mul_zero] at e
  exact ⟨e,by simpa only [e,zero_smul,zero_add] using force⟩

/-- The Cartesian derivative of the tangent director in an umbilic level
is the corresponding normal curvature times its normal. The companion
field has zero derivative along the director. -/
theorem umbilic_director_jets {m n : V → V} {x : V} {k a : ℝ} (dm : DifferentiableAt ℝ m x) (dn : DifferentiableAt ℝ n x)
    (meas : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1 ∧ dot (m y) (n y)=0) (nn : dot (n x) (n x)=1)
    (straight : fderiv ℝ n x (n x)=0)
    (force : divergence (fun y=>axialTensor 0 1 (m y)) x=a • n x)
    (shape : ∀ v : V,dot v (n x)=0 → fderiv ℝ n x v=k • v) :
    let t:=fun y=>crossProduct (n y) (m y)
    fderiv ℝ m x (m x)=(-k) • n x ∧ fderiv ℝ m x (t x)=0 ∧ fderiv ℝ t x (m x)=0 := by
  intro t
  obtain ⟨mm,mn⟩:=meas.self_of_nhds
  obtain ⟨div,acc⟩:=tangent_projector_balance dm (meas.mono fun _ h=>h.1) mn force
  have tan:=tangent_director_parallel dm dn meas nn straight div acc
  have val (v : V) (per : dot v (n x)=0) : fderiv ℝ m x v=(-k*dot (m x) v) • n x:=by
    obtain ⟨b,e⟩:=tan v per
    have eq : (fun y=>dot (m y) (n y)) =ᶠ[𝓝 x] fun _=>(0:ℝ):=meas.mono fun _ h=>h.2
    have deriv:=Ericksen.Tilt.dot_derivative (fun _=>v) m n dm dn
    change fderiv ℝ (fun y=>dot (m y) (n y)) x v=dot (fderiv ℝ m x v) (n x)+dot (m x) (fderiv ℝ n x v) at deriv
    rw [eq.fderiv_eq,fderiv_const,e,shape v per] at deriv
    change 0=dotProduct (_ • _) _+dotProduct _ (_ • _) at deriv
    rw [smul_dotProduct,dotProduct_smul] at deriv
    change 0=b*dot (n x) (n x)+k*dot (m x) v at deriv
    rw [nn] at deriv;rw [e,show b= -k*dot (m x) v by linarith]
  have one : fderiv ℝ m x (m x)=(-k) • n x:=by simpa only [mm,mul_one] using val _ mn
  have tn : dot (t x) (n x)=0:=(dotProduct_comm ..).trans (dot_self_cross ..)
  have mt : dot (m x) (t x)=0:=dot_cross_self ..
  refine ⟨one,by rw [val _ tn,mt,mul_zero,zero_smul],?_⟩
  change fderiv ℝ (fun y=>crossProduct (n y) (m y)) x (m x)=_
  rw [cross_reading_derivative dn dm,one,shape _ mn,map_smul,LinearMap.smul_apply,map_smul,cross_self,cross_self,smul_zero,smul_zero,add_zero]

/-- A smooth unit tangent principal director with normal projector force
cannot live on a nonzero umbilic parallel foliation. This excludes the
spherical alternative for distinct tangential eigenfields in B.3. -/
theorem umbilic_director_zero_curvature {m n : V → V} {k a : V → ℝ} {z : V}
    (sm : ContDiffAt ℝ 2 m z) (sn : ContDiffAt ℝ 2 n z) (dk : DifferentiableAt ℝ k z)
    (law : ∀ᶠ x in 𝓝 z,dot (m x) (m x)=1 ∧ dot (m x) (n x)=0 ∧ dot (n x) (n x)=1 ∧ fderiv ℝ n x (n x)=0 ∧
      divergence (fun y=>axialTensor 0 1 (m y)) x=a x • n x ∧ ∀ v : V,dot v (n x)=0 → fderiv ℝ n x v=k x • v) :
    k z=0 := by
  let T:=fun x=>crossProduct (n x) (m x)
  have dm:=sm.differentiableAt (by decide)
  have dn:=sn.differentiableAt (by decide)
  have dt : DifferentiableAt ℝ T z:=by
    apply differentiableAt_pi.mpr;intro i;fin_cases i <;> simp [T,cross_apply] <;>
      exact ((differentiableAt_pi.mp dn _).mul (differentiableAt_pi.mp dm _)).sub ((differentiableAt_pi.mp dn _).mul (differentiableAt_pi.mp dm _))
  have jets : ∀ᶠ x in 𝓝 z,fderiv ℝ m x (m x)=(-k x) • n x ∧ fderiv ℝ m x (T x)=0 ∧ fderiv ℝ T x (m x)=0:=by
    filter_upwards [eventually_eventually_nhds.mpr law,sm.eventually (by decide),sn.eventually (by decide)] with x eq dx nx
    obtain ⟨_,_,nn,str,force,shape⟩:=eq.self_of_nhds
    exact umbilic_director_jets (dx.differentiableAt (by decide)) (nx.differentiableAt (by decide)) (eq.mono fun _ h=>⟨h.1,h.2.1⟩) nn str force shape
  have j:=jets.self_of_nhds;have h:=law.self_of_nhds
  have tm : Ericksen.Tilt.dir T m =ᶠ[𝓝 z] fun _=>0:=jets.mono fun _ h=>h.2.1
  have mm : Ericksen.Tilt.dir m m =ᶠ[𝓝 z] fun x=>(-k x) • n x:=jets.mono fun _ h=>h.1
  have br : bracket T m z=0:=by change fderiv ℝ m z (T z)-fderiv ℝ T z (m z)=0;rw [j.2.1,j.2.2,sub_self]
  have swap:=sphere_vector_commutator T m m z sm dt dm
  rw [br,map_zero] at swap
  change fderiv ℝ (Ericksen.Tilt.dir m m) z (T z)-fderiv ℝ (Ericksen.Tilt.dir T m) z (m z)=0 at swap
  rw [mm.fderiv_eq,tm.fderiv_eq,fderiv_const] at swap
  have nt : dot (T z) (n z)=0:=(dotProduct_comm ..).trans (dot_self_cross ..)
  have tt : dot (T z) (T z)=1:=((director_frame_metric h.1 h.2.1).2.2.1).trans h.2.2.1
  rw [(dk.neg.hasFDerivAt.smul dn.hasFDerivAt).fderiv] at swap
  change (-k z) • fderiv ℝ n z (T z)+fderiv ℝ (fun x=> -k x) z (T z) • n z-0=0 at swap
  rw [h.2.2.2.2.2 _ nt,smul_smul,sub_zero] at swap
  have e:=congrArg (dotProduct (T z)) swap
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,show dotProduct (T z) (T z)=1 from tt,show dotProduct (T z) (n z)=0 from nt,dotProduct_zero,mul_zero,add_zero,mul_one] at e
  nlinarith
end
end Ericksen.Variable
