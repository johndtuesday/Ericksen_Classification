import Ericksen.PhysicalCylinderProfiles
import Ericksen.TangentSurfaceChart
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- A scalar profile whose pullback by the marked invariant is smooth is
smooth at the marked value. The adapted chart supplies a smooth right inverse. -/
theorem regular_level_profile_smooth {c : Chart} {u F : V → ℝ} {m : V → V} {p a : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) (reg : ContDiffAt ℝ ∞ F z)
    (eq : ∀ᶠ x in 𝓝 z,F x=a (u x)) : ContDiffAt ℝ ∞ a (u z) := by
  obtain ⟨X,_,mark,sx,_,_,_,_,_,_,_,_,flow⟩:=physical_level_developments patch
  let sec:=fun t : ℝ=>(![0,0,t] : V)
  have ds : ContDiff ℝ ∞ sec := by
    apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_const;exact contDiff_const;exact contDiff_id
  have lim : Tendsto (X ∘ sec) (𝓝 (u z)) (𝓝 z):=by
    simpa only [sec,mark] using sx.continuousAt.tendsto.comp (ds.continuous.tendsto (u z))
  have sF : ContDiffAt ℝ ∞ (F ∘ X ∘ sec) (u z):=ContDiffAt.comp (g:=F) (f:=(X : V → V) ∘ sec) (u z) (mark.symm ▸ reg : ContDiffAt ℝ ∞ F (X (sec (u z)))) (ContDiffAt.comp (g:=(X : V → V)) (f:=sec) (u z) sx ds.contDiffAt)
  apply sF.congr_of_eventuallyEq
  filter_upwards [lim.eventually eq,(ds.continuous.tendsto (u z)).eventually flow] with t e h
  change F (X (sec t))=a (u (X (sec t))) at e
  rw [show u (X (sec t))=t from h.1] at e
  exact e.symm

/-- Angular velocity field of unit rate about the oriented line through C. -/
def cylinderTurn (Z C x : V) : V := crossProduct Z (x-C)

/-- The angular column has this same derivative at every physical point. -/
theorem cylinderTurn_jet (Z C x : V) :
    HasFDerivAt (cylinderTurn Z C) (crossProduct Z).toContinuousLinearMap x :=
  (((crossProduct Z).toContinuousLinearMap.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const C)).congr_fderiv (by ext;simp)

/-- On a unit-axis cylinder the squared angular speed is exactly the squared
radius. In particular a regular generator is independent of the axial column. -/
theorem cylinderTurn_length {Z C x N : V} {t r : ℝ} (zz : dot Z Z=1)
    (nn : dot N N=1) (zn : dot Z N=0) (line : x=C+t • Z+r • N) :
    dot (cylinderTurn Z C x) (cylinderTurn Z C x)=r^2 := by
  have w : cylinderTurn Z C x=r • crossProduct Z N:=by
    unfold cylinderTurn
    rw [line,show C+t • Z+r • N-C=t • Z+r • N by abel,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]
  have v:=(director_frame_metric (m:=N) nn ((dotProduct_comm ..).trans zn)).2.2.1
  change dot (crossProduct Z N) (crossProduct Z N)=dot Z Z at v
  rw [w];change dotProduct (_ • _) (_ • _)=_;rw [smul_dotProduct,dotProduct_smul]
  change r*(r*dot (crossProduct Z N) (crossProduct Z N))=_
  rw [v,zz];ring

/-- A nonzero spatial derivative of a profiled reading makes the profile
locally injective. Equal readings then imply equal invariant values on one germ. -/
theorem regular_profile_fibres {u F : V → ℝ} {h : ℝ → ℝ} {z v : V}
    (su : DifferentiableAt ℝ u z) (sh : ContDiffAt ℝ ∞ h (u z))
    (profile : F =ᶠ[𝓝 z] h ∘ u) (live : fderiv ℝ F z v ≠ 0) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, F x = F y → u x = u y := by
  have dh := sh.differentiableAt (by decide)
  rw [profile.fderiv_eq, fderiv_comp z dh su, ContinuousLinearMap.comp_apply, dh.hasDerivAt.hasFDerivAt.fderiv] at live
  change fderiv ℝ u z v * deriv h (u z) ≠ 0 at live
  have active := right_ne_zero_of_mul live
  have inj : Function.Injective (fderiv ℝ h (u z)) := by
    rw [dh.hasDerivAt.hasFDerivAt.fderiv]
    intro a b e
    exact mul_right_cancel₀ active (show a * deriv h (u z) = b * deriv h (u z) from e)
  obtain ⟨I,mi,hi⟩ := strict_immersion_inj_on ((sh.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).hasStrictFDerivAt le_rfl) inj
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (profile.and (su.continuousAt.tendsto.eventually mi))
  exact ⟨U,op,mem,fun x hx y hy eq => hi (sub hx).2 (sub hy).2 ((sub hx).1.symm.trans (eq.trans (sub hy).1))⟩

/-- A smooth squared-radius profile on a regular nonaxis germ distinguishes
invariant values, as follows by differentiation in the radial direction. -/
theorem injective_radius_profile {u : V → ℝ} {h : ℝ → ℝ} {z Z C : V}
    (su : ContDiffAt ℝ ∞ u z) (sh : ContDiffAt ℝ ∞ h (u z))
    (rad : ∀ᶠ x in 𝓝 z,dot (cylinderTurn Z C x) (cylinderTurn Z C x)=h (u x))
    (nz : dot (cylinderTurn Z C z) (cylinderTurn Z C z)≠0) :
    ∃ U : Set V,IsOpen U ∧ z∈U ∧ ∀ x∈U,∀ y∈U,
      dot (cylinderTurn Z C x) (cylinderTurn Z C x)=dot (cylinderTurn Z C y) (cylinderTurn Z C y) → u x=u y := by
  let W:=cylinderTurn Z C
  let F:=fun x=>dot (W x) (W x)
  have du:=su.differentiableAt (by decide)
  have val:=(Ericksen.Tilt.dot_derivative (fun _=>z-C) W W (cylinderTurn_jet Z C z).differentiableAt (cylinderTurn_jet Z C z).differentiableAt)
  change fderiv ℝ F z (z-C)=dot (fderiv ℝ W z (z-C)) (W z)+dot (W z) (fderiv ℝ W z (z-C)) at val
  rw [(cylinderTurn_jet Z C z).fderiv] at val
  change fderiv ℝ F z (z-C)=F z+F z at val
  exact regular_profile_fibres du sh (F := F) (v := z-C) rad (fun zero => nz (by change F z = 0; linarith only [zero,val]))

/-- Equal squared radii imply equal invariant values on one open physical
neighborhood. The local injectivity is proved from the nonzero radial
derivative and therefore covers both signs of the signed radius. -/
theorem regular_radius_fibres {c : Chart} {u : V → ℝ} {m : V → V} {p h : ℝ → ℝ} {z Z C : V}
    (patch : repeatedDirectorPatch c u m p z)
    (rad : ∀ᶠ x in 𝓝 z,dot (cylinderTurn Z C x) (cylinderTurn Z C x)=h (u x))
    (nz : dot (cylinderTurn Z C z) (cylinderTurn Z C z)≠0) :
    ∃ U : Set V,IsOpen U ∧ z∈U ∧ ∀ x∈U,∀ y∈U,
      dot (cylinderTurn Z C x) (cylinderTurn Z C x)=dot (cylinderTurn Z C y) (cylinderTurn Z C y) → u x=u y := by
  have sw : ContDiff ℝ ∞ (cylinderTurn Z C):=((crossProduct Z).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
  exact injective_radius_profile patch.2.1 (regular_level_profile_smooth patch ((lower.contDiff.comp sw).clm_apply sw).contDiffAt rad) rad nz
end
end Ericksen.Variable
