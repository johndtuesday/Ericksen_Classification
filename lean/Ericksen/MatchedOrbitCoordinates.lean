import Ericksen.CylinderOrbitCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Independence of a pair of Euclidean Killing velocities persists on a
real open neighborhood of a regular mark. -/
theorem orbit_pair_regular_near {A B : KillingData} {z : V}
    (h : crossProduct (A.field z) (B.field z)≠0) :
    ∀ᶠ y in 𝓝 z,crossProduct (A.field y) (B.field y)≠0 := by
  have ca : ContinuousAt A.field z:=(A.field_derivative z).continuousAt
  have cb : ContinuousAt B.field z:=(B.field_derivative z).continuousAt
  have read : ContinuousAt (fun y=>crossProduct (A.field y) (B.field y)) z:=by
    apply continuousAt_pi.mpr;intro i;fin_cases i <;> simp only [cross_apply,cons_val_zero,cons_val_one,cons_val_two] <;>
      exact ((continuousAt_pi.mp ca _).mul (continuousAt_pi.mp cb _)).sub ((continuousAt_pi.mp ca _).mul (continuousAt_pi.mp cb _))
  exact read.eventually_ne h

/-- Matching the tangent generators and the normal–tangent orthogonality
equations in an isochoric germ matches all three marked orbit coordinates.
Both tangential parameters agree on the entire neighborhood. -/
theorem matched_orbit_coordinates {f : V→V} {z : V} {A B P R : KillingData} {L T : V→V}
    (src : orbitLabelJet A B z L) (ref : orbitLabelJet P R (f z) T)
    (i : crossProduct (A.field z) (B.field z)≠0) (j : crossProduct (P.field (f z)) (R.field (f z))≠0)
    (df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y) (volume : ∀ᶠ y in 𝓝 z,(jac f y).det=1)
    (col : ∀ᶠ y in 𝓝 z, let J:=fderiv ℝ f y;let a:=A.field y;let b:=B.field y;let n:=crossProduct a b
      J a=P.field (f y) ∧ J b=R.field (f y) ∧ dot (J n) (J a)=0 ∧ dot (J n) (J b)=0) :
    T ∘ f =ᶠ[𝓝 z] L := by
  have lim:=df.self_of_nhds.continuousAt.tendsto
  have e:=Ericksen.Repeated.ruling_zero_derivative_constant (f:=fun y=>T (f y)-L y) (x:=z) (by
    filter_upwards [col,df,volume,src.2.2,lim.eventually ref.2.2,orbit_pair_regular_near i,
      lim.eventually (orbit_pair_regular_near j),(src.2.1.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      lim.eventually ((ref.2.1.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide))] with y pair fy vol s t n m ds dt
    let J:=fderiv ℝ f y; let v:=crossProduct (A.field y) (B.field y);let w:=crossProduct (P.field (f y)) (R.field (f y))
    have nn : dot w w≠0:=fun h=>m (dotProduct_self_eq_zero.mp h)
    have normal : J v=(dot v v/dot w w) • w:=by
      simpa only [pair.1,pair.2.1] using normal_column_from_area (a:=A.field y) (b:=B.field y) vol
        (by simpa only [pair.1,pair.2.1] using m) pair.2.2.1 pair.2.2.2
    have same : (fderiv ℝ T (f y)).comp J=fderiv ℝ L y:=by
      apply orbit_frame_ext n
      · exact (congrArg (fderiv ℝ T (f y)) pair.1).trans (t.1.trans s.1.symm)
      · exact (congrArg (fderiv ℝ T (f y)) pair.2.1).trans (t.2.1.trans s.2.1.symm)
      · change fderiv ℝ T (f y) (J v)=fderiv ℝ L y v
        rw [normal,map_smul,t.2.2,s.2.2,smul_smul,div_mul_cancel₀ _ nn]
    simpa only [show fderiv ℝ f y=J from rfl,same,sub_self] using
      (((dt.differentiableAt (by decide)).hasFDerivAt.comp y fy.hasFDerivAt).sub (ds.differentiableAt (by decide)).hasFDerivAt))
  exact e.mono fun y h=>sub_eq_zero.mp (h.trans (by change T (f z)-L z=0;rw [ref.1,src.1,sub_zero]))

/-- Both Euclidean reconstructions in one common set of physical orbit
parameters. The two mixed metric readings and unit determinant remove every
possible transverse-dependent angular and axial shift. -/
theorem two_ruler_orbit_reconstruction {f : V→V} {z : V} {A B P R : KillingData}
    (ab : A.commutator B=0) (pr : P.commutator R=0)
    (i : crossProduct (A.field z) (B.field z)≠0) (j : crossProduct (P.field (f z)) (R.field (f z))≠0)
    (df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y) (vol : ∀ᶠ y in 𝓝 z,(jac f y).det=1)
    (col : ∀ᶠ y in 𝓝 z,let J:=fderiv ℝ f y;let a:=A.field y;let b:=B.field y;let n:=crossProduct a b
      J a=P.field (f y) ∧ J b=R.field (f y) ∧ dot (J n) (J a)=0 ∧ dot (J n) (J b)=0) :
    ∃ L T : V→V,orbitLabelJet A B z L ∧ orbitReconstruction A B z L ∧
      orbitLabelJet P R (f z) T ∧ orbitReconstruction P R (f z) T ∧ T ∘ f =ᶠ[𝓝 z] L := by
  obtain ⟨L,sl,sform⟩:=commuting_orbit_coordinates ab i
  obtain ⟨T,tl,tform⟩:=commuting_orbit_coordinates pr j
  exact ⟨L,T,sl,sform,tl,tform,matched_orbit_coordinates sl tl i j df vol col⟩
end
end Ericksen.Variable
