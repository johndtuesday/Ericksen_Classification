import Ericksen.LeafKillingDevelopment

namespace Ericksen.OneTwist
open Filter Set Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff

/-- A constant Cartesian generator has exact work on the adapted chart.
Commuting the two transverse derivatives forces Q_x to vanish wherever the
vertical metric coefficient is positive. No cylindrical coordinates are used. -/
theorem translation_forces_zero_shift {u v Q : V → ℝ} {d : V} (F : Chart) {c : V}
    (d₂ : 0<d 2) (dQ : DifferentiableAt ℝ Q F.base.coords)
    (metric : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,Tilt.derivativeMetric (placed F) y A B =
      adaptedLeafMetric u v Q d y A B)
    (push : ∀ᶠ y in 𝓝 F.base.coords,pd 2 (placed F) y=c) : pd 1 Q F.base.coords=0 := by
  let L : V →L[ℝ] ℝ := ∑ k : Fin 3,c k • (ContinuousLinearMap.proj k : V →L[ℝ] ℝ)
  have val (a : V) : L a=dot a c := by simp [L,dot,ContinuousLinearMap.sum_apply,mul_comm]
  let f := L ∘ placed F
  have sm : ContDiffAt ℝ ∞ f F.base.coords :=
    L.contDiff.contDiffAt.comp _ (F.smooth.contDiffAt (F.openSource.mem_nhds F.hasBase))
  have df (y : V) (mem : y∈F.source) (i : Fin 3) : pd i f y=L (pd i (placed F) y) := by
    have dfy : DifferentiableAt ℝ (placed F) y := (F.smooth.contDiffAt (F.openSource.mem_nhds mem)).differentiableAt (by decide)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp y dfy.hasFDerivAt).fderiv _
  have measures : ∀ᶠ y in 𝓝 F.base.coords, pd 0 f y=dot c c*Q y ∧ pd 1 f y=0 ∧
      dot c c=d 2*Real.exp (2*v y) := by
    filter_upwards [metric,push,F.openSource.mem_nhds F.hasBase] with y h pushY mem
    have e (i : Fin 3) := h (basisVector i) (basisVector 2)
    change fderiv ℝ (placed F) y (basisVector 2)=c at pushY
    have v₀:=e 0;have v₁:=e 1;have v₂:=e 2
    simp only [Tilt.derivativeMetric,pushY] at v₀ v₁ v₂
    simp [adaptedLeafMetric,basisVector] at v₀ v₁ v₂
    rw [df y mem 0,df y mem 1,val,val]
    exact ⟨by simpa [pd,v₂] using v₀,v₁,v₂⟩
  have dx := pd_congr (measures.mono fun _ h => h.1) 1
  have dt := pd_congr (measures.mono fun _ h => h.2.1) 0
  rw [pd_commute sm 1 0] at dx
  rw [dt] at dx
  simp only [pd,fderiv_const,ContinuousLinearMap.zero_apply,(dQ.hasFDerivAt.const_mul (dot c c)).fderiv] at dx
  have pos : 0<dot c c := measures.self_of_nhds.2.2 ▸ mul_pos d₂ (Real.exp_pos _)
  exact (mul_eq_zero.mp (show dot c c*pd 1 Q F.base.coords=0 from dx.symm)).resolve_left pos.ne'

/-- With nonzero measured shear the developed Cartesian Killing generator must
have nonzero spin, even if the original mark lies on its screw axis. -/
theorem shear_forces_leaf_spin {u v Q : V → ℝ} {d : V} (F : Chart) (S : Generator 0)
    (d₂ : 0<d 2) (dQ : DifferentiableAt ℝ Q F.base.coords) (shear : pd 1 Q F.base.coords≠0)
    (metric : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,Tilt.derivativeMetric (placed F) y A B =
      adaptedLeafMetric u v Q d y A B)
    (push : ∀ᶠ y in 𝓝 F.base.coords,pd 2 (placed F) y=S.field (placed F y)) : S.spin≠0 := by
  intro zero
  exact shear (translation_forces_zero_shift F d₂ dQ metric
    (push.mono fun y eq => eq.trans (S.killing_forms.1 zero _)))

/-- The off-axis marks of a nontranslational Killing generator meet every
neighborhood in an actual Cartesian development. The placement derivative is
invertible, and skew symmetry precludes a nonzero square-zero rotation. -/
theorem regular_leaf_marks_frequent (F : Chart) (S : Generator 0) (nz : S.spin≠0)
    {z : V} (mem : z∈F.source) : ∃ᶠ y in 𝓝 z,S.rotation (S.field (placed F y))≠0 := by
  intro never
  have gone : (fun y => S.rotation (S.field (placed F y))) =ᶠ[𝓝 z] fun _ => 0 :=
    never.mono fun _ h => not_ne_iff.mp h
  have df := (F.smooth.contDiffAt (F.openSource.mem_nhds mem)).differentiableAt (by decide)
  have field : HasFDerivAt S.field S.rotation (placed F z) := by
    simpa [Generator.field] using (S.rotation.hasFDerivAt (x:=placed F z)).add_const S.translation
  have der := S.rotation.hasFDerivAt.comp z (field.comp z df.hasFDerivAt)
  have zero := gone.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_const,show fderiv ℝ (fun y => S.rotation (S.field (placed F y))) z=_ from der.fderiv] at zero
  have onto:=LinearMap.surjective_of_injective (f:=(fderiv ℝ (placed F) z).toLinearMap)
    (placed_derivative_injective F mem)
  have kill (v : V) : S.rotation v=0 := by
    obtain ⟨a,ha⟩:=onto v
    have ev:=DFunLike.congr_fun zero a
    change S.rotation (S.rotation (fderiv ℝ (placed F) z a))=0 at ev
    change fderiv ℝ (placed F) z a=v at ha
    rw [ha] at ev
    have sk:=S.skew (S.rotation v) v
    rw [ev] at sk
    exact dotProduct_self_eq_zero.mp (show dot (S.rotation v) (S.rotation v)=0 from by simpa only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] using sk)
  apply nz
  simp [Generator.spin,kill]

/-- For two nontranslational developments on the common source, points that
are off both axes simultaneously occur in every neighborhood of the mark. -/
theorem paired_regular_leaf_marks (F J : Chart) (S T : Generator 0) (ss : S.spin≠0) (st : T.spin≠0)
    {z : V} (f : z∈F.source) (j : z∈J.source) :
    ∃ᶠ y in 𝓝 z,S.rotation (S.field (placed F y))≠0 ∧ T.rotation (T.field (placed J y))≠0 := by
  intro absent
  have srcF : ∀ᶠ y in 𝓝 z,y∈F.source := F.openSource.mem_nhds f
  have srcJ : ∀ᶠ y in 𝓝 z,y∈J.source := J.openSource.mem_nhds j
  obtain ⟨x,hx,nx,fx,jx⟩:=((regular_leaf_marks_frequent F S ss f).and_eventually
    ((eventually_eventually_nhds.mpr absent).and (srcF.and srcJ))).exists
  have dc : ContinuousAt (fun y => S.rotation (S.field (placed F y))) x := by
    have ct := (F.smooth.contDiffAt (F.openSource.mem_nhds fx)).continuousAt
    have flu : ContinuousAt S.field (placed F x) := by
      have field : HasFDerivAt S.field S.rotation (placed F x) := by
        simpa [Generator.field] using (S.rotation.hasFDerivAt (x:=placed F x)).add_const S.translation
      exact field.continuousAt
    exact S.rotation.continuous.continuousAt.comp (flu.comp ct)
  obtain ⟨y,ty,sy,ex⟩:=((regular_leaf_marks_frequent J T st jx).and_eventually ((dc.eventually_ne hx).and nx)).exists
  exact ex ⟨sy,ty⟩
end Ericksen.OneTwist
