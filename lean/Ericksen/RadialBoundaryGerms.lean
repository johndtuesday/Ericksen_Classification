import Ericksen.AnalyticFamilyContinuation
import Mathlib.Analysis.InnerProductSpace.NormPow

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
noncomputable section

/-- At the limit of regular open germs on which two C¹ readings agree,
their values and Cartesian derivatives still agree. The mark may be outside
every one of those regular germs. -/
theorem boundary_first_jet {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [NeBot l]
    {x : E} {p : ι→E} (lim : Tendsto p l (𝓝 x)) {f g : E→F}
    (sf : ContDiffAt ℝ 1 f x) (sg : ContDiffAt ℝ 1 g x)
    (near : ∀ᶠ i in l,f =ᶠ[𝓝 (p i)] g) : f x=g x ∧ fderiv ℝ f x=fderiv ℝ g x :=
  ⟨tendsto_nhds_unique_of_eventuallyEq (sf.continuousAt.tendsto.comp lim) (sg.continuousAt.tendsto.comp lim)
    (near.mono fun _ h=>h.self_of_nhds),
   tendsto_nhds_unique_of_eventuallyEq (((sf.fderiv_right (m:=0) (by decide)).continuousAt).tendsto.comp lim)
    (((sg.fderiv_right (m:=0) (by decide)).continuousAt).tendsto.comp lim) (near.mono fun _ h=>h.fderiv_eq)⟩

/-- For a submersive transverse coordinate its pth power of the Euclidean
radius is stationary exactly at radius zero, for every p>1. The coordinate
can be the two Cartesian components normal to an axis or all three components
relative to a center. -/
theorem radial_power_critical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : V→E} {x : V} {p : ℝ} (hp : 1<p) (d : DifferentiableAt ℝ T x)
    (onto : Function.Surjective (fderiv ℝ T x)) :
    fderiv ℝ (fun y=>‖T y‖^p) x=0 ↔ T x=0 := by
  change fderiv ℝ ((fun w : E=>‖w‖^p) ∘ T) x=0 ↔ T x=0
  rw [((hasFDerivAt_norm_rpow (T x) hp).comp x d.hasFDerivAt).fderiv]
  constructor
  · intro eq;by_contra nz
    obtain ⟨v,hv⟩:=onto (T x)
    have z:=DFunLike.congr_fun eq v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,hv,
      innerSL_apply,real_inner_self_eq_norm_sq,ContinuousLinearMap.zero_apply,smul_eq_mul] at z
    exact (mul_ne_zero (mul_ne_zero (by linarith : p≠0) (Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _).ne') (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))) z
  · intro eq;simp [eq]

/-- F3 (p=2) and F4 (p=3) cannot end at an interior boundary where only
one radius vanishes. At a common zero the integration constant vanishes.
The affine radial law is needed only at accumulating regular open germs. -/
theorem simultaneous_radial_boundary {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {l : Filter ι} [NeBot l] {p : ι→V} {x : V}
    {S : V→E} {T : V→F} (lim : Tendsto p l (𝓝 x)) (ss : ContDiffAt ℝ 1 S x) (st : ContDiffAt ℝ 1 T x)
    (os : Function.Surjective (fderiv ℝ S x)) (ot : Function.Surjective (fderiv ℝ T x))
    {e A C : ℝ} (pe : 1<e) (nz : A≠0)
    (law : ∀ᶠ i in l,∀ᶠ y in 𝓝 (p i),‖T y‖^e=A*‖S y‖^e+C) :
    (T x=0 ↔ S x=0) ∧ (S x=0 → C=0) := by
  have sr:= (contDiff_norm_rpow (E:=E) pe).contDiffAt.comp x ss
  have tr:= (contDiff_norm_rpow (E:=F) pe).contDiffAt.comp x st
  have rhs : ContDiffAt ℝ 1 (fun y=>A*‖S y‖^e+C) x:=(contDiffAt_const.mul sr).add contDiffAt_const
  obtain ⟨val,df⟩:=boundary_first_jet lim tr rhs law
  have d:=sr.differentiableAt (by decide : (1:WithTop ℕ∞)≤1)
  have jet : fderiv ℝ (fun y=>A*‖S y‖^e+C) x=A • fderiv ℝ (fun y=>‖S y‖^e) x:=
    ((d.hasFDerivAt.const_mul A).add_const C).fderiv
  change fderiv ℝ (fun y=>‖T y‖^e) x=_ at df
  change ‖T x‖^e=A*‖S x‖^e+C at val
  have both : T x=0 ↔ S x=0:=by
    rw [←radial_power_critical pe (st.differentiableAt (by decide)) ot,df,jet,smul_eq_zero,or_iff_right nz,
      radial_power_critical pe (ss.differentiableAt (by decide)) os]
  refine ⟨both,fun h=>?_⟩
  simpa [h,both.mpr h,Real.zero_rpow (by linarith : e≠0)] using val.symm

/-- For F1, and for F2 viewed in the inverse chart, a radial power cannot
collapse at a regular planar reading of nonzero derivative. -/
theorem plane_radial_boundary {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : Filter ι} [NeBot l] {p : ι→V} {x : V} {T : V→E} {f : V→ℝ}
    (lim : Tendsto p l (𝓝 x)) (st : ContDiffAt ℝ 1 T x) (sf : ContDiffAt ℝ 1 f x)
    (reg : fderiv ℝ f x≠0) {e : ℝ} (pe : 1<e)
    (law : ∀ᶠ i in l,∀ᶠ y in 𝓝 (p i),‖T y‖^e=f y) : T x≠0 := by
  intro h
  have eq:=(boundary_first_jet lim ((contDiff_norm_rpow (E:=E) pe).contDiffAt.comp x st) sf law).2
  apply reg;rw [←eq,((hasFDerivAt_norm_rpow (T x) pe).comp x (st.differentiableAt (by decide)).hasFDerivAt).fderiv,h];simp

end
end Ericksen.Variable
