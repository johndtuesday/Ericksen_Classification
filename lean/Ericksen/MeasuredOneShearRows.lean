import Ericksen.FrozenLeafDirections
import Ericksen.OneShearCurvatureRows

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A scalar jet read after subtracting the shift value at the mark by a
constant affine shear of the independent variables. -/
def frozenReading (f : V → ℝ) (z : V) (c : ℝ) := leafJet (f ∘ frozenLeafMap z c) z

/-- The remaining shift in the frozen chart vanishes at the marked point. -/
def residualShift (Q : V → ℝ) (z : V) := fun y=>Q (frozenLeafMap z (Q z) y)-Q z

/-- Subtracting the frozen shift value preserves both derivative orders. -/
theorem residual_shift_jet {Q : V → ℝ} {z : V} (sq : ContDiffAt ℝ 2 Q z) :
    leafJet (residualShift Q z) z={frozenReading Q z (Q z) with val:=0} := by
  have pt:=(frozen_leaf_map_calculus z (Q z)).1
  have sm : ContDiffAt ℝ 2 (Q ∘ frozenLeafMap z (Q z)) z :=
    (show ContDiffAt ℝ 2 Q (frozenLeafMap z (Q z) z) by rwa [pt]).comp z
      ((frozen_leaf_map_calculus z (Q z)).2.1.contDiffAt.of_le (by decide))
  change leafJet (fun y=>(Q ∘ frozenLeafMap z (Q z)) y+ -(Q z)) z=_
  rw [leaf_jet_add sm contDiffAt_const,leaf_jet_const]
  simp [frozenReading,leafJet,LeafJet.plus,LeafJet.const,pt]

/-- Symmetry of the measured Hessian follows from local C² regularity. -/
theorem leaf_jet_symmetric {f : V → ℝ} {x : V} (s : ContDiffAt ℝ 2 f x) : (leafJet f x).symmetric := by
  intro i j
  have reg := (s.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have eq (a b : Fin 3) : pd a (pd b f) x=fderiv ℝ (fderiv ℝ f) x (basisVector a) (basisVector b) := by
    unfold pd;rw [fderiv_clm_apply reg (differentiableAt_const _)];simp
  change pd i (pd j f) x=pd j (pd i f) x
  rw [eq,eq];exact s.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- A genuine Cartesian placement of one ruler produces all four curvature
rows. The only input on the shift derivatives is Q_y=0 on a neighborhood.
The length and lapse are arbitrary smooth profiles to second order. -/
theorem measured_one_shear_rows {f : V → V} {u v Q : V → ℝ} {z : V} (d : V) (pos : ∀ i,0<d i)
    (sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z)
    (shift : pd 2 Q =ᶠ[𝓝 z] fun _=>0)
    (metric : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric f y A B=adaptedLeafMetric u v Q d y A B) :
    LeafFlatRows (d 0*Real.exp (2*u z)) (d 1*Real.exp (-(2*u z+2*v z))) (d 2*Real.exp (2*v z))
      (frozenReading u z (Q z)) (frozenReading v z (Q z)) (leafJet (residualShift Q z) z) := by
  let φ:=frozenLeafMap z (Q z)
  have pt : φ z=z := (frozen_leaf_map_calculus z (Q z)).1
  have sm := (frozen_leaf_map_calculus z (Q z)).2.1
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by simpa only [φ,(frozen_leaf_map_calculus z (Q z)).1] using (sm.continuous.continuousAt (x:=z)).tendsto
  have reg {a : V → ℝ} (s : ContDiffAt ℝ 2 a z) : ContDiffAt ℝ 2 (a ∘ φ) z :=
    (show ContDiffAt ℝ 2 a (φ z) by rwa [pt]).comp z (sm.contDiffAt.of_le (by decide))
  have qr : ContDiffAt ℝ 2 (residualShift Q z) z := (reg sq).sub contDiffAt_const
  have q0 : residualShift Q z z=0 := by simp [residualShift,(frozen_leaf_map_calculus z (Q z)).1]
  have meters : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric (f ∘ φ) y A B=
      adaptedLeafMetric (u ∘ φ) (v ∘ φ) (residualShift Q z) d y A B := by
    filter_upwards [lim.eventually (sf.and metric)] with y h
    intro A B
    have deriv := (h.1.differentiableAt (by decide)).hasFDerivAt.comp y ((frozen_leaf_map_calculus z (Q z)).2.2 y)
    unfold Tilt.derivativeMetric
    rw [deriv.fderiv];simp only [ContinuousLinearMap.comp_apply]
    exact (h.2 _ _).trans (frozen_leaf_metric z (Q z) u v Q d y A B)
  have flat := centered_leaf_flat (f:=f ∘ φ) d pos ((lim.eventually sf).mono fun y h=>h.comp y sm.contDiffAt)
    (reg su) (reg sv) qr q0 meters
  simp only [Function.comp_apply,pt] at flat
  apply leaf_flat_rows_of_curvature (mul_ne_zero (pos 0).ne' (Real.exp_ne_zero _))
    (mul_ne_zero (pos 1).ne' (Real.exp_ne_zero _)) (mul_ne_zero (pos 2).ne' (Real.exp_ne_zero _))
    (leaf_jet_symmetric qr) q0 _ _ flat
  · rw [residual_shift_jet sq];change (frozenReading Q z (Q z)).grad 2=0
    simpa [frozenReading,shift.self_of_nhds] using (frozen_leaf_jets (Q z) sq).1 2
  · intro i;rw [residual_shift_jet sq];change (frozenReading Q z (Q z)).hess i 2=0
    have zero (a) : pd a (pd 2 Q) z=0 := by simpa [pd] using pd_congr shift a
    simpa [frozenReading,zero] using (frozen_leaf_jets (Q z) sq).2 i 2 (by decide)

end
end Ericksen.OneTwist
