import Ericksen.ProperLongitudinalCurrent
import Ericksen.ProperConformalGauge

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Weighted Cartesian volume of the conformal ruler in three dimensions.
The time may be pulled back from the other physical ruler. -/
def properVolumeWeight (ε : ℝ) (τ : V → ℝ) (x : V) := Real.exp (-3*ε*τ x)

/-- The conformal volume produces the drift −3ε dτ(J), with the exact
physical horizontal current J allowed to have nonzero time component. -/
theorem proper_weighted_divergence (J : V → V) (τ : V → ℝ) (ε : ℝ) (x : V)
    (dj : DifferentiableAt ℝ J x) (dt : DifferentiableAt ℝ τ x) :
    vectorDiv (fun z=>properVolumeWeight ε τ z • J z) x =
      properVolumeWeight ε τ x*(vectorDiv J x-3*ε*fderiv ℝ τ x (J x)) := by
  have weight:=(Real.hasDerivAt_exp (-3*ε*τ x)).hasFDerivAt.comp x (dt.hasFDerivAt.const_mul (-3*ε))
  rw [Tilt.vdiv_smul (c:=properVolumeWeight ε τ) weight.differentiableAt dj]
  change _+fderiv ℝ (properVolumeWeight ε τ) x (J x)=_
  erw [weight.fderiv];simp [properVolumeWeight,ContinuousLinearMap.comp_apply];ring

/-- In based coordinates the properly normalized Cartesian divergence is
the zoom scale times its original physical value, including at zero scale. -/
theorem proper_zoom_div (J : V → V) (p z : V) (ε : ℝ) (dj : DifferentiableAt ℝ J (p+ε • z)) :
    vectorDiv (fun w=>J (p+ε • w)) z=ε*vectorDiv J (p+ε • z) := by
  let X:=fun w : V=>p+ε • w
  have d : HasFDerivAt X (ε • ContinuousLinearMap.id ℝ V) z:=((hasFDerivAt_id z).const_smul ε).const_add p
  have row (i : Fin 3) : partialD i (fun w=>J (X w) i) z=ε*partialD i (fun w=>J w i) (X z):=by
    have h:=((differentiableAt_pi.mp dj i).hasFDerivAt.comp z d).fderiv
    change fderiv ℝ ((fun w=>J w i) ∘ X) z _=_
    rw [h];simp [partialD,X]
  change (∑ i,partialD i (fun w=>J (X w) i) z)=_
  simp only [row,vectorDiv,Finset.mul_sum,X]

/-- Both finite pressure slopes appear with one power of ε. This germ
records one Cartesian balance and the corresponding conformal balance
for every differentiable time at once, retaining the density drift. -/
def properZoomBalance (F : V → V) (Y D : Generator 1) (p : V) (k L : ℝ) : Prop :=
  ∀ ε : ℝ,∀ᶠ z in 𝓝 (0:V),Y.field (p+ε • z)≠0 →
    let X:=fun w : V=>p+ε • w
    let J:=fun w=>properHorizontalCurrent F Y D (X w)
    let β:=properSpeedRatio F Y D (X z)
    DifferentiableAt ℝ J z ∧ vectorDiv J z=ε*(k+L-3*β) ∧
    ∀ τ : V → ℝ,DifferentiableAt ℝ τ z →
      vectorDiv (fun w=>properVolumeWeight ε τ w • J w) z=
        properVolumeWeight ε τ z*ε*(k+L-3*β-3*fderiv ℝ τ z (J z))

/-- A genuine pressure balance and a locally constant slope and trace
supply the complete scaled Cartesian current germ, with conformal drift. -/
theorem proper_zoom_balance_of_pressure (F : V → V) (Y D : Generator 1) (p : V) (P : V → ℝ) (k L : ℝ)
    (reg : ContDiffAt ℝ 2 F p)
    (push : ∀ᶠ x in 𝓝 p,fderiv ℝ F x (Y.field x)=D.field (F x))
    (bal : pressureBalances (pullMetric F) P p)
    (slope : ∀ᶠ x in 𝓝 p,fderiv ℝ P x (Y.field x)=k) (trace : ∀ᶠ x in 𝓝 p,(pullMetric F x).trace=L) :
    properZoomBalance F Y D p k L := by
  intro ε
  let X:=fun w : V=>p+ε • w
  have dX (z : V) : HasFDerivAt X (ε • ContinuousLinearMap.id ℝ V) z:=((hasFDerivAt_id z).const_smul ε).const_add p
  have near : Tendsto X (𝓝 0) (𝓝 p):=by simpa [X] using (dX 0).continuousAt.tendsto
  filter_upwards [near.eventually (reg.eventually (by norm_num)),near.eventually push,near.eventually (pressure_reads_force bal),
    near.eventually slope,near.eventually trace] with z rz law press read tr
  intro moving
  obtain ⟨dj,div⟩:=proper_current_divergence F Y D (X z) rz law moving
  have j:=dj.comp z (dX z).differentiableAt
  rw [←press.2,read,tr] at div
  have zoom:=(proper_zoom_div (properHorizontalCurrent F Y D) p z ε dj).trans (congrArg (ε*·) div)
  refine ⟨j,zoom,fun τ dt=>?_⟩
  erw [proper_weighted_divergence _ τ ε z j dt,zoom];dsimp only [Function.comp_apply,X];ring

/-- On the two original rulers of an incompressible based frame, one
physical pressure in each direction supplies its scaled longitudinal
balance simultaneously for every zoom. No polar, spectral simplicity
or pressure-rank assumption is needed. -/
theorem paired_physical_zoom_balances {d : V} (f : BasedFrame d) (Y D : Generator 1)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,
      fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∃ P S : V → ℝ,pressureBalances (pullMetric (placed f.chart)) P f.chart.base.coords ∧
      pressureBalances (pullMetric (inverseCoord f.chart)) S f.point ∧
      properZoomBalance (placed f.chart) Y D f.chart.base.coords
        (fderiv ℝ P f.chart.base.coords (Y.field f.chart.base.coords)) (diagonal d).trace ∧
      properZoomBalance (inverseCoord f.chart) D Y f.point
        (fderiv ℝ S f.point (D.field f.point)) (diagonal d).adjugate.trace := by
  obtain ⟨P,S,b,c,h,k⟩:=paired_proper_pressure_constants f.chart f.inc Y D push
  exact ⟨P,S,b,c,proper_zoom_balance_of_pressure _ Y D _ P _ _
    ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)) push b h
    ((based_material_trace_pair f).mono fun z e=>congrArg (fun v : Pair=>v 0) e),
    proper_zoom_balance_of_pressure _ D Y _ S _ _
    ((f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (by decide))
    (inverse_proper_match f.chart Y D push) c k (inverse_fixed_trace f)⟩

end
end Ericksen.Plane.Dilation
