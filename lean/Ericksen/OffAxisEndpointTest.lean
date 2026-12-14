import Ericksen.MarkedSphereSlopeTransport
import Ericksen.ReciprocalTerminalEscape

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix
open scoped unitInterval NNReal

/-- The compact off-axis circle estimate forces the limiting material
displacement of a family to be axial whenever its fixed positive escape
constant is bounded by bracket norm times a vanishing nonnegative scale.
Only the two force slopes, spectrum and generators must be fixed. -/
theorem bracket_escape_forces_axis {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {A : Type*} {l : Filter A} [NeBot l] (f : A → BasedFrame d)
    (D Y : Generator 1) (q x : V) (cen : D.field q=0)
    (sl : ℝ×ℝ) (constantSlopes : ∀ᶠ t in l,materialSlopePair (f t) D Y=sl)
    (law : ∀ᶠ t in l,∀ᶠ y in 𝓝 (f t).chart.base.coords,
      fderiv ℝ (placed (f t).chart) y (D.field y)=Y.field (placed (f t).chart y))
    (lim : Tendsto (fun t=>(f t).chart.base.coords) l (𝓝 x)) (ε : A → ℝ)
    (small : Tendsto ε l (𝓝 0)) (nn : ∀ᶠ t in l,0≤ε t) {w : ℝ} (pw : 0<w)
    (esc : ∀ᶠ t in l,w≤‖brackets (f t).state‖*ε t) : D.rotation (x-q)=0 := by
  by_contra off
  have openBand : IsOpen {v : V | D.rotation v ≠ 0}:=isOpen_ne_fun D.rotation.continuous continuous_const
  obtain ⟨r,pr,away⟩:=Metric.mem_nhds_iff.mp (openBand.mem_nhds off)
  let c : MaterialCircleBand:=
    { material:=D,spatial:=Y,sourceCenter:=q,source_zero:=cen,
      band:=closedBall (x-q) (r/2),compact_band:=isCompact_closedBall ..,
      off_axis:=fun _ hv=>away (lt_of_le_of_lt hv (half_lt_self pr)),accelerationBound:=0,
      forwardSlope:=sl.1,inverseSlope:=sl.2 }
  obtain ⟨M,_,bound⟩:=uniform_off_axis_physical_marks pos inj c
  have member : ∀ᶠ t in l,(f t).chart.base.coords-q∈c.band:=
    (lim.sub_const q).eventually (Metric.closedBall_mem_nhds _ (half_pos pr))
  have finalBound : ∀ᶠ t in l,w≤M*ε t:=by
    filter_upwards [member,constantSlopes,law,esc,nn] with t ht hs hp big nonneg
    exact big.trans (mul_le_mul_of_nonneg_right (bound _ ht hs hp).le nonneg)
  have zero : w≤M*0:=ge_of_tendsto (small.const_mul M) finalBound
  exact (not_lt_of_ge (by simpa using zero : w≤0)) pw

/-- At a positive time of the closed unit interval there are earlier times
in every neighborhood. Thus preterminal limits here determine actual
values in Hausdorff spaces, including when the missing time equals one. -/
theorem earlier_time_filter {T : I} (pos : 0<T) : NeBot (𝓝[<] T) := by
  exact nhdsWithin_Iio_self_neBot' ⟨0,pos⟩

/-- The escape scale used by both rulers tends to zero from above at T. -/
theorem remaining_length_limit (K : ℝ≥0) (T : I) :
    Tendsto (fun t : I=>(K:ℝ)*((T:ℝ)-t)) (𝓝[<] T) (𝓝 0) := by
  have c : Continuous (fun t : I=>(K:ℝ)*((T:ℝ)-t)):=continuous_const.mul (continuous_const.sub continuous_subtype_val)
  simpa using (c.continuousAt (x:=T)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio T))
end
end Ericksen.Plane.Dilation
