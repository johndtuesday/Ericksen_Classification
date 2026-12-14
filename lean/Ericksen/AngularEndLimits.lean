import Ericksen.MarkedPolarFlatness

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix
local notation "𝕊" => {x : V // dot x x=1}

/-- Approach to a chosen pole with longitude completely unrestricted. -/
def angularEndFilter (e : ℝ) : Filter shellStrip := comap (fun z : shellStrip=>|z.val.1-e|) (𝓝 0)

/-- Every positive-width angular collar contains a lifted label at either pole. -/
theorem angular_end_nonempty {e : ℝ} (pole : e=0 ∨ e=Real.pi) : NeBot (angularEndFilter e) := by
  apply comap_neBot
  intro W hW
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp hW
  obtain ⟨b,close⟩:=pole_has_close_label pole pr
  exact ⟨b,sub (by simpa [Real.dist_eq] using close)⟩

/-- A uniform linear Cartesian trace estimate gives convergence even when longitude diverges. -/
theorem angular_end_tendsto {e C : ℝ} {G : shellStrip → V} {X : V}
    (bound : ∀ z : shellStrip,dist (G z) X≤C*|z.val.1-e|) : Tendsto G (angularEndFilter e) (𝓝 X) := by
  have small : Tendsto (fun z : shellStrip=>|z.val.1-e|) (angularEndFilter e) (𝓝 0):=tendsto_comap
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) bound (by simpa using small.const_mul C)

/-- The material Cartesian limit at a blocked spatial pole lies on the material rotation
axis. This conclusion uses actual charts with the slopes transported along this strip. -/
theorem blocked_material_axis {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cq : D.field q=0) (U : Mat) (ort : U.transpose*U=1)
    (S : C(shellStrip,realizedSphereInverses d D Y)) (track : ∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val)
    (b : shellStrip) {e : ℝ} (pole : e=0 ∨ e=Real.pi) (obs : ¬angularCapSection (inverseSphereProjection d D Y) U ort e S)
    (X : V) (lim : Tendsto (fun z=>materialReading (S z)) (angularEndFilter e) (𝓝 X)) : D.rotation (X-q)=0 := by
  letI := angular_end_nonempty pole
  let f (z : shellStrip):=(S z).property.choose
  have rep (z) : realizesSphereInverse D Y (S z).val (f z):=(S z).property.choose_spec
  obtain ⟨k,pk,low⟩:=blocked_angular_brackets pos inj
  exact bracket_escape_forces_axis pos inj f D Y q X cq (inverseSphereSlopes (S b))
    (Eventually.of_forall fun z=>inverse_strip_slopes pos inj S b z _ (rep z))
    (Eventually.of_forall fun z=>(rep z).2.2) (lim.congr fun z=>material_reading_eq _ (rep z))
    _ tendsto_comap (Eventually.of_forall fun z=>abs_nonneg (z.val.1-e)) pk
    (Eventually.of_forall fun z=>by simpa [mul_comm] using (low D Y U ort S track e pole obs z _ (rep z)).1.le)

/-- Uniform positive-power convergence of the squared radius identifies the squared
radius of the Cartesian limit exactly. -/
theorem angular_end_radius {G : shellStrip → V} {e K η α d : ℝ} (pole : e=0 ∨ e=Real.pi)
    (pη : 0<η) (pa : 0<α) (q X : V) (lim : Tendsto G (angularEndFilter e) (𝓝 X))
    (rate : ∀ z : shellStrip,|z.val.1-e|≤η → |placedRadiusSq id q (G z)-d|≤K*|z.val.1-e|^α) :
    dot (X-q) (X-q)=d := by
  letI := angular_end_nonempty pole
  have small : Tendsto (fun z : shellStrip=>|z.val.1-e|) (angularEndFilter e) (𝓝 0):=tendsto_comap
  have bound:=((Real.continuous_rpow_const pa.le).continuousAt.tendsto.comp small).const_mul K
  have hit : Tendsto (fun z=>placedRadiusSq id q (G z)) (angularEndFilter e) (𝓝 d) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg)
    · filter_upwards [small.eventually (Iio_mem_nhds pη)] with z hz
      exact rate z hz.le
    · simpa [Real.zero_rpow pa.ne'] using bound
  have continuousR : Continuous (placedRadiusSq id q):=by unfold placedRadiusSq dot;fun_prop
  exact tendsto_nhds_unique (continuousR.continuousAt.tendsto.comp lim) hit
end
end Ericksen.Plane.Dilation
