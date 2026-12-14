import Ericksen.RulerAngularTransport

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian

/-- Every entry of the source spin in the actual signed material frame at a
radius-normalized mark. The state and generator use reciprocal length weights. -/
theorem physical_spin_entries {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (u : V) {r : ℝ} (pr : 0<r)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f r 0).2.2.1 i) (j k : Fin 3) :
    ∑ i,(u i/r)*connectionForm (fun _=>1) i j k (brackets (dilation r f.state))=
      dotProduct (s.rotation ((radiusRulers f r 0).2.2.1 j)) ((radiusRulers f r 0).2.2.1 k) := by
  let T:=radiusRulers f r
  let F:=inverseProjection ∘ T
  let cur:=radiusGenerator t f.point r
  let mat:=radiusGenerator s f.chart.base.coords r
  have origin : undilate f.point r 0=f.point := by simp [undilate]
  have un : ContDiff ℝ 2 (undilate f.point r) := contDiff_const.add (contDiff_const.smul contDiff_id)
  have mem:=f.chart.mapsTo _ f.chart.hasBase
  have inv : ContDiffAt ℝ 2 (inverseCoord f.chart) (undilate f.point r 0) := by
    rw [origin]; exact (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds mem)).of_le (by decide)
  have smooth : ContDiffAt ℝ 2 F 0 :=
    contDiffAt_const.smul ((inv.comp 0 un.contDiffAt).sub contDiffAt_const)
  have pull : Tendsto (undilate f.point r) (𝓝 0) (𝓝 f.point) := by simpa only [origin] using (un.continuous.continuousAt (x:=0)).tendsto
  have mark:=radius_ruler_mark f pr pos inj
  have laws : ∀ᶠ z in 𝓝 (0:V),spatialLaw (cartesianRate d) T z ∧ gram (T z).2.1 d ∧ gram (T z).2.2.1 (fun _=>1) := by
    filter_upwards [mark.2.2,pull.eventually f.frame,pull.eventually (f.chart.openTarget.mem_nhds mem)] with z h a b
    exact ⟨h,chart_grams f.chart d pos f.axes b a.2.1 a.2.2.1⟩
  have v:=paired_mark_columns f r s t u push.self_of_nhds vel
  have normalized : cur.field 0=∑ i,(u i/r) • (T 0).2.1 i := by
    rw [radius_generator_field _ _ _ pr.ne',origin,v,Finset.smul_sum]
    simp only [smul_smul,div_eq_inv_mul,T]
  have eq:=ruler_spin_entries pos inj T 0 cur mat (fun i=>u i/r) smooth laws (radius_inverse_push f s t pr push) normalized j k
  have markEq : (radiusRulers f r 0).1=dilation r f.state := mark.1
  simpa only [T,markEq,mat,radiusGenerator] using eq

/-- The measured squared angular speed of an actual normalized chart equals
the squared source spin, for every positive normalization radius. -/
theorem normalized_physical_angular_rate {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (u : V) {r : ℝ} (pr : 0<r)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f r 0).2.2.1 i) :
    angularRateSq (dilation r f.state) (fun i=>u i/r)=dot s.spin s.spin := by
  simp only [angularRateSq,physical_spin_entries f pos inj s t u pr push vel,s.rotation_eq_cross]
  exact spin_norm_in_ruler _ (radius_ruler_mark f pr pos inj).2.1.2.2.1 _

/-- Physical spin identity at the original mark, including the case of a
pure translation. The pressure slopes and pitches are unrestricted. -/
theorem physical_angular_rate {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (u : V)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,u i • (radiusRulers f 1 0).2.2.1 i) :
    angularRateSq f.state u=dot s.spin s.spin := by
  have result:=normalized_physical_angular_rate f pos inj s t u zero_lt_one push vel
  simpa [show dilation 1 f.state=f.state by ext i; simp [dilation]] using result

/-- Continuity in the joint state and velocity transports the measured
angular level to every point of the normalized real closure. -/
theorem angular_rate_continuous : Continuous (fun z : Vec 17 × V=>angularRateSq z.1 z.2) := by
  have br : Continuous (fun z : Vec 17 × V=>brackets z.1) := continuous_pi fun j=>
    (continuous_apply (into17 (into15 j))).comp continuous_fst
  exact (continuous_finset_sum _ fun j _=>continuous_finset_sum _ fun k _=>
    (continuous_finset_sum _ fun i _=>((continuous_apply i).comp continuous_snd).mul
      ((connectionForm (fun _=>1) i j k).continuous.comp br)).pow 2).div_const 2

/-- The source-spin level holds on the entire normalized image closure
without compactness, a rank assumption, a nonzero slope, or a limiting frame. -/
theorem closure_physical_angular_rate {d : V} (g : P → BasedFrame d) (u : P → V) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (measure : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i)
    {z : Vec 17 × V} (mem : z∈closure (rotationReading (fun y=>(g y).state) u '' {y|0<y 0})) :
    angularRateSq z.1 z.2=dot s.spin s.spin := by
  apply closure_minimal (t:={a : Vec 17 × V | angularRateSq a.1 a.2=dot s.spin s.spin}) _ (isClosed_eq angular_rate_continuous continuous_const) mem
  rintro _ ⟨y,hy,rfl⟩
  exact normalized_physical_angular_rate (g y) pos inj s t (u y) hy (measure y hy).1 (measure y hy).2

end
end Ericksen.Plane
