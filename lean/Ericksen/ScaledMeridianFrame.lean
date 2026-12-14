import Ericksen.SimultaneousDilation

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- Simultaneous dilation preserves the signed principal frame and
its specified spatial spectrum at the corresponding current points. -/
def dilationFrame {d : V} (f : BasedFrame d) (s : ℝ) (hs : s≠0) : BasedFrame d where
  chart := dilationChart f.chart s hs
  inc := dilation_incompressible f.chart f.inc s hs
  axes := fun y => f.axes (s • y)
  frame := by
    let c := dilationChart f.chart s hs
    have atBase : s • (c.place c.base).coords=f.point := by
      change s • s⁻¹ • placed f.chart (s • s⁻¹ • f.chart.base.coords)=_
      rw [smul_inv_smul₀ hs,smul_inv_smul₀ hs]; rfl
    have lim : Tendsto (fun y : V => s • y) (𝓝 (c.place c.base).coords) (𝓝 f.point) :=
      atBase ▸ (dilationEquiv s hs).continuous.continuousAt.tendsto
    filter_upwards [lim.eventually f.frame] with y h
    exact ⟨h.1,h.2.1,(dilation_spatial_tensor _ _ _ _).trans h.2.2.1,
      fun i j => (h.2.2.2 i j).comp y (dilationEquiv s hs).contDiff.contDiffAt⟩

/-- The axial rotation field commutes with scalar multiplication. -/
theorem axis_rotation_smul (k s : ℝ) (x : V) : (axisRotation k).field (s • x)=s • (axisRotation k).field x := by
  rw [axis_rotation_field,axis_rotation_field]
  ext i; fin_cases i <;> simp <;> ring

/-- Positive dilation acts on measured radius and signed height by
the same factor. -/
theorem cylindrical_reading_smul {s : ℝ} (hs : 0≤s) (x : V) :
    cylindricalReading (s • x)=s • cylindricalReading x := by
  ext i; fin_cases i
  · change Real.sqrt ((s*x 0)^2+(s*x 1)^2)=s*Real.sqrt ((x 0)^2+(x 1)^2)
    rw [mul_pow,mul_pow,←mul_add,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]
  · rfl

/-- Simultaneously dilating both physical configurations carries a
realized meridian mark with the same angular rate and Euler drift.
The conclusion identifies the whole forward Cartesian representative. -/
theorem simultaneous_meridian_rescaling {d : V} {G : P → P} {k : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (s : ℝ) (hs : 0<s) :
    ∃ n : RealizedMeridianMark d (dilationConjugate s G) k (s⁻¹ • p),n.drift=m.drift ∧
      placed n.frame.chart=dilationConjugate s (placed m.frame.chart) := by
  let f := placed m.frame.chart
  let g := dilationFrame m.frame s hs.ne'
  have base : g.chart.base.coords=s⁻¹ • m.frame.chart.base.coords := rfl
  have mark : g.chart.base.coords=meridianEmbedding (s⁻¹ • p) := by rw [base,m.mark,map_smul]
  have same : placed g.chart=dilationConjugate s f := rfl
  have lim : Tendsto (fun y : V => s • y) (𝓝 g.chart.base.coords) (𝓝 m.frame.chart.base.coords) := by
    rw [base]
    have ct : ContinuousAt (fun y : V => s • y) (s⁻¹ • m.frame.chart.base.coords) := (continuous_const.smul continuous_id).continuousAt
    simpa only [smul_inv_smul₀ hs.ne'] using ct.tendsto
  have ip : Tendsto (fun y : P => s • y) (𝓝 (s⁻¹ • p)) (𝓝 p) := by
    have ct : ContinuousAt (fun y : P => s • y) (s⁻¹ • p) := (continuous_const.smul continuous_id).continuousAt
    simpa only [smul_inv_smul₀ hs.ne'] using ct.tendsto
  let n : RealizedMeridianMark d (dilationConjugate s G) k (s⁻¹ • p) := {
    frame:=g,drift:=m.drift,mark:=mark
    offAxis:=by
      rw [same,dilationConjugate,map_smul,smul_inv_smul₀ hs.ne']
      change 0<(s⁻¹*f (meridianEmbedding p) 0)^2+(s⁻¹*f (meridianEmbedding p) 1)^2
      rw [mul_pow,mul_pow,←mul_add]
      exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hs.ne')) m.offAxis
    rotation:=by
      filter_upwards [lim.eventually m.rotation] with x eq
      rw [same,dilation_conjugate_derivative s hs.ne',dilationConjugate,axis_rotation_smul]
      rw [axis_rotation_smul,map_smul] at eq
      rw [←eq,inv_smul_smul₀ hs.ne']
    dilation:=by
      filter_upwards [lim.eventually m.dilation] with x eq
      rw [same,dilation_conjugate_derivative s hs.ne',dilationConjugate,axis_rotation_smul]
      rw [map_smul] at eq
      have h := congrArg (s⁻¹ • ·) eq
      simpa only [inv_smul_smul₀ hs.ne',smul_add,smul_comm s⁻¹ m.drift] using h
    agreement:=by
      filter_upwards [ip.eventually m.agreement] with q eq
      change G (s • q)=cylindricalReading (f (meridianEmbedding (s • q))) at eq
      change s⁻¹ • G (s • q)=cylindricalReading (s⁻¹ • f (s • meridianEmbedding q))
      rw [cylindrical_reading_smul (inv_pos.mpr hs).le,eq,map_smul] }
  exact ⟨n,rfl,same⟩

end
end Ericksen.Plane
