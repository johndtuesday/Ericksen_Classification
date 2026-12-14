import Ericksen.LogShearPressure
import Ericksen.LogShearSpectrum

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
noncomputable section

/-- A regular physical shear with the specified principal spectrum, a
nonzero marked pressure slope and the stated signed ratio. The spatial
principal twists vanish together on a neighborhood. -/
def logShearEndpoint (d : V) (e : ℝ) : Prop :=
  ∃ (s : BasedFrame d) (a σ b : ℝ), 0<a ∧ 0<σ ∧ 0<b ∧ a^2*b=1 ∧ b^2=e ∧
    F3.source (![1,0,0] : V)=s.chart.base.coords ∧ placed s.chart=cartesianLogShear a σ b ∧
    let plus := forceSlope (placed s.chart) (axisRotation 1) s.chart.base.coords
    let minus := forceSlope (inverseCoord s.chart) (axisRotation 1) s.point
    plus≠0 ∧ minus≠0 ∧ -minus/plus=e ∧ (∀ᶠ y in 𝓝 s.point,∀ i,principalTwist s.axes i y=0)

private theorem endpoint_of_block {d : V} {a σ b : ℝ} (inj : Function.Injective d)
    (ha : 0<a) (hs : 0<σ) (hb : 0<b) (vol : a^2*b=1)
    (spec : ∃ W : Mat,W.transpose*W=1 ∧
      let L:=logShearBlock a 1 σ b; L*L.transpose=BlockStress.conjugate W (diagonal d)) :
    logShearEndpoint d (b^2) := by
  let q : V := ![1,0,0]
  have hr : 0<q 0 := zero_lt_one
  obtain ⟨c,mark,cart,_⟩ := log_shear_chart a σ b ha vol hr
  have agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a 1 σ b 0 (fun _ => 0) := by
    rw [cart]; exact Filter.Eventually.of_forall fun z => cartesian_log_shear_polar _ _ _ z
  have hv : a^2*1*b=1 := by simpa using vol
  obtain ⟨W,orth,diag⟩ := spec
  obtain ⟨s,eq⟩ := log_shear_based_frame hr mark ha hv agree inj orth diag
  subst c
  have slopes := marked_log_shear_slopes 1 hr mark ha hv agree
  simp only [one_mul,mul_one] at slopes
  have plus : forceSlope (placed s.chart) (axisRotation 1) s.chart.base.coords≠0 := by
    rw [slopes.1]; positivity
  have listed := listed_log_profile ha (show 1*a^2*b=1 by simpa using vol) hr mark agree
  refine ⟨s,a,σ,b,ha,hs,hb,vol,rfl,mark,cart,plus,?_ ,slopes.2.2 one_ne_zero hs.ne',
    listed_logCylinder_twists_germ s inj listed⟩
  change forceSlope (inverseCoord s.chart) (axisRotation 1) (placed s.chart s.chart.base.coords)≠0
  rw [slopes.2.1]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hb.ne') plus)

/-- Both endpoints of one and the same prescribed positive simple
unit-volume spectrum are attained by actual smooth incompressible
placements. Each witness carries its own oriented spatial principal
frame. No chart, development, pressure or eigenframe is assumed. -/
theorem physical_log_shear_endpoints (d : V) (h0 : 0<d 0) (h01 : d 0<d 1)
    (h12 : d 1<d 2) (vol : d 0*d 1*d 2=1) :
    logShearEndpoint d (d 0) ∧ logShearEndpoint d (d 2) := by
  let x := Real.sqrt (d 0)
  let y := Real.sqrt (d 1)
  let z := Real.sqrt (d 2)
  have h1 := h0.trans h01
  have h2 := h1.trans h12
  have px : 0<x := Real.sqrt_pos.mpr h0
  have py : 0<y := Real.sqrt_pos.mpr h1
  have pz : 0<z := Real.sqrt_pos.mpr h2
  have xy : x<y := Real.sqrt_lt_sqrt h0.le h01
  have yz : y<z := Real.sqrt_lt_sqrt h1.le h12
  have sx : x^2=d 0 := Real.sq_sqrt h0.le
  have sy : y^2=d 1 := Real.sq_sqrt h1.le
  have sz : z^2=d 2 := Real.sq_sqrt h2.le
  have prod : x*y*z=1 := by
    have sq : (x*y*z)^2=1 := by rw [mul_pow,mul_pow,sx,sy,sz,vol]
    nlinarith [mul_pos (mul_pos px py) pz]
  have inj : Function.Injective d := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (h01.ne eq)
    | exact False.elim (h12.ne eq)
    | exact False.elim ((h01.trans h12).ne eq)
    | exact False.elim (h01.ne eq.symm)
    | exact False.elim (h12.ne eq.symm)
    | exact False.elim ((h01.trans h12).ne eq.symm)
  have order : ![x^2,y^2,z^2]=d := by ext i; fin_cases i <;> assumption
  constructor
  · let a := Real.sqrt (y*z)
    have ha : 0<a := Real.sqrt_pos.mpr (mul_pos py pz)
    have scale : a^2=y*z := Real.sq_sqrt (mul_pos py pz).le
    obtain ⟨W,orth,sp⟩ := log_shear_planar_spectrum x ha scale
    have frame := log_shear_cycle_frame orth sp
    rw [order] at frame
    rw [←sx]
    apply endpoint_of_block inj ha (div_pos (sub_pos.mpr yz) ha) px _ frame
    rw [scale]; linear_combination prod
  · let a := Real.sqrt (x*y)
    have ha : 0<a := Real.sqrt_pos.mpr (mul_pos px py)
    have scale : a^2=x*y := Real.sq_sqrt (mul_pos px py).le
    have frame := log_shear_planar_spectrum z ha scale
    rw [order] at frame
    rw [←sz]
    exact endpoint_of_block inj ha (div_pos (sub_pos.mpr xy) ha) pz (by rwa [scale]) frame

end
end Ericksen.Plane.Meridian
