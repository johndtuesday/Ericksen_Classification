import Ericksen.PitchedBasedBand
import Ericksen.MeridianFlowInvariance

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The unscaled radius and height derivatives on a based band hold all
the way down to each strictly positive material radius. -/
theorem based_band_derivatives {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {r : ℝ} (pr : 0<r) (j : ℝ) :
    let F := screwStateField d (dot s.spin s.spin)
    HasDerivAt (z j) (r⁻¹ • F 0 (z j r)) r ∧ HasDerivAt (fun a=>z a r) (r⁻¹ • F 1 (z j r)) j := by
  obtain ⟨reg,law⟩ := based_screw_band_jets band pos inj (y:=(![r,j]:P)) pr
  exact meridian_slice_derivatives (fun a : P=>z (a 1) (a 0)) _ pr.ne' (reg.differentiableAt (by decide)) law

/-- Logarithmic radius changes the normalized radial equation to an all-time
autonomous flow through any positive base radius. -/
theorem log_radial_band_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) (F : E → E) (ode : ∀ r,0<r → HasDerivAt z (r⁻¹ • F (z r)) r)
    {a : ℝ} (pa : 0<a) (u : ℝ) :
    HasDerivAt (fun v=>z (a*Real.exp v)) (F (z (a*Real.exp u))) u := by
  have p := mul_pos pa (Real.exp_pos u)
  simpa only [Function.comp_def,smul_smul,mul_inv_cancel₀ p.ne',one_smul] using
    (ode _ p).scomp u ((Real.hasDerivAt_exp u).const_mul a)

/-- One measured value determines the complete band for fixed radial and
axial fields. First follow the zero-height ray in logarithmic radius, then
follow the full axial line at each fixed positive radius. -/
theorem normalized_band_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Z : E → E) (rreg : ContDiff ℝ 1 R) (zreg : ContDiff ℝ 1 Z)
    (x y : ℝ → ℝ → E) {a : ℝ} (pa : 0<a) (same : x 0 a=y 0 a)
    (ode : ∀ f∈({x,y} : Set (ℝ → ℝ → E)),∀ r,0<r → ∀ j,
      HasDerivAt (f j) (r⁻¹ • R (f j r)) r ∧ HasDerivAt (fun t=>f t r) (r⁻¹ • Z (f j r)) j) :
    ∀ r,0<r → ∀ j,x j r=y j r := by
  have dx := ode x (by simp)
  have dy := ode y (by simp)
  have ray := complete_curves_agree R rreg _ _
    (log_radial_band_curve (x 0) R (fun r pr=>(dx r pr 0).1) pa)
    (log_radial_band_curve (y 0) R (fun r pr=>(dy r pr 0).1) pa) (by simpa using same)
  intro r pr
  have start := congrFun ray (Real.log (r/a))
  rw [Real.exp_log (div_pos pr pa),show a*(r/a)=r by field_simp] at start
  have axial := complete_curves_agree (fun v=>r⁻¹ • Z v) (contDiff_const.smul zreg) _ _
    (fun j=>(dx r pr j).2) (fun j=>(dy r pr j).2) start
  exact congrFun axial

/-- The based band is unique on positive radii for the given physical mark,
irrespective of the representatives, signed lifts, or extensions used. -/
theorem based_screw_band_unique {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V}
    {m : PhysicalMeridian s c f.chart.base.coords} {x y} (hx : basedScrewBand f s t m x)
    (hy : basedScrewBand f s t m y) (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ r,0<r → ∀ j,x j r=y j r := by
  let F := screwStateField d (dot s.spin s.spin)
  have reg (i : Fin 2) : ContDiff ℝ 1 (F i) := contDiff_iff_contDiffAt.mpr fun v=>(screw_state_field_analytic d _ i v).contDiffAt
  apply normalized_band_unique (F 0) (F 1) (reg 0) (reg 1) x y m.positive
    (hx.1.self_of_nhds.trans hy.1.self_of_nhds.symm)
  intro z hz r pr j
  rcases hz with eq | eq
  · subst z; exact based_band_derivatives hx pos inj pr j
  · have eq' : z=y := eq; subst z; exact based_band_derivatives hy pos inj pr j

end
end Ericksen.Plane.CylinderModes
