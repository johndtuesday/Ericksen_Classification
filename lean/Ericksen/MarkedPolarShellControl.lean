import Ericksen.PolarFullShellNorm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Uniform linear connection estimates on one lifted hemisphere and its
whole finite similarity tube, with one nonnegative constant. -/
def PoleLinearControl {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧
    (∀ s∈Ioc (0:ℝ) 1,poleEnvelope (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) s≤C*s) ∧
    ∀ y : V,0<Real.cos e*Real.cos (tubeShellLabel ω y).val.1 →
      polePlaneAmplitude (poleDevelopedCartesian g y)*(Real.exp (tubeLogPolar y 1))^2≤C*Real.exp (y 0)

/-- Status of the phase at one physical polar end. The shell law, spectrum
bound, uniform vanishing, and actual symbol subsequences are unconditional
fields. The linear rate is deduced once the stated finite balances hold. -/
structure PoleEndPhaseControl {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop where
  transport : PoleShellAmplitudeLaw g
  bounded : ∃ B>0,∀ z,poleShellReading g z≤B
  vanishing : PoleShellDecay g e
  full_vanishing : PoleFullShellDecay g e
  full_linear_of_balances : PoleFiniteSubsequence g e → ∃ K : ℝ,0≤K ∧ ∀ s∈Ioc (0:ℝ) (1/2),
    poleEnvelope (@poleSideRadius e) (fun z : poleSide e=>poleFullShellReading g z.val) s≤K*s
  symbols : ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) →
    ∃ (σ : ℕ→ℕ) (θ : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),StrictMono σ ∧ Tendsto θ atTop (𝓝 a) ∧
      (∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.2) ∧
      PoleSymbolLimits g (fun n=>Real.sin (z (σ n)).val.1) (fun n=>Real.cos (z (σ n)).val.1) k
  linear_of_balances : PoleFiniteSubsequence g e → PoleLinearControl g e

/-- A single physical development with classified spiral tangents has all
the stated shell, image metric and pole estimates before any record sequence
is chosen. The only extra input for the linear rate is the raw finite
balance subsequence at this end. -/
theorem pole_end_phase_control {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (e : ℝ) (pole : e=0 ∨ e=Real.pi) {h}
    (tangents : ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) → UnitPoleSpiral g h z) :
    PoleEndPhaseControl g e := by
  obtain ⟨B,pB,bd⟩:=pole_shell_uniform_bound pos
  have b:=bd g sc cd ort det spin phys
  have law:=pole_developed_shell_amplitude pos inj g sc cd ort det spin (fun z=>(phys z).1)
  have decay:=pole_uniform_shell_decay g e pole (fun z hz=>pole_spiral_phase_decay g sc cd ort det spin phys pole z hz (tangents z hz))
  let K:=Real.sqrt (5+4*ω^2)
  have pk : 0<K:=Real.sqrt_pos.mpr (by positivity)
  have comparison:=pole_full_shell_bound pos g sc cd ort det spin phys
  have full:=pole_full_shell_decay g e pk b comparison decay
  have linear (finite : PoleFiniteSubsequence g e) : PoleLinearControl g e:=by
    obtain ⟨C,rate⟩:=pole_hemisphere_linear_estimate pos inj g sc cd ort det spin phys e pole (fun z hz=>
      pole_balance_limit_of_spiral g sc cd ort det spin phys e pole z hz (tangents z hz) finite)
    have cap (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :=(rate s hs).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hs.1.le)
    exact ⟨max C 0,le_max_right ..,cap,pole_linear_tube_transport g law e _ (pole_shell_linear_values g e (fun w=>b w.val) cap)⟩
  refine ⟨law,⟨B,pB,b⟩,decay,full,?_,fun z hz=>pole_spiral_symbol_subsequence g sc cd ort det spin phys pole z hz (tangents z hz),linear⟩
  intro finite
  obtain ⟨C,pC,rate,_⟩:=linear finite
  exact ⟨K*C,mul_nonneg pk.le pC,pole_full_shell_linear g e pk.le b comparison rate pC⟩

/-- From the original normalized fully twisting mark, select its nonremovable
end and a realized reciprocal development. On that same branch the actual
unit-shell amplitude vanishes uniformly, the finite transport law is exact,
both physical row symbols have classified limits, and the raw finite
balance obligation implies the uniform linear estimate. -/
theorem marked_polar_shell_control {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d)
    (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y))
    (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y))
      (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧
      realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧
      (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧
      ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U ω (ambientInverseStrip S),
        PoleEndPhaseControl g e := by
  obtain ⟨U,ω,b,ort,S,det,pw,spin,rep,track,e,pole,bad⟩:=marked_angular_obstruction pos inj D Y cy f unit off law twist
  obtain ⟨p,ch,phys,_⟩:=inverse_strip_reciprocal_data pos inj cy U ort S track b f rep
  have dp (i) : 0<(d i)⁻¹:=inv_pos.mpr (pos i)
  have di : Function.Injective (fun i=>(d i)⁻¹):=fun _ _ eq=>inj (inv_injective eq)
  obtain ⟨g⟩:=developed_polar_family dp di (poleSeedBand p Y D 0 cy) q rfl cd U ort det ω spin _ phys
  obtain ⟨h,_,spirals⟩:=unit_shell_spiral_tangents pos inj cd ort det spin track rfl rfl rfl g phys
  exact ⟨U,ω,b,ort,S,e,p,det,pw,spin,rep,track,pole,bad,ch,g,
    pole_end_phase_control dp di g rfl cd ort det spin phys e pole (spirals e pole bad)⟩

end
end Ericksen.Plane.Dilation
