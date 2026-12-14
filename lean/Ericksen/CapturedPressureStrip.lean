import Ericksen.PressureRadialJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- A captured strip supplies actual positive-radius states and both measured
velocities along the analytic parametrization at each interior physical label. -/
structure CapturedPressureStrip {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (d : V) (G H k l : ℝ) (o : AugmentedIndex → ℝ) (F : D → AugmentedIndex → ℝ)
    (v : ℝ → D) (I : Set ℝ) : Prop where
  analytic : AnalyticAt ℝ F 0
  mark : F 0=o
  amplitude : AnalyticOnNhd ℝ v I
  actual : ∀ w∈I,∀ᶠ r in 𝓝[>] (0:ℝ),F (r • v w)∈actualLocus d G H k l
  radial : ∀ w∈I,∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt (fun s => F (s • v w)) (r⁻¹ • stateField d G 0 (F (r • v w))) r
  axial : ∀ w∈I,∀ᶠ r in 𝓝[>] (0:ℝ),HasDerivAt (fun t => F (r • v t)) (r⁻¹ • stateField d G 1 (F (r • v w))) w

/-- A measured strip agreeing at positive radii with one analytic parametrization
inherits both ODEs in that parametrization on the open interval of labels. -/
theorem measured_pressure_strip {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ} {F : D → AugmentedIndex → ℝ} {v : ℝ → D}
    {I : Set ℝ} (op : IsOpen I) (an : AnalyticAt ℝ F 0) (mark : F 0=o) (av : AnalyticOnNhd ℝ v I)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j : ℝ}
    (all : ∀ r : ℝ,0<r → ∀ i,z i r∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun w => z w r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (rep : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈I,z (j+w) r=F (r • v w)) :
    CapturedPressureStrip d G H k l o F v I := by
  refine ⟨an,mark,av,?_,?_,?_⟩
  · intro w hw
    filter_upwards [rep,self_mem_nhdsWithin] with r h hr
    exact h w hw ▸ all r hr (j+w)
  · intro w hw
    obtain ⟨δ,dp,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp rep
    filter_upwards [Ioo_mem_nhdsGT dp] with r hr
    have eq : (fun t => F (t • v w)) =ᶠ[𝓝 r] z (j+w) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (sub ht w hw).symm
    rw [←sub hr w hw]
    exact (rad r hr.1 (j+w)).congr_of_eventuallyEq eq
  · intro w hw
    filter_upwards [rep,self_mem_nhdsWithin] with r h hr
    have eq : (fun t => F (r • v t)) =ᶠ[𝓝 w] fun t => z (j+t) r := by
      filter_upwards [op.mem_nhds hw] with t ht; exact (h t ht).symm
    have law := (ax r hr (j+w)).scomp w ((hasDerivAt_id w).const_add j)
    rw [←h w hw]
    exact (show HasDerivAt (fun t => z (j+t) r) _ w from by simpa using law).congr_of_eventuallyEq eq

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ} {F : D → AugmentedIndex → ℝ}
  {v : ℝ → D} {I : Set ℝ}

/-- A scalar state reading on one captured ray as a function of ordinary radius. -/
def pressureRay (F : D → AugmentedIndex → ℝ) (v : D) (g : (AugmentedIndex → ℝ) → ℝ) (r : ℝ) := g (F (r • v))

omit [CompleteSpace D] in
/-- The radial linear coefficient of a measured scalar is its actual differential
on the embedding tangent, including at a singular fixed-data mark. -/
theorem pressure_ray_jet (s : CapturedPressureStrip d G H k l o F v I) (u : D)
    {g : (AugmentedIndex → ℝ) → ℝ} (ag : AnalyticAt ℝ g o) :
    ∃ c : ℝ,PressureRadialJet (pressureRay F u g) (g o) (fderiv ℝ (g ∘ F) 0 u) c := by
  let f := g ∘ F
  have af := ag.comp_of_eq s.analytic s.mark
  have ray : AnalyticAt ℝ (pressureRay F u g) 0 := af.comp_of_eq (f:=fun t : ℝ => t • u)
    (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
  have dr : HasDerivAt (fun t : ℝ => t • u) u 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const u
  have first := af.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 dr (zero_smul _ _).symm
  have h := pressure_radial_jet ray
  refine ⟨deriv (deriv (pressureRay F u g)) 0/2,?_⟩
  rw [show pressureRay F u g 0=g o by simp [pressureRay,s.mark],show deriv (pressureRay F u g) 0=_ from first.deriv] at h
  exact h

/-- On a captured ray the radial Lie reading is the Euler derivative of the
original scalar throughout the sufficiently small positive interval. -/
theorem pressure_radial_lie_jet (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {g : (AugmentedIndex → ℝ) → ℝ} (ag : AnalyticAt ℝ g o) {a b c : ℝ}
    (j : PressureRadialJet (pressureRay F (v w) g) a b c) :
    PressureRadialJet (pressureRay F (v w) (lieReading g (stateField d G 0))) 0 b (2*c) := by
  obtain ⟨_,jet⟩ := pressure_ray_jet s (v w) (lieReading_analytic ag (state_field_analytic d G 0 o))
  have t : Tendsto (fun r : ℝ => r • v w) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).smul_const (v w)).mono_left nhdsWithin_le_nhds
  have tf := (s.mark ▸ s.analytic.continuousAt.tendsto).comp t
  apply pressure_jet_transfer (pressure_jet_euler j) jet.analytic
  filter_upwards [s.radial w hw,tf.eventually ag.eventually_analyticAt,self_mem_nhdsWithin] with r h dG hr
  have der := dG.differentiableAt.hasFDerivAt.comp_hasDerivAt r h
  change r*deriv (pressureRay F (v w) g) r=_
  rw [show deriv (pressureRay F (v w) g) r=_ from der.deriv,map_smul]
  change r*(r⁻¹*_)=_
  rw [←mul_assoc,mul_inv_cancel₀ (show 0<r from hr).ne',one_mul]
  rfl

/-- The quadratic coefficient of the axial Lie reading equals the axial
derivative of the first radial coefficient. Both lower coefficients vanish. -/
theorem pressure_axial_lie_jet (s : CapturedPressureStrip d G H k l o F v I) {w : ℝ} (hw : w∈I)
    {g : (AugmentedIndex → ℝ) → ℝ} (ag : AnalyticAt ℝ g o) :
    PressureRadialJet (pressureRay F (v w) (lieReading g (stateField d G 1))) 0 0
      (fderiv ℝ (g ∘ F) 0 (deriv v w)) := by
  let f := g ∘ F
  have af : AnalyticAt ℝ f 0 := ag.comp_of_eq s.analytic s.mark
  let u := deriv v w
  have line : AnalyticAt ℝ (fun t : ℝ => t • v w) 0 := analyticAt_id.smul analyticAt_const
  have limit : Tendsto (fun t : ℝ => t • v w) (𝓝[>] 0) (𝓝 0) :=
    by simpa using line.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have actual := (s.mark ▸ s.analytic.continuousAt.tendsto).comp limit
  obtain ⟨_,jl⟩ := pressure_ray_jet s (v w) (lieReading_analytic ag (state_field_analytic d G 1 o))
  have an := ((ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp (af.fderiv.comp_of_eq line (zero_smul _ _))
  apply pressure_jet_transfer (show PressureRadialJet (fun r => (r*r)*fderiv ℝ f (r • v w) u) 0 0 _ from
    by simpa only [Function.comp_apply,ContinuousLinearMap.apply_apply,zero_smul] using pressure_jet_quadratic an) jl.analytic
  filter_upwards [s.axial w hw,limit.eventually af.eventually_analyticAt,actual.eventually ag.eventually_analyticAt,self_mem_nhdsWithin] with r ax hr hg hp
  have left := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt w ax
  have right := hr.differentiableAt.hasFDerivAt.comp_hasDerivAt w (((s.amplitude w hw).differentiableAt.hasDerivAt).const_smul r)
  have eq := left.unique (show HasDerivAt (fun t => g (F (r • v t))) _ w from right)
  simp only [map_smul] at eq
  change r⁻¹*_ = r*_ at eq
  change r*r*_ = _
  rw [mul_assoc,←eq,←mul_assoc,mul_inv_cancel₀ (show 0<r from hp).ne',one_mul]
  rfl

end
end Ericksen.Plane.CylinderModes
