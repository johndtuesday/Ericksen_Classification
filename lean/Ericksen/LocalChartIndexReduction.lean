import Ericksen.StereoDiskIndexSum

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- Local angular-to-stereographic index comparison at a single physical
zero. The tangent condition is a sphere germ and regularity is at the mark.
No global zero list, hemisphere sum, or other index is an input. -/
def localSphereChartIndexTransport : Prop :=
  ∀ (A : V → V) (x : V) (Q U : Mat) (s : Bool) (k : ℤ),
    dot x x=1 → A x=0 → ContDiffAt ℝ 1 A x →
    (∀ᶠ y in 𝓝 x,dot y y=1 → dot y (A y)=0) →
    Q.transpose*Q=1 → Q.det=1 → regularShellMark 0 Q (Real.pi/2,0)=x →
    U.transpose*U=1 → U.det=1 → 0<stereoHeight s (U.transpose.mulVec x) →
    sphereVelocityIndex A Q (Real.pi/2,0) k → stereoLocalIndex A U s x k

/-- The local change-of-chart implication supplies all hemisphere index
comparisons in the preceding checkpoint, with exact physical zero enumeration. -/
theorem hemisphere_localization_of_chart_transport (transport : localSphereChartIndexTransport) :
    hemisphereIndexLocalization := by
  intro A Z i U reg tan zeros inds o det free s
  have loc (x : V) (hx : x∈hemisphereZeros s U Z) : stereoLocalIndex A U s x (i x) := by
    obtain ⟨mem,side⟩:=Finset.mem_filter.mp hx
    obtain ⟨unit,zero⟩:=(zeros x).mp mem
    obtain ⟨Q,ort,proper,mark,idx⟩:=inds x mem
    exact transport A x Q U s _ unit zero (reg x unit) (Eventually.of_forall tan)
      ort proper mark o det side idx
  have result:=hemisphere_stereo_index_sum A Z U s o (fun x hx=>(reg x hx).continuousAt.continuousWithinAt)
    tan zeros free i loc
  cases s <;> simpa [hemisphereZeros,stereoHeight,poleTurn] using result

/-- Per-zero change of chart suffices for the sphere formula with the
manuscript's equatorial angular local indices. -/
theorem sphere_index_of_local_chart_transport (transport : localSphereChartIndexTransport) : spherePoincareHopf :=
  sphere_index_of_hemisphere_localization (hemisphere_localization_of_chart_transport transport)

/-- Under the regular-sphere director hypotheses, local index transport
alone now supplies the remaining topological input for helicity vanishing. -/
theorem regular_sphere_helicity_of_local_chart_transport (transport : localSphereChartIndexTransport)
    (e : V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x)
    (unit : ∀ x,dot x x=1 → (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∀ x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (move : ∀ x,dot x x=1 → Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (nonpos : ∀ x,dot x x=1 → directorSphereField Y e x=0 →
      dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0) :
    ∀ x,dot x x=1 → directorHelicity e x=0 :=
  regular_sphere_helicity_of_index_formula (sphere_index_of_local_chart_transport transport)
    e Y center an unit bal move nonpos

end
end Ericksen.Plane.Dilation
