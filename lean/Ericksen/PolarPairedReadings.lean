import Ericksen.PolarPlacedSlice

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Changing the image origin translates the rescaled section by a
constant. Its tangent columns equal those of the moving-point reading. -/
theorem pole_paired_slice_columns {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) (x : P) :
    let t:=polePairedSlice g δ h k o
    let v:=poleTargetSectionAt g δ h k x
    (properOrbitReading c.spatial t x).velocity x=(properOrbitReading c.spatial v x).velocity x ∧
    ∀ i,t.tangent i x=v.tangent i x := by
  intro t v
  let f:=g.frame (poleZoomLabel δ h k (sliceMap x))
  let s:=poleSourceSection δ h
  have mark : physicalPoint s x=f.chart.base.coords:=(pole_source_restores pd h k x).trans (g.mark _).symm
  have ds:=sliceMap.differentiableAt.comp x (planar_area 1 0 x).1
  have df : DifferentiableAt ℝ (placed f.chart) (physicalPoint s x):=mark.symm ▸
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by simp)
  have a:=pole_image_section_data s (placed f.chart) o x pd.ne' ds df
  have b:=pole_image_section_data s (placed f.chart) f.point x pd.ne' ds df
  constructor
  · rw [proper_reading_velocity,proper_reading_velocity]
    change c.spatial.field (physicalPoint t x)=c.spatial.field (physicalPoint v x)
    rw [pole_paired_restores g pd.ne'];apply congrArg;exact (congrArg (placed f.chart) mark.symm).trans b.1.symm
  · intro i
    have eq:=(pole_paired_slice_germ g pd h k o x).fderiv_eq (𝕜:=ℝ)
    exact (DFunLike.congr_fun eq _).trans ((a.2 i).trans (b.2 i).symm)

/-- Squared speed, signed density, metric and connection depend only on the
velocity and tangent columns at the point. -/
theorem pole_section_columns_readings (a b : OrbitSection) (x : P) (vel : a.velocity x=b.velocity x)
    (tan : ∀ i,a.tangent i x=b.tangent i x) :
    a.speed x=b.speed x ∧ a.density x=b.density x ∧ a.metric x=b.metric x ∧ a.connection x=b.connection x := by
  have co : a.connection x=b.connection x:=by
    funext i;simp only [OrbitSection.connection,OrbitSection.mixed,OrbitSection.speed,vel,tan]
  simp only [co,OrbitSection.density,OrbitSection.metric,OrbitSection.gramEntry,OrbitSection.connection,
    OrbitSection.mixed,OrbitSection.speed,vel,tan,and_self]

/-- The two symbols of Stage 14 are functions of the coherent source and
target sections, so their divergences can be differentiated on the lift. -/
theorem pole_paired_symbols {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) :
    poleZoomSymbols g δ h k=fun x=>
      let s:=poleSourceSection δ h
      let t:=polePairedSlice g δ h k o
      let Y:=polarRulerGenerator c.material U
      (properRowSymbol s t Y c.spatial x,properRowSymbol t s c.spatial Y x) := by
  funext x
  obtain ⟨v,j⟩:=pole_paired_slice_columns g pd h k o x
  obtain ⟨speed,dens,metric,_⟩:=pole_section_columns_readings _ _ x v j
  simp only [poleZoomSymbols,properRowSymbol,speed,dens,metric]

/-- The unnormalized developed phase equals the relative connection of the
coherent pair as a function on the entire lifted section. -/
theorem pole_paired_phase {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {δ : ℝ} (pd : 0<δ) (h : ℝ) (k : ℤ) (o : V) :
    poleDevelopedPhase g δ h k=poleSectionPhase (poleSourceSection δ h) (polePairedSlice g δ h k o)
      (polarRulerGenerator c.material U) c.spatial := by
  funext x
  let f:=g.frame (poleZoomLabel δ h k (sliceMap x))
  let s:=poleSourceSection δ h
  let v:=poleImageSection s (placed f.chart) o
  let t:=polePairedSlice g δ h k o
  have data:=(pole_developed_phase_germ g pd h k x o).self_of_nhds
  have eq: t.position =ᶠ[𝓝 x] v.position:=pole_paired_slice_germ g pd h k o x
  have reading : properConnection c.spatial (c.spatial.field o) δ t.position x=
      properConnection c.spatial (c.spatial.field o) δ v.position x:=by
    funext i;simp only [properConnection,properSectionVelocity,dir,eq.self_of_nhds,eq.fderiv_eq (𝕜:=ℝ)]
  rw [data,poleSectionPhase,proper_reading_connection,proper_reading_connection]
  exact congrArg (fun a : P=>a-properConnection _ _ δ s.position x) reading.symm

end
end Ericksen.Plane.Dilation
