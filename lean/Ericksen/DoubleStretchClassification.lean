import Ericksen.PhysicalDoubleRank
import Ericksen.RepeatedLocalClassification

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes
open scoped ContDiff
noncomputable section

/-- Local constancy of the physical rank test in both Cartesian
developments from a single fixed positive spatial spectrum. Each
development chooses its own alternative. -/
theorem paired_double_open_rank (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    ((∀ᶠ y in 𝓝 (placed c c.base.coords),nonplanarProjector (spatialB c) m s y) ∨
      ∀ᶠ y in 𝓝 (placed c c.base.coords),¬nonplanarProjector (spatialB c) m s y) ∧
    ((∀ᶠ y in 𝓝 c.base.coords,nonplanarProjector (pullMetric (placed c)) m s y) ∨
      ∀ᶠ y in 𝓝 c.base.coords,¬nonplanarProjector (pullMetric (placed c)) m s y) := by
  have ⟨⟨p,cur⟩,⟨q,mat⟩⟩:=paired_simple_line_pressures c inc m s
  have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
  have hy:=c.mapsTo _ c.hasBase
  constructor
  · have met : ∀ᶠ y in 𝓝 (placed c c.base.coords),pullMetric (inverseCoord c) y=(m*s) • (1:Mat)+(m^2-m*s) • simpleLineProjector m s (spatialB c y):=by
      filter_upwards [spec,inverse_gram_strain_germ c inc.1] with y ⟨U,g,h⟩ z
      exact z.trans (adjugate_double_strain ds g h)
    exact physical_double_open_rank ds (mul_pos pm ps) (sq_pos_of_pos pm) (by intro eq;apply ds;apply mul_left_cancel₀ pm.ne';nlinarith only [eq])
      ((c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)) (fun i j=>(strain_entries_smooth c _ hy i j).1.of_le (by decide)) spec met cur
  · exact physical_double_open_rank ds pm ps ds ((c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide))
      (fun i j=>(material_gram_smooth c c.hasBase i j).of_le (by decide)) (material_spectrum_of_current c _ pos spec)
      (Filter.Eventually.of_forall fun z=>reconstruct_line_strain m s ds _) mat

/-- Proposition C.5 at the original mark in both Cartesian spaces, under
physical hypotheses alone. The two fixed unit vectors are chosen separately. -/
theorem physical_double_axes (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    (∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y).mulVec d=m • d) ∧
    (∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d) := by
  obtain ⟨sp,ma⟩:=paired_double_open_rank c inc pm ps ds spec
  have axes:=physical_paired_rank_one_axes c inc pm ps ds spec
  constructor
  · rcases sp with h|h
    · exact axes.1 h.self_of_nhds
    · exact physical_planar_repeated_axis c m s inc pm ps ds spec h
  · rcases ma with h|h
    · exact axes.2 h.self_of_nhds
    · have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
      exact planar_axis_of_spacing ds (physical_material_double_spacing c inc pm ps ds (material_spectrum_of_current c _ pos spec)) h

/-- The physical repeated-stretch branch of the incompressible
classification. With positive constant squared stretches m,m,s, m ≠ s,
the actual placement agrees locally with a listed affine map or F5.
There is no rank, analyticity, or prior fixed-axis hypothesis. -/
theorem double_stretch_classification (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    doubleListed c := by
  obtain ⟨d,unit,axis⟩:=(physical_double_axes c inc pm ps ds spec).2
  have pos (i : Fin 3) : 0<(![m,m,s] : V) i:=by fin_cases i <;> first | exact pm | exact ps
  exact double_listed_of_material_axis inc pm ds unit axis (material_spectrum_of_current c _ pos spec)

end
end Ericksen.Repeated
