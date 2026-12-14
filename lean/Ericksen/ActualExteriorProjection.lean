import Ericksen.ExteriorAmplitudeClassification

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o : ι → ℝ}

/-- An actual-locus tail in the archived augmented state variables. Membership
and the radial ODE are required only eventually, with a fixed limiting mark. -/
def actualExteriorState (S : Set (ι → ℝ)) (V : (ι → ℝ) → (ι → ℝ)) (o : ι → ℝ) (z : ℝ → (ι → ℝ)) : Prop :=
  Tendsto z atTop (𝓝 o) ∧ (∀ᶠ r in atTop,z r∈S) ∧ ∀ᶠ r in atTop, HasDerivAt z (r⁻¹ • V (z r)) r

def exteriorProjection (C : IdealTangentChart S o) (z : ℝ → (ι → ℝ)) (r : ℝ) :=
  C.project (z r-o)

theorem projected_chart_actual {C : IdealTangentChart S o} :
    ∀ᶠ x in 𝓝[S] o, chartParam C (C.project (x-o))=x := by
  filter_upwards [C.actual,mem_nhdsWithin_of_mem_nhds (C.chart.open_source.mem_nhds C.source)] with x hx src
  change C.chart.symm _=x
  rw [← hx,C.chart.left_inv src]

theorem actual_exterior_projection (C : IdealTangentChart S o) {V : (ι → ℝ) → (ι → ℝ)} {z}
    (h : actualExteriorState S V o z) :
    exteriorFieldGerm (chartField C V) (exteriorProjection C z) ∧
      z =ᶠ[atTop] (fun r => chartParam C (exteriorProjection C z r)) := by
  have lim : Tendsto z atTop (𝓝[S] o) := tendsto_nhdsWithin_iff.mpr ⟨h.1,h.2.1⟩
  have rec := lim.eventually (projected_chart_actual (C:=C))
  have to0 : Tendsto (fun r => z r-o) atTop (𝓝 0) := by simpa using h.1.sub (tendsto_const_nhds (x:=o))
  refine ⟨⟨(C.project.continuous.tendsto' 0 0 (map_zero _)).comp to0,?_⟩,rec.mono fun _ hx => hx.symm⟩
  filter_upwards [h.2.2,rec] with r hr back
  have hd := C.project.hasFDerivAt.comp_hasDerivAt r (hr.sub_const o)
  change HasDerivAt (fun t => C.project (z t-o)) (r⁻¹ • C.project (V (chartParam C (C.project (z r-o))))) r
  rw [back,← map_smul]
  exact hd

/-- Coordinates on the ideal tangent reconstruct uniquely near zero in the containing chart. -/
theorem chartParam_germ_injective (C : IdealTangentChart S o) {v w : ℝ → idealTangent S o}
    (hv : Tendsto v atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (eq : (chartParam C ∘ v) =ᶠ[atTop] (chartParam C ∘ w)) : v =ᶠ[atTop] w := by
  have tgt : (0 : ι → ℝ)∈C.chart.target := C.mark ▸ C.chart.map_source C.source
  have nb := C.chart.open_target.mem_nhds tgt
  have incl := (idealTangent S o).subtypeL.continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [(incl.comp hv).eventually_mem nb,(incl.comp hw).eventually_mem nb,eq] with r h₁ h₂ he
  exact Subtype.ext (C.chart.symm.injOn h₁ h₂ he)
end
end Ericksen.Plane.CylinderModes
