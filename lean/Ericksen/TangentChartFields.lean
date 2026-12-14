import Ericksen.IdealTangentChart
import Ericksen.CylinderTangentDerivations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {o : ι → ℝ}

/-- The zero free coordinate returns to the specified mark. -/
theorem tangent_chart_origin (C : IdealTangentChart S o) : C.chart.symm 0=o :=
  C.mark ▸ C.chart.left_inv C.source

/-- The embedding of the free plane into the original ambient coordinates. -/
def chartParam (C : IdealTangentChart S o) (t : idealTangent S o) := C.chart.symm t.val

/-- The chart embedding is analytic and its derivative at zero is inclusion
of the full ideal tangent. -/
theorem chart_param_jet (C : IdealTangentChart S o) :
    AnalyticAt ℝ (chartParam C) 0 ∧ HasFDerivAt (chartParam C) (idealTangent S o).subtypeL 0 := by
  let T := idealTangent S o
  let I := ContinuousLinearEquiv.refl ℝ (ι → ℝ)
  have zero : (0 : ι → ℝ)∈C.chart.target := C.mark ▸ C.chart.map_source C.source
  have inv : HasFDerivAt C.chart.symm (ContinuousLinearMap.id ℝ _) 0 :=
    C.chart.hasFDerivAt_symm (f':=I) zero (by rw [tangent_chart_origin]; exact C.derivative)
  exact ⟨C.inverse.comp (f:=T.subtypeL) (T.subtypeL.analyticAt 0),inv.comp (f:=T.subtypeL) 0 T.subtypeL.hasFDerivAt⟩

/-- Free components of an ambient field on the regular analytic manifold. -/
def chartField (C : IdealTangentChart S o) (V : (ι → ℝ) → (ι → ℝ)) := C.project ∘ V ∘ chartParam C

/-- The free field is analytic at the mark and has the projected ambient
derivative restricted to the ideal tangent. -/
theorem chart_field_jet (C : IdealTangentChart S o) {V : (ι → ℝ) → (ι → ℝ)} (an : AnalyticAt ℝ V o) :
    AnalyticAt ℝ (chartField C V) 0 ∧ ∀ v : idealTangent S o,
      fderiv ℝ (chartField C V) 0 v=C.project (fderiv ℝ V o v.val) := by
  let T := idealTangent S o
  have mark : chartParam C 0=o := tangent_chart_origin C
  have reg : AnalyticAt ℝ V (chartParam C 0) := mark.symm ▸ an
  have jet := chart_param_jet C
  have inner : AnalyticAt ℝ (V ∘ chartParam C) 0 := reg.comp jet.1
  refine ⟨(C.project.analyticAt _).comp (f:=V ∘ chartParam C) (x:=0) inner,?_⟩
  intro v
  unfold chartField
  rw [fderiv_comp (f:=V ∘ chartParam C) 0 C.project.differentiableAt inner.differentiableAt,
    fderiv_comp (f:=chartParam C) 0 reg.differentiableAt jet.2.differentiableAt,
    C.project.fderiv,jet.2.fderiv,mark]; rfl

/-- On nearby actual states the free field gives the full physical
pushforward in flattened coordinates whenever the ambient velocity belongs
to the pointwise ideal tangent. -/
theorem chart_field_actual {V : (ι → ℝ) → (ι → ℝ)} (C : IdealTangentChart S o)
    (vel : ∀ x∈S,V x∈idealTangent S x) :
    ∀ᶠ x in 𝓝[S] o, fderiv ℝ C.chart x (V x)=(chartField C V (C.project (x-o))).val := by
  let T := idealTangent S o
  let P := T.subtypeL.comp C.project
  have agree := eventually_nhdsWithin_iff.mp C.actual
  have germs := (eventually_eventually_nhds.mpr agree).filter_mono (nhdsWithin_le_nhds : 𝓝[S] o≤𝓝 o)
  filter_upwards [germs,C.forward.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (C.chart.open_source.mem_nhds C.source)] with x g ax hx src
  have eq : C.chart =ᶠ[𝓝[S] x] fun y => P (y-o) := eventually_nhdsWithin_iff.mpr g
  have val := eq.self_of_nhdsWithin hx
  change C.chart x=P (x-o) at val
  have dp : HasFDerivAt (fun y => P (y-o)) P x := by
    exact P.hasFDerivAt.comp (f:=fun y => y-o) x ((hasFDerivAt_id x).sub_const o)
  have a : AnalyticAt ℝ (fun y => P (y-o)) x := (P.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have law := tangent_identity (vel x hx) ax a eq
  rw [dp.fderiv] at law
  have back : chartParam C (C.project (x-o))=x := by change C.chart.symm (P (x-o))=x; rw [←val,C.chart.left_inv src]
  change _=P (V (chartParam C (C.project (x-o))))
  rw [back]; exact law

end
end Ericksen.Plane.CylinderModes
