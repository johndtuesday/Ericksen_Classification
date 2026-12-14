import Ericksen.AnalyticVanishingRows

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

/-- Analytic coordinates at a possibly singular set. Nearby actual states lie
in the tangent plane; the free-coordinate projection is linear on that set. -/
structure IdealTangentChart (S : Set (ι → ℝ)) (o : ι → ℝ) where
  chart : PartialHomeomorph (ι → ℝ) (ι → ℝ)
  project : (ι → ℝ) →L[ℝ] idealTangent S o
  retract : ∀ v : idealTangent S o,project v.val=v
  source : o∈chart.source
  mark : chart o=0
  forward : AnalyticAt ℝ chart o
  inverse : AnalyticAt ℝ chart.symm 0
  derivative : HasFDerivAt chart (ContinuousLinearMap.id ℝ _) o
  actual : ∀ᶠ x in 𝓝[S] o,chart x=(project (x-o)).val

/-- An arbitrary subset of a finite-dimensional real coordinate space is locally
contained at each of its points in a regular analytic manifold tangent to its
analytic ideal tangent. The chart has identity derivative at the base. -/
theorem ideal_tangent_chart_exists (S : Set (ι → ℝ)) {o} (mem : o∈S) : Nonempty (IdealTangentChart S o) := by
  classical
  let E := ι → ℝ
  let T := idealTangent S o
  obtain ⟨L,left⟩ := T.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let Q := L.toContinuousLinearMap
  let P : E →L[ℝ] E := T.subtypeL.comp Q
  have back (v : T) : Q v.val=v := LinearMap.congr_fun left v
  let I := ContinuousLinearEquiv.refl ℝ E
  let N : E →L[ℝ] E := ContinuousLinearMap.id ℝ E-P
  obtain ⟨g,ag,zero,dg⟩ := realize_normal_differential S o N (by
    intro v hv; change v-(Q v).val=0; exact sub_eq_zero.mpr (congrArg Subtype.val (back ⟨v,hv⟩)).symm)
  let F := fun x => P (x-o)+g x
  have base : F o=0 := by simp [F,zero.self_of_nhdsWithin mem]
  have ap : AnalyticAt ℝ (fun x => P (x-o)) o := P.analyticAt _ |>.comp (analyticAt_id.sub analyticAt_const)
  have an : AnalyticAt ℝ F o := ap.add ag
  have dp : HasFDerivAt (fun x => P (x-o)) P o := by
    exact (P.hasFDerivAt (x:=o-o)).comp (f:=fun x : E => x-o) o ((hasFDerivAt_id o).sub_const o)
  have eq : P+N=(I : E →L[ℝ] E) := by change P+(ContinuousLinearMap.id ℝ E-P)=_; abel
  have jet : HasFDerivAt F (I : E →L[ℝ] E) o := eq ▸ dp.add dg
  have strict : HasStrictFDerivAt F (I : E →L[ℝ] E) o := jet.fderiv ▸ an.hasStrictFDerivAt
  let e := strict.toPartialHomeomorph F
  have src : o∈e.source := strict.mem_toPartialHomeomorph_source
  have inv : AnalyticAt ℝ e.symm (F o) := e.analyticAt_symm' src an jet.fderiv
  exact ⟨⟨e,Q,back,src,base,an,base ▸ inv,jet,zero.mono (fun x h => by change P (x-o)+g x=_; rw [h,add_zero]; rfl)⟩⟩

/-- In the inverse chart the physical germ is contained in the parametrized
analytic manifold through the base, with parameter in the ideal tangent. -/
theorem chart_contains_actual_germ {S : Set (ι → ℝ)} {o} (C : IdealTangentChart S o) :
    ∀ᶠ x in 𝓝[S] o, ∃ v : idealTangent S o, v.val∈C.chart.target ∧ C.chart.symm v.val=x := by
  filter_upwards [C.actual,mem_nhdsWithin_of_mem_nhds (C.chart.open_source.mem_nhds C.source)] with x val hx
  refine ⟨C.project (x-o),val ▸ C.chart.map_source hx,?_⟩
  rw [←val,C.chart.left_inv hx]

end
end Ericksen.Plane.CylinderModes
