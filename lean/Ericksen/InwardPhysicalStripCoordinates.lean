import Ericksen.InwardAxialStripAmplitude

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

/-- On a smaller fixed physical rectangle, projection of the measured family
satisfies both chart ODEs and the graph reconstructs every actual state. -/
theorem inward_physical_strip_coordinates {d : V} {G H k l : ℝ} {o : AugmentedIndex → ℝ}
    (C : IdealTangentChart (actualLocus d G H k l) o) {z : ℝ → ℝ → AugmentedIndex → ℝ} {j δ : ℝ}
    (dp : 0<δ) (actual : ∀ r : ℝ,0<r → ∀ i,z i r∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {P : ℝ×ℝ → AugmentedIndex → ℝ} (ap : AnalyticAt ℝ P 0) (edge : ∀ w,P (0,w)=o)
    (matchP : ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,z (j+w) r=P (r,w)) :
    let x := fun w r => C.project (z (j+w) r-o)
    let X := fun u => C.project (P u-o)
    AnalyticAt ℝ X 0 ∧ (∀ w,X (0,w)=0) ∧ ∃ b : ℝ,0<b ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-b) b,x w r=X (r,w) ∧ chartParam C (x w r)=z (j+w) r ∧
      HasDerivAt (x w) (r⁻¹ • chartField C (stateField d G 0) (x w r)) r ∧
      HasDerivAt (fun v => x v r) (r⁻¹ • chartField C (stateField d G 1) (x w r)) w := by
  intro x X
  have tp : Tendsto P (𝓝 0) (𝓝 o) := (edge 0) ▸ ap.continuousAt.tendsto
  obtain ⟨b,bp,box⟩ := inward_square_of_germ (tp.eventually (eventually_nhdsWithin_iff.mp (projected_chart_actual (C:=C))))
  let η := min b δ
  refine ⟨(C.project.analyticAt _).comp (ap.sub analyticAt_const),fun w => by simp [X,edge],
    η,lt_min bp dp,?_⟩
  filter_upwards [matchP,Ioo_mem_nhdsGT bp] with r matchR hr w hw
  have same := matchR w (abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_right _ _)))
  have back : chartParam C (x w r)=z (j+w) r := by
    have hb := box r w (by simpa only [abs_of_pos hr.1] using hr.2) ((abs_lt.mpr hw).trans_le (min_le_left _ _))
    simpa only [x,←same] using hb (same ▸ actual r hr.1 (j+w))
  refine ⟨congrArg (fun v => C.project (v-o)) same,back,?_,?_⟩
  · have h := C.project.hasFDerivAt.comp_hasDerivAt r ((rad r hr.1 (j+w)).sub_const o)
    simpa only [chartField,Function.comp_apply,back,map_smul] using h
  · have shift : HasDerivAt (fun v : ℝ => j+v) 1 w := (hasDerivAt_id w).const_add j
    have h := C.project.hasFDerivAt.comp_hasDerivAt w (((ax r hr.1 (j+w)).scomp w shift).sub_const o)
    simpa only [chartField,Function.comp_apply,back,map_smul,one_smul] using h

end
end Ericksen.Plane.CylinderModes
