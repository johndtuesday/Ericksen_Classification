import Ericksen.InwardPhysicalStripCoordinates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Compatibility

set_option maxHeartbeats 1600000 in
/-- The complete unstable-amplitude conclusion on a fixed physical interval.
Starting from an actual seed and convergence on one ray, construct one unstable
chart and one analytic amplitude satisfying a single homogeneous quadratic axial ODE. -/
theorem inward_physical_amplitude_law {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    (lim : Tendsto (z j) (𝓝[>] 0) (𝓝 o)) :
    ∃ C : IdealTangentChart (actualLocus d G H k l) o,
    let R := chartField C (stateField d G 0)
    let A := fderiv ℝ R 0
    ∃ (U : growingSpace A → idealTangent (actualLocus d G H k l) o)
      (v : ℝ → growingSpace A) (Q : growingSpace A →L[ℝ] growingSpace A →L[ℝ] growingSpace A) (η : ℝ),
      AnalyticAt ℝ U 0 ∧ U 0=0 ∧ fderiv ℝ U 0=(growingSpace A).subtypeL ∧ 0<η ∧
      AnalyticOnNhd ℝ v (Ioo (-η) η) ∧ (∀ w∈Ioo (-η) η,HasDerivAt v (Q (v w) (v w)) w) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,z (j+w) r=chartParam C (U (r • v w)) := by
  have all := inward_seed_realization pos inj pr seed rad ax
  have mem := (actual_locus_closed pos inj G H k l).mem_of_tendsto lim
    (show ∀ᶠ r in 𝓝[>] (0:ℝ),z j r∈actualLocus d G H k l by
      filter_upwards [self_mem_nhdsWithin] with r hr; exact all r hr j)
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  let R := chartField C (stateField d G 0)
  let Z := chartField C (stateField d G 1)
  let A := fderiv ℝ R 0
  have rf := actual_axial_zero_radial pos inj mem slope zf
  obtain ⟨ar,fr,dr,_⟩ := physical_chart_field_laws pos inj C 0 rf
  obtain ⟨az,fz,dz,_⟩ := physical_chart_field_laws pos inj C 1 zf
  have sp : radialSplit A := by
    rw [show A=(physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap from ContinuousLinearMap.ext dr]
    exact fun t => (physical_mixed_tangent_modes pos inj mem block mix rf zf t).2.2
  obtain ⟨U,q,au,mark,tan,aq,back,_,tube⟩ := unstable_chart_with_capture (R:=R) ar fr rfl sp
  have kill : (fderiv ℝ Z 0).comp (fderiv ℝ U 0)=0 := by
    rw [tan]
    apply ContinuousLinearMap.ext
    intro u
    exact (dz u.val).trans ((physical_mixed_tangent_modes pos inj mem block mix rf zf u.val).2.1
      (Or.inr ((dr u.val).symm.trans (sub_eq_zero.mp u.property))))
  obtain ⟨Q,quadratic⟩ := inward_chart_amplitudes au mark aq az fz kill back
  obtain ⟨P,δ,_,ap,edge,dp,_,matchP⟩ := inward_convergent_physical_strip pos inj slope block mix zf pr seed rad ax lim
  let x := fun w r => C.project (z (j+w) r-o)
  obtain ⟨aX,zero,b,bp,data⟩ := inward_physical_strip_coordinates C dp all rad ax ap edge
    (matchP.mono fun r h w hw => (h w hw).1)
  obtain ⟨v,e,ep,av,rep⟩ := inward_analytic_strip_amplitude (x:=x) tube aq aX zero bp
    (data.mono fun r h w hw => ⟨(h w hw).1,(h w hw).2.2.1⟩)
  let η := min b e
  have bsub {w : ℝ} (hw : w∈Ioo (-η) η) := abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_left b e))
  have esub : Ioo (-η) η⊆Ioo (-e) e := fun _ hw => abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_right b e))
  have an := av.mono esub
  refine ⟨C,U,v,Q,η,au,mark,tan,lt_min bp ep,an,quadratic x v _ (fun w hw => (an w hw).continuousAt) ?_ ?_,?_⟩
  · intro w hw
    filter_upwards [Ioo_mem_nhdsGT ep] with r hr
    filter_upwards [isOpen_Ioo.mem_nhds (esub hw)] with i hi
    exact (rep r hr i hi).2
  · intro w hw
    exact data.mono fun r h => (h w (bsub hw)).2.2.2
  · filter_upwards [data,Ioo_mem_nhdsGT ep] with r h hr w hw
    exact (h w (bsub hw)).2.1.symm.trans (congrArg (chartParam C) (rep r hr w (esub hw)).2)

end
end Ericksen.Plane.CylinderModes
