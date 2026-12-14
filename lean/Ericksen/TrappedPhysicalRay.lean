import Ericksen.RebasedClosureMeridian

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility

set_option maxHeartbeats 2200000 in
/-- A single neighborhood captures all forward trapped physical rays. Its
stable normal form implies convergence without an assumed limit of the ray. -/
theorem forward_trapped_physical_ray {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h δ : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h δ) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) :
    ∃ ρ : ℝ,0<ρ ∧ ∀ w : ℝ → AugmentedIndex → ℝ,
      (∀ r : ℝ,1≤r → w r∈actualLocus d G H k l ∧ dist (w r) o≤ρ ∧
        HasDerivAt w (r⁻¹ • stateField d G 0 (w r)) r) → Tendsto w atTop (𝓝 o) := by
  obtain ⟨C⟩ := ideal_tangent_chart_exists _ mem
  let A := (physicalOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  obtain ⟨F,Q,af,base,_,_,lift⟩ := physical_trapped_stable_chart pos inj mem block mix rf zf C
  change trappedRadialLift F (chartField C (stateField d G 0)) (normalVelocity A Q) at lift
  have nl : trappedRadialLift F (chartField C (stateField d G 0))
      (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) := by
    simpa only [show normalVelocity A Q=(fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) from funext (normalVelocity_formula A Q)] using lift
  obtain ⟨W,near,q,_,_,_,capture⟩ := nl univ univ_mem
  let π := fun x => C.project (x-o)
  have pi0 : π o=0 := by simp [π]
  have pic : Continuous π := C.project.continuous.comp (continuous_id.sub continuous_const)
  have good : ∀ᶠ x in 𝓝 o, x∈actualLocus d G H k l → π x∈W ∧ chartParam C (π x)=x := by
    filter_upwards [(pic.tendsto' _ _ pi0).eventually near,eventually_nhdsWithin_iff.mp (projected_chart_actual (C:=C))] with x hx back
    exact fun m => ⟨hx,back m⟩
  obtain ⟨ε,pe,incl⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨ε/2,by positivity,?_⟩
  intro w stay
  let u := π ∘ w
  have chart (r : ℝ) (pr : 1≤r) : u r∈W ∧ chartParam C (u r)=w r :=
    incl (show w r∈ball o ε from lt_of_le_of_lt (stay r pr).2.1 (by linarith)) (stay r pr).1
  have ode (r : ℝ) (pr : 1≤r) : HasDerivAt u (r⁻¹ • chartField C (stateField d G 0) (u r)) r := by
    have hd := C.project.hasFDerivAt.comp_hasDerivAt r ((stay r pr).2.2.sub_const o)
    change HasDerivAt _ (r⁻¹ • C.project (stateField d G 0 (chartParam C (u r)))) r
    rwa [(chart r pr).2,←map_smul]
  have tail := lifted_clock_tail (F:=F) (q:=q) (W:=W) (U:=univ) (R:=chartField C (stateField d G 0)) (V:=fun v => (-v.1,(-2:ℝ) • v.2+Q v.1 v.1)) (s:=0) (z:=u) capture (fun t ht => by
    have p : 1≤Real.exp t := Real.one_le_exp ht
    exact ⟨(chart _ p).1,ode _ p⟩)
  obtain ⟨p,rep⟩ := lifted_tail_amplitudes Q tail
  have back : ∀ᶠ r in atTop,w r=chartParam C (F (stableExteriorRay Q p.1 p.2 r)) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r pr
    exact (chart r pr.le).2.symm.trans (congrArg (chartParam C) (rep r (by rwa [Real.exp_zero])))
  have ori : chartParam C 0=o := by simp [chartParam,tangent_chart_origin]
  have ulim := (base ▸ af.continuousAt.tendsto).comp (stableExteriorRay_tendsto Q p.1 p.2)
  have clim := (chart_param_jet C).1.continuousAt.tendsto.comp ulim
  rw [ori] at clim
  exact clim.congr' (back.mono fun _ h => h.symm)

end
end Ericksen.Plane.CylinderModes
