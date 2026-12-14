import Ericksen.AnalyticTrialOrbit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- A local actual radial solution with log-radius time through every
specified actual mark, using the meridian patch about that mark. -/
theorem actual_log_radial_germ {d G H k l x} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (mem : x∈actualLocus d G H k l) (t : ℝ) :
    ∃ f : ℝ → AugmentedIndex → ℝ,f t=x ∧ ∀ᶠ s in 𝓝 t,f s∈actualLocus d G H k l ∧
      HasDerivAt f (stateField d G 0 (f s)) s := by
  obtain ⟨y,X,hy,base,patch⟩ := actual_locus_patch pos inj mem
  let clk := fun s : ℝ => y 0*Real.exp (s-t)
  let path := fun s : ℝ => (![clk s,y 1] : P)
  have dt s : HasDerivAt clk (clk s) s := by
    simpa [clk] using (((hasDerivAt_id s).sub_const t).exp.const_mul (y 0))
  have mark : path t=y := by ext i; fin_cases i <;> simp [path,clk]
  have ct : Continuous path := continuous_pi fun i => by fin_cases i <;> dsimp [path,clk] <;> fun_prop
  refine ⟨X ∘ path,by simpa only [Function.comp_apply,mark] using base,?_⟩
  filter_upwards [(ct.tendsto' _ _ mark).eventually patch] with s q
  have pr : 0<clk s := mul_pos hy (Real.exp_pos _)
  have radial := (meridian_slice_derivatives X (stateField d G) (r:=clk s) (j:=y 1) pr.ne'
    (q.2.1.differentiableAt (by norm_num)) q.2.2).1
  exact ⟨q.1,by simpa only [Function.comp_def,path,smul_smul,mul_inv_cancel₀ pr.ne',one_smul] using radial.scomp s (dt s)⟩

/-- A radial solution on all positive radii stays actual if one of its marks is actual. -/
theorem entire_radial_actual {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {z : ℝ → AugmentedIndex → ℝ} {r : ℝ} (pr : 0<r) (mem : z r∈actualLocus d G H k l)
    (law : ∀ u : ℝ,0<u → HasDerivAt z (u⁻¹ • stateField d G 0 (z u)) u) :
    ∀ u : ℝ,0<u → z u∈actualLocus d G H k l := by
  let g := z ∘ Real.exp
  have ode (t : ℝ) : HasDerivAt g (stateField d G 0 (g t)) t := by
    simpa only [g,Function.comp_apply,smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul] using
      (law _ (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  let S := g ⁻¹' actualLocus d G H k l
  have closed : IsClosed S := (actual_locus_closed pos inj ..).preimage (continuous_iff_continuousAt.mpr (fun t => (ode t).continuousAt))
  have opened : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨a,base,localLaw⟩ := actual_log_radial_germ pos inj ht t
    obtain ⟨K,U,near,lip⟩ := ((physical_field_contDiff d G 0).contDiffAt (x:=g t)).exists_lipschitzOnWith
    have eq := ODE_solution_unique_of_eventually (v:=fun _ => stateField d G 0) (s:=fun _ => U)
      (Eventually.of_forall fun _ => lip) ((Eventually.of_forall ode).and ((ode t).continuousAt.eventually near))
      ((localLaw.mono fun _ h => h.2).and (localLaw.self_of_nhds.2.continuousAt.eventually (base.symm ▸ near))) base.symm
    filter_upwards [eq,localLaw] with y e h
    change g y∈actualLocus d G H k l; rw [e]; exact h.1
  have full := (show IsClopen S from ⟨closed,opened⟩).eq_univ ⟨Real.log r,by simpa [S,g,Real.exp_log pr] using mem⟩
  intro u hu
  have hit : Real.log u∈S := full.symm ▸ mem_univ _
  simpa [S,g,Real.exp_log hu] using hit

/-- If one positive radius on a complete radial trajectory is a zero of
the free radial field, the trajectory is constant on all positive radii. -/
theorem radial_fixed_propagates {d G} {z : ℝ → AugmentedIndex → ℝ} {o : AugmentedIndex → ℝ} {r : ℝ}
    (pr : 0<r) (mark : z r=o) (fixed : stateField d G 0 o=0)
    (law : ∀ u : ℝ,0<u → HasDerivAt z (u⁻¹ • stateField d G 0 (z u)) u) :
    ∀ u : ℝ,0<u → z u=o := by
  let g := z ∘ Real.exp
  have dg (t : ℝ) : HasDerivAt g (stateField d G 0 (g t)) t := by
    simpa only [g,Function.comp_apply,smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul] using
      (law _ (Real.exp_pos t)).scomp t (Real.hasDerivAt_exp t)
  have all := connected_ode_agreement (physical_field_contDiff d G 0) isOpen_univ isPreconnected_univ
    (f:=g) (g:=fun _ => o) (mem_univ (Real.log r)) (by simpa [g,Real.exp_log pr] using mark)
    (fun t _ => dg t) (fun t _ => by simpa only [fixed] using hasDerivAt_const t o)
  intro u hu
  simpa only [g,Function.comp_apply,Real.exp_log hu] using all (mem_univ (Real.log u))

end
end Ericksen.Plane.CylinderModes
