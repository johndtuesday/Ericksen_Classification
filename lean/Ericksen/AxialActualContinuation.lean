import Ericksen.ClosedActualLocus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- At every actual point the physical patch supplies an axial solution
through the prescribed state, with any constant time multiplier. -/
theorem actual_axial_solution_germ {d G H k l x} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (mem : x∈actualLocus d G H k l) (c j : ℝ) :
    ∃ a : ℝ → AugmentedIndex → ℝ,a j=x ∧ ∀ᶠ z in 𝓝 j,
      a z∈actualLocus d G H k l ∧ HasDerivAt a (c • stateField d G 1 (a z)) z := by
  obtain ⟨y,X,hy,base,patch⟩ := actual_locus_patch pos inj mem
  let clk := fun z : ℝ => y 1+(y 0*c)*(z-j)
  let path := fun z : ℝ => (![y 0,clk z] : P)
  have velocity z : HasDerivAt clk (y 0*c) z := by
    simpa [clk] using (((hasDerivAt_id z).sub_const j).const_mul (y 0*c)).const_add (y 1)
  have atj : path j=y := by ext i; fin_cases i <;> simp [path,clk]
  have ct : Continuous path := continuous_pi fun i => by fin_cases i <;> dsimp [path,clk] <;> fun_prop
  refine ⟨X ∘ path,by simpa only [Function.comp_apply,atj] using base,?_⟩
  filter_upwards [(ct.tendsto' _ _ atj).eventually patch] with z h
  have lab := (meridian_slice_derivatives X (stateField d G) (r:=y 0) (j:=clk z) hy.ne'
    (h.2.1.differentiableAt (by norm_num)) h.2.2).2
  refine ⟨h.1,?_⟩
  have eq : (y 0*c)*(y 0)⁻¹=c := by field_simp [hy.ne']
  simpa only [smul_smul,eq,Function.comp_def,path] using lab.scomp z (velocity z)

/-- If a label curve solves the axial equation across the real line, one
actual label suffices for actual membership at every label at that radius. -/
theorem actual_entire_axial_orbit {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {z : ℝ → AugmentedIndex → ℝ} {j c : ℝ} (mark : z j∈actualLocus d G H k l)
    (ode : ∀ t,HasDerivAt z (c • stateField d G 1 (z t)) t) : ∀ t,z t∈actualLocus d G H k l := by
  let S := z ⁻¹' actualLocus d G H k l
  have closed : IsClosed S := (actual_locus_closed pos inj ..).preimage (continuous_iff_continuousAt.mpr (fun t => (ode t).continuousAt))
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨a,base,law⟩ := actual_axial_solution_germ pos inj ht c t
    let F := fun x => c • stateField d G 1 x
    have reg : ContDiff ℝ 1 F := contDiff_const.smul (physical_field_contDiff d G 1)
    obtain ⟨K,U,near,lip⟩ := (reg.contDiffAt (x:=z t)).exists_lipschitzOnWith
    have za := (ode t).continuousAt.eventually near
    have aa := law.self_of_nhds.2.continuousAt.eventually (base.symm ▸ near)
    have eq := ODE_solution_unique_of_eventually (v:=fun _ => F) (s:=fun _ => U)
      (Eventually.of_forall fun _ => lip) ((Eventually.of_forall ode).and za)
      ((law.mono fun _ h => h.2).and aa) base.symm
    filter_upwards [eq,law] with y h mem
    change z y∈actualLocus d G H k l
    rw [h]; exact mem.1
  have all := (show IsClopen S from ⟨closed,op⟩).eq_univ ⟨j,mark⟩
  intro t; exact (show t∈S from all.symm ▸ mem_univ t)

/-- Every moving-label limit is physically realized if the entire axial
equation and just one actually occupied label are given on an exterior tail. -/
theorem actual_moving_limit {d G H k l} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j : ℝ}
    (mem : ∀ᶠ r in atTop,z j r∈actualLocus d G H k l)
    (axial : ∀ᶠ r in atTop,∀ i,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {x} (lim : movingAxialLimit z x) : x∈actualLocus d G H k l := by
  obtain ⟨r,i,far,cv⟩ := lim
  apply (actual_locus_closed pos inj ..).mem_of_tendsto cv
  filter_upwards [far.eventually (mem.and axial)] with n h
  exact actual_entire_axial_orbit pos inj (z:=fun y => z y (r n)) (j:=j) (c:=(r n)⁻¹) h.1 h.2 (i n)

end
end Ericksen.Plane.CylinderModes
