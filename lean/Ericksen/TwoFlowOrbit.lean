import Ericksen.CompactFlowGerms

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R Z : E → E}

/-- The independent velocities make the actual composition of the two
time maps a C¹ rank-two parametrization through the starting point. -/
theorem two_flow_immersion (P : CompleteFlowGerms K R) (Q : CompleteFlowGerms K Z) (x : K)
    (ind : LinearIndependent ℝ ![R x.val,Z x.val]) :
    let F := fun u : OrbitPlane => P.flow (u 0,Q.flow (u 1,x.val))
    F 0 = x.val ∧ ContDiffAt ℝ 1 F 0 ∧ Function.Injective (fderiv ℝ F 0) := by
  let F := fun u : OrbitPlane => P.flow (u 0,Q.flow (u 1,x.val))
  have p0 (z : K) : P.flow (0,z.val) = z.val := (P.zero _ z.property).self_of_nhds
  have q0 : Q.flow (0,x.val) = x.val := (Q.zero _ x.property).self_of_nhds
  have sq : ContDiffAt ℝ 1 (fun u : OrbitPlane => Q.flow (u 1,x.val)) 0 :=
    ((Q.smooth 0 _ x.property).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp 0
      ((contDiff_apply (𝕜:=ℝ) (E:=ℝ) (1 : Fin 2)).contDiffAt.prodMk contDiffAt_const)
  have pc : ContDiffAt ℝ 1 P.flow (0,Q.flow (0,x.val)) := by
    rw [q0]; exact (P.smooth 0 _ x.property).of_le (by norm_num)
  have smooth : ContDiffAt ℝ 1 F 0 := pc.comp 0
    ((contDiff_apply (𝕜:=ℝ) (E:=ℝ) (0 : Fin 2)).contDiffAt.prodMk sq)
  have axis (i : Fin 2) : HasDerivAt (fun t : ℝ => F (t • chartBasis i)) (fderiv ℝ F 0 (chartBasis i)) 0 := by
    have line := (hasDerivAt_id (0:ℝ)).smul_const (chartBasis i)
    simpa using (smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have a0 : fderiv ℝ F 0 (chartBasis 0) = R x.val := by
    apply (axis 0).unique
    have hp := (P.ode 0 _ x.property).self_of_nhds
    rw [p0 x] at hp
    convert hp using 1
    ext t
    simp [F,chartBasis,Pi.basisFun_apply,q0]
  have a1 : fderiv ℝ F 0 (chartBasis 1) = Z x.val := by
    apply (axis 1).unique
    have hq := (Q.ode 0 _ x.property).self_of_nhds
    rw [q0] at hq
    convert hq using 1
    ext t
    simpa [F,chartBasis,Pi.basisFun_apply] using p0 ⟨Q.flow (t,x.val),Q.inside t x.property⟩
  refine ⟨by simp [q0,p0],smooth,?_⟩
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ F 0).toLinearMap)).mp
  apply le_antisymm _ bot_le
  intro v hv
  change fderiv ℝ F 0 v = 0 at hv
  have decomp : v 0 • chartBasis 0 + v 1 • chartBasis 1 = v := by
    ext i; fin_cases i <;> simp [chartBasis,Pi.basisFun_apply]
  have h : ∑ i : Fin 2, v i • ![R x.val,Z x.val] i = 0 := by
    simpa [Fin.sum_univ_two,map_add,map_smul,a0,a1] using (congrArg (fderiv ℝ F 0) decomp).trans hv
  exact funext ((Fintype.linearIndependent_iff.mp ind) v h)

theorem two_flow_chart_in_orbit (P : CompleteFlowGerms K R) (Q : CompleteFlowGerms K Z) (x : K) (u : OrbitPlane) :
    ∃ g : twoFlowGroup P Q, P.flow (u 0,Q.flow (u 1,x.val)) = (g • x).val := by
  let g : twoFlowGroup P Q := ⟨flowTimePerm P (u 0),Subgroup.subset_closure (Or.inl ⟨_,rfl⟩)⟩
  let h : twoFlowGroup P Q := ⟨flowTimePerm Q (u 1),Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)⟩
  exact ⟨g*h,rfl⟩

/-- The subgroup orbit itself is preserved by each generating time map. -/
theorem two_flow_orbit_invariance (P : CompleteFlowGerms K R) (Q : CompleteFlowGerms K Z) (a : K) (t : ℝ) :
    let S := Subtype.val '' MulAction.orbit (twoFlowGroup P Q) a
    MapsTo (fun y => P.flow (t,y)) S S ∧ MapsTo (fun y => Q.flow (t,y)) S S := by
  have preserves (g : twoFlowGroup P Q) (y : K) (hy : y ∈ MulAction.orbit (twoFlowGroup P Q) a) :=
    MulAction.mem_orbit_of_mem_orbit g hy
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    let g : twoFlowGroup P Q := ⟨flowTimePerm P t,Subgroup.subset_closure (Or.inl ⟨_,rfl⟩)⟩
    exact ⟨g • y,preserves g y hy,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    let g : twoFlowGroup P Q := ⟨flowTimePerm Q t,Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)⟩
    exact ⟨g • y,preserves g y hy,rfl⟩

end
end Ericksen.Plane
