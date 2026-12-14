import Ericksen.OppositePoleRemoval
import Ericksen.ScaledMaterialPoleBall

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- On a nonremovable physical cap the bracket grows at least inversely
with angular distance, uniformly in the full real longitude. The constant
w is chosen before the ruler, radius, poles, section and all frames. -/
theorem nonremovable_bracket_growth {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∃ w>0,∀ (c : MaterialCircleBand) (U : Mat) (r e : ℝ) (S : C(shellStrip,AmbientGerm (id : V → V))),
      U.transpose*U=1 → 0<r → (e=0 ∨ e=Real.pi) →
      (∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z)) →
      ¬polarCapExtends d c U r e S → ∀ (z : shellStrip) (f : BasedFrame d),
      f.chart.base.coords=materialShellMark c.sourceCenter U r z → S z∈graph (placed f.chart) univ →
      let s:=|z.val.1-e|; let B:=‖brackets f.state‖
      w≤4*r*s*(1+B) ∧ (s≤w/(8*r) → w/(8*r*s)≤B) := by
  obtain ⟨w,pw,balls⟩:=physical_bracket_scaled_ball pos inj
  refine ⟨w,pw,?_⟩;intro c U r e S ort hr pole phys blocked z f m gr s B
  have ps : 0<s := abs_pos.mpr (sub_ne_zero.mpr (by rcases pole with rfl|rfl;exact z.property.1.1.ne';exact z.property.1.2.ne))
  obtain ⟨k,mk,sl,law,rep⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
  have same:=Germ.coe_eq.mp (gr.2.symm.trans rep.2)
  rw [(phys z).1] at same
  have ak:=material_pair_at_overlap inj c k k (mk ▸ k.chart.hasBase) mk EventuallyEq.rfl
  have af:=material_pair_at_overlap inj c k f (mk ▸ k.chart.hasBase) m same
  have budget : ‖brackets k.state‖=B := congrArg Prod.fst (ak.symm.trans af)
  obtain ⟨F,an,ag,chart⟩:=balls k
  have pb : 0<1+B:=by dsimp [B];positivity
  have force:=polar_ball_match k _ _ (convex_ball _ _).isPreconnected (mem_ball_self (div_pos pw (budget.symm ▸ pb))) F an ag law
  have lead : w≤4*r*s*(1+B) := by
    by_contra! less
    have wide : 2*r*(2*s)≤w/(1+‖brackets k.state‖):=by
      rw [budget];apply (le_div_iff₀ pb).mpr;nlinarith only [less]
    apply blocked (forward_ball_removes_pole c U ort hr pole (by positivity : 0<2*s) wide S (fun t=>(phys t).1) z
      (by change s<2*s;linarith) k mk rep F an ag ?_)
    intro x hx
    obtain ⟨h,b,fw⟩:=chart x hx
    exact ⟨h,b,fw,(polar_ball_slopes k _ _ isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self (div_pos pw (budget.symm ▸ pb))) F ag force
      chart hx h b (fw ▸ EventuallyEq.rfl)).trans sl,Filter.mem_of_superset (isOpen_ball.mem_nhds hx) force⟩
  refine ⟨lead,?_⟩;intro small
  have bound:=(le_div_iff₀ (by positivity : 0<8*r)).mp small
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [lead,bound]

end
end Ericksen.Plane.Dilation
