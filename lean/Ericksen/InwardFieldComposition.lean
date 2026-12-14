import Ericksen.InwardBidirectionalSeries
import Ericksen.InwardMultilinearConvolution

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Finset
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The single-block composition contributes exactly the derivative of the outer field.
All other compositions of a positive order have at least two blocks. -/
theorem inward_radial_composition_terms {R : E → F} {a : FormalMultilinearSeries ℝ E F}
    (ha : HasFPowerSeriesAt R a 0) (v : ℕ → E) {n : ℕ} (hn : 0<n) :
    (a.comp (inwardOrdinarySeries v)).coeff n=fderiv ℝ R 0 (v n)+
      ∑ c : Composition n, if 2≤c.length then a c.length (fun i => v (c.blocksFun i)) else 0 := by
  classical
  let term := fun c : Composition n => a c.length (fun i => v (c.blocksFun i))
  have split (c : Composition n) : term c =
      (if c=Composition.single n hn then fderiv ℝ R 0 (v n) else 0)+
        (if 2≤c.length then term c else 0) := by
    by_cases eq : c=Composition.single n hn
    · subst c
      simp only [if_true,Composition.single_length,show ¬2≤1 by decide,if_false,add_zero,
        ha.fderiv_eq,continuousMultilinearCurryFin1_apply,term]
      congr 1
      funext i
      simp [Composition.single_blocksFun,Fin.snoc_zero]
    · have ne : c.length≠1 := fun he => eq ((Composition.eq_single_iff_length hn).2 he)
      have len := c.length_pos_of_pos hn
      have big : 2≤c.length := by omega
      simp [eq,big]
  calc
    _ = ∑ c : Composition n,term c := by
      simp [FormalMultilinearSeries.coeff,FormalMultilinearSeries.comp,
        FormalMultilinearSeries.compAlongComposition_apply,FormalMultilinearSeries.applyComposition,
        inwardOrdinarySeries,term]
      apply sum_congr rfl
      intro c _
      apply congrArg (a c.length)
      funext i
      change (inwardOrdinarySeries v (c.blocksFun i)) (fun _ => 1) = _
      simp [inwardOrdinarySeries]
    _ = _ := by
      rw [Finset.sum_congr rfl (fun c _ => split c)]
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,term]

/-- For positive radial order the coefficients of an analytic composition have
exactly the linear part and the nonlinear convolution of the archived recurrence. -/
theorem inward_field_composition [CompleteSpace E] [CompleteSpace F]
    {X : ℝ×ℝ → E} {Y : ℝ×ℝ → F} {R : E → F} {a : FormalMultilinearSeries ℝ E F}
    {u : ℕ → ℕ → E} {v : ℕ → ℕ → F} (hx : InwardSlices X u) (hy : InwardSlices Y v)
    (ha : HasFPowerSeriesAt R a 0) (edge : ∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),Y q=R (X q)) {n : ℕ} (hn : 0<n) (k : ℕ) :
    v n k=fderiv ℝ R 0 (u n k)+
      ∑ c : Composition n, if 2≤c.length then
        ∑ d : Fin c.length → Fin (k+1), if ∑ i,(d i).val=k then a c.length (fun i => u (c.blocksFun i) (d i)) else 0
        else 0 := by
  classical
  let L := fderiv ℝ R 0
  let row := inwardScaledRow u
  let nonlinear := fun (c : Composition n) (s : ℝ) =>
    if 2≤c.length then a c.length (fun i => row (c.blocksFun i) s) else 0
  let coeff := fun (c : Composition n) (j : ℕ) => if 2≤c.length then
    ∑ d : Fin c.length → Fin (j+1), if ∑ i,(d i).val=j then a c.length (fun i => u (c.blocksFun i) (d i)) else 0
    else 0
  have rows : inwardScaledRow v n =ᶠ[𝓝 0] fun s => L (row n s)+∑ c, nonlinear c s := by
    filter_upwards [hx.outer,hy.outer,edge,inward_slice_eventually eq] with s xs ys zero law
    let b := inwardOrdinarySeries (fun m => row m s)
    have comp := (show HasFPowerSeriesAt R a (X (0,s)) by rw [zero]; exact ha).comp (f:=fun t => X (t,s)) (inward_power_iff.mp xs)
    have actual : InwardPower (fun t => R (X (t,s))) (a.comp b).coeff := by
      simpa only [InwardPower,zero_add,Function.comp_apply,b,row] using hasFPowerSeriesAt_iff.mp comp
    exact (congrFun (inward_power_unique ys actual law) n).trans (inward_radial_composition_terms ha _ hn)
  have each (c : Composition n) : InwardPower (nonlinear c) (coeff c) := by
    by_cases big : 2≤c.length
    · simpa only [nonlinear,coeff,if_pos big,row] using inward_multilinear_power (a c.length) (fun i => hx.inner (c.blocksFun i))
    · simpa [InwardPower,nonlinear,coeff,big] using (Eventually.of_forall (f:=𝓝 (0:ℝ))
        (fun t : ℝ => (hasSum_zero : HasSum (fun _ : ℕ => (0:F)) 0)))
  have nonlin := inward_power_sum (Finset.univ : Finset (Composition n)) (fun c _ => each c)
  have lin : InwardPower (fun s => L (row n s)) (fun j => L (u n j)) := by
    filter_upwards [hx.inner n] with t ht
    simpa only [map_smul] using L.hasSum ht
  have joined : InwardPower (fun s => L (row n s)+∑ c,nonlinear c s) (fun j => L (u n j)+∑ c,coeff c j) := by
    filter_upwards [lin,nonlin] with t h j
    simpa only [smul_add] using h.add j
  exact congrFun (inward_power_unique (hy.inner n) joined rows) k

end
end Ericksen.Plane.CylinderModes
