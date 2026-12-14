import Ericksen.PhysicalOutwardBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E X Y J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The same C² reading decodes the amplitudes of all labels at all sufficiently
large radii. This permits differentiation within the label interval. -/
theorem decoded_exterior_band {K : Set J} {z : J → ℝ → E} {F : X×Y → E} {R : E → E}
    (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    (lim : uniformRadialLimit K z 0) (ode : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • R (z j r)) r) :
    ∃ (q : E → X×Y) (p : J → X×Y), ContDiffAt ℝ 2 q 0 ∧
      ∀ᶠ r in atTop,∀ j∈K,q (z j r)=stableExteriorRay Q (p j).1 (p j).2 r ∧ F (q (z j r))=z j r := by
  obtain ⟨W,hw,q,smooth,_,_,all⟩ := lift univ univ_mem
  obtain ⟨s,start⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually ((lim W hw).and ode))
  have tail j (hj : j∈K) := lifted_clock_tail (F:=F) (R:=R) (V:=fun u : X×Y => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1))
    (U:=univ) (W:=W) (q:=q) (z:=z j) (s:=s) all (fun t ht => And.intro ((start t ht).1 j hj) ((start t ht).2 j hj))
  have pair j (hj : j∈K) : ∃ p : X×Y,∀ r>Real.exp s,q (z j r)=stableExteriorRay Q p.1 p.2 r := by
    let u := q ∘ z j
    have laws r (hr : r∈Ioi (Real.exp s)) : stableRadiusLaws Q (fun t => (u t).1) (fun t => (u t).2) r := by
      have h := (tail j hj r hr).2.2
      exact ⟨(ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt r h,
        (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt r h⟩
    obtain ⟨p,hp,_⟩ := stable_radius_representation Q isOpen_Ioi isPreconnected_Ioi
      (fun r hr => (Real.exp_pos s).trans hr) (show Real.exp s+1∈Ioi (Real.exp s) from lt_add_one (Real.exp s)) laws
    exact ⟨p,fun r hr => Prod.ext (hp r hr).1 (hp r hr).2⟩
  choose! p hp using pair
  refine ⟨q,p,smooth,(eventually_gt_atTop (Real.exp s)).mono fun r hr j hj => ?_⟩
  exact ⟨hp j hj r hr,(tail j hj r hr).2.1⟩

theorem exterior_slow_reading (Q : X →L[ℝ] X →L[ℝ] Y) (p : X×Y) {r : ℝ} (hr : r≠0) :
    p.1=r • (stableExteriorRay Q p.1 p.2 r).1 := by simp [stableExteriorRay,smul_smul,hr]

theorem exterior_fast_reading (Q : X →L[ℝ] X →L[ℝ] Y) (p : X×Y) {r : ℝ} (hr : r≠0) :
    p.2=r^2 • (stableExteriorRay Q p.1 p.2 r).2-Real.log r • Q p.1 p.1 := by
  simp [stableExteriorRay,smul_smul,hr]

end
end Ericksen.Plane.CylinderModes
