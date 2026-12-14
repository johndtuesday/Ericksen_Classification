import Ericksen.PrincipalFrameProjectors

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Assemble the two physical ruler hypotheses of B.2 and B.3 from local
principal readings. Tangential multiplicity may be two. The two force
profiles can be read directly on the actual strain and its adjugate. -/
theorem assemble_simple_physical_spectrum {c : Chart} {z : V} (hz : z∈c.target)
    {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ}
    (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z≠0)
    (sd : ∀ i, ContDiffAt ℝ ∞ (d i) (u z)) (sp : ∀ i j k, ContDiffAt ℝ ∞ (fun y=>P i y j k) z)
    (gap : ∀ i : Fin 3, i≠0 → d i (u z)≠d 0 (u z))
    (obs : ∀ᶠ y in 𝓝 z, ∃ Q : Mat,Q.transpose*Q=1 ∧
      BlockStress.conjugate Q (spatialB c y)=diagonal (fun i=>d i (u y)) ∧ ∀ i,P i y=axialTensor 0 1 (Q i))
    (law : ∀ᶠ y in 𝓝 z,(spatialB c y).det=1 ∧
      (spatialB c y).mulVec (invariantGradient u y)=d 0 (u y) • invariantGradient u y ∧
      divergence (spatialB c) y=p (u y) • invariantGradient u y ∧
      divergence (fun x=>(spatialB c x).adjugate) y=q (u y) • invariantGradient u y) :
    simpleNormalSpectralBalance u d P p q z ∧ spectralInverseRuler c u d P z := by
  let n:=increasingLevelNormal u
  obtain ⟨_,_,norm⟩:=regular_gradient_normalization su reg
  have sep (i : Fin 3) (hi : i≠0) : ∀ᶠ y in 𝓝 z,d i (u y)≠d 0 (u y) :=
    (((sd i).continuousAt.sub (sd 0).continuousAt).comp su.continuousAt |>.eventually_ne (sub_ne_zero.mpr (gap i hi))).mono fun _ h=>sub_ne_zero.mp h
  have diag : ∀ᶠ y in 𝓝 z, (∑ i,d i (u y) • P i y)=spatialB c y ∧
      (∑ i,(d i (u y))⁻¹ • P i y)=(spatialB c y).adjugate := by
    filter_upwards [obs,law] with y ⟨Q,o,h,eq⟩ v
    simp only [eq,←frame_dyad_sum]
    exact ⟨(restore_frame_diagonal o h).symm,(restore_frame_diagonal o (reciprocal_principal_frame o h v.1)).symm⟩
  have smooth {f : V→ℝ} (s : ContDiffAt ℝ ∞ f z) : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y :=
    ((s.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ e=>e.differentiableAt (by decide)
  constructor
  · refine ⟨su,reg,?_,?_⟩
    · apply Filter.Eventually.and
      · exact Filter.eventually_all.mpr fun i=>su.continuousAt.tendsto.eventually
          ((((sd i).of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ e=>e.differentiableAt (by decide))
      · exact Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>Filter.eventually_all.mpr fun k=>smooth (sp i j k)
    filter_upwards [obs,law,c.openTarget.mem_nhds hz,sep 1 (by decide),sep 2 (by decide),norm,eventually_eventually_nhds.mpr diag] with y ⟨Q,o,h,eq⟩ v hy g1 g2 unit localEq
    have gap' (i : Fin 3) (hi : i≠0) : d i (u y)≠d 0 (u y) := by fin_cases i <;> trivial
    have act:=simple_principal_indicators o h gap' v.2.1
    have an : (axialTensor 0 1 (Q 0)).mulVec (n y)=n y := by
      have a:=act 0
      rw [if_pos rfl,unit.2.1,mulVec_smul] at a
      ext i; exact mul_left_cancel₀ unit.1.ne' (congrFun a i)
    have sum : (∑ i,P i y)=1 := by
      have e := frame_dyad_sum Q (fun _=>1)
      simp [BlockStress.conjugate,diagonal_one, o] at e
      simpa only [eq] using e.symm
    refine ⟨fun i=>physical_principal_value_positive hy (fun e=>by have f:=(principal_frame_row o h i).1;rw [e] at f;simp [dot] at f)
      (principal_frame_row o h i).2,g1.symm,g2.symm,sum,(eq 0).trans (unit_fixed_dyad unit.2.2 (principal_frame_row o h 0).1 an),
      fun i=>eq i ▸ act i,?_,?_⟩
    · exact (germ_divergence_equal _ _ (localEq.mono fun _ h=>h.1)).trans v.2.2.1
    · exact (germ_divergence_equal _ _ (localEq.mono fun _ h=>h.2)).trans v.2.2.2
  · refine ⟨hz,sp,?_⟩
    filter_upwards [obs,law,diag,c.openTarget.mem_nhds hz] with y ⟨Q,o,_,eq⟩ v e hy
    have J := c.oriented _ (c.inverseMapsTo y hy)
    have det:=v.1
    simp only [spatialB,det_mul,det_transpose] at det
    change 0 < (gradient c.place (inverseCoord c y)).det at J
    change (gradient c.place (inverseCoord c y)).det * (gradient c.place (inverseCoord c y)).det = 1 at det
    have one : (gradient c.place (inverseCoord c y)).det=1 := by nlinarith
    exact ⟨⟨Q,(CylinderModes.gram_unit_matrix Q).mpr (mul_eq_one_comm.mp o),eq⟩,(inverse_metric_at c hy one).trans e.2.symm⟩

end
end Ericksen.Variable
