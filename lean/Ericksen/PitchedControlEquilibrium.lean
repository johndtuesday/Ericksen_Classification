import Ericksen.PitchCartesianPressure

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix Meridian

/-- Polar reading of the complete Cartesian correction, including the
quadratic hoop and axial normal entries. -/
theorem pitch_correction_polar (R T H Z θ z : ℝ) {r : ℝ} (hr : 0<r) :
    pitchStressCorrection R T H Z (cyl r θ z) = BlockStress.conjugate (F3.rotation θ)
      ((1/r) • axialCross R T + (1/r^2) • Matrix.diagonal (![0,H,Z]:V)) := by
  let B : ℝ → BlockStress.Block := fun u => ⟨0,H/u,0,Z/u⟩
  have ht := BlockStress.rotated_tensor B r θ z hr
  have diag : (B (r^2)).mat=(1/r^2) • Matrix.diagonal (![0,H,Z]:V) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,BlockStress.Block.mat,Matrix.diagonal,div_eq_mul_inv,smul_eq_mul,mul_comm]
  have dif : (fun u : ℝ=>(0-H/u)/u)=(fun u=> -H/u^2) := by ext u; simp [div_eq_mul_inv,pow_two,mul_assoc]
  change BlockStress.rotated θ (B (r^2)).mat=cylindricalStress (fun u=>H/u) (fun u=>(0-H/u)/u)
    (fun u=>0/Real.sqrt u) (fun u=>Z/u) _ at ht
  rw [diag,dif] at ht
  simp only [zero_div] at ht
  rw [pitchStressCorrection,axial_cross_in_polar _ _ _ _ hr,←ht]
  simp only [BlockStress.conjugate,BlockStress.rotated,mul_add,add_mul]

/-- On the real material section the two full Cartesian stress differences
are precisely the corrections with the physical pitch coefficients. -/
theorem pitch_control_stress_differences (X Y Z b h θ z : ℝ) {r : ℝ} (hr : 0<r) :
    let Q := BlockStress.conjugate (F3.rotation θ)
    let B := pitchGram X Y Z b (h/r)
    let B₀ := pitchGram X Y Z b 0
    Q B-Q B₀=pitchStressCorrection 0 (h*b) (h^2) 0 (cyl r θ z) ∧
    Q B.adjugate-Q B₀.adjugate=pitchStressCorrection (h*Y*b) (-(h*X*b)) 0 (h^2*X) (cyl r θ z) := by
  intro Q B B₀
  have laws := pitch_stress_increments X Y Z b (h/r)
  have sub (P L : Mat) : Q P-Q L=Q (P-L) := by simp [Q,BlockStress.conjugate,mul_sub,sub_mul]
  constructor
  · rw [pitch_correction_polar _ _ _ _ _ _ hr,sub]
    apply congrArg Q
    rw [show B=_ from laws.1]
    change pitchGram X Y Z b 0+_+_-pitchGram X Y Z b 0=_
    rw [add_assoc,add_sub_cancel_left]
    ext i j; fin_cases i <;> fin_cases j <;> simp [axialCross,Matrix.diagonal,smul_eq_mul] <;> ring
  · rw [pitch_correction_polar _ _ _ _ _ _ hr,sub]
    apply congrArg Q
    rw [show B.adjugate=_ from laws.2]
    change (pitchGram X Y Z b 0).adjugate+_+_-(pitchGram X Y Z b 0).adjugate=_
    rw [add_assoc,add_sub_cancel_left]
    ext i j; fin_cases i <;> fin_cases j <;> simp [axialCross,Matrix.diagonal,smul_eq_mul] <;> ring

/-- The two explicit stress differences are the actual material tensors of
any differentiable Cartesian placements realizing the controls on the same
open sector. This identifies full germs, allowing Cartesian differentiation. -/
theorem pitch_cartesian_stress_germs (f g : V → V) (a κ σ b h : ℝ) {q : V} (hr : 0<q 0)
    (reg : ∀ᶠ x in 𝓝 (F3.source q),DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x)
    (newLaw : f ∘ F3.source =ᶠ[𝓝 q] pitchControl a κ σ b h)
    (oldLaw : g ∘ F3.source =ᶠ[𝓝 q] pitchControl a κ σ b 0) :
    let X := a^2+(a*σ)^2
    let Y := a^2*σ*κ
    ((fun x=>pullMetric f x-pullMetric g x) =ᶠ[𝓝 (F3.source q)] pitchStressCorrection 0 (h*b) (h^2) 0) ∧
      ((fun x=>(pullMetric f x).adjugate-(pullMetric g x).adjugate) =ᶠ[𝓝 (F3.source q)]
        pitchStressCorrection (h*Y*b) (-(h*X*b)) 0 (h^2*X)) := by
  intro X Y
  unfold Filter.EventuallyEq
  rw [←Filter.eventually_and,←F3.source_map_nhds q hr]
  change ∀ᶠ p in 𝓝 q,_
  filter_upwards [(continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr),
    (F3.source_smooth q).continuousAt.tendsto.eventually reg,newLaw.eventuallyEq_nhds,oldLaw.eventuallyEq_nhds] with p hp dr nf og
  have calcGram (F : V → V) (m : ℝ) (df : DifferentiableAt ℝ F (F3.source p))
      (law : F ∘ F3.source =ᶠ[𝓝 p] pitchControl a κ σ b m) :
      pullMetric F (F3.source p)=BlockStress.conjugate (F3.rotation (p 1)) (pitchGram X Y ((a*κ)^2) b (m/p 0)) := by
    rw [pullMetric,chartJac_eq df,cartesian_gram_of_polar_germ hp df law,pitch_control_gram _ _ _ _ _ hp,pitch_block_gram]
    change cylinderAxes (cyl (p 0) (p 1) (p 2))*_*(cylinderAxes (cyl (p 0) (p 1) (p 2))).transpose=_
    rw [cylinder_axes_at_polar hp]; rfl
  simp only [calcGram f h dr.1 nf,calcGram g 0 dr.2 og,zero_div,
    BlockStress.adjugate_conj _ _ (F3.rotation_transpose_mul _)]
  exact pitch_control_stress_differences X Y ((a*κ)^2) b h (p 1) (p 2) hp

/-- The actual finite forward-stress increment in this placement has a
conservative quadratic radial force; the actual adjugate increment has
zero force. The conclusion concerns both material pressure tests. -/
theorem pitch_control_pressure_tests (f g : V → V) (a κ σ b h : ℝ) {q : V} (hr : 0<q 0)
    (reg : ∀ᶠ x in 𝓝 (F3.source q),DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x)
    (newLaw : f ∘ F3.source =ᶠ[𝓝 q] pitchControl a κ σ b h)
    (oldLaw : g ∘ F3.source =ᶠ[𝓝 q] pitchControl a κ σ b 0) :
    ∀ᶠ x in 𝓝 (F3.source q),
      (∀ i,divergence (fun y=>pullMetric f y-pullMetric g y) x i =
        fderiv ℝ (fun y=>h^2/(2*radiusSq y)) x (basisVector i)) ∧
      divergence (fun y=>(pullMetric f y).adjugate-(pullMetric g y).adjugate) x=0 := by
  obtain ⟨c,d⟩ := pitch_cartesian_stress_germs f g a κ σ b h hr reg newLaw oldLaw
  have pos : 0<radiusSq (F3.source q) := by rw [F3.source,BlockStress.radius_cyl]; exact sq_pos_of_pos hr
  have ct : Continuous radiusSq := by unfold radiusSq; fun_prop
  filter_upwards [divergence_germ_congr c,divergence_germ_congr d,ct.continuousAt.eventually (lt_mem_nhds pos)] with x hc hd px
  exact ⟨fun i=>(congrFun hc i).trans (pitch_stress_correction_pressure _ _ _ _ px.ne' i),
    hd.trans (by rw [pitch_stress_correction_divergence _ _ _ _ px.ne']; simp)⟩

end
end Ericksen.Plane.CylinderModes
