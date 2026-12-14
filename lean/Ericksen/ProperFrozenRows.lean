import Ericksen.ProperBandSchurLimit

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.coordinates_limit Ericksen.Phase.limit_contraction from Ericksen.CylindricalPhase

/-- A bounded row source times the vanishing normalized zoom tends to zero. -/
theorem proper_source_vanishes {U : Set P} {F : ℕ → P → ℝ} {a : ℕ → ℝ} {x : P}
    (h : UniformValues U F) (hx : x∈U) (small : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n=>a n*F n x) atTop (𝓝 0) := by
  obtain ⟨K,_,bd⟩:=h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g:=fun n=>‖a n‖*K) (fun _=>norm_nonneg _) (fun n=>by
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (bd n x hx) (norm_nonneg _))
  simpa using small.norm.mul_const K

/-- Uniform second jets and convergence to a constant matrix make both
first-order coefficient terms in its divergence tend to zero. -/
theorem proper_lower_vanishes {U : Set P} (op : IsOpen U) {A : ℕ → P → Sym} {a : Sym}
    (jets : UniformJets 2 U A) (lim : ∀ x∈U,Tendsto (fun n=>A n x) atTop (𝓝 a)) {x} (hx : x∈U) (j : Fin 2) :
    Tendsto (fun n=>lowerCoeff (A n) x j) atTop (𝓝 0) := by
  have part (i : Fin 2) (l : Fin 3) :
      Tendsto (fun n=>partial₂ i (fun y=>A n y l) x) atTop (𝓝 0):=by
    have d:=derivative_limit_of_jets op (f₀:=fun _=>a l) (jets.map op (ContinuousLinearMap.proj (R:=ℝ) l))
      (fun y hy=>tendsto_pi_nhds.mp (lim y hy) l) hx
    have v:=((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).continuous.continuousAt.tendsto).comp d
    simpa only [fderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.apply_apply] using v
  fin_cases j
  · simpa only [add_zero] using (part 0 0).add (part 1 1)
  · simpa only [add_zero] using (part 0 1).add (part 1 2)

/-- Multiplication by a label-independent constant commutes with both
the phase curl and the full variable-symbol flux divergence. -/
theorem proper_scaled_rows (b : P → P) (A : P → Sym) (c : ℝ) (x : P)
    (df : DifferentiableAt ℝ b x) (da : DifferentiableAt ℝ A x) :
    curl (phaseJac (fun z=>c • b z) x)=c*curl (phaseJac b x) ∧
    fluxDiv A (fun z=>c • b z) x=c*fluxDiv A b x := by
  have jac (i j : Fin 2) : phaseJac (fun z=>c • b z) x i j=c*phaseJac b x i j:=by
    change fderiv ℝ (fun z=>c*b z j) x (basisVector i)=_
    rw [fderiv_const_mul (differentiableAt_pi.mp df j)];rfl
  constructor
  · simp only [curl,jac];ring
  · rw [divergence_reading _ _ da (df.const_smul c),divergence_reading _ _ da df]
    simp only [contraction,jac,Pi.smul_apply,smul_eq_mul];ring

/-- Passing the measured curl and full flux to a C² limit gives the two
homogeneous tests, even when the finite symbols depend on position. -/
theorem proper_row_limit {U : Set P} (op : IsOpen U) {A : ℕ → P → Sym} {a : Sym} {h : ℕ → P → P} {w : P → P}
    (jets : UniformJets 2 U A) (lim : ∀ x∈U,Tendsto (fun n=>A n x) atTop (𝓝 a))
    (cv : C2Converges h w U) {x : P} (hx : x∈U) (dh : ∀ n,DifferentiableAt ℝ (h n) x) (dw : DifferentiableAt ℝ w x)
    (res : Tendsto (fun n=>curl (phaseJac (h n) x)) atTop (𝓝 0))
    (row : Tendsto (fun n=>fluxDiv (A n) (h n) x) atTop (𝓝 0)) :
    curl (phaseJac w x)=0 ∧ contraction a (phaseJac w x)=0 := by
  have jac:=Ericksen.Phase.coordinates_limit (cv.first.tendsto_at hx) dh dw
  have j i:=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp jac i)
  have z i:=proper_lower_vanishes op jets lim hx i
  have val:=tendsto_pi_nhds.mp (cv.value.tendsto_at hx)
  have l:=(Ericksen.Phase.limit_contraction (lim x hx) jac).add (((z 0).mul (val 0)).add ((z 1).mul (val 1)))
  have eq n:=divergence_reading (A n) (h n) ((jets.regular n x hx).differentiableAt (by decide)) (dh n)
  refine ⟨tendsto_nhds_unique ((j 1 0).sub (j 0 1)) res,?_⟩
  simpa only [zero_mul,add_zero] using tendsto_nhds_unique l (row.congr eq)

end
end Ericksen.Plane.Dilation
