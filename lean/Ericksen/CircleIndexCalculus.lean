import Ericksen.DirectorIndexSign

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

/-- A nonzero constant loop has winding zero. -/
theorem circle_index_constant (c : ℂ) (hc : c≠0) : hasCircleIndex (fun _=>c) 0 := by
  refine ⟨continuous_const,fun _=>rfl,fun _=>hc,fun _=>c.arg,continuous_const,fun _=>?_,by simp⟩
  simpa only [circleMap_zero] using Complex.norm_mul_exp_arg_mul_I c

/-- Winding adds under pointwise multiplication of two nonvanishing periodic loops. -/
theorem circle_index_product {f g : ℝ → ℂ} {i j : ℤ}
    (hf : hasCircleIndex f i) (hg : hasCircleIndex g j) :
    hasCircleIndex (fun t=>f t*g t) (i+j) := by
  obtain ⟨cf,pf,nf,A,cA,hA,dA⟩:=hf
  obtain ⟨cg,pg,ng,B,cB,hB,dB⟩:=hg
  refine ⟨cf.mul cg,fun t=>by simp only [pf t,pg t],fun t=>mul_ne_zero (nf t) (ng t),
    fun t=>A t+B t,cA.add cB,fun t=>?_,fun t=>?_⟩
  · rw [norm_mul,←circleMap_zero_mul,hA,hB]
  · simp only [dA,dB,Int.cast_add];ring

/-- Reversing the direction in which a periodic loop is traversed negates its index. -/
theorem circle_index_reverse {f : ℝ → ℂ} {i : ℤ} (h : hasCircleIndex f i) :
    hasCircleIndex (fun t=>f (-t)) (-i) := by
  obtain ⟨cf,pf,nf,A,cA,hA,dA⟩:=h
  have back (t : ℝ) : -(t+2*Real.pi)+2*Real.pi= -t := by ring
  refine ⟨cf.comp continuous_neg,fun t=>by simpa only [back] using (pf (-(t+2*Real.pi))).symm,
    fun t=>nf _,fun t=>A (-t),cA.comp continuous_neg,fun _=>hA _,fun t=>?_⟩
  have d:=dA (-(t+2*Real.pi));rw [back] at d
  rw [Int.cast_neg];linarith only [d]

/-- The square of the unit-circle parametrization has index two. -/
theorem circle_index_square_turn : hasCircleIndex (fun t=>circleMap 0 1 t ^ 2) 2 := by
  have one : hasCircleIndex (circleMap 0 1) 1 := by
    refine ⟨continuous_circleMap _ _,periodic_circleMap _ _,fun _=>circleMap_ne_center one_ne_zero,
      id,continuous_id,by simp,by simp⟩
  simpa [pow_two] using circle_index_product one one

/-- A loop contained in the slit plane has a periodic principal argument and index zero. -/
theorem circle_index_slit {g : ℝ → ℂ} (cg : Continuous g)
    (pg : Function.Periodic g (2*Real.pi)) (slit : ∀ t,g t∈Complex.slitPlane) :
    hasCircleIndex g 0 := by
  refine ⟨cg,pg,fun t=>Complex.slitPlane_ne_zero (slit t),fun t=>(g t).arg,
    continuous_iff_continuousAt.mpr (fun t=>(Complex.continuousAt_arg (slit t)).comp cg.continuousAt),
    fun t=>?_,fun t=>by simp [pg t]⟩
  simpa only [circleMap_zero] using Complex.norm_mul_exp_arg_mul_I (g t)

/-- Two loops have the same given winding if their pointwise quotient has a
single-valued principal argument. The denominator is supplied with its actual lift. -/
theorem circle_index_transfer {f g : ℝ → ℂ} {k : ℤ} (hf : hasCircleIndex f k)
    (cg : Continuous g) (pg : Function.Periodic g (2*Real.pi))
    (slit : ∀ t,g t/f t∈Complex.slitPlane) : hasCircleIndex g k := by
  have nz:=hf.2.2.1
  have hg:=circle_index_slit (cg.div hf.1 nz) (fun t=>by simp only [Pi.div_apply,pg t,hf.2.1 t]) slit
  simpa only [Pi.div_apply,mul_div_cancel₀ _ (nz _),Int.add_zero] using circle_index_product hf hg

end
end Ericksen.Plane.Dilation
