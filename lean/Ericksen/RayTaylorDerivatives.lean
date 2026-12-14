import Ericksen.UniformMixedSymbol
import Mathlib.Analysis.Calculus.Taylor

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Restrict a spatial Fréchet derivative to a line segment inside
an open smoothness region. This includes both endpoints with the
one-sided derivatives of Taylor's theorem. -/
theorem segment_iterated_reading {F : V→V} {U : Set V} (op : IsOpen U) (sf : ContDiffOn ℝ ∞ F U)
    (x v : V) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (inside : x+t • v∈U) (n : ℕ) :
    iteratedDerivWithin n (fun s : ℝ=>F (x+s • v)) (Icc 0 1) t =
      iteratedFDeriv ℝ n F (x+t • v) (fun _=>v) := by
  let L:=ContinuousLinearMap.smulRight (1 : ℝ→L[ℝ]ℝ) v
  let G:=fun y : V=>F (x+y)
  let S:=(fun y : V=>x+y) ⁻¹' U
  have os : IsOpen S := op.preimage (continuous_const.add continuous_id)
  have smooth : ContDiffOn ℝ ∞ G S := sf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h=>h)
  have ot : IsOpen (L ⁻¹' S) := os.preimage L.continuous
  have mem : L t∈S := inside
  have sg := smooth.contDiffAt (os.mem_nhds mem)
  have line : ContDiffAt ℝ ∞ (G ∘ L) t := sg.comp _ L.contDiff.contDiffAt
  have h:=L.iteratedFDerivWithin_comp_right smooth os.uniqueDiffOn ot.uniqueDiffOn mem (i:=n) (WithTop.coe_le_coe.mpr (show (_ : ℕ∞) ≤ ⊤ from le_top))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ot.uniqueDiffOn (line.of_le (WithTop.coe_le_coe.mpr (show (_ : ℕ∞) ≤ ⊤ from le_top))) mem,
    iteratedFDerivWithin_eq_iteratedFDeriv os.uniqueDiffOn (sg.of_le (WithTop.coe_le_coe.mpr (show (_ : ℕ∞) ≤ ⊤ from le_top))) mem] at h
  change iteratedFDerivWithin ℝ n (G ∘ L) (Icc 0 1) t (fun _=>1)=_
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num)) (line.of_le (WithTop.coe_le_coe.mpr (show (_ : ℕ∞) ≤ ⊤ from le_top))) ht,h]
  simp [G,L,iteratedFDeriv_comp_add_left]

/-- The Taylor polynomial along the segment is the diagonal evaluation
of the spatial Taylor tensors at its initial point. -/
theorem segment_taylor_sum {F : V→V} {U : Set V} (op : IsOpen U) (sf : ContDiffOn ℝ ∞ F U)
    {x : V} (hx : x∈U) (v : V) (n : ℕ) :
    taylorWithinEval (fun t : ℝ=>F (x+t • v)) n (Icc 0 1) 0 1 =
      ∑ i∈Finset.range (n+1),((i.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ i F x fun _=>v) := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl;intro i _
  rw [segment_iterated_reading op sf x v (left_mem_Icc.mpr (by norm_num)) (by simpa using hx)]
  simp

/-- A factorial estimate on all spatial derivatives bounds the remainder
along any segment in the interior ball. The explicit loss n+1 comes from
the vector-valued mean-value remainder. -/
theorem factorial_segment_remainder {F : V→V} {x v : V} {r C A : ℝ} (hv : ‖v‖<r)
    (sf : ContDiffOn ℝ ∞ F (Metric.ball x r))
    (est : ∀ z∈Metric.ball x r,∀ n : ℕ,‖iteratedFDeriv ℝ n F z‖ ≤ C*(n.factorial:ℝ)*A^n) (n : ℕ) :
    ‖F (x+v) - ∑ i∈Finset.range (n+1),((i.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ i F x fun _=>v)‖ ≤
      C*(n+1 : ℕ)*(A*‖v‖)^(n+1) := by
  let path:=fun t : ℝ=>x+t • v
  have inball (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : path t∈Metric.ball x r := by
    change dist (x+t • v) x<r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have smooth : ContDiff ℝ ∞ path := contDiff_const.add (contDiff_id.smul contDiff_const)
  let N:=n+1
  have reading (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖iteratedDerivWithin N (F ∘ path) (Icc 0 1) t‖ ≤
      C*(N.factorial:ℝ)*A^N*‖v‖^N := by
    change ‖iteratedDerivWithin N (fun t : ℝ=>F (x+t • v)) (Icc 0 1) t‖ ≤ _
    rw [segment_iterated_reading Metric.isOpen_ball sf x v ht (inball t ht)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ N F (path t)‖*∏ _ : Fin N,‖v‖ :=
        (iteratedFDeriv ℝ N F (path t)).le_opNorm _
      _ ≤ _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; gcongr; exact est _ (inball t ht) _
  have h:=taylor_mean_remainder_bound (a:=0) (b:=1) (x:=1) (n:=n) (by norm_num)
    ((sf.comp smooth.contDiffOn inball).of_le (WithTop.coe_le_coe.mpr (show (_ : ℕ∞) ≤ ⊤ from le_top))) (right_mem_Icc.mpr (by norm_num)) reading
  change ‖F (x+(1:ℝ) • v)-taylorWithinEval (fun t : ℝ=>F (x+t • v)) n _ 0 1‖≤_ at h
  rw [one_smul,segment_taylor_sum Metric.isOpen_ball sf (Metric.mem_ball_self ((norm_nonneg v).trans_lt hv))] at h
  apply h.trans_eq
  simp only [N,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sub_zero,one_pow,mul_one,mul_pow]
  field_simp
  ring

end
end Ericksen.Variable
