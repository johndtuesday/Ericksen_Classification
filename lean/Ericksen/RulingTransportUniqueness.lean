import Ericksen.AxialRankDrop
import Ericksen.ClockFlowReadings
namespace Ericksen.Repeated
open Set Metric Filter Topology
noncomputable section
variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform signed-time uniqueness for a whole family of homogeneous linear
inequalities. The neighborhood is independent of the test vector or index,
even when admissible indices depend on the initial point. -/
theorem ruling_transport_family {I : Type*} {H : ℝ→Y→I→E} {P : Y→I→Prop} {x : Y} {C : ℝ}
    (rate : ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ i,P z.2 i → ∃ v : E,HasDerivAt (fun t=>H t z.2 i) v z.1 ∧ ‖v‖≤C*‖H z.1 z.2 i‖) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ i,P z.2 i → H 0 z.2 i=0 → H z.1 z.2 i=0 := by
  rw [nhds_prod_eq] at rate
  obtain ⟨T,hT,U,hU,sub⟩:=Filter.mem_prod_iff.mp rate
  obtain ⟨r,hr,small⟩:=Metric.mem_nhds_iff.mp hT
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds 0 hr),
    continuous_snd.continuousAt.preimage_mem_nhds hU] with z ht hy
  intro i admissible initial
  let f (s : ℝ):=H (z.1*s) z.2 i
  have pt (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ∃ v : E,HasDerivAt (fun t=>H t z.2 i) v (z.1*s) ∧ ‖v‖≤C*‖f s‖ := by
    apply sub (a:=(z.1*s,z.2)) (Set.mk_mem_prod (small ?_) hy) i admissible
    change z.1∈ball 0 r at ht
    rw [mem_ball,Real.dist_eq,sub_zero] at ht ⊢
    rw [abs_mul,abs_of_nonneg hs.1];exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans_lt ht
  have der (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt f (deriv f s) s ∧ ‖deriv f s‖≤(|z.1| * C)*‖f s‖ := by
    obtain ⟨v,d,b⟩:=pt s hs
    have df : HasDerivAt f (z.1 • v) s:=by simpa [f,Function.comp_def] using d.scomp s ((hasDerivAt_id s).const_mul z.1)
    rw [df.deriv,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact ⟨df,mul_le_mul_of_nonneg_left b (abs_nonneg _)⟩
  have zero : f 0=0:=by simpa [f] using initial
  have est:=norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=1) (δ:=0) (K:=|z.1| * C) (ε:=0)
    (fun s hs=>(der s hs).1.continuousAt.continuousWithinAt)
    (fun s hs=>(der s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt) (by rw [zero,norm_zero])
    (fun s hs=>by simpa using (der s (Ico_subset_Icc_self hs)).2) 1 (right_mem_Icc.mpr zero_le_one)
  have vanish : f 1=0:=norm_le_zero_iff.mp (by simpa [gronwallBound] using est)
  simpa [f] using vanish

/-- A homogeneous differential inequality with zero initial value forces
vanishing in a two-sided product neighborhood, uniformly in the initial
parameter. The rescaled proof also handles negative and zero time. -/
theorem ruling_transport_zero {H : ℝ→Y→E} {x : Y} {C : ℝ}
    (initial : ∀ᶠ y in 𝓝 x,H 0 y=0)
    (rate : ∀ᶠ z in 𝓝 ((0:ℝ),x),∃ v : E,HasDerivAt (fun t=>H t z.2) v z.1 ∧ ‖v‖≤C*‖H z.1 z.2‖) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),H z.1 z.2=0 := by
  have family:=ruling_transport_family (I:=Unit) (H:=fun t y _=>H t y) (P:=fun _ _=>True)
    (rate.mono fun z hz _ _=>hz)
  filter_upwards [family,continuous_snd.continuousAt.preimage_mem_nhds initial] with z h hi
  exact h () trivial hi

/-- A quantity with vanishing signed-time derivative is equal to its own
zero-time reading on a product neighborhood, including for vector-valued readings. -/
theorem ruling_transport_constant {H : ℝ→Y→E} {x : Y}
    (rate : ∀ᶠ z in 𝓝 ((0:ℝ),x),HasDerivAt (fun t=>H t z.2) 0 z.1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),H z.1 z.2=H 0 z.2 := by
  have h:=ruling_transport_zero (H:=fun t y=>H t y-H 0 y) (C:=0)
    (Eventually.of_forall fun _=>sub_self _) (rate.mono fun z d=>⟨0,d.sub_const _,by simp⟩)
  exact h.mono fun _ a=>sub_eq_zero.mp a

end
end Ericksen.Repeated
