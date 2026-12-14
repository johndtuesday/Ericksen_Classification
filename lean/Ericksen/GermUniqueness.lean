import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Ericksen.RealRank
noncomputable section
open Set Filter Topology
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A spatial first-order system whose RHS is locally Lipschitz in its discrepancy
and is zero at zero has a zero germ from a single zero initial value. The proof
uses the same Lipschitz neighborhood on all short Cartesian segments. -/
theorem homogeneous_germ (P : Set V) (y : V) (nearP : P ∈ 𝓝 y) (Z : V → H)
    (G : (V × V) × H → H) (initial : Z y = 0)
    (dz : ∀ z ∈ P, DifferentiableAt ℝ Z z)
    (law : ∀ z ∈ P, ∀ w, fderiv ℝ Z z w = G ((z,w),Z z))
    (zero : ∀ z ∈ P, ∀ w, G ((z,w),0) = 0)
    (reg : ContDiffAt ℝ 1 G ((y,0),0)) : ∀ᶠ z in 𝓝 y, Z z = 0 := by
  obtain ⟨K,N,nh,lip⟩ := reg.exists_lipschitzOnWith
  have hz := (dz y (mem_of_mem_nhds nearP)).continuousAt
  have c1 : ContinuousAt (fun q : V × V => (q,Z q.1)) (y,0) :=
    continuousAt_id.prodMk (hz.comp continuousAt_fst)
  have c0 : ContinuousAt (fun q : V × V => (q,(0 : H))) (y,0) :=
    continuousAt_id.prodMk continuousAt_const
  have loc : ∀ᶠ q : V × V in 𝓝 (y,0), q.1 ∈ P ∧ (q,Z q.1) ∈ N ∧ (q,(0 : H)) ∈ N := by
    have p : ∀ᶠ q : V × V in 𝓝 (y,0), q.1 ∈ P := continuousAt_fst.preimage_mem_nhds nearP
    filter_upwards [p,c1.preimage_mem_nhds (by simpa [initial] using nh),c0.preimage_mem_nhds nh]
      with q hq h1 h0 using ⟨hq,h1,h0⟩
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp loc
  filter_upwards [Metric.ball_mem_nhds y pos] with z hdist
  let w := z-y
  let line := fun t : ℝ => y+t • w
  have small : ‖w‖ < ε := by simpa [w,Metric.mem_ball,dist_eq_norm] using hdist
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (line t,w) ∈ Metric.ball (y,0) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    refine ⟨?_,small⟩
    rw [dist_eq_norm,show line t-y = t • w by simp [line],norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt small
  have pt (t) (ht : t ∈ Icc (0:ℝ) 1) := ball (inside t ht)
  have path (t : ℝ) : HasDerivAt line w t := by
    simpa [line] using ((hasDerivAt_id t).smul_const w).const_add y
  let D := fun t => fderiv ℝ Z (line t) w
  have diff (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (Z ∘ line) (D t) t :=
    (dz _ (pt t ht).1).hasFDerivAt.comp_hasDerivAt t (path t)
  have est (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖D t‖ ≤ (K:ℝ) * ‖(Z ∘ line) t‖ + 0 := by
    obtain ⟨p,n1,n0⟩ := pt t (Ico_subset_Icc_self ht)
    have eq := lip.dist_le_mul _ n1 _ n0
    simpa [D,law _ p w,zero _ p w,Prod.dist_eq] using eq
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖(Z ∘ line) 0‖ ≤ 0 by simp [line,initial]) est 1 (right_mem_Icc.mpr zero_le_one)
  simpa [line,w,gronwallBound_ε0_δ0] using gr

end
end Ericksen.RealRank
