import Ericksen.BracketSlice
import Ericksen.FrameTransport

namespace Ericksen.Frame
noncomputable section
open Set Metric Filter Topology Local Compatibility
open scoped ContDiff

/-- Squared Euclidean length of a block of readings. The ambient topology uses the finite product norm. -/
def squareSum {n : ℕ} (x : Vec n) := ∑ i, (x i)^2

theorem norm_le_of_squareSum_one {n} {x : Vec n} (h : squareSum x=1) : ‖x‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  have a : (x i)^2≤squareSum x :=
    Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at a; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem motionColumns_continuous (d : Vec 3) :
    Continuous (fun z : Vec 17 × Vec 4 => motionColumns d z.1 z.2) := by
  apply continuous_pi; intro j
  apply Continuous.add
  · apply continuous_finset_sum; intro i _
    exact ((continuous_apply i.castSucc).comp continuous_snd).mul
      (((circuit d (geometricRhs d) i j).continuous_eval).comp continuous_fst)
  · exact (((continuous_apply 3).comp continuous_snd).mul continuous_const).mul ((continuous_apply j).comp continuous_fst)

/-- Unit brackets, unit material generator value, bounded rate and the actual 17 kernel equations. -/
def stateKernelSet (d : Vec 3) : Set (Vec 17 × Vec 4) :=
  {z | z.1∈scaledStates d ∧ squareSum (brackets z.1)=1 ∧
    squareSum (fun i : Fin 3 => z.2 i.castSucc)=1 ∧ |z.2 3|≤1 ∧ motionColumns d z.1 z.2=0}

theorem compact_state_kernel (d : Vec 3) (iso : IsolatedBrackets d) : IsCompact (stateKernelSet d) := by
  have cont {n} : Continuous (squareSum (n := n)) := continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have br : Continuous (fun z : Vec 17 × Vec 4 => brackets z.1) := continuous_pi (fun i =>
    (continuous_apply (into17 (into15 i))).comp continuous_fst)
  have vec : Continuous (fun z : Vec 17 × Vec 4 => fun i : Fin 3 => z.2 i.castSucc) := continuous_pi (fun i =>
    (continuous_apply i.castSucc).comp continuous_snd)
  have cl : IsClosed (stateKernelSet d) := ((scaledStates_closed d).preimage continuous_fst).inter
    ((isClosed_eq (cont.comp br) continuous_const).inter ((isClosed_eq (cont.comp vec) continuous_const).inter
    ((isClosed_le (((continuous_apply (3:Fin 4)).comp continuous_snd).abs) continuous_const).inter
    (isClosed_eq (motionColumns_continuous d) continuous_const))))
  apply ((compact_bracket_band d iso 1 zero_le_one).prod (isCompact_closedBall (0:Vec 4) 1)).of_isClosed_subset cl
  rintro z ⟨mem,b,u,r,_⟩
  refine ⟨⟨mem,norm_le_of_squareSum_one b⟩,?_⟩
  rw [mem_closedBall,dist_zero_right]; apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i; induction i using Fin.lastCases with
  | last => exact r
  | cast i => exact (norm_le_pi_norm (fun i : Fin 3 => z.2 i.castSucc) i).trans (norm_le_of_squareSum_one u)

/-- With full positive weighted invariance, this is the entire normalized real locus in I.2. -/
theorem compact_full_state_kernel (d : Vec 3) (iso : IsolatedBrackets d)
    (cone : ∀ s∈realStates d, ∀ t : ℝ, 0<t → dilation t s∈realStates d) :
    IsCompact {z : Vec 17 × Vec 4 | z.1∈realStates d ∧ squareSum (brackets z.1)=1 ∧
      squareSum (fun i : Fin 3 => z.2 i.castSucc)=1 ∧ |z.2 3|≤1 ∧ motionColumns d z.1 z.2=0} := by
  have eq : scaledStates d=realStates d := Subset.antisymm (scaledStates_subset d) (fun _ h => cone _ h)
  simpa only [stateKernelSet,eq] using compact_state_kernel d iso

/-- All weighted dilations of a genuine signed eigenframe state lie in the complex locus. -/
theorem actual_scaled_states (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0<d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (Matrix.diagonal d)) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det=1 ∧ (U z).transpose*U z=1 ∧ spatialB c z=BlockStress.conjugate (U z) (Matrix.diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧
      state17 (eigenFrame d U) (measured (eigenFrame d U) d) z∈scaledStates d := by
  obtain ⟨U,hu⟩ := oriented_eigenframe c d distinct fixed
  obtain ⟨P,hp,_,h⟩ := chart_smooth_system c inc d positive distinct U (hu.mono fun _ hz => hz.2)
  refine ⟨U,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [hu,h.op.mem_nhds hp] with z hz mem
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,h.state_mem_scaled mem⟩

/-- Rescaling a nonzero bracket measurement by its reciprocal produces a compact
sequence of complete 17-slot states. The limit retains unit bracket norm. -/
theorem normalized_state_subsequence (d : Vec 3) (iso : IsolatedBrackets d) (S : ℕ → Vec 17)
    (valid : ∀ n, S n∈scaledStates d) (nonzero : ∀ n, brackets (S n)≠0) :
    ∃ s∈scaledStates d, ‖brackets s‖=1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => dilation ‖brackets (S (φ n))‖⁻¹ (S (φ n))) atTop (𝓝 s) := by
  let f := fun n => dilation ‖brackets (S n)‖⁻¹ (S n)
  have pos (n) := norm_pos_iff.mpr (nonzero n)
  have unit (n) : ‖brackets (f n)‖=1 := by
    rw [(block_dilation _ _).1,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos n)).le,inv_mul_cancel₀ (pos n).ne']
  obtain ⟨s,hs,φ,mono,lim⟩ := (compact_bracket_band d iso 1 zero_le_one).tendsto_subseq
    (x := f) (fun n => ⟨scaledStates_dilate (valid n) (inv_pos.mpr (pos n)),(unit n).le⟩)
  have ct : Continuous (fun s : Vec 17 => ‖brackets s‖) :=
    (continuous_pi (fun j => continuous_apply (into17 (into15 j)))).norm
  exact ⟨s,hs.1,tendsto_nhds_unique (ct.continuousAt.tendsto.comp lim)
    (tendsto_const_nhds.congr (fun n => (unit (φ n)).symm)),φ,mono,lim⟩

end
end Ericksen.Frame
