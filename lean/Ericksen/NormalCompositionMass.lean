import Ericksen.ConvergentRadialNormalSeries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset FormalMultilinearSeries
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered composition sum with outer arity at least two. -/
def nonlinearMass (b a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ (Finset.univ : Finset (Composition n)).filter (fun c => 2≤c.length),
    b c.length * ∏ i,a (c.blocksFun i)

theorem nonlinearMass_nonneg {b a : ℕ → ℝ} (hb : ∀ i,0≤b i) (ha : ∀ i,0≤a i) (n : ℕ) :
    0≤nonlinearMass b a n := Finset.sum_nonneg fun c _ => mul_nonneg (hb _) (Finset.prod_nonneg fun _ _ => ha _)

theorem nonlinearMass_scale (b a : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    nonlinearMass b (fun i => a i*r^i) n=nonlinearMass b a n*r^n := by
  simp only [nonlinearMass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum, c.sum_blocksFun,mul_assoc]

/-- Summing through degree N uses inner coefficients strictly below N. The upper
bound includes all positive ordered block sizes, with their actual multiplicities. -/
theorem nonlinearMass_partial {a b : ℕ → ℝ} (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1),nonlinearMass b a n ≤
    ∑ k ∈ Finset.Ico 2 (N+1), b k*(∑ i ∈ Finset.Ico 1 N,a i)^k := by
  classical
  let weight := fun c : Σ n, Composition n => b c.2.length*∏ i,a (c.2.blocksFun i)
  let S := (Finset.range (N+1)).sigma (fun n => (Finset.univ : Finset (Composition n)).filter (fun c => 2≤c.length))
  have sub : S⊆compPartialSumTarget 2 (N+1) N := by
    rintro ⟨n,c⟩ hc
    obtain ⟨hn,lc⟩ : n<N+1 ∧ 2≤c.length := by simpa [S] using hc
    have pos : 0<n := by have := c.length_le; omega
    have ne : c≠Composition.single n pos := fun eq => by rw [eq,Composition.single_length] at lc; omega
    exact mem_compPartialSumTarget_iff.mpr ⟨lc,lt_of_le_of_lt c.length_le hn,fun i => lt_of_lt_of_le ((Composition.ne_single_iff pos).mp ne i) (Nat.le_of_lt_succ hn)⟩
  let src := fun v : Σ k,Fin k → ℕ => b v.1 * ∏ i,a (v.2 i)
  have swap : ∑ v ∈ compPartialSumSource 2 (N+1) N,src v = ∑ c ∈ compPartialSumTarget 2 (N+1) N, weight c := by
    apply compChangeOfVariables_sum
    rintro ⟨k,f⟩ hf
    dsimp only [src,weight]
    have len := compChangeOfVariables_length 2 (N+1) N hf
    apply congrArg₂ (· * ·) (congrArg b len.symm)
    apply Fintype.prod_equiv (finCongr len.symm)
    intro i
    exact congrArg a (compChangeOfVariables_blocksFun 2 (N+1) N hf i).symm
  calc
    _ = ∑ c ∈ S, weight c := (Finset.sum_sigma ..).symm
    _ ≤ ∑ c ∈ compPartialSumTarget 2 (N+1) N, weight c :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun c _ _ => mul_nonneg (hb _) (Finset.prod_nonneg fun _ _ => ha _)
    _ = _ := by
      rw [←swap,compPartialSumSource,Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      simp only [src,←Finset.mul_sum,Finset.sum_prod_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

set_option maxHeartbeats 1200000 in
/-- Taylor coefficient bound for the nonlinear part of the actual composition with
a finite chart. The arity-one term vanishes because the chart stops before n. -/
theorem nonlinear_comp_trunc_norm (g : FormalMultilinearSeries ℝ E E) (p : FormalMultilinearSeries ℝ D E)
    {n : ℕ} (hn : 0<n) :
    ‖g.comp (chartTruncate p n) n‖≤nonlinearMass (fun k => ‖g k‖) (fun k => ‖p k‖) n := by
  classical
  calc
    _ ≤ ∑ c : Composition n, ‖g.compAlongComposition (chartTruncate p n) c‖ := norm_sum_le _ _
    _ ≤ ∑ c : Composition n, if 2≤c.length then ‖g c.length‖ * ∏ i,‖p (c.blocksFun i)‖ else 0 := by
      apply Finset.sum_le_sum
      intro c _
      split_ifs with big
      · apply (g.compAlongComposition_norm _ c).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _; dsimp only [chartTruncate]; split <;> simp
      · have one : c.length=1 := by have := c.length_pos_of_pos hn; omega
        have eq := (Composition.eq_single_iff_length hn).2 one
        subst c
        have z : g.compAlongComposition (chartTruncate p n) (Composition.single n hn)=0 := by
          ext v
          rw [compAlongComposition_apply]
          apply ContinuousMultilinearMap.map_coord_zero _ ⟨0,by simp⟩
          simp [applyComposition,chartTruncate,Composition.single_blocksFun]
          rfl
        simp [z]
    _ = _ := by simp [nonlinearMass,Finset.sum_filter]
end
end Ericksen.Plane.CylinderModes
