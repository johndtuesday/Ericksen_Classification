import Ericksen.AffineTransport

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility
open scoped ContDiff

private abbrev Arguments := (V × V) × Discrepancy

private def fullRhs (d : Vec 3) (e : Fin 3 → V → V) (S : V → Vec 17) (p : Arguments) :=
  ∑ i, rulerCoords d (fun k => e k p.1.1) p.1.2 i • errorRhs d e S i p.1.1 p.2

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

private lemma rhs_smooth (h : SmoothSystem P e x d) {p : Arguments} (hy : p.1.1 ∈ P) :
    ContDiffAt ℝ ∞ (fullRhs d e (state17 e x)) p := by
  let z := fun p : Arguments => p.1.1
  let w := fun p : Arguments => p.1.2
  let u := fun p : Arguments => p.2.1
  let v := fun (i : Fin 3) (p : Arguments) => p.2.2 i
  have sz : ContDiffAt ℝ ∞ z p := contDiffAt_fst.comp p contDiffAt_fst
  have sw : ContDiffAt ℝ ∞ w p := contDiffAt_snd.comp p contDiffAt_fst
  have su : ContDiffAt ℝ ∞ u p := contDiffAt_fst.comp p contDiffAt_snd
  have sv (i) : ContDiffAt ℝ ∞ (v i) p := (ContinuousLinearMap.proj i :
    (Fin 3 → V) →L[ℝ] V).contDiff.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have se (i) := (h.he _ hy i).comp p sz
  have s := h.state_smooth hy
  have ss := s.comp p sz
  have ds := (s.fderiv_right (m := ∞) (by simp)).comp p sz
  apply ContDiffAt.sum; intro i _
  apply ContDiffAt.smul
  · apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro a _
    exact (contDiffAt_pi.mp sw a).mul (contDiffAt_pi.mp (se i) a)
  · apply ContDiffAt.prodMk
    · exact ((((determining_smooth d i).fderiv_right (m := ∞) (by simp)).contDiffAt.comp p ss).clm_apply su).add
        (ds.clm_apply (sv i))
    · apply contDiffAt_pi.mpr
      intro k
      apply ContDiffAt.sub _ ((((h.he _ hy k).fderiv_right (m := ∞) (by simp)).comp p sz).clm_apply (sv i))
      apply ContDiffAt.sum; intro a _
      let C := (connectionForm d i k a).comp bracketProjection
      exact ((C.contDiff.contDiffAt.comp p ss).smul (sv a)).sub ((C.contDiff.contDiffAt.comp p su).smul (se a))

private def dual (d : Vec 3) (b : Fin 3 → V) (i : Fin 3) : V →L[ℝ] ℝ :=
  (d i)⁻¹ • ∑ a, b i a • (ContinuousLinearMap.proj a : V →L[ℝ] ℝ)

private lemma dual_frame (d : Vec 3) (b : Fin 3 → V) (metric : gram b d)
    (units : ∀ i, d i ≠ 0) (i k : Fin 3) :
    dual d b i (b k) = if i=k then 1 else 0 := by
  simp only [dual,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,metric i k]
  split_ifs <;> simp_all

/-- Any specified kernel velocity and rate extend on a full real neighborhood.
The single affine Cartesian candidate is fixed by its value and the three frame
derivatives at the base. The 26 discrepancies vanish along all short segments. -/
theorem prescribed_affine_motion (h : SmoothSystem P e x d) (cn : frameConnection P e x d)
    (metric : ∀ y ∈ P, gram (fun i => e i y) d) (units : ∀ i, d i ≠ 0)
    {y : V} (hy : y ∈ P) (v : V) (γ : ℝ) (ker : reading (state17 e x) γ y v = 0) :
    ∃ A : V →L[ℝ] V, ∃ b : V, affineField A b y = v ∧
      ∀ᶠ z in 𝓝 y, z ∈ P ∧ reading (state17 e x) γ z (affineField A b z) = 0 ∧
        ∀ i, bracket (e i) (affineField A b) z = γ • e i z := by
  let B := fun i => fderiv ℝ (e i) y v + γ • e i y
  let A := ∑ i, (dual d (fun k => e k y) i).smulRight (B i)
  let b := v-A y
  have base : affineField A b y = v := by simp [affineField,b]
  have cols (i) : A (e i y) = B i := by
    simp [A,ContinuousLinearMap.sum_apply,dual_frame d _ (metric y hy) units,ite_smul]
  let S := state17 e x
  let Z := discrepancy e S A b γ
  have init : Z y = 0 := by
    apply Prod.ext
    · simpa [Z,discrepancy,base,S] using ker
    · funext i
      simp [Z,discrepancy,frameError,base,cols,B]
  have eq := RealRank.homogeneous_germ P y (h.op.mem_nhds hy) Z (fullRhs d e S) init
    (fun _ hz => discrepancy_differentiable h hz A b γ) (fun z hz w => by
      conv_lhs => rw [← ruler_expansion d (fun i => e i z) (metric z hz) units w]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul]
      exact congrArg (rulerCoords d (fun i => e i z) w i • ·) (discrepancy_direction h cn hz A b γ i))
    (fun z _ w => by
      have empty (i) : errorRhs d e S i z 0 = 0 := by
        apply Prod.ext
        · simp [errorRhs]
        · funext k; simp [errorRhs]
      simp [fullRhs,empty]) ((rhs_smooth h hy).of_le (by simp))
  refine ⟨A,b,base,?_⟩
  filter_upwards [h.op.mem_nhds hy,eq] with z hz hzero
  refine ⟨hz,congrArg Prod.fst hzero,?_⟩
  intro i
  have r := congrArg (fun m : Discrepancy => m.2 i) hzero
  change frameError A b γ (e i) z = 0 at r
  simpa [frameError,bracket,(affineField_hasFDerivAt A b z).fderiv,sub_eq_zero] using r

end
end Ericksen.Frame
