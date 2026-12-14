import Ericksen.Cartesian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff

private abbrev pr {n : ℕ} (i : Fin n) := (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

private lemma gradientEntry (c : Chart) (x : V) (hx : x ∈ c.source) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => gradient c.place t i j) x := by
  have hp := (c.smooth x hx).contDiffAt (c.openSource.mem_nhds hx)
  exact (pr i).contDiff.contDiffAt.comp x
    ((hp.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := basisVector j)))

private lemma bEntry (c : Chart) (y : V) (hy : y ∈ c.target) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => spatialB c t i j) y := by
  have inv := (c.smoothInverse y hy).contDiffAt (c.openTarget.mem_nhds hy)
  unfold spatialB
  simp only [Matrix.mul_apply, transpose_apply]
  apply ContDiffAt.sum
  intro k _
  exact ((gradientEntry c _ (c.inverseMapsTo _ hy) i k).comp y inv).mul
    ((gradientEntry c _ (c.inverseMapsTo _ hy) j k).comp y inv)

private lemma adjEntry {B : V → Mat} {y : V}
    (entry : ∀ i j, ContDiffAt ℝ ∞ (fun t => B t i j) y) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => (B t).adjugate i j) y := by
  simp only [adjugate_fin_three]
  have prod (i j k l : Fin 3) := (entry i j).mul (entry k l)
  fin_cases i <;> fin_cases j
  · exact (prod 1 1 2 2).sub (prod 1 2 2 1)
  · exact (prod 0 1 2 2).neg.add (prod 0 2 2 1)
  · exact (prod 0 1 1 2).sub (prod 0 2 1 1)
  · exact (prod 1 0 2 2).neg.add (prod 1 2 2 0)
  · exact (prod 0 0 2 2).sub (prod 0 2 2 0)
  · exact (prod 0 0 1 2).neg.add (prod 0 2 1 0)
  · exact (prod 1 0 2 1).sub (prod 1 1 2 0)
  · exact (prod 0 0 2 1).neg.add (prod 0 1 2 0)
  · exact (prod 0 0 1 1).sub (prod 0 1 1 0)

theorem strain_entries_smooth (c : Chart) (y : V) (hy : y ∈ c.target) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => spatialB c z i j) y ∧
    ContDiffAt ℝ ∞ (fun z => (spatialB c z).adjugate i j) y :=
  ⟨bEntry c y hy i j,adjEntry (bEntry c y hy) i j⟩

theorem tracePair_smooth (c : Chart) (y : V) (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (fun t => tracePair (spatialB c t)) y := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ContDiffAt.sum (s := Finset.univ) (fun j _ => bEntry c y hy j j)
  · exact ContDiffAt.sum (s := Finset.univ) (fun j _ => adjEntry (bEntry c y hy) j j)

/-- The Cartesian one-form dual to the force div Σ. -/
def elasticWork (c : Chart) (W : Pair → ℝ) (y : V) : V →L[ℝ] ℝ :=
  ∑ i, divergence (elastic c W) y i • pr i

theorem elasticWork_basis (c : Chart) (W : Pair → ℝ) (y : V) (i : Fin 3) :
    elasticWork c W y (basisVector i) = divergence (elastic c W) y i := by
  simp [elasticWork, pr, ContinuousLinearMap.sum_apply, basisVector]

theorem elasticWork_smooth (c : Chart) (W : Pair → ℝ) (y : V) (hy : y ∈ c.target)
    (hW : ContDiffAt ℝ 3 W (tracePair (spatialB c y))) : ContDiffAt ℝ 1 (elasticWork c W) y := by
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have dW (j : Fin 2) : ContDiffAt ℝ 2 (fun t => 2 * fderiv ℝ W (tracePair (spatialB c t)) (basisVector j)) y := by
    have H := hW.fderiv_right (m := 2) (by exact_mod_cast (show (2:ℕ)+1 ≤ 3 by decide))
    have H' : ContDiffAt ℝ 2 (fun z => fderiv ℝ W z (basisVector j)) (tracePair (spatialB c y)) :=
      H.clm_apply (contDiffAt_const (c := basisVector j))
    have H'' := H'.comp (f := fun t => tracePair (spatialB c t)) y ((tracePair_smooth c y hy).of_le le2)
    exact contDiffAt_const.mul H''
  have entry (i j : Fin 3) : ContDiffAt ℝ 2 (fun t => elastic c W t i j) y :=
    ((dW 0).mul ((bEntry c y hy i j).of_le le2)).sub
    ((dW 1).mul ((adjEntry (bEntry c y hy) i j).of_le le2))
  unfold elasticWork
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  apply ContDiffAt.sum
  intro j _
  exact ((entry i j).fderiv_right (m := 1) (by exact_mod_cast (show (1:ℕ)+1 ≤ 2 by decide))).clm_apply
    (contDiffAt_const (c := basisVector j))

/-- A differentiable pressure germ whose derivative equals this C¹ form forces
symmetry of the derivative of the form itself. -/
theorem symmetric_of_pressure {F : V → (V →L[ℝ] ℝ)} {x : V} (hF : ContDiffAt ℝ 1 F x)
    {p : V → ℝ} (hp : ∀ᶠ y in 𝓝 x, HasFDerivAt p (F y) y) :
    ∀ v w : V, fderiv ℝ F x v w = fderiv ℝ F x w v := by
  have eq : fderiv ℝ p =ᶠ[𝓝 x] F := hp.mono fun _ h => h.fderiv
  have H : ContDiffAt ℝ 2 p x := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨F,⟨_,hp,fun _ hy => hy⟩,hF⟩
  intro v w
  rw [← eq.fderiv_eq]
  exact H.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w

end
end Ericksen.Local
