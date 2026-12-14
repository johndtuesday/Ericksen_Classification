import Ericksen.SectionJets

namespace Ericksen.Phase
noncomputable section
open Filter Set Topology Metric Local
open scoped ContDiff

variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set P} {F : ℕ → P → W}

omit [NormedSpace ℝ W] [NormedSpace ℝ E] in
private theorem compact_observation {H I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    (states : UniformValues S F) (n : I → ℕ) (p : I → H) (L : ℝ) (hp : ∀ i,‖p i‖≤L)
    (a : H × W → E) (smooth : Continuous a) : UniformValues S (fun i x => a (p i,F (n i) x)) := by
  obtain ⟨B,_,bound⟩:=states
  obtain ⟨C,upper⟩:=(isCompact_closedBall (0:H×W) (max L B)).bddAbove_image smooth.norm.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro i x hx
  apply le_trans _ (le_max_right _ _)
  apply upper; refine ⟨(p i,F (n i) x),?_,rfl⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le_max (hp i) (bound _ _ hx)

/-- Bounded solutions of a smooth first-order system have uniform label jets
of each finite order for every smooth observation of the state. -/
theorem jets_of_bounded_state (op : IsOpen S) (states : UniformValues S F)
    (sm : ∀ n x,x∈S → ContDiffAt ℝ ∞ (F n) x) (B : W → P →L[ℝ] W) (smoothB : ContDiff ℝ ∞ B)
    (law : ∀ n x,x∈S → HasFDerivAt (F n) (B (F n x)) x) (k : ℕ) (a : W → E) (sa : ContDiff ℝ ∞ a) :
    UniformJets k S (fun n x => a (F n x)) := by
  have recurse (k : ℕ) : ∀ {H I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H],
      ∀ (n : I → ℕ) (p : I → H) (L : ℝ), (∀ i,‖p i‖≤L) →
      ∀ (f : H × W → E), ContDiff ℝ ∞ f → UniformJets k S (fun i x => f (p i,F (n i) x)) := by
    induction k with
    | zero =>
      intro H I _ _ _ n p L hp f sf
      exact ⟨fun i x hx => (sf.contDiffAt.comp x (contDiffAt_const.prodMk (sm (n i) x hx))).of_le (by simp),
        compact_observation states n p L hp f sf.continuous⟩
    | succ k ih =>
      intro H I _ _ _ n p L hp f sf
      let next (z : (H × P) × W) := fderiv ℝ f (z.1.1,z.2) (0,B z.2 z.1.2)
      have deriv : ContDiff ℝ ∞ (fderiv ℝ f) := sf.fderiv_right (by simp)
      have smoothNext : ContDiff ℝ ∞ next :=
        ((deriv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))).clm_apply
          (contDiff_const.prodMk ((smoothB.comp contDiff_snd).clm_apply (contDiff_snd.comp contDiff_fst)))
      let read (i : I × UnitDirection) : H × P:=(p i.1,i.2)
      have bounded (i) : ‖read i‖≤max L 1:=max_le_max (hp i.1) i.2.2
      have jets:=ih (fun i : I × UnitDirection => n i.1) read (max L 1) bounded next smoothNext
      refine ⟨fun i x hx => (sf.contDiffAt.comp x (contDiffAt_const.prodMk (sm (n i) x hx))).of_le (by exact_mod_cast (show ((k+1:ℕ) : ℕ∞)≤⊤ from le_top)),
        compact_observation states n p L hp f sf.continuous,?_⟩
      apply (UniformJets.congrOn op jets (g:=spatialDerivative (fun i x => f (p i,F (n i) x))) ?_).bounds
      intro i x hx
      have dp:=(hasFDerivAt_const (p i.1) x).prodMk (law (n i.1) x hx)
      have df:=(sf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x dp
      change _=fderiv ℝ (f ∘ fun z => (p i.1,F (n i.1) z)) x i.2.1
      rw [df.fderiv]; rfl
  exact recurse k id (fun _ => (0:ℝ)) 0 (fun _ => by simp) (a ∘ Prod.snd) (sa.comp contDiff_snd)

end
end Ericksen.Phase
