import Ericksen.SmoothFlowJets
namespace Ericksen.Repeated
noncomputable section
open Set Filter Topology Ericksen.Frame Ericksen.Plane
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local inversion of the rescaled integral equation. Subtracting P(c)
makes the derivative of the correction vanish at (0,c). -/
theorem finite_path_resolvent (P : E → E) {k : ℕ} (pos : 1 ≤ k) (reg : ContDiff ℝ k P) (c : E) :
    ∃ H : ℝ × E → E, ContDiffAt ℝ k H (0,c) ∧
      ∀ᶠ z : ℝ × E in 𝓝 (0,c), H (z.1,z.2-z.1 • P z.2) = z.2 := by
  have one : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast pos
  let a : ℝ × E := (0,c)
  let S (z : ℝ × E) := z.1 • (P z.2 - P c)
  let F (z : ℝ × E) := z - (0,S z)
  have q : ContDiff ℝ k (fun z : ℝ × E => P z.2 - P c) := (reg.comp contDiff_snd).sub contDiff_const
  have sreg : ContDiff ℝ k S := contDiff_fst.smul q
  have freg : ContDiff ℝ k F := contDiff_id.sub (contDiff_const.prodMk sreg)
  have ds : HasFDerivAt S (0 : (ℝ × E) →L[ℝ] E) a := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := a)).smul ((q.differentiable one a).hasFDerivAt)
    have zero : (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0:E) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [ContinuousLinearMap.smulRight_apply]
    simpa [S,a,zero] using h
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have dF : HasFDerivAt F (I : (ℝ × E) →L[ℝ] (ℝ × E)) a := by
    have z : (ContinuousLinearMap.prod (0 : (ℝ × E) →L[ℝ] ℝ) (0 : (ℝ × E) →L[ℝ] E)) = 0 := rfl
    simpa [F,I,z] using (hasFDerivAt_id a).sub ((hasFDerivAt_const (0:ℝ) a).prodMk ds)
  let sm := freg.contDiffAt (x := a)
  let e := sm.toPartialHomeomorph F dF one
  have ha : a ∈ e.source := sm.mem_toPartialHomeomorph_source dF one
  have base : F a = a := by simp [F,S,a]
  have back : ContDiffAt ℝ k e.symm a := base ▸ sm.to_localInverse dF one
  let J (z : ℝ × E) := (z.1,z.2 + z.1 • P c)
  have jb : J a = a := by simp [J,a]
  have jr : ContDiff ℝ k J := contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  refine ⟨fun z => (e.symm (J z)).2,contDiffAt_snd.comp a ((jb ▸ back).comp a jr.contDiffAt),?_⟩
  filter_upwards [e.open_source.mem_nhds ha] with z hz
  have eq : J (z.1,z.2-z.1 • P z.2) = F z := by
    apply Prod.ext
    · simp [J,F]
    · simp [J,F,S,smul_sub]; abel
  rw [eq]
  exact congrArg Prod.snd (e.left_inv hz)

end
end Ericksen.Repeated
