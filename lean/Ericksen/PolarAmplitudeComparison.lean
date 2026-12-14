import Ericksen.PolarPhaseMovingMark
import Ericksen.ProperPhysicalFrozenPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- An unbounded real sequence has indices escaping to infinity along
which its values tend to positive infinity. -/
theorem phase_unbounded_indices (f : ℕ→ℝ) (unb : ¬BddAbove (range f)) :
    ∃ ψ : ℕ→ℕ,Tendsto ψ atTop atTop ∧ Tendsto (f ∘ ψ) atTop atTop := by
  have hit (k : ℕ) : ∃ n≥k,(k:ℝ)<f n:=by
    by_contra! h
    exact unb (isBoundedUnder_of_eventually_le (eventually_atTop.mpr ⟨k,h⟩)).bddAbove_range
  choose ψ large above using hit
  exact ⟨ψ,tendsto_atTop_mono large tendsto_id,tendsto_atTop_mono (fun k=>(above k).le) tendsto_natCast_atTop_atTop⟩

/-- The augmented amplitude divided by the physical amplitude stays bounded.
If this ratio escaped, compactness in the augmented normalization would give
a nonzero germ whose values vanish on an entire disk. -/
theorem phase_amplitude_comparison {p : P} {R : ℝ} (pr : 0<R)
    (raw : ℕ→P→P) (a c : ℕ→Sym) (a₀ c₀ : Sym) (ε A η : ℕ→ℝ)
    (posA : ∀ n,0<A n) (posη : ∀ n,0<η n)
    (size : ∀ n,η n=‖raw n p‖+|freePart (a n) (c n) (phaseJac (raw n) p)|+ε n)
    (reg : ∀ n,DifferentiableAt ℝ (raw n) p)
    (ep : ∀ n,0≤ε n) (scale : BddAbove (range (fun n=>ε n/A n)))
    (ca : Tendsto a atTop (𝓝 a₀)) (cc : Tendsto c atTop (𝓝 c₀)) (ind : normal a₀ c₀≠0)
    (bd : UniformValues (ball p R) (fun n x=>(A n)⁻¹ • raw n x))
    (jets : UniformJets 3 (ball p R) (fun n x=>(η n)⁻¹ • raw n x)) :
    BddAbove (range (fun n=>η n/A n)) := by
  by_contra unb
  obtain ⟨ψ,high,blow⟩:=phase_unbounded_indices _ unb
  obtain ⟨φ,mono,V,sm,cv⟩:=proper_compact_phase pr (jets.reindex ψ)
  let σ:=ψ ∘ φ
  have late : Tendsto σ atTop atTop:=high.comp mono.tendsto_atTop
  have ratio : Tendsto (fun n=>A (σ n)/η (σ n)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,inv_div,σ] using tendsto_inv_atTop_zero.comp (blow.comp mono.tendsto_atTop)
  have forcing : Tendsto (fun n=>ε (σ n)/η (σ n)) atTop (𝓝 0):=by
    obtain ⟨C,upper⟩:=scale
    apply squeeze_zero (g:=fun n=>C*(A (σ n)/η (σ n))) (fun n=>div_nonneg (ep _) (posη _).le) _ (by simpa using ratio.const_mul C)
    intro n
    rw [←div_mul_div_cancel₀ (a:=ε (σ n)) (c:=η (σ n)) (posA (σ n)).ne']
    exact mul_le_mul_of_nonneg_right (upper (mem_range_self _)) (div_pos (posA _) (posη _)).le
  have nz:=proper_limit_nonzero (half_pos pr) (raw ∘ σ) (ε ∘ σ) (η ∘ σ)
    (a ∘ σ) (c ∘ σ) a₀ c₀ V (fun n=>posη _) (fun n=>size _) (fun n=>reg _)
    ((sm p (mem_ball_self (half_pos pr))).differentiableAt (by decide)) forcing (ca.comp late) (cc.comp late) ind cv
  apply nz
  apply Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (half_pos pr)))
  intro x hx
  obtain ⟨B,_,bound⟩:=bd
  have zero : Tendsto (fun n=>(η (σ n))⁻¹ • raw (σ n) x) atTop (𝓝 0):=by
    apply squeeze_zero_norm (a:=fun n=>(A (σ n)/η (σ n))*B)
    · intro n
      have e : (η (σ n))⁻¹ • raw (σ n) x=(A (σ n)/η (σ n)) • ((A (σ n))⁻¹ • raw (σ n) x):=by
        rw [smul_smul];congr 1;field_simp [(posA _).ne',(posη _).ne']
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (posA _) (posη _))]
      exact mul_le_mul_of_nonneg_left (bound _ x (ball_subset_ball (half_le_self pr.le) hx)) (div_pos (posA _) (posη _)).le
    · simpa using ratio.mul_const B
  exact tendsto_nhds_unique (cv.value.tendsto_at hx) zero

end
end Ericksen.Plane.Dilation
