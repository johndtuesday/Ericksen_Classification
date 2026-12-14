import Ericksen.ProperPhysicalNullPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Ordered ordinary coordinate derivatives in the two logarithmic labels.
The empty word reads the phase value. -/
def properLabelDerivative (f : P → P) : List (Fin 2) → P → P
  | [] => f
  | i::w => properLabelDerivative (dir (basisVector i) f) w

/-- Uniform first jets on a bounded label ball upgrade convergence at each
point to a constant into uniform convergence throughout that ball. -/
theorem proper_uniform_constant {p : P} {r : ℝ} {f : ℕ → P → P} {e : P}
    (h : UniformJets 1 (ball p r) f) (lim : ∀ x∈ball p r,Tendsto (fun n=>f n x) atTop (𝓝 e)) :
    TendstoUniformlyOn f (fun _=>e) atTop (ball p r) := by
  obtain ⟨K,hK,bd⟩:=h.derivative.values
  have lip n : LipschitzOnWith ⟨K,hK⟩ (f n) (ball p r):=by
    apply (convex_ball p r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    · exact fun x hx=>(h.regular n x hx).differentiableAt le_rfl
    · intro x hx;exact ContinuousLinearMap.opNorm_le_of_unit_norm hK (fun u hu=>bd (n,⟨u,hu.le⟩) x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr;intro δ hδ
  let s:=δ/(2*(K+1))
  have ps : 0<s:=by dsimp [s];positivity
  obtain ⟨T,sub,fin,cov⟩:=finite_approx_of_totallyBounded ((isCompact_closedBall p r).totallyBounded.subset ball_subset_closedBall) s ps
  have marks : ∀ᶠ n in atTop,∀ t∈T,dist (f n t) e<δ/2:=
    fin.eventually_all.mpr (fun t ht=>(lim t (sub ht)).eventually (ball_mem_nhds _ (half_pos hδ)))
  filter_upwards [marks] with n hm x hx
  obtain ⟨t,ht,near⟩:=mem_iUnion₂.mp (cov hx)
  have l:=(lip n).dist_le_mul x hx t (sub ht)
  change dist (f n x) (f n t)≤K*dist x t at l
  change dist x t<s at near
  have iden : (K+1)*s=δ/2:=by dsimp [s];field_simp;ring
  rw [dist_comm];apply (dist_triangle _ (f n t) _).trans_lt
  nlinarith [hm t ht,mul_le_mul_of_nonneg_left near.le hK]

/-- Under all-order uniform jets, convergence to a constant holds in every
ordered coordinate derivative on the same sequence and the same open disk. -/
theorem proper_smooth_constant {p : P} {r : ℝ} (w : List (Fin 2)) (f : ℕ → P → P) (e : P)
    (jets : ∀ k,UniformJets k (ball p r) f)
    (lim : ∀ x∈ball p r,Tendsto (fun n=>f n x) atTop (𝓝 e)) :
    TendstoUniformlyOn (fun n=>properLabelDerivative (f n) w)
      (properLabelDerivative (fun _=>e) w) atTop (ball p r) := by
  induction w generalizing f e with
  | nil => exact proper_uniform_constant (jets 1) lim
  | cons i w ih =>
    have part (x) (hx : x∈ball p r) : Tendsto (fun n=>dir (basisVector i) (f n) x) atTop (𝓝 0):=by
      have d:=derivative_limit_of_jets isOpen_ball (jets 2) lim hx
      have v:=((ContinuousLinearMap.apply ℝ P (basisVector i : P)).continuous.continuousAt.tendsto).comp d
      simpa only [fderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.apply_apply] using v
    have c : dir (basisVector i) (fun _ : P=>e)=fun _=>0:=by funext x;simp [dir]
    simp only [properLabelDerivative,c]
    exact ih _ 0 (fun k=>(jets (k+1)).basisPartial i) part

end
end Ericksen.Plane.Dilation
