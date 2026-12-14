import Ericksen.ProperQuadraticScale

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.dir2_eval Ericksen.Phase.dir_fixed Ericksen.Phase.dir_eq Ericksen.Phase.scale_bound from Ericksen.PhaseEstimates
open private Ericksen.Phase.coordinates_limit from Ericksen.CylindricalPhase

/-- Uniform third spatial jets on an open disk give uniform convergence
through the second Fréchet derivative along one subsequence on the half disk. -/
theorem proper_compact_phase {b : ℕ → P → P} {p : P} {R : ℝ} (pr : 0<R)
    (h : UniformJets 3 (ball p R) b) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ w : P → P,(∀ x∈ball p (R/2),ContDiffAt ℝ 2 w x) ∧
      C2Converges (fun n=>b (φ n)) w (ball p (R/2)) := by
  obtain ⟨A,pa,a⟩:=h.values
  obtain ⟨B,pb,b₁⟩:=h.derivative.values
  obtain ⟨C,pc,b₂⟩:=h.derivative.derivative.values
  obtain ⟨H,ph,b₃⟩:=h.derivative.derivative.derivative.values
  let M:=A+B+C+H
  have pm : 0≤M:=by dsimp [M];linarith
  have sub : closedBall p (R/2)⊆ball p R:=closedBall_subset_ball (half_lt_self pr)
  have hp : p∈ball p R:=mem_ball_self pr
  apply compact_C2 _ _ _ M (half_pos pr) ⟨M,pm⟩
  intro n
  have d1 (z) (hz : z∈ball p R) : ‖Phase.D (b n) z‖≤M:=by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm pm;intro u hu
    exact (b₁ (n,⟨u,hu.le⟩) z hz).trans (by dsimp [M];linarith)
  have d2 (z) (hz : z∈ball p R) : ‖DD (b n) z‖≤M:=by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm pm;intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm pm;intro u hu
    rw [show DD (b n) z v u=dir v (dir u (b n)) z from
      (Ericksen.Phase.dir2_eval _ u v z ((h.regular n z hz).of_le (by decide))).symm]
    exact (b₂ ((n,⟨u,hu.le⟩),⟨v,hv.le⟩) z hz).trans (by dsimp [M];linarith)
  refine ⟨(a n p hp).trans (by dsimp [M];linarith),d1 p hp,d2 p hp,
    fun z hz=>h.regular n z (sub hz),fun z hz=>d1 z (sub hz),fun z hz=>d2 z (sub hz),?_⟩
  intro z hz q
  refine Ericksen.Phase.scale_bound (E:=P) (F:=DDP) (fderiv ℝ (DD (b n)) z) pm ?_ q
  intro t ht
  apply ContinuousLinearMap.opNorm_le_of_unit_norm pm;intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm pm;intro u hu
  have near : dir v (dir u (b n)) =ᶠ[𝓝 z] fun x=>DD (b n) x v u:=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (sub hz)) (fun y hy=>Ericksen.Phase.dir2_eval _ _ _ y ((h.regular n y hy).of_le (by decide)))
  have dd : DifferentiableAt ℝ (DD (b n)) z:=(((h.regular n z (sub hz)).fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have eq : dir t (dir v (dir u (b n))) z=fderiv ℝ (DD (b n)) z t v u:=by
    rw [Ericksen.Phase.dir_eq near,Ericksen.Phase.dir_fixed (dd.clm_apply (differentiableAt_const v)) _ u,Ericksen.Phase.dir_fixed dd _ v];rfl
  rw [←eq]
  exact (b₃ (((n,⟨u,hu.le⟩),⟨v,hv.le⟩),⟨t,ht.le⟩) z (sub hz)).trans (by dsimp [M];linarith)

/-- Scaling a phase by a constant scales its measured free derivative by
the same constant, including with spatially varying coefficient symbols. -/
theorem proper_free_scaling (a b : Sym) (f : P → P) (p : P) (c₀ : ℝ) (df : DifferentiableAt ℝ f p) :
    freePart a b (phaseJac (fun x=>c₀ • f x) p)=c₀*freePart a b (phaseJac f p) := by
  have jac (i j : Fin 2) : phaseJac (fun x=>c₀ • f x) p i j=c₀*phaseJac f p i j:=by
    change fderiv ℝ (fun x=>c₀*(f x j)) p (basisVector i)=_
    rw [fderiv_const_mul (differentiableAt_pi.mp df j)];rfl
  simp [freePart,dot,Fin.sum_univ_three,jac];ring

/-- Under measured base normalization, independent limiting symbols and a
vanishing scale fraction rule out a zero germ for any interior C² limit. -/
theorem proper_limit_nonzero {p : P} {r : ℝ} (pr : 0<r) (f : ℕ → P → P) (ε η : ℕ → ℝ)
    (a b : ℕ → Sym) (A B : Sym) (w : P → P) (pos : ∀ n,0<η n)
    (normed : ∀ n,η n=‖f n p‖+|freePart (a n) (b n) (phaseJac (f n) p)|+ε n)
    (df : ∀ n,DifferentiableAt ℝ (f n) p) (dw : DifferentiableAt ℝ w p)
    (small : Tendsto (fun n=>ε n/η n) atTop (𝓝 0)) (ca : Tendsto a atTop (𝓝 A)) (cb : Tendsto b atTop (𝓝 B))
    (nd : normal A B≠0)
    (cv : C2Converges (fun n x=>(η n)⁻¹ • f n x) w (ball p r)) : ¬w =ᶠ[𝓝 p] fun _=>0 := by
  intro zero
  have hp : p∈ball p r:=mem_ball_self pr
  have v0 : w p=0:=zero.self_of_nhds
  have j0 : phaseJac w p=0:=by
    funext i j
    have e : (fun x=>w x j) =ᶠ[𝓝 p] fun _=>0:=zero.mono fun x ex=>congrFun ex j
    simp only [phaseJac,partial₂,e.fderiv_eq (𝕜:=ℝ),fderiv_const,ContinuousLinearMap.zero_apply];rfl
  have normlim:= (cv.value.tendsto_at hp).norm
  rw [v0,norm_zero] at normlim
  have jac:=Ericksen.Phase.coordinates_limit (cv.first.tendsto_at hp) (fun n=>(df n).const_smul _) dw
  rw [j0] at jac
  have free:=proper_free_part_vanishes ca cb jac nd
  have l:= (normlim.add free.abs).add small
  simp only [abs_zero,zero_add] at l
  have eqn (n) : ‖(η n)⁻¹ • f n p‖+|freePart (a n) (b n) (phaseJac (fun x=>(η n)⁻¹ • f n x) p)|+ε n/η n=1:=by
    rw [norm_smul,Real.norm_eq_abs,proper_free_scaling _ _ _ _ _ (df n),abs_mul,abs_of_pos (inv_pos.mpr (pos n))]
    field_simp [(pos n).ne'];linarith [normed n]
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr (fun n=>(eqn n).symm)) l)

end
end Ericksen.Plane.Dilation
