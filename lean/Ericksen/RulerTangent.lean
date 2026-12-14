import Ericksen.PlacementSpectrum

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
noncomputable section

/-- The derivative of a pointwise limit on an open planar patch is recovered
pointwise from uniform second-order control into a finite-dimensional space. -/
theorem derivative_limit_of_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set P} (op : IsOpen S) {f : ℕ → P → E} {f₀ : P → E}
    (jets : UniformJets 2 S f) (lim : ∀ x∈S, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    {x : P} (hx : x∈S) : Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ f₀ x)) := by
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let B := closedBall x (R/2)
  have sub : B ⊆ S := (closedBall_subset_ball (half_lt_self hR)).trans inside
  obtain ⟨K,hK,b⟩ := jets.coefficientBounds
  let F := fun n => fderiv ℝ (f n)
  have k1 (n z) (hz : z ∈ B) : ‖F n z‖≤K :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hK ((b n).first z (sub hz))
  have reg (n z) (hz : z∈B) := ((b n).smooth z (sub hz)).fderiv_right (m := 1) (by norm_num)
  have k2 (n z) (hz : z ∈ B) : ‖fderiv ℝ (F n) z‖≤K := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro w hw; apply ContinuousLinearMap.opNorm_le_of_unit_norm hK; intro u hu
    have d := (b n).second z (sub hz) u w hu hw
    change ‖(fderiv ℝ (fun y => F n y u) z) w‖ ≤ K at d
    rw [fderiv_clm_apply ((reg n z hz).differentiableAt le_rfl) (differentiableAt_const u)] at d
    simpa using d
  letI : ProperSpace (P →L[ℝ] E) := FiniteDimensional.proper ℝ _
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ,g,unif⟩ := compact_fields (fun n => F (φ n)) x (R/2) K (half_pos hR).le ⟨K,hK⟩
    (fun n => k1 _ _ (mem_closedBall_self (half_pos hR).le))
    (fun n z hz => (reg _ z hz).differentiableAt le_rfl) (fun n z hz => k2 _ z hz)
  have small := unif.mono (s' := ball x (R/2)) ball_subset_closedBall
  have center : x ∈ ball x (R/2) := mem_ball_self (half_pos hR)
  have eq : HasFDerivAt f₀ (g x) x := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball small
    (fun n y hy => ((b (φ (ψ n))).smooth y (sub (ball_subset_closedBall hy))).differentiableAt (by norm_num) |>.hasFDerivAt)
    (fun y hy => (lim y (sub (ball_subset_closedBall hy))).comp (hφ.comp hψ.tendsto_atTop)) center
  refine ⟨ψ,?_⟩
  simpa only [← eq.fderiv,Function.comp_def,F] using small.tendsto_at center


def planarColumn (M L : ℝ) (x : P) (i : Fin 2) : P :=
  let a := M*x 1+L*x 0
  let u := basisVector i
  let b := M*u 1+L*u 0
  ![u 0*Real.cos a-b*Real.sin a,u 0*Real.sin a+b*Real.cos a]

private lemma planar_deriv (M L : ℝ) (x : P) :
    DifferentiableAt ℝ (planar M L) x ∧ ∀ i, dir (basisVector i) (planar M L) x=Real.exp (x 0) • planarColumn M L x i := by
  let π := fun i : Fin 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  have p (i : Fin 2) := (π i).hasFDerivAt (x := x)
  have a := ((p 1).const_mul M).add ((p 0).const_mul L)
  have exp := (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p 0)
  have d₀ := exp.mul ((Real.hasDerivAt_cos _).comp_hasFDerivAt x a)
  have d₁ := exp.mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt x a)
  have df : DifferentiableAt ℝ (planar M L) x := differentiableAt_pi.mpr (fun i => by
    fin_cases i; exact d₀.differentiableAt; exact d₁.differentiableAt)
  refine ⟨df,fun i => ?_⟩
  have d (j : Fin 2) := DFunLike.congr_fun ((hasFDerivAt_pi'.mp df.hasFDerivAt j).fderiv) (basisVector i)
  funext j; fin_cases j
  · refine (d 0).symm.trans ?_
    rw [show fderiv ℝ (fun y => planar M L y 0) x=_ from d₀.fderiv]
    simp [planarColumn,π]; ring
  · refine (d 1).symm.trans ?_
    rw [show fderiv ℝ (fun y => planar M L y 1) x=_ from d₁.fderiv]
    simp [planarColumn,π]; ring

/-- A scaled Euclidean plane in the normal space of the limiting orbit.
The scale multiplies squared lengths. -/
structure NormalPlane {c q speed M L} (r : BasedRuler c q speed M L) where
  scale : ℝ
  positive : 0<scale
  inner : ∀ u v, dot (r.plane u) (r.plane v)=scale*(u 0*v 0+u 1*v 1)
  normal : ∀ u, dot r.velocity (r.plane u)=0

def planeMetric (σ M L : ℝ) : Sym := σ • ![1+L^2,L*M,M^2]

theorem ruler_tangent_limit {c q speed M L} (r : BasedRuler c q speed M L) (b : r.SectionBounds)
    {x : P} (hx : x∈c.patch) (i : Fin 2) :
    Tendsto (fun n => (r.sectionAt n).tangent i x) atTop (𝓝 (r.plane (Real.exp (x 0) • planarColumn M L x i))) := by
  let h := fun y => r.plane (planar M L y-planar M L c.base)
  have df := (planar_deriv M L x).1
  have diff := r.plane.hasFDerivAt.comp x (df.hasFDerivAt.sub_const (planar M L c.base))
  have eq : fderiv ℝ h x (basisVector i)=r.plane (Real.exp (x 0) • planarColumn M L x i) := by
    rw [show fderiv ℝ h x=_ from diff.fderiv]; exact congrArg r.plane ((planar_deriv M L x).2 i)
  rw [← eq]
  exact (ContinuousLinearMap.apply ℝ V (basisVector i)).continuous.continuousAt.tendsto.comp
    (derivative_limit_of_jets isOpen_ball b.positions.lower.lower.lower r.displacement_limit hx)

private theorem pair_limit {u v : ℕ → V} {a b : V} (h : Tendsto u atTop (𝓝 a)) (k : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => dot (u n) (v n)) atTop (𝓝 (dot a b)) :=
  tendsto_finset_sum _ (fun j _ => (tendsto_pi_nhds.mp h j).mul (tendsto_pi_nhds.mp k j))

theorem ruler_geometry_limits {c q speed M L} (r : BasedRuler c q speed M L) (b : r.SectionBounds) (p : NormalPlane r)
    (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) {x : P} (hx : x∈c.patch) :
    Tendsto (fun n => (r.sectionAt n).connection x) atTop (𝓝 0) ∧
    Tendsto (fun n => (r.sectionAt n).metric x) atTop (𝓝 (Real.exp (2*x 0) • planeMetric p.scale M L)) := by
  let col := fun i => Real.exp (x 0) • planarColumn M L x i
  have tan (i) := ruler_tangent_limit r b hx i
  have vel := ruler_velocity_limit r small hx
  have u := ruler_speed_limit r small hx
  have nz : dot r.velocity r.velocity≠0 := by
    obtain ⟨ε,he,fl⟩ := b.speed_floor
    have le := le_of_tendsto_of_tendsto tendsto_const_nhds u.abs (Eventually.of_forall (fun n => fl n x hx))
    exact abs_pos.mp (he.trans_le le)
  have mixed (i) : Tendsto (fun n => (r.sectionAt n).mixed i x) atTop (𝓝 0) := by
    simpa only [OrbitSection.mixed,p.normal] using pair_limit vel (tan i)
  have g (i j : Fin 2) : Tendsto (fun n => (r.sectionAt n).gramEntry i j x) atTop
      (𝓝 (p.scale*(col i 0*col j 0+col i 1*col j 1))) := by
    simpa only [OrbitSection.gramEntry,p.inner,zero_mul,zero_div,sub_zero,col] using
      (pair_limit (tan i) (tan j)).sub (((mixed i).mul (mixed j)).div u nz)
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_),tendsto_pi_nhds.mpr (fun i => ?_)⟩
  · simpa only [OrbitSection.connection,zero_div,Pi.zero_apply] using (mixed i).div u nz
  · have ex : Real.exp (2*x 0)=Real.exp (x 0)*Real.exp (x 0) := by rw [two_mul,Real.exp_add]
    have trig := Real.sin_sq_add_cos_sq (M*x 1+L*x 0)
    fin_cases i
    · convert g 0 0 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(p.scale*Real.exp (x 0)^2*(1+L^2))*trig
    · convert g 0 1 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(p.scale*Real.exp (x 0)^2*L*M)*trig
    · convert g 1 1 using 2
      simp [planeMetric,col,planarColumn,basisVector,ex]
      linear_combination -(p.scale*Real.exp (x 0)^2*M^2)*trig

end
end Ericksen.Phase
