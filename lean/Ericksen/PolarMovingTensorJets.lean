import Ericksen.PolarSpectralAngleRegularity
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Convergence on every compact set controls evaluation at a moving point
of the lifted cylinder. The angular coordinates may vary with the index. -/
theorem pole_moving_tensor_value {E : Type*} [PseudoMetricSpace E] {F : ℕ → V → E} {T : V → E}
    {x : ℕ → V} {o : V} (val : ∀ K : Set V,IsCompact K → TendstoUniformlyOn F T atTop K)
    (ct : ContinuousAt T o) (cv : Tendsto x atTop (𝓝 o)) : Tendsto (fun n => F n (x n)) atTop (𝓝 (T o)) := by
  have inside := cv.eventually (Metric.closedBall_mem_nhds o zero_lt_one)
  rw [Metric.tendsto_nhds];intro ε pe
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (val _ (isCompact_closedBall o 1)) _ (half_pos pe),
    inside,Metric.tendsto_nhds.mp (ct.tendsto.comp cv) _ (half_pos pe)] with n hn hm hl
  change dist (T (x n)) (T o)<ε/2 at hl
  exact (dist_triangle _ (T (x n)) _).trans_lt (by rw [dist_comm (F n _)];linarith [hn _ hm])

/-- In finite coordinate dimension, convergence of all Cartesian columns
gives convergence in the operator norm. -/
theorem pole_clm_of_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {J : ℕ → (Fin m → ℝ) →L[ℝ] E} {A : (Fin m → ℝ) →L[ℝ] E}
    (cols : ∀ i,Tendsto (fun n => J n (basisVector i)) atTop (𝓝 (A (basisVector i)))) :
    Tendsto J atTop (𝓝 A) := by
  let e : ((Fin m → ℝ) →L[ℝ] E) ≃L[ℝ] (Fin m → E) := ContinuousLinearEquiv.piRing (Fin m)
  have basis (i : Fin m) : Pi.single i (1:ℝ)=basisVector i := by
    ext j;by_cases h : j=i
    · subst j;simp [basisVector]
    · simp [basisVector,h]
  have h : Tendsto (fun n => e (J n)) atTop (𝓝 (e A)) := by
    apply tendsto_pi_nhds.mpr;intro i
    change Tendsto (fun n => J n (Pi.single i 1)) _ (𝓝 (A (Pi.single i 1)));rw [basis];exact cols i
  simpa [Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp h

/-- The empty and singleton tensor words recover the full Cartesian first
jet at a moving witness, in the Fréchet operator norm. -/
theorem pole_moving_tensor_jet {T : ℕ → V → (Fin 3 → V)} {L : V → (Fin 3 → V)} {x : ℕ → V} {o : V}
    (smooth : ContDiffAt ℝ 2 L o) (cv : Tendsto x atTop (𝓝 o))
    (jets : ∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n => poleTensorWord w (T n)) (poleTensorWord w L) atTop K) :
    Tendsto (fun n => T n (x n)) atTop (𝓝 (L o)) ∧
    Tendsto (fun n => fderiv ℝ (T n) (x n)) atTop (𝓝 (fderiv ℝ L o)) := by
  refine ⟨pole_moving_tensor_value (fun K ck => jets K ck []) smooth.continuousAt cv,pole_clm_of_columns fun i => ?_⟩
  exact pole_moving_tensor_value (F:=fun n => poleTensorWord [i] (T n)) (T:=poleTensorWord [i] L) (x:=x) (o:=o) (fun K ck => jets K ck [i])
    (((smooth.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).continuousAt) cv

/-- Compose convergent first jets of in-plane strain fields with a single
joint azimuth/strain observable. Only local C² regularity at the limit is needed. -/
theorem pole_moving_angle_derivative {T : ℕ → V → (Fin 3 → V)} {L : V → (Fin 3 → V)}
    {x : ℕ → P} {o : P} (cv : Tendsto x atTop (𝓝 o))
    (sm : ∀ n,DifferentiableAt ℝ (T n) (sliceMap (x n))) (lim : ContDiffAt ℝ 2 L (sliceMap o))
    (jets : ∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n => poleTensorWord w (T n)) (poleTensorWord w L) atTop K)
    {G : ℝ × (Fin 3 → V) → ℂ} (reg : ContDiffAt ℝ 2 G (o 1,L (sliceMap o))) :
    Tendsto (fun n => fderiv ℝ (fun y : P => G (y 1,T n (sliceMap y))) (x n)) atTop
      (𝓝 (fderiv ℝ (fun y : P => G (y 1,L (sliceMap y))) o)) := by
  obtain ⟨v,j⟩:=pole_moving_tensor_jet lim (sliceMap.continuous.continuousAt.tendsto.comp cv) jets
  let Z := ℝ × (Fin 3 → V)
  let C := (ContinuousLinearMap.proj 1 : P →L[ℝ] ℝ)
  let A (J : V →L[ℝ] (Fin 3 → V)) : P →L[ℝ] Z := C.prod (J.comp sliceMap)
  have ca : Continuous A := by
    apply continuous_clm_apply.mpr;intro p;exact continuous_const.prodMk ((ContinuousLinearMap.apply ℝ _ (sliceMap p)).continuous)
  have joint := ((continuous_apply (1:Fin 2)).continuousAt.tendsto.comp cv).prodMk_nhds v
  have dg := (reg.fderiv_right (m:=1) (by decide)).continuousAt.tendsto.comp joint
  have comp : Continuous (fun s : (Z →L[ℝ] ℂ) × (P →L[ℝ] Z) => s.1.comp s.2) := by fun_prop
  have con := comp.continuousAt.tendsto.comp (dg.prodMk_nhds (ca.continuousAt.tendsto.comp j))
  have deriv {F : V → (Fin 3 → V)} {p : P} (hf : DifferentiableAt ℝ F (sliceMap p))
      (hg : DifferentiableAt ℝ G (p 1,F (sliceMap p))) :
      fderiv ℝ (fun y : P => G (y 1,F (sliceMap y))) p = (fderiv ℝ G _).comp (A (fderiv ℝ F _)) :=
    (hg.hasFDerivAt.comp p (C.hasFDerivAt.prodMk (hf.hasFDerivAt.comp p sliceMap.hasFDerivAt))).fderiv
  rw [deriv (lim.differentiableAt (by decide)) (reg.differentiableAt (by decide))]
  exact con.congr' ((joint.eventually (reg.eventually (by decide))).mono fun n hn => (deriv (sm n) (hn.differentiableAt (by decide))).symm)
end
end Ericksen.Plane.Dilation
