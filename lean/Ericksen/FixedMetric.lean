import Ericksen.TranslationReduction
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian Compatibility
open scoped ContDiff

theorem gram_pair_swap (J : Mat) : tracePair (J.transpose*J)=tracePair (J*J.transpose) := by
  have t (A B : Mat) : tr (A*B)=tr (B*A) := Matrix.trace_mul_comm _ _
  simp [tracePair,t J.transpose J,adjugate_mul_distrib,t J.adjugate J.transpose.adjugate]

private lemma entry {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => chartJac f z i j) x :=
  (((contDiffAt_pi.mp hf i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private lemma swap {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) (i j k : Fin 3) :
    partialD j (fun z => chartJac f z i k) x=partialD k (fun z => chartJac f z i j) x := by
  have cv := commutes_on_scalar (fun _ => basisVector k) (fun _ => basisVector j) (fun z => f z i) x
    (contDiffAt_pi.mp hf i) (differentiableAt_const _) (differentiableAt_const _)
  symm; simpa [chartJac,partialD,along,bracket,sub_eq_zero] using cv

private lemma dp {a b : Fin 3 → V → ℝ} {x : V}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ i, DifferentiableAt ℝ (b i) x) (j : Fin 3) :
    partialD j (fun z => ∑ i, a i z*b i z) x =
    ∑ i, (a i x*partialD j (b i) x+b i x*partialD j (a i) x) := by
  simp [partialD,fderiv_sum (fun i _ => (ha i).mul (hb i)),ContinuousLinearMap.sum_apply,fderiv_mul (ha _) (hb _)]


/-- At a regular point a locally constant Cartesian Gram matrix forces every Cartesian Hessian entry to vanish. -/
theorem constant_gram_hessian {f : V → V} {x : V} {M : Mat} (reg : ContDiffAt ℝ 2 f x)
    (invert : (jac f x).det≠0) (germ : pullMetric f =ᶠ[𝓝 x] fun _ => M) :
    ∀ i j k,partialD k (fun z => chartJac f z i j) x=0 := by
  let J := chartJac f
  let D (i j k : Fin 3) := ∑ a, J x a k * partialD i (fun z => J z a j) x
  have sym (i j k) : D i j k=D j i k := by simp only [D,J,swap reg _ i j]
  have skew (i j k) : D i j k+D i k j=0 := by
    have e : (fun z => pullMetric f z k j) =ᶠ[𝓝 x] fun _ => M k j :=
      germ.mono fun z h => congrFun (congrFun h k) j
    have de : partialD i (fun z => pullMetric f z k j) x=0 := by simp [partialD,e.fderiv_eq]
    change partialD i (fun z => ∑ a, J z a k*J z a j) x=0 at de
    rw [dp (fun a => entry reg a k) (fun a => entry reg a j),Finset.sum_add_distrib] at de
    exact de
  have zero (i j k) : D i j k=0 := by
    linarith [skew i j k,skew k i j,skew j k i,sym i k j,sym k j i,sym j i k]
  have unit : IsUnit (J x).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose, isUnit_iff_ne_zero]
    change (chartJac f x).det≠0
    rw [chartJac_eq (reg.differentiableAt (by norm_num))]
    exact invert
  intro a j i
  let h : V := fun b => partialD i (fun z => J z b j) x
  have eq : (J x).transpose.mulVec h=0 := by funext k; exact zero i j k
  have all := Matrix.mulVec_injective_iff_isUnit.mpr unit (eq.trans (Matrix.mulVec_zero _).symm)
  exact congrFun all a
theorem affine_of_constant_gram (c : Chart) {M : Mat}
    (fixed : pullMetric (placed c) =ᶠ[𝓝 c.base.coords] fun _ => M) : affinePositive c := by
  apply affineOfHessianZero c
  apply BlockStress.near_of_eventually c.openSource c.hasBase
  filter_upwards [c.openSource.mem_nhds c.hasBase,eventually_eventually_nhds.mpr fixed] with x hx germ
  let f := placed c
  have reg : ContDiffAt ℝ 2 f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  exact constant_gram_hessian reg (c.oriented x hx).ne' germ

/-- A twice continuously differentiable map with orthogonal Jacobian on a neighborhood is one fixed Euclidean motion there, with either orientation. -/
theorem rigid_of_unit_gram {f : V → V} {o : V} (sm : ContDiffAt ℝ 2 f o)
    (gram : pullMetric f =ᶠ[𝓝 o] fun _ => 1) : ∃ m : Motion,f =ᶠ[𝓝 o] m.act := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp ((sm.eventually (by norm_num)).and (eventually_eventually_nhds.mpr gram))
  let J:=chartJac f
  have orth (x) (hx : x∈Metric.ball o r) : (J x).transpose*J x=1 := (H hx).2.self_of_nhds
  have atO : o∈Metric.ball o r := Metric.mem_ball_self hr
  have fixed (x) (hx : x∈Metric.ball o r) : J x=J o := by
    ext i j
    apply Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball o r).isPreconnected
      (f:=fun z => J z i j) (fun z hz => (entry (H hz).1 i j).differentiableWithinAt) _ hx atO
    intro z hz
    have inv : (jac f z).det≠0 := by
      have h:=congrArg Matrix.det (orth z hz)
      rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
      intro bad; rw [← chartJac_eq ((H hz).1.differentiableAt (by norm_num))] at bad
      change (J z).det=0 at bad
      simp [bad] at h
    apply ContinuousLinearMap.ext; intro w
    conv_lhs => rw [← Cartesian.basis_sum w]
    simp only [map_sum,map_smul]
    have h (k) := constant_gram_hessian (H hz).1 inv (H hz).2 i j k
    simp only [partialD] at h
    simp [J,h]
  let L:=Cartesian.linear (J o)
  have der (z) (hz : z∈Metric.ball o r) : fderiv ℝ f z=L := by
    ext w i
    have eq:=congrFun (congrArg (fun m : Mat => m.mulVec w) (fixed z hz)) i
    change (J z).mulVec w i=(J o).mulVec w i at eq
    rw [show J z=jac f z from chartJac_eq ((H hz).1.differentiableAt (by norm_num)),mat_action] at eq
    exact eq
  obtain ⟨b,law⟩:=Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball o r).isPreconnected
    (f:=f) (g:=fun x => L x) (fun z hz => ((H hz).1.differentiableAt (by norm_num)).differentiableWithinAt)
    L.differentiable.differentiableOn (fun z hz => (der z hz).trans L.hasFDerivAt.fderiv.symm)
  exact ⟨⟨J o,orth o atO,b⟩,Filter.mem_of_superset (Metric.ball_mem_nhds o hr) (fun _ hx => law hx)⟩
end
end Ericksen.Frame
