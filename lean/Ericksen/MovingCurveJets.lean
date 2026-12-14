import Ericksen.PhysicalReciprocal

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Both derivatives of a scalar-parameter curve composed with a C² observation.
The acceleration term is evaluated separately from the Hessian. -/
theorem curve_chain_jets (f : E → F) (g : ℝ → E) {x : ℝ}
    (sf : ContDiffAt ℝ 2 f (g x)) (sg : ContDiffAt ℝ 2 g x) :
    deriv (f ∘ g) x=fderiv ℝ f (g x) (deriv g x) ∧
    deriv (deriv (f ∘ g)) x=fderiv ℝ (fderiv ℝ f) (g x) (deriv g x) (deriv g x)+
      fderiv ℝ f (g x) (deriv (deriv g) x) := by
  have dg:=(sg.differentiableAt (by norm_num)).hasDerivAt
  have df:=(sf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have eq : deriv (f ∘ g) =ᶠ[𝓝 x] fun y => fderiv ℝ f (g y) (deriv g y) := by
    filter_upwards [sg.eventually (by norm_num),dg.continuousAt.tendsto.eventually (sf.eventually (by norm_num))] with y a b
    exact ((b.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
      (a.differentiableAt (by norm_num)).hasDerivAt).deriv
  have dd : DifferentiableAt ℝ (deriv g) x := by
    change DifferentiableAt ℝ (fun y => fderiv ℝ g y (1:ℝ)) x
    exact ((sg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact ⟨eq.self_of_nhds,eq.deriv_eq.trans (((df.hasFDerivAt.comp_hasDerivAt x dg).clm_apply dd.hasDerivAt).deriv)⟩

private theorem applied_limit {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {L : ℕ → A →L[ℝ] B} {v : ℕ → A} {l w}
    (h : Tendsto L atTop (𝓝 l)) (k : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => L n (v n)) atTop (𝓝 (l w)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds k)

/-- At a fixed mark, convergence of the first two derivatives of the
observations and of the curve jets gives both derivatives of the compositions. -/
theorem moving_curve_jets (f : ℕ → E → F) (g : ℕ → ℝ → E) {p : E}
    (based : ∀ n,g n 0=p) (smooth : ∀ᶠ n in atTop,ContDiffAt ℝ 2 (f n) p)
    (curves : ∀ n,ContDiffAt ℝ 2 (g n) 0) {J : E →L[ℝ] F} {H : E →L[ℝ] E →L[ℝ] F}
    (first : Tendsto (fun n => fderiv ℝ (f n) p) atTop (𝓝 J))
    (second : Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) p) atTop (𝓝 H))
    {u a : E} (vel : Tendsto (fun n => deriv (g n) 0) atTop (𝓝 u))
    (acc : Tendsto (fun n => deriv (deriv (g n)) 0) atTop (𝓝 a)) :
    Tendsto (fun n => deriv (f n ∘ g n) 0) atTop (𝓝 (J u)) ∧
    Tendsto (fun n => deriv (deriv (f n ∘ g n)) 0) atTop (𝓝 (H u u + J a)) := by
  have eq := smooth.mono (fun n h => curve_chain_jets (f n) (g n) ((based n).symm ▸ h) (curves n))
  simp only [based] at eq
  exact ⟨(applied_limit first vel).congr' (eq.mono fun _ h => h.1.symm),
    ((applied_limit (applied_limit second vel) vel).add (applied_limit first acc)).congr' (eq.mono fun _ h => h.2.symm)⟩

/-- An invertible derivative of the fixed coordinate map recovers both
label-jet limits from convergent developed velocities and accelerations. -/
theorem recover_curve_jets (T : E → E) (g : ℕ → ℝ → E) {p : E}
    (based : ∀ n,g n 0=p) (st : ContDiffAt ℝ 2 T p) (curves : ∀ n,ContDiffAt ℝ 2 (g n) 0)
    (L : E ≃L[ℝ] E) (eqL : (L : E →L[ℝ] E)=fderiv ℝ T p) {w b : E}
    (vel : Tendsto (fun n => deriv (T ∘ g n) 0) atTop (𝓝 w))
    (acc : Tendsto (fun n => deriv (deriv (T ∘ g n)) 0) atTop (𝓝 b)) :
    ∃ u a : E,Tendsto (fun n => deriv (g n) 0) atTop (𝓝 u) ∧
      Tendsto (fun n => deriv (deriv (g n)) 0) atTop (𝓝 a) := by
  let H:=fderiv ℝ (fderiv ℝ T) p
  have eq n:=curve_chain_jets T (g n) ((based n).symm ▸ st) (curves n)
  simp only [based,←eqL,ContinuousLinearEquiv.coe_coe] at eq
  have v : Tendsto (fun n => deriv (g n) 0) atTop (𝓝 (L.symm w)) :=
    (L.symm.continuous.continuousAt.tendsto.comp vel).congr (fun n => by simp [(eq n).1])
  have hv:=applied_limit (H.continuous.continuousAt.tendsto.comp v) v
  refine ⟨_,L.symm (b-H (L.symm w) (L.symm w)),v,?_⟩
  exact (L.symm.continuous.continuousAt.tendsto.comp (acc.sub hv)).congr (fun n => by
    change L.symm (deriv (deriv (T ∘ g n)) 0 - H (deriv (g n) 0) (deriv (g n) 0))=_
    rw [(eq n).2]; simp [H])
end
end Ericksen.Plane
