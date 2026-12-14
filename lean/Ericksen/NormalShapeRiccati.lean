import Ericksen.SimpleNormalDistance
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Differentiating the straight-normal equation gives the Cartesian
Riccati equation on every test vector. -/
theorem straight_normal_riccati {n : V → V} {z : V} (sn : ContDiffAt ℝ 2 n z)
    (straight : ∀ᶠ x in 𝓝 z,fderiv ℝ n x (n x)=0) (v : V) :
    fderiv ℝ (fun x=>fderiv ℝ n x v) z (n z)= -fderiv ℝ n z (fderiv ℝ n z v) := by
  have dn:=sn.differentiableAt (by decide)
  have dj:=(sn.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have eq : (fun x=>fderiv ℝ n x (n x)) =ᶠ[𝓝 z] fun _=>0:=straight
  have zero:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_clm_apply dj dn,fderiv_const] at zero
  rw [fderiv_clm_apply dj (differentiableAt_const v)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,fderiv_const,ContinuousLinearMap.zero_apply,map_zero,zero_add,add_zero] at zero ⊢
  change fderiv ℝ n z (0:V)+fderiv ℝ (fderiv ℝ n) z (n z) v=_
  rw [map_zero,zero_add,(sn.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq (n z) v]
  change fderiv ℝ n z (fderiv ℝ n z v)+fderiv ℝ (fderiv ℝ n) z v (n z)=0 at zero
  exact eq_neg_of_add_eq_zero_right zero

/-- The derivative of the measured divergence in the normal direction
is minus the trace of the square of the normal derivative matrix. -/
theorem straight_normal_mean_rate {n : V → V} {z : V} (sn : ContDiffAt ℝ 2 n z)
    (straight : ∀ᶠ x in 𝓝 z,fderiv ℝ n x (n x)=0) :
    fderiv ℝ (fun x=>(jac n x).trace) z (n z)= -((jac n z)*(jac n z)).trace := by
  let J:=fderiv ℝ n
  have dj:=(sn.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have col (i : Fin 3) : DifferentiableAt ℝ (fun x=>J x (basisVector i)) z:=dj.clm_apply (differentiableAt_const _)
  have e (i : Fin 3) : fderiv ℝ (fun x=>J x (basisVector i) i) z (n z)= -((jac n z)*(jac n z)) i i:=by
    have h:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp (col i).hasFDerivAt i).fderiv) (n z)
    change fderiv ℝ (fun x=>J x (basisVector i) i) z (n z)=fderiv ℝ (fun x=>J x (basisVector i)) z (n z) i at h
    rw [h,straight_normal_riccati sn straight];change -(fderiv ℝ n z (fderiv ℝ n z (basisVector i))) i=_
    rw [←mat_action];rfl
  change fderiv ℝ (fun x=>∑ i,J x (basisVector i) i) z (n z)=_
  rw [fderiv_sum (A:=fun i x=>J x (basisVector i) i) (fun i _=>differentiableAt_pi.mp (col i) i),ContinuousLinearMap.sum_apply]
  simp only [e,Finset.sum_neg_distrib];rfl

/-- Any single-valued profile with a smooth pullback along a regular
scalar is smooth at the base value, via its local transverse section. -/
theorem smooth_profile_of_regular_pullback {u F : V → ℝ} {H : ℝ → ℝ} {z : V}
    (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z≠0) (sf : ContDiffAt ℝ ∞ F z)
    (law : ∀ᶠ x in 𝓝 z,F x=H (u x)) : ContDiffAt ℝ ∞ H (u z) := by
  obtain ⟨e,hz,_,si,last⟩:=regular_scalar_coordinate su reg
  let b:=e z
  let sec:=fun s : ℝ=>(![b 0,b 1,s] : V)
  have mark : sec (u z)=b:=by ext i;fin_cases i <;> simp [sec,b,last]
  have ds : ContDiff ℝ ∞ sec:=by apply contDiff_pi.mpr;intro i;fin_cases i;exact contDiff_const;exact contDiff_const;exact contDiff_id
  let X:ℝ → V:=e.symm ∘ sec
  have step : ContDiffAt ℝ ∞ X (u z):=ContDiffAt.comp (g:=(e.symm : V → V)) (f:=sec) (u z) (mark.symm ▸ si) ds.contDiffAt
  have mx : X (u z)=z:=by change e.symm (sec (u z))=z;rw [mark,e.left_inv hz]
  have ht : Tendsto X (𝓝 (u z)) (𝓝 z):=by simpa only [mx] using step.continuousAt.tendsto
  have sc : Tendsto sec (𝓝 (u z)) (𝓝 b):=by simpa only [mark] using ds.continuous.tendsto (u z)
  apply (ContDiffAt.comp (g:=F) (f:=X) (u z) (mx.symm ▸ sf) step).congr_of_eventuallyEq
  filter_upwards [ht.eventually law,sc.eventually (e.open_target.mem_nhds (e.map_source hz))] with s eq mem
  have ux : u (X s)=s:=by change u (e.symm (sec s))=s;rw [←last,e.right_inv mem];rfl
  rw [ux] at eq;exact eq.symm

/-- Both shape traces are smooth scalar readings on the marked distance
levels. Smoothness of the given mean profile follows from the regular
distance and the measured normal; it is not assumed separately. -/
theorem normal_shape_traces {r : V → ℝ} {n : V → V} {H : ℝ → ℝ} {z : V}
    (sr : ContDiffAt ℝ ∞ r z) (sn : ContDiffAt ℝ ∞ n z)
    (law : ∀ᶠ x in 𝓝 z,invariantGradient r x=n x ∧ dot (n x) (n x)=1 ∧
      fderiv ℝ n x (n x)=0 ∧ (jac n x).trace=H (r x)) :
    ContDiffAt ℝ ∞ H (r z) ∧ ∀ᶠ x in 𝓝 z,(jac n x).trace=H (r x) ∧ ((jac n x)*(jac n x)).trace= -deriv H (r x) := by
  have reg : invariantGradient r z≠0:=by
    rw [law.self_of_nhds.1];intro bad;have one:=law.self_of_nhds.2.1;rw [bad] at one;simp [dot] at one
  have smooth : ContDiffAt ℝ ∞ (fun x=>(jac n x).trace) z:=by
    change ContDiffAt ℝ ∞ (fun x=>∑ i,fderiv ℝ n x (basisVector i) i) z
    exact ContDiffAt.sum fun i _=>contDiffAt_pi.mp ((sn.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const) i
  have hs:=smooth_profile_of_regular_pullback sr reg smooth (law.mono fun _ h=>h.2.2.2)
  refine ⟨hs,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr law,(sn.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
    (sr.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),sr.continuousAt.tendsto.eventually ((hs.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide))] with x h dn dr dh
  have eq : (fun y=>(jac n y).trace) =ᶠ[𝓝 x] H ∘ r:=h.mono fun _ k=>k.2.2.2
  have rt:=straight_normal_mean_rate dn (h.mono fun _ k=>k.2.2.1)
  rw [eq.fderiv_eq,fderiv_comp x (dh.differentiableAt (by decide)) (dr.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,invariant_differential,h.self_of_nhds.1,h.self_of_nhds.2.1] at rt
  change deriv H (r x)= -_ at rt
  exact ⟨h.self_of_nhds.2.2.2,by linarith only [rt]⟩

/-- Two measured principal curvatures are determined up to permutation
by their sum and the sum of their squares, also at an umbilic point. -/
theorem principal_pair_on_level {a b c d : ℝ} (sum : a+b=c+d) (sq : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have product : (a-c)*(a-d)=0:=by
    have hd : d=a+b-c:=by linarith
    rw [hd] at sq ⊢;linear_combination sq/2
  rcases mul_eq_zero.mp product with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h,by linarith⟩
  · exact Or.inr ⟨sub_eq_zero.mp h,by linarith⟩
end
end Ericksen.Variable
