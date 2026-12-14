import Ericksen.PolarPhysicalBalancePatches

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- On the enlarged disk a finite section at height near the selected pole
has log-coordinate phase of size at most a constant times its zoom radius. -/
theorem pole_linear_disk_values {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {e : ℝ} (ctl : PoleLinearControl g e) :
    ∃ B : ℝ,0≤B ∧ ∀ {δ : ℝ},0<δ → ∀ {h : ℝ},3/4≤|h| → 0<Real.cos e*h → ∀ k x,
      x∈poleLogDisk (Real.log (3/2)) → ‖poleDevelopedPhase g δ h k x‖≤B*δ := by
  obtain ⟨C,pC,_,tube⟩:=ctl
  refine ⟨6*C,by positivity,?_⟩
  intro δ pd h height signed k x hx
  let y:=poleZoomLabel δ h k (sliceMap x)
  let r:=Real.exp (tubeLogPolar y 1)
  let v:=poleDevelopedCartesian g y
  let A:=polePlaneAmplitude v
  have pA : 0≤A:=Real.sqrt_nonneg _
  have disk : Real.exp (x 0)<3/2:=(Real.lt_log_iff_exp_lt (by norm_num)).mp hx
  obtain ⟨floor,side,_⟩:=pole_zoom_shell_radius pd le_rfl height k x disk spinRate
  have side' : 0<Real.cos e*Real.cos (tubeShellLabel spinRate y).val.1:=by
    rcases mul_pos_iff.mp signed with s|s <;> rcases mul_pos_iff.mp side with t|t
    · exact mul_pos s.1 t.2
    · linarith [s.2,t.1]
    · linarith [s.2,t.1]
    · exact mul_pos_of_neg_of_neg s.1 t.2
  have bound:=tube y side'
  have rad : Real.exp (y 0)=δ*Real.exp (x 0):=by simp [y,poleZoomLabel,sliceMap,Real.exp_add,Real.exp_log pd]
  change A*r^2≤C*Real.exp (y 0) at bound
  rw [rad] at bound
  have rr : (1:ℝ)/2≤r^2:=by change 3/4≤r at floor;nlinarith [sq_nonneg (r-3/4)]
  have up : A≤3*C*δ:=by
    have ve:=mul_le_mul_of_nonneg_left rr pA
    nlinarith only [bound,ve,mul_le_mul_of_nonneg_left disk.le (mul_nonneg pC pd.le)]
  have val:=(pole_log_covector_upper x v pA (by exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm.le))
  exact val.trans (by nlinarith only [mul_le_mul_of_nonneg_left disk.le pA,up,mul_nonneg pC pd.le])

/-- On an approach sequence with the two physical symbol limits, each
lifted interior ball can be chosen with bounded jets of the phase divided
by the physical zoom radius. The same tail works at every fixed order. -/
theorem pole_annular_phase_jets {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (ctl : PoleLinearControl g e)
    (z : ℕ→shellStrip) (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e)) (k : ℕ→ℤ) :
    let δ:=fun n=>Real.sin (z n).val.1
    let h:=fun n=>Real.cos (z n).val.1
    PoleFinitePatches g δ h k → PoleSymbolLimits g δ h k →
    ∀ p∈poleLogDisk (Real.log (3/2)),∃ R>0,closedBall p R⊆poleLogDisk (Real.log (3/2)) ∧ ∃ J : ℕ,
      ∀ j,UniformJets j (ball p R) (fun n x=>(δ (n+J))⁻¹ • poleDevelopedPhase g (δ (n+J)) (h (n+J)) (k (n+J)) x) := by
  intro δ h finite limits p hp
  have pd (n) : 0<δ n:=Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2
  have hc : Tendsto h atTop (𝓝 (Real.cos e)):=Real.continuous_cos.continuousAt.tendsto.comp near
  have cs : |Real.cos e|=1:=by rcases pole with rfl|rfl <;> simp
  have sq : Real.cos e*Real.cos e=1:=by rcases pole with rfl|rfl <;> simp
  have m:=hc.const_mul (Real.cos e);rw [sq] at m
  have hgt:=hc.abs;rw [cs] at hgt
  obtain ⟨I,tail⟩:=eventually_atTop.mp ((hgt.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ)<1))).and
    (m.eventually (Ioi_mem_nhds zero_lt_one)))
  obtain ⟨R,pr,sub,K,F,jets,eq⟩:=finite p hp
  obtain ⟨N,α,β,sym,eig,pa,pb,lim⟩:=limits
  let a : Sym:=![1,0,1];let l : Sym:=![N 1 1,-N 0 1,N 0 0]
  have independent:=pole_metric_symbols_independent N sym eig
  have nd:=polar_weighted_symbol_margins pa pb independent
    (normal_det_neg a l (by norm_num [a]) (by change (0:ℝ)<1*1-0^2;norm_num) independent).ne
  let b:=fun n=>poleDevelopedPhase g (δ (n+K)) (h (n+K)) (k (n+K))
  let A:=fun n x=>poleZoomSymbols g (δ (n+K)) (h (n+K)) (k (n+K)) x
  have rows : PolarRawRows (ball p R) b (fun n x=>(A n x).1) (fun n x=>(A n x).2) F (fun n=>δ (n+K)) (α • a) (β • l):=
    ⟨jets,fun x _=>((lim x).1.comp (tendsto_add_atTop_nat K)),fun x _=>((lim x).2.comp (tendsto_add_atTop_nat K)),eq⟩
  let σ:=fun n=>n+I
  obtain ⟨B,pB,bd⟩:=pole_linear_disk_values g ctl
  have lin : ∃ C : ℝ,0≤C ∧ ∀ n x,x∈ball p R → ‖b (σ n) x‖≤C*δ (σ n+K):=by
    refine ⟨B,pB,?_⟩;intro n x hx
    have cap:=tail (σ n+K) (by dsimp [σ];omega)
    exact bd (pd _) cap.1.le cap.2 _ _ (sub (ball_subset_closedBall hx))
  obtain ⟨J,j⟩:=pole_radius_scaled_jets pr (polar_rows_reindex rows σ (tendsto_add_atTop_nat I)) (fun _=>pd _) nd.1 nd.2 lin
  exact ⟨R,pr,sub,J+I+K,fun v=>by simpa only [Function.comp_apply,σ,b,Nat.add_assoc] using j v⟩

end
end Ericksen.Plane.Dilation
