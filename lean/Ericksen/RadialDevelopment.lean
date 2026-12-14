import Ericksen.CompactFlow

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Metric Local
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Cartesian direction is carried as a constant part of the ODE state. -/
def rayField (G : Fin 3 → E → E) (p : V × E) : V × E :=
  (0,∑ i, p.1 i • G i p.2)

theorem rayField_smooth (G : Fin 3 → E → E) (reg : ∀ i, ContDiff ℝ 1 (G i)) :
    ContDiff ℝ 1 (rayField G) := by
  apply ContDiff.prodMk contDiff_const
  apply ContDiff.sum; intro i _
  exact (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff.comp contDiff_fst).smul ((reg i).comp contDiff_snd))

def rayEndpoint {G : Fin 3 → E → E} {R : ℝ} (f : BoundedFlow (rayField G) R) (a : E) (x : V) :=
  (f.path (f.time⁻¹ • x,a) f.time).2

private lemma in_bound {G : Fin 3 → E → E} {R : ℝ} (f : BoundedFlow (rayField G) R)
    (pr : 1≤R) {a : E} (ha : ‖a‖≤R) {x : V} (hx : ‖x‖≤f.time) : ‖(f.time⁻¹ • x,a)‖≤R := by
  rw [Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr f.time_pos).le]
  exact ⟨(by calc f.time⁻¹ * ‖x‖ ≤ f.time⁻¹*f.time := mul_le_mul_of_nonneg_left hx (inv_pos.mpr f.time_pos).le
                  _ = 1 := inv_mul_cancel₀ f.time_pos.ne'
                  _ ≤ _ := pr),ha⟩

theorem rayEndpoint_stability {G : Fin 3 → E → E} {R : ℝ} (f : BoundedFlow (rayField G) R)
    (pr : 1≤R) {a b : E} (ha : ‖a‖≤R) (hb : ‖b‖≤R) {x : V} (hx : ‖x‖≤f.time) :
    dist (rayEndpoint f a x) (rayEndpoint f b x)≤f.stability*dist a b := by
  have h := f.dependence _ (in_bound f pr ha hx) _ (in_bound f pr hb hx) f.time ⟨f.time_pos.le,le_rfl⟩
  exact (le_max_right _ _).trans (by simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using h)

theorem rayEndpoint_uniform_limit {G : Fin 3 → E → E} {R : ℝ} (f : BoundedFlow (rayField G) R)
    (pr : 1≤R) {a : ℕ → E} {b : E} (ha : ∀ n, ‖a n‖≤R) (hb : ‖b‖≤R)
    (lim : Tendsto a atTop (𝓝 b)) :
    TendstoUniformlyOn (fun n => rayEndpoint f (a n)) (rayEndpoint f b) atTop (closedBall 0 f.time) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε pos
  have le := (Metric.tendsto_nhds.mp lim (ε/f.stability) (div_pos pos f.stability_pos))
  filter_upwards [le] with n hn x hx
  rw [mem_closedBall,dist_zero_right] at hx
  have est := rayEndpoint_stability f pr (ha n) hb hx
  simpa [dist_comm] using est.trans_lt (show f.stability*dist (a n) b<ε by
    rw [mul_comm]; exact (lt_div_iff₀ f.stability_pos).mp hn)

private lemma unique_segment [FiniteDimensional ℝ E] (F : E → E) (reg : ContDiff ℝ 1 F)
    {T : ℝ} {p q : ℝ → E} (dp : ∀ t∈Icc (0:ℝ) T, HasDerivAt p (F (p t)) t)
    (dq : ∀ t∈Icc (0:ℝ) T, HasDerivAt q (F (q t)) t) (base : p 0=q 0) :
    EqOn p q (Icc (0:ℝ) T) := by
  have cp : ContinuousOn p (Icc 0 T) := fun t h => (dp t h).continuousAt.continuousWithinAt
  have cq : ContinuousOn q (Icc 0 T) := fun t h => (dq t h).continuousAt.continuousWithinAt
  obtain ⟨A,ba⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  obtain ⟨B,bb⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  let K := closedBall (0:E) (max A B)
  obtain ⟨D,bd⟩ := (isCompact_closedBall (0:E) (max A B)).exists_bound_of_continuousOn
    (reg.continuous_fderiv le_rfl).continuousOn
  let L : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  have lip : LipschitzOnWith L F K :=
    (convex_closedBall 0 _).lipschitzOnWith_of_nnnorm_fderiv_le (fun _ _ => reg.differentiable le_rfl _)
      (fun x h => (bd x h).trans (le_max_left _ _))
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K) (fun _ _ => lip)
    cp (fun t h => (dp t (Ico_subset_Icc_self h)).hasDerivWithinAt) _ cq
    (fun t h => (dq t (Ico_subset_Icc_self h)).hasDerivWithinAt) _ base
  · intro t ht; rw [mem_closedBall,dist_zero_right]; exact (ba t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
  · intro t ht; rw [mem_closedBall,dist_zero_right]; exact (bb t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)

/-- The map on the common ball agrees with an actual Cartesian solution at every
endpoint whose radial segment stays in the physical solution domain. -/
theorem rayEndpoint_agrees [FiniteDimensional ℝ E] (G : Fin 3 → E → E) (reg : ∀ i, ContDiff ℝ 1 (G i))
    {R : ℝ} (f : BoundedFlow (rayField G) R) (pr : 1≤R) {S : V → E} {U : Set V} {y x : V}
    (hs : ‖S y‖≤R) (hx : ‖x‖≤f.time)
    (seg : ∀ t∈Icc (0:ℝ) 1, y+t • x∈U)
    (ds : ∀ z∈U, DifferentiableAt ℝ S z)
    (law : ∀ z∈U, ∀ i, fderiv ℝ S z (basisVector i)=G i (S z)) :
    rayEndpoint f (S y) x=S (y+x) := by
  let u := f.time⁻¹ • x
  let p := (u,S y)
  let line := fun t : ℝ => y+t • u
  let q := fun t : ℝ => (u,S (line t))
  have start := in_bound f pr hs hx
  have dq (t) (ht : t∈Icc 0 f.time) : HasDerivAt q (rayField G (q t)) t := by
    have a : t/f.time∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 f.time_pos.le,(div_le_one f.time_pos).mpr ht.2⟩
    have mem : line t∈U := by simpa [line,u,smul_smul,div_eq_mul_inv] using seg _ a
    have der : HasDerivAt line u t := by simpa [line] using ((hasDerivAt_id t).smul_const u).const_add y
    have du : u=∑ i, u i • basisVector i := by ext j; simp [basisVector]
    have rhs : fderiv ℝ S (line t) u=∑ i, u i • G i (S (line t)) := by
      conv_lhs => rw [du,map_sum]; simp only [map_smul,law _ mem]
    have dd := (ds _ mem).hasFDerivAt.comp_hasDerivAt t der
    exact (hasDerivAt_const t u).prodMk (rhs ▸ dd)
  have same := unique_segment (rayField G) (rayField_smooth G reg)
    (f.equation p start) dq (by simpa [q,line,p] using f.start p start)
  have out := congrArg Prod.snd (same (show f.time∈Icc (0:ℝ) f.time from ⟨f.time_pos.le,le_rfl⟩))
  simpa only [rayEndpoint,q,line,p,u,smul_smul,mul_inv_cancel₀ f.time_pos.ne',one_smul] using out

theorem rayEndpoint_germ [FiniteDimensional ℝ E] (G : Fin 3 → E → E) (reg : ∀ i, ContDiff ℝ 1 (G i))
    {R} (f : BoundedFlow (rayField G) R) (pr : 1≤R) {S : V → E} {U : Set V} {y : V}
    (near : U∈𝓝 y) (hs : ‖S y‖≤R) (ds : ∀ z∈U, DifferentiableAt ℝ S z)
    (law : ∀ z∈U, ∀ i, fderiv ℝ S z (basisVector i)=G i (S z)) :
    rayEndpoint f (S y) =ᶠ[𝓝 0] fun x => S (y+x) := by
  obtain ⟨r,pos,b⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds (0:V) (lt_min pos f.time_pos)] with x hx
  rw [mem_ball,dist_zero_right,lt_min_iff] at hx
  apply rayEndpoint_agrees G reg f pr hs hx.2.le _ ds law
  intro t ht; apply b; rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx.1

end
end Ericksen.Frame
