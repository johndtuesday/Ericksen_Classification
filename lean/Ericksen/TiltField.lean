import Ericksen.TiltSymmetry

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Metric Local Compatibility Cartesian
open scoped ContDiff

/-- A concrete Cartesian field on an open germ. Independence is tested
against every real multiple of the original axial translation. -/
structure LevelSymmetry (θ τ : V → ℝ) (o : V) where
  field : V → V
  properties : ∀ᶠ x in 𝓝 o, DifferentiableAt ℝ field x ∧ along field τ x=0 ∧
    bracket (normal θ) field x=0 ∧ bracket (tangent θ) field x=0 ∧ bracket axial field x=0 ∧
    ∀ c : ℝ,field x≠c • axial x

theorem QuotientEquilibrium.second_field {s : Profiles} {U : Set V} (q : QuotientEquilibrium s U)
    {o : V} (ho : o∈U) (speed : q.a o^2+q.b o^2≠0)
    (regularLevels : ∀ x∈U, (s.jet (q.tilt x)).leading≠0)
    (vertical : ∀ x∈U,along axial q.tilt x=0 ∧ along axial q.angle x=0) :
    Nonempty (LevelSymmetry q.angle q.tilt o) := by
  let τ := q.tilt; let θ := q.angle; let z := τ o
  have reg := q.tiltSmooth o ho
  have dθ := (q.angleSmooth o ho).of_le (show (1:WithTop ℕ∞)≤2 by decide)
  have sm (Y : V → V) (hY : ContDiffAt ℝ 1 Y o) : ContDiffAt ℝ 1 (along Y τ) o :=
    (reg.fderiv_right (m := 1) (by norm_num)).clm_apply hY
  have cn : ContDiffAt ℝ 1 (normal θ) o := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    all_goals first | exact dθ.cos | exact dθ.sin | exact contDiffAt_const
  have ct : ContDiffAt ℝ 1 (tangent θ) o := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    all_goals first | exact dθ.cos | exact dθ.sin.neg | exact contDiffAt_const
  have nz : fderiv ℝ τ o≠0 := by
    intro h; apply speed
    change (fderiv ℝ τ o _) ^ 2 + (fderiv ℝ τ o _) ^ 2=0; simp [h]
  have level (S : Set V) (cs : IsPreconnected S) (sub : S⊆U) (const : ∀ x∈S,∀ y∈S,τ x=τ y)
      (x : V) (hx : x∈S) (y : V) (hy : y∈S) : q.a x=q.a y ∧ q.b x=q.b y :=
    q.level_constancy cs sub (fun w hw => const w hw x hx) (regularLevels x (sub hx)) x hx y hy
  obtain ⟨A,cA,eA⟩ := regular_level_profile q.openSet ho τ q.a (reg.of_le (by decide)) (sm _ cn) nz
    (fun _ cs sub eq x hx y hy => (level _ cs sub eq x hx y hy).1)
  obtain ⟨B,cB,eB⟩ := regular_level_profile q.openSet ho τ q.b (reg.of_le (by decide)) (sm _ ct) nz
    (fun _ cs sub eq x hx y hy => (level _ cs sub eq x hx y hy).2)
  let R := fun t => B t/t; let S := fun t => (s.P-A t)/t
  have nz0 : z≠0 := (q.regular o ho).nonzero
  have nzB : A z^2+B z^2≠0 := by simpa only [eA.self_of_nhds,eB.self_of_nhds] using speed
  have cA' := cA.eventually (by decide); have cB' := cB.eventually (by decide)
  have good : ∀ᶠ t in 𝓝 z,t≠0 ∧ A t^2+B t^2≠0 := (continuousAt_id.eventually_ne nz0).and
    (((cA.continuousAt.pow 2).add (cB.continuousAt.pow 2)).eventually_ne nzB)
  have cd {F : ℝ → ℝ} {y : ℝ} (c : ContDiffAt ℝ 1 F y) : ContinuousAt (deriv F) y :=
    ((c.fderiv_right (m := 0) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))).continuousAt
  have cβ : ∀ᶠ y in 𝓝 z,ContinuousAt (symmetryRate A B R S) y := by
    filter_upwards [cA',cB',good] with y hA hB h
    have RA : ContinuousAt R y := hB.continuousAt.div continuousAt_id h.1
    have SA : ContinuousAt S y := (continuousAt_const.sub hA.continuousAt).div continuousAt_id h.1
    exact ((hB.continuousAt.mul ((cd hB).add RA)).add (hA.continuousAt.mul ((cd hA).sub SA))).div
      ((hA.continuousAt.pow 2).add (hB.continuousAt.pow 2)) h.2
  obtain ⟨L,pos,dL⟩ := positive_factor _ z cβ
  let K := levelField θ τ A B L
  have pull : Tendsto τ (𝓝 o) (𝓝 z) := reg.continuousAt.tendsto
  refine ⟨⟨K,?_⟩⟩
  filter_upwards [q.openSet.mem_nhds ho,eventually_eventually_nhds.mpr eA,eventually_eventually_nhds.mpr eB,
    pull.eventually cA',pull.eventually cB',pull.eventually good,pull.eventually dL] with x hx ea eb hA hB hg hl
  change q.a =ᶠ[𝓝 x] A ∘ τ at ea; change q.b =ᶠ[𝓝 x] B ∘ τ at eb
  have h := q.first_balances hx
  have nr : along (normal θ) θ x=R (τ x) := by
    apply (eq_div_iff hg.1).2
    have w : q.b x=B (τ x) := eb.self_of_nhds
    change _*τ x=B (τ x); rw [← w,h.1,mul_comm]
  have ts : along (tangent θ) θ x=S (τ x) := by
    apply (eq_div_iff hg.1).2
    have w : q.a x=A (τ x) := ea.self_of_nhds
    change _*τ x=s.P-A (τ x); rw [← w,h.2.1]; ring
  have dθx := (q.angleSmooth x hx).differentiableAt (by norm_num)
  have dτx := (q.tiltSmooth x hx).differentiableAt (by norm_num)
  have dt := angle_frame_diff _ dθx
  have dK : DifferentiableAt ℝ K x := by
    have s1 := (hl.differentiableAt.neg.mul (hB.differentiableAt le_rfl)).comp x dτx
    have s2 := (hl.differentiableAt.mul (hA.differentiableAt le_rfl)).comp x dτx
    exact (s1.smul dt.1).add (s2.smul dt.2)
  obtain ⟨ker,n,t,v⟩ := level_field_brackets θ τ A B R S L dθx (q.tiltSmooth x hx)
    (hA.differentiableAt le_rfl) (hB.differentiableAt le_rfl) ea eb hg.2 nr ts (vertical x hx).1 (vertical x hx).2 hl
  exact ⟨dK,ker,n,t,v,level_field_independent _ _ _ _ _ _ (pos _) hg.2⟩

end
end Ericksen.Tilt
