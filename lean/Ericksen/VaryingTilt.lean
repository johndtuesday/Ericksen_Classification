import Ericksen.TiltExceptional
namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Compatibility Cartesian
open scoped ContDiff

theorem frequently_regular_level (τ : V → ℝ) (o : V) (reg : ContDiffAt ℝ 1 τ o)
    (speed : fderiv ℝ τ o≠0) {Z : Set ℝ} (finite : Z.Finite) :
    ∃ᶠ x in 𝓝 o,τ x∉Z := by
  classical
  apply Classical.byContradiction; intro h
  have bad : ∀ᶠ x in 𝓝 o,τ x∈Z := (Filter.not_frequently.mp h).mono fun _ e => not_not.mp e
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (bad.and (reg.eventually (by decide)))
  let S := ball o r
  have base : o∈S := mem_ball_self pr
  have f : (τ '' S).Finite := finite.subset (by rintro _ ⟨x,hx,rfl⟩; exact (sub hx).1)
  have c := (convex_ball o r).isPreconnected.image τ (fun x hx => (sub hx).2.continuousAt.continuousWithinAt)
  have eq : τ =ᶠ[𝓝 o] fun _ => τ o := by
    filter_upwards [ball_mem_nhds o pr] with x hx
    apply Classical.byContradiction; intro ne
    exact c.infinite_of_nontrivial ⟨_,⟨x,hx,rfl⟩,_,⟨o,base,rfl⟩,ne⟩ f
  exact speed (by simp [eq.fderiv_eq])

/-- Physical varying-tilt result, with no supplied nonvanishing coefficient,
longitudinal slopes, second vector field or potential on the quotient. -/
theorem AdaptedTranslation.nearby_common_killing {c : Chart} {s : Profiles} (h : AdaptedTranslation c s)
    (inc : incompressible c) (v : V) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (speed : (along (normal h.θ) h.τ c.base.coords)^2+(along (tangent h.θ) h.τ c.base.coords)^2≠0)
    {b : SpectralEnd} {I : Set ℝ} (B : SpectralBranch s b I) (level : h.τ c.base.coords∈I) :
    ∃ᶠ x in 𝓝 c.base.coords,∃ K : V → V,∀ᶠ z in 𝓝 x,DifferentiableAt ℝ K z ∧ along K h.τ z=0 ∧
      bracket axial K z=0 ∧ (∀ a : ℝ,K z≠a • axial z) ∧ rate (fderiv ℝ K z) 0 ∧
      kills (fun y v w => pulledMetric c ⟨y⟩ v w) K z := by
  let o := c.base.coords
  have dτ := h.smooth.self_of_nhds.2.1
  have dθ := h.smooth.self_of_nhds.1.differentiableAt (by norm_num)
  have nz : fderiv ℝ h.τ o≠0 := by intro e; apply speed; change (fderiv ℝ h.τ o _)^2+(fderiv ℝ h.τ o _)^2=0; simp [e]
  have fq := frequently_regular_level h.τ o (dτ.of_le (by decide)) nz (b.exceptional_finite B.speed)
  have speedn (X : V → V) (dx : DifferentiableAt ℝ X o) : DifferentiableAt ℝ (along X h.τ) o :=
    ((dτ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply dx
  obtain ⟨dn,dt⟩ := angle_frame_diff _ dθ
  have spr := (((speedn _ dn).continuousAt.pow 2).add ((speedn _ dt).continuousAt.pow 2)).eventually_ne speed
  obtain ⟨P,Q,U,q,ho,θ,τ,_⟩ := h.physical_quotient inc v push
  have meas : ∀ᶠ z in 𝓝 o,∀ v w,pulledMetric c ⟨z⟩ v w=profileRuler h.θ h.τ (pullbackProfile s) z v w := by
    filter_upwards [h.shape,c.openSource.mem_nhds c.hasBase] with z hz src
    have df : DifferentiableAt ℝ (placed c) z := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).differentiableAt (by simp)
    intro v w; rw [← material_ruler,← hz]
    change dot ((jac (placed c) z).mulVec v) ((jac (placed c) z).mulVec w)=dot (((chartJac (placed c) z).transpose*chartJac (placed c) z).mulVec v) w
    rw [chartJac_eq df,← mulVec_mulVec]; change dotProduct _ _=dotProduct _ _
    rw [dotProduct_mulVec,mulVec_transpose]
  have inI := dτ.continuousAt.tendsto.eventually (B.openSet.mem_nhds level)
  have um : ∀ᶠ x in 𝓝 o,x∈U := q.openSet.mem_nhds ho
  apply (fq.and_eventually ((um.and spr).and
    ((eventually_eventually_nhds.mpr (h.vertical.and inI)).and (eventually_eventually_nhds.mpr meas)))).mono
  intro x hx
  obtain ⟨ne,⟨mem,sp⟩,info,metric⟩ := hx
  have tx : ContinuousAt h.τ x := τ ▸ (q.tiltSmooth x mem).continuousAt
  have off := tx.tendsto.eventually ((b.exceptional_finite B.speed).isClosed.isOpen_compl.mem_nhds ne)
  obtain ⟨N,op,mark,sub,ok⟩ := BlockStress.near_of_eventually q.openSet mem (info.and off)
  let a := q.restrict op sub
  have e : a.angle=h.θ := θ
  have t : a.tilt=h.τ := τ
  obtain ⟨K,k⟩ := a.second_common_killing mark (by simpa only [QuotientEquilibrium.a,QuotientEquilibrium.b,e,t] using sp)
    (fun z hz => by rw [t,leading_independent_of_pressures]; exact fun bad => (ok z hz).2 (B.exceptional_of_zero (ok z hz).1.2 bad))
    (fun z hz => by rw [e,t]; exact (ok z hz).1.1)
  refine ⟨K,?_⟩
  filter_upwards [k,eventually_eventually_nhds.mpr metric] with z hk eq
  rw [e,t] at hk
  refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.1,?_⟩
  intro v w
  have g : (fun y => pulledMetric c ⟨y⟩ v w) =ᶠ[𝓝 z] fun y => profileRuler h.θ h.τ (pullbackProfile s) y v w := eq.mono fun y hy => hy v w
  have atz : ∀ a b,pulledMetric c ⟨z⟩ a b=profileRuler h.θ h.τ (pullbackProfile s) z a b := eq.self_of_nhds
  change along K (fun y => pulledMetric c ⟨y⟩ v w) z+pulledMetric c ⟨z⟩ _ w+pulledMetric c ⟨z⟩ v _=0
  rw [along_eq g,atz,atz]; exact hk.2.2.2.2.2 v w

end
end Ericksen.Tilt
