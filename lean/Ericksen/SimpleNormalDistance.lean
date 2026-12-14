import Ericksen.RegularLevelFactorization
import Ericksen.PhysicalNormalOffsets
import Ericksen.SimpleLevelForces
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Under the normalized-gradient and straight-ray equations the physical
speed is one positive smooth function of the level value. No repeated
director or pre-existing system of level coordinates is required. -/
theorem straight_normal_speed_profile {u G : V → ℝ} {n : V → V} {z : V}
    (su : ContDiffAt ℝ ∞ u z) (sg : ContDiffAt ℝ ∞ G z) (sn : ContDiffAt ℝ ∞ n z)
    (reg : invariantGradient u z≠0)
    (law : ∀ᶠ x in 𝓝 z,0<G x ∧ invariantGradient u x=G x • n x ∧ dot (n x) (n x)=1 ∧ fderiv ℝ n x (n x)=0) :
    ∃ g : ℝ → ℝ,ContDiffAt ℝ ∞ g (u z) ∧ 0<g (u z) ∧ ∀ᶠ x in 𝓝 z,G x=g (u x) := by
  obtain ⟨g,hg,eq⟩:=regular_scalar_factor su reg sg (show ∀ᶠ x in 𝓝 z,∀ v : V,fderiv ℝ u x v=0 → fderiv ℝ G x v=0 by
    filter_upwards [eventually_eventually_nhds.mpr law,
      (su.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      (sg.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
      (sn.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x h du dg dn
    intro v tv
    have atx:=h.self_of_nhds
    apply simple_normal_speed_tangent du (dg.differentiableAt (by decide)) (dn.differentiableAt (by decide))
      (h.mono fun y k=>⟨k.2.1,k.2.2.1⟩) atx.2.2.2
    rw [invariant_differential,atx.2.1] at tv
    exact (mul_eq_zero.mp (show G x*dot (n x) v=0 from (smul_dotProduct ..).symm.trans tv)).resolve_left atx.1.ne')
  exact ⟨g,hg,eq.self_of_nhds ▸ law.self_of_nhds.1,eq⟩

/-- A measured normal projector force with a scalar coefficient in the
invariant supplies a marked distance, its unit gradient, the mean-curvature
profile, and the straight normal offsets jointly in time and starting point. -/
theorem simple_normal_distance_from_projector {u G : V → ℝ} {n : V → V} {z : V} {h : ℝ → ℝ}
    (su : ContDiffAt ℝ ∞ u z) (sg : ContDiffAt ℝ ∞ G z) (sn : ContDiffAt ℝ ∞ n z)
    (reg : invariantGradient u z≠0)
    (law : ∀ᶠ x in 𝓝 z,0<G x ∧ invariantGradient u x=G x • n x ∧ dot (n x) (n x)=1 ∧
      divergence (fun y=>axialTensor 0 1 (n y)) x=(h (u x)*G x) • n x) :
    ∃ g R H : ℝ → ℝ,ContDiffAt ℝ ∞ g (u z) ∧ ContDiffAt ℝ ∞ R (u z) ∧ R (u z)=0 ∧
      (∀ᶠ x in 𝓝 z,G x=g (u x) ∧ invariantGradient (R ∘ u) x=n x ∧
        fderiv ℝ n x (n x)=0 ∧ (jac n x).trace=H (R (u x))) ∧
      ∀ᶠ q : ℝ × V in 𝓝 (0,z),n (q.2+q.1 • n q.2)=n q.2 ∧ R (u (q.2+q.1 • n q.2))=R (u q.2)+q.1 := by
  have both : ∀ᶠ x in 𝓝 z,fderiv ℝ n x (n x)=0 ∧ (jac n x).trace=h (u x)*G x:=by
    filter_upwards [eventually_eventually_nhds.mpr law,(sn.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x e dx
    exact normal_projector_straight (dx.differentiableAt (by decide)) (e.mono fun _ k=>k.2.2.1) e.self_of_nhds.2.2.2
  obtain ⟨g,sG,pg,prof⟩:=straight_normal_speed_profile su sg sn reg ((law.and both).mono fun _ e=>⟨e.1.1,e.1.2.1,e.1.2.2.1,e.2.1⟩)
  obtain ⟨R,base,sR,dR⟩:=positive_speed_primitive sG pg
  obtain ⟨δ,pδ,sub⟩:=Metric.mem_nhds_iff.mp dR
  let I:=ball (u z) δ
  have mono : StrictMonoOn R I:=strictMonoOn_of_deriv_pos (convex_ball _ _) (fun t ht=>(sub ht).2.continuousAt.continuousWithinAt)
    (fun t ht=>by have k:=sub (interior_subset ht);rw [k.2.deriv];exact inv_pos.mpr k.1)
  let H:=fun s=>h (Function.invFunOn R I s)*g (Function.invFunOn R I s)
  have geom : ∀ᶠ x in 𝓝 z,G x=g (u x) ∧ invariantGradient (R ∘ u) x=n x ∧ fderiv ℝ n x (n x)=0 ∧ (jac n x).trace=H (R (u x)):=by
    filter_upwards [law,both,prof,su.continuousAt.tendsto.eventually (ball_mem_nhds _ pδ),
      (su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x e b pr hx dx
    have rg:=(sub hx).2
    have grad : invariantGradient (R ∘ u) x=(g (u x))⁻¹ • invariantGradient u x:=by
      ext i;change fderiv ℝ (R ∘ u) x (basisVector i)=_
      rw [fderiv_comp x rg.differentiableAt (dx.differentiableAt (by decide)),rg.hasFDerivAt.fderiv]
      change fderiv ℝ u x (basisVector i)*(g (u x))⁻¹=(g (u x))⁻¹*fderiv ℝ u x (basisVector i);ring
    rw [e.2.1,←pr,smul_smul,inv_mul_cancel₀ e.1.ne',one_smul] at grad
    refine ⟨pr,grad,b.1,?_⟩
    simp only [H,mono.injOn.leftInvOn_invFunOn hx,←pr,b.2]
  let d:=R ∘ u
  have nn : ∀ᶠ x in 𝓝 z,dot (invariantGradient d x) (invariantGradient d x)=1:=(geom.and law).mono fun _ h=>h.1.2.1.symm ▸ h.2.2.2.1
  have motion:=distance_normal_lines (sR.comp z su) nn
  have endc : ContinuousAt (fun q : ℝ × V=>q.2+q.1 • n q.2) (0,z):=continuousAt_snd.add (continuousAt_fst.smul (sn.continuousAt.comp continuousAt_snd))
  have lim : Tendsto (fun q : ℝ × V=>q.2+q.1 • n q.2) (𝓝 (0,z)) (𝓝 z):=by simpa using endc.tendsto
  refine ⟨g,R,H,sG,sR,base,geom,?_⟩
  filter_upwards [motion,(continuous_snd.tendsto ((0:ℝ),z)).eventually geom,lim.eventually geom] with q k s t
  simpa only [s.2.1,t.2.1,d,Function.comp_apply] using k
end
end Ericksen.Variable
