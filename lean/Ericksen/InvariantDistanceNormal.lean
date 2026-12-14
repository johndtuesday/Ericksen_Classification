import Ericksen.PhysicalLevelSpeed
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix MeasureTheory Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Integrating the reciprocal speed gives an increasing scalar coordinate
near its base value. At that value the primitive has every finite order
of differentiability supplied by the smooth speed germ. -/
theorem positive_speed_primitive {g : ℝ → ℝ} {s : ℝ} (sg : ContDiffAt ℝ ∞ g s) (pg : 0<g s) :
    ∃ R : ℝ → ℝ,R s=0 ∧ ContDiffAt ℝ ∞ R s ∧ ∀ᶠ t in 𝓝 s,0<g t ∧ HasDerivAt R (g t)⁻¹ t := by
  let h:=fun t=>(g t)⁻¹
  have sh : ContDiffAt ℝ ∞ h s:=sg.inv pg.ne'
  have near := ((sh.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).and
    (sg.continuousAt.eventually (Ioi_mem_nhds pg))
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp near
  let U:=ball s r
  have cc : ContinuousOn h U:=fun x hx=>(sub hx).1.continuousAt.continuousWithinAt
  let R:=fun t=>∫ v in s..t,h v
  have d (t : ℝ) (ht : t∈U) : HasDerivAt R (h t) t := intervalIntegral.integral_hasDerivAt_right
    (cc.mono ((convex_ball s r).ordConnected.uIcc_subset (mem_ball_self pr) ht)).intervalIntegrable
    (cc.stronglyMeasurableAtFilter isOpen_ball t ht) (sub ht).1.continuousAt
  have du : ∀ᶠ t in 𝓝 s,HasDerivAt R (h t) t := by filter_upwards [ball_mem_nhds s pr] with t ht;exact d t ht
  refine ⟨R,by simp [R],contDiffAt_infty.mpr ?_,?_⟩
  · intro n;cases n with
    | zero => exact contDiffAt_zero.mpr ⟨U,ball_mem_nhds s pr,fun t ht=>(d t ht).continuousAt.continuousWithinAt⟩
    | succ n =>
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      exact ⟨fun t=>ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h t),
        ⟨U,ball_mem_nhds s pr,fun t ht=>(d t ht).hasFDerivAt⟩,
        (contDiffAt_const : ContDiffAt ℝ n (fun _ : ℝ=>(1 : ℝ →L[ℝ] ℝ)) s).smulRight (contDiffAt_infty.mp sh n)⟩
  · filter_upwards [du,ball_mem_nhds s pr] with t dt ht;exact ⟨(sub ht).2,dt⟩

/-- The gradient of a twice differentiable Euclidean unit-speed distance
has zero acceleration in its own direction. -/
theorem distance_normal_straight {r : V → ℝ} {z : V} (s : ContDiffAt ℝ 2 r z)
    (unit : ∀ᶠ x in 𝓝 z,dot (invariantGradient r x) (invariantGradient r x)=1) :
    fderiv ℝ (invariantGradient r) z (invariantGradient r z)=0 := by
  let n:=invariantGradient r
  have dn : DifferentiableAt ℝ n z:=differentiableAt_pi.mpr fun i=>(normal_pd_regular (k:=1) s i).differentiableAt (by decide)
  ext i
  let v:=basisVector i
  have flat : (fun x=>dot (n x) (n x)) =ᶠ[𝓝 z] fun _=>(1:ℝ) := unit
  have e := DFunLike.congr_fun (flat.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_const] at e
  have dd:=Ericksen.Tilt.dot_derivative (fun _=>v) n n dn dn
  change fderiv ℝ (fun y=>dot (n y) (n y)) z v=dot (fderiv ℝ n z v) (n z)+dot (n z) (fderiv ℝ n z v) at dd
  have swap : dot (n z) (fderiv ℝ n z v)=dot (fderiv ℝ n z v) (n z) := by simp only [dot,mul_comm]
  have zero : dot (fderiv ℝ n z v) (n z)=0 := by rw [swap] at dd;change _=0 at e;linarith
  rw [←invariant_gradient_symmetric s (n z) v] at zero
  simpa [dot,v,basisVector] using zero

/-- The measured repeated-normal branch has a signed distance coordinate
through the physical mark. Its gradient is the normalized invariant gradient
on a neighborhood and the acceleration of this normal field vanishes there. -/
theorem physical_repeated_distance {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ R : ℝ → ℝ,R (u z)=0 ∧ ContDiffAt ℝ ∞ R (u z) ∧ (∃ I ∈ 𝓝 (u z),StrictMonoOn R I) ∧
      let n:=invariantGradient (R ∘ u)
      ∀ᶠ x in 𝓝 z,n x=(Real.sqrt (dot (invariantGradient u x) (invariantGradient u x)))⁻¹ • invariantGradient u x ∧
        dot (n x) (n x)=1 ∧ fderiv ℝ n x (n x)=0 := by
  obtain ⟨g,sg,pg,speed⟩:=physical_level_speed_profile patch
  obtain ⟨R,base,sR,rate⟩:=positive_speed_primitive sg pg
  have su:=patch.2.1
  have smoothR:=(sR.comp z su).of_le (show (2:WithTop ℕ∞)≤∞ by decide)
  let n:=invariantGradient (R ∘ u)
  have law : ∀ᶠ x in 𝓝 z,n x=(Real.sqrt (dot (invariantGradient u x) (invariantGradient u x)))⁻¹ • invariantGradient u x ∧ dot (n x) (n x)=1 := by
    filter_upwards [su.continuousAt.tendsto.eventually rate,speed,
      (su.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with x h eq ux
    have normal : n x=(g (u x))⁻¹ • invariantGradient u x := by
      ext i;change fderiv ℝ (R ∘ u) x (basisVector i)=_
      rw [fderiv_comp x h.2.differentiableAt (ux.differentiableAt (by decide)),h.2.hasFDerivAt.fderiv]
      simp [pd,invariantGradient,Pi.smul_apply,mul_comm]
    have g2 : (g (u x))^2=dot (invariantGradient u x) (invariantGradient u x) := by
      rw [←eq];apply Real.sq_sqrt;exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _
    refine ⟨eq ▸ normal,?_⟩
    rw [normal];change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul];change _ * (_ * dot _ _)=_;rw [←g2];field_simp [h.1.ne'] <;> ring
  obtain ⟨δ,pδ,inside⟩:=Metric.mem_nhds_iff.mp rate
  have mono:=strictMonoOn_of_deriv_pos (convex_ball (u z) δ)
    (fun t ht=>(inside ht).2.continuousAt.continuousWithinAt) (fun t ht=>by
      have h:=inside (interior_subset ht);rw [h.2.deriv];exact inv_pos.mpr h.1)
  refine ⟨R,base,sR,⟨ball (u z) δ,ball_mem_nhds _ pδ,mono⟩,?_⟩
  filter_upwards [law,eventually_eventually_nhds.mpr (law.mono fun _ h=>h.2),smoothR.eventually (by decide)] with x hx near sx
  exact ⟨hx.1,hx.2,distance_normal_straight sx near⟩
end
end Ericksen.Variable
