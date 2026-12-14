import Ericksen.MeridianStationarity

namespace Ericksen.Phase
noncomputable section
open Set Filter Topology Metric Local Frame

/-- At the common mark the finite connection tends to zero. The limit section
lies in the plane normal to the limiting orbit velocity. No lower bound on the
finite quotient metric or on the phase amplitude is required here. -/
theorem SectionDevelopment.marked_connection_limit {c s M L} (w : SectionDevelopment c s M L)
    (inside : c.base∈c.patch) (nv : w.velocity≠0) :
    Tendsto (fun n => (s n).connection c.base) atTop (𝓝 0) := by
  let f z:=w.plane (planar M L z-planar M L c.base)
  let J:=fderiv ℝ (planar M L) c.base
  have dplan : DifferentiableAt ℝ (planar M L) c.base:=by
    apply differentiableAt_pi.mpr; intro i; fin_cases i <;> simp [planar] <;> fun_prop
  have ff : fderiv ℝ f c.base=w.plane.comp J:=
    (w.plane.hasFDerivAt.comp c.base (dplan.hasFDerivAt.sub_const _)).fderiv
  have jac:=derivative_limit_of_jets isOpen_ball w.positions.lower.lower.lower w.displacement_limit inside
  have vel : Tendsto (fun n => (s n).velocity c.base) atTop (𝓝 w.velocity):=by
    simpa only [OrbitSection.velocity,w.based,smul_zero,add_zero] using w.base_limit
  have dots {X Y : ℕ → V} {x y : V} (a : Tendsto X atTop (𝓝 x)) (b : Tendsto Y atTop (𝓝 y)) :
      Tendsto (fun n => dot (X n) (Y n)) atTop (𝓝 (dot x y)):=
    tendsto_finset_sum _ (fun i _ => (tendsto_pi_nhds.mp a i).mul (tendsto_pi_nhds.mp b i))
  apply tendsto_pi_nhds.mpr; intro i
  have tan:= (ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp jac
  change Tendsto (fun n => (s n).tangent i c.base) atTop (𝓝 (fderiv ℝ f c.base (basisVector i))) at tan
  rw [ff] at tan
  have mixed:=dots vel tan
  change Tendsto (fun n => (s n).mixed i c.base) atTop (𝓝 (dot w.velocity (w.plane (J (basisVector i))))) at mixed
  rw [w.normal] at mixed
  simpa only [OrbitSection.connection,zero_div,Pi.zero_apply] using
    mixed.div (dots vel vel) (fun h => nv (dotProduct_self_eq_zero.mp h))

end
end Ericksen.Phase

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- On the retained nonzero phase subsequence the measured reciprocal at the
mark diverges and the bracket norm times the square of its inverse diverges.
In particular the amplitude is eventually positive and satisfies the unit floor. -/
theorem marked_amplitude_bounds {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n))
      (targetOrbitSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D.radius/2)))
    (large : Tendsto (fun n =>
      let Z:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
      Z.m m.label^2/Z.δ) atTop atTop) :
    let Z n:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n)) (targetOrbitSlice q m.toMarkedCylinder (φ n))
    let R n:=(Z n).reciprocalAmplitude m.label
    let B n:=‖brackets (g (q.index (φ n))).state‖
    Tendsto R atTop atTop ∧ Tendsto (fun n => B n*(R n)⁻¹^2) atTop atTop ∧
      ∀ᶠ n in atTop,0<(R n)⁻¹ ∧ 1≤B n*(R n)⁻¹^2 := by
  let Z n:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n)) (targetOrbitSlice q m.toMarkedCylinder (φ n))
  let R n:=(Z n).reciprocalAmplitude m.label
  let B n:=‖brackets (g (q.index (φ n))).state‖
  let a n:=(Z n).m m.label
  have pa n : 0<a n:=add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sqrt_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (nz _))))
  have mark : m.label∈ball m.label (D.radius/2):=mem_ball_self (half_pos D.positive)
  have inside : (phaseCylinder m s t D.radius 0 0).base∈(phaseCylinder m s t D.radius 0 0).patch:=
    mem_ball_self D.positive
  have src:=(sourceSectionDevelopment m D 0 0 nz).marked_connection_limit inside q.material_nonzero
  have tgt:=(targetSectionDevelopment m D 0 0).marked_connection_limit inside q.spatial_nonzero
  have cb : Tendsto (fun n => (Z n).b m.label) atTop (𝓝 0):=by
    simpa only [sub_zero] using (tgt.sub src).comp mono.tendsto_atTop
  have cp:= (phase.value.tendsto_at mark).norm
  have normphase : Tendsto (fun n => ‖(Z n).phase m.label m.label‖) atTop (𝓝 ‖e‖):=cp
  have den:=normphase.eventually (isOpen_ne.mem_nhds (norm_ne_zero_iff.mpr ne))
  have ca : Tendsto a atTop (𝓝 0):=by
    have rate:=cb.norm.div normphase (norm_ne_zero_iff.mpr ne)
    simp only [norm_zero,zero_div] at rate
    apply rate.congr'
    filter_upwards [den] with n hn
    have h : ‖(Z n).b m.label‖=a n*‖(Z n).phase m.label m.label‖:=by
      change _=a n*‖(a n)⁻¹ • (Z n).b m.label‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pa n)),←mul_assoc,mul_inv_cancel₀ (pa n).ne',one_mul]
    exact (div_eq_iff hn).mpr h
  obtain ⟨k,pk,cv,_⟩:=physical_stationary_law m D nz high φ mono e ne phase
  have val : Tendsto (fun n => a n*R n) atTop (𝓝 (k*Real.exp (m.label 0))):=
    (cv _ isCompact_singleton (singleton_subset_iff.mpr mark)).value.tendsto_at (mem_singleton _)
  have pl:=mul_pos pk (Real.exp_pos (m.label 0))
  have ia:=tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ca,Eventually.of_forall pa⟩)
  have unbounded : Tendsto R atTop atTop:=by
    apply (ia.atTop_mul_pos pl val).congr
    intro n; change (a n)⁻¹*(a n*R n)=R n
    rw [←mul_assoc,inv_mul_cancel₀ (pa n).ne',one_mul]
  have scale : Tendsto (fun n => (a n)^2/(Z n).δ) atTop atTop:=large.comp mono.tendsto_atTop
  have limit:=scale.atTop_mul_pos (inv_pos.mpr (sq_pos_of_pos pl)) ((val.pow 2).inv₀ (sq_pos_of_pos pl).ne')
  have floor : Tendsto (fun n => B n*(R n)⁻¹^2) atTop atTop:=by
    apply limit.congr
    intro n; change a n^2/(B n)⁻¹*((a n*R n)^2)⁻¹=B n*(R n)⁻¹^2
    rw [div_inv_eq_mul,mul_pow,mul_inv_rev,←inv_pow]
    have a2 : a n^2≠0:=pow_ne_zero _ (pa n).ne'
    calc
      _=B n*((R n)^2)⁻¹*((a n)^2*((a n)^2)⁻¹):=by ring
      _=_:=by rw [mul_inv_cancel₀ a2,mul_one,inv_pow]
  exact ⟨unbounded,floor,(unbounded.eventually_gt_atTop 0).and (floor.eventually_ge_atTop 1) |>.mono
    (fun _ h => ⟨inv_pos.mpr h.1,h.2⟩)⟩

end
end Ericksen.Plane
