import Ericksen.LocalLongitudeProfile

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Meridian

/-- Signed incompressibility calibrates both meridian scales against
the actual rotation rate at a regular marked chart. -/
theorem calibrated_meridian_volume {d : V} {G : P → P} {k a b : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (hp : 0<p 0)
    (scales : ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1]) : k*a^2*b=1 := by
  have vol := (realized_meridian_invariants hp m).1
  change G =ᶠ[𝓝 p] (fun q : P => ![a*q 0,b*q 1]) at scales
  have h (i : Fin 2) := (scales.fun_comp (fun q : P => q i)).fderiv_eq (𝕜:=ℝ)
  have entry (i j : Fin 2) : partial₂ j (fun q => G q i) p=partial₂ j (fun q : P => (![a*q 0,b*q 1]:P) i) p :=
    DFunLike.congr_fun (h i) _
  unfold areaReading at vol
  rw [entry 0 0,entry 0 1,entry 1 0,entry 1 1] at vol
  dsimp only at vol
  rw [scales.self_of_nhds] at vol
  simp [scaled_meridian_partial,basisVector] at vol
  exact mul_right_cancel₀ hp.ne' (show k*a^2*b*p 0=1*p 0 by linear_combination vol)

/-- A positive-radius normalized physical mark with locally calibrated
radius and height is a full logarithmic cylinder germ. Its shear,
pressure reading and spatial trace are determined by the same drift. -/
theorem physical_logarithmic_germ {d : V} {G : P → P} {k a b : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (hp : 0<p 0) (ha : 0<a)
    (scales : ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1]) :
    let σ := k*m.drift
    k*a^2*b=1 ∧ forceSlope (placed m.frame.chart) (axisRotation 1) m.frame.chart.base.coords=2*k*a^2*σ ∧
      (diagonal d).trace=a^2+(a*k)^2+b^2+a^2*σ^2 ∧
      ∃ δ : ℝ, placed m.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding p)]
        cylinderProfile a k σ b δ (fun _ => 0) := by
  intro σ
  have vol := calibrated_meridian_volume m hp scales
  have hk : k≠0 := by intro z; rw [z] at vol; norm_num at vol
  let τ := (diagonal d).trace
  let S := (τ-a^2-(a*k)^2-b^2)/a^2
  let K := forceSlope (placed m.frame.chart) (axisRotation 1) m.frame.chart.base.coords
  obtain ⟨ψ,cp,agree,law⟩ := calibrated_local_longitude m hp ha scales
  have flux := calibrated_pressure_divergence m hp cp agree
  have energy : ∀ᶠ y in 𝓝 p,(y 0)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2)=S := by
    filter_upwards [law] with y v
    apply (eq_div_iff (pow_ne_zero 2 ha.ne')).mpr
    linear_combination v.2
  have pressure : ∀ᶠ y in 𝓝 p,3*(y 0*partial₂ 0 ψ y)+(y 0)^2*
      (partial₂ 0 (partial₂ 0 ψ) y+partial₂ 1 (partial₂ 1 ψ) y)=K/(k*a^2) := by
    filter_upwards [flux,cp.eventually (by norm_num),(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp)] with y v sm hr
    rw [calibrated_pressure_expansion sm] at v
    apply (eq_div_iff (mul_ne_zero hk (pow_ne_zero 2 ha.ne'))).mpr
    apply mul_left_cancel₀ hr.ne'
    linear_combination v
  obtain ⟨pr,en,δ,profile⟩ := local_longitude_log_profile hp cp (law.mono fun _ v => v.1) energy pressure
  have pressureVal := (div_eq_iff (mul_ne_zero hk (pow_ne_zero 2 ha.ne'))).mp pr
  have traceVal := (div_eq_iff (pow_ne_zero 2 ha.ne')).mp en
  refine ⟨vol,by change K=_; linear_combination pressureVal,by change τ=_; linear_combination traceVal,δ,?_⟩
  have near : Tendsto radiusHeight (𝓝 (meridianEmbedding p)) (𝓝 p) :=
    by simpa only [radius_height_meridian] using (radiusHeight.continuous.continuousAt (x:=meridianEmbedding p)).tendsto
  filter_upwards [agree,near.eventually profile] with q h eq
  have proj : radiusHeight q=![q 0,q 2] := by ext i; fin_cases i <;> rfl
  rw [proj] at eq
  rw [h]
  simp only [quotientPlacement,cylinderProfile,eq,cons_val_zero,one_mul,add_zero,add_assoc]
  rfl

/-- A calibrated mark attains a listed F5 chart with the physical
logarithmic coefficient. No sign condition on the shear is imposed. -/
theorem calibrated_mark_listed {d : V} {G : P → P} {k a b : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) (hp : 0<p 0) (ha : 0<a)
    (scales : ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1]) :
    ∃ vol : a^2*k*b=1,listedFamily m.frame.chart (.logCylinder a k (k*m.drift) b 1 ha one_pos vol) := by
  obtain ⟨v,_,_,δ,row⟩ := physical_logarithmic_germ m hp ha scales
  exact ⟨by linear_combination v,listed_log_profile ha v hp ((source_meridian_section p).trans m.mark.symm) row⟩

/-- Physical marks covering the open meridian share the two scales.
Each marked placement is a listed logarithmic cylinder in its own
chart, with its own residual drift. -/
theorem open_realized_log_cylinders {d : V} (G : P → P) (k : ℝ) (hk : 0<k)
    (marks : ∀ p : P,0<p 0 → Nonempty (RealizedMeridianMark d G k p)) :
    ∃ (a b : ℝ) (ha : 0<a) (v : a^2*k*b=1),∀ p : P,0<p 0 → ∀ m : RealizedMeridianMark d G k p,
      listedFamily m.frame.chart (.logCylinder a k (k*m.drift) b 1 ha one_pos v) := by
  obtain ⟨α,hα,scale⟩ := open_realized_meridian_scales G k hk marks
  let a := Real.sqrt α
  let b := 1/(k*α)
  have ha : 0<a := Real.sqrt_pos.mpr hα
  have vol : a^2*k*b=1 := by dsimp [a,b]; rw [Real.sq_sqrt hα.le]; field_simp; ring
  refine ⟨a,b,ha,vol,?_⟩
  intro p hp m
  have germ : ∀ᶠ q in 𝓝 p,G q=![a*q 0,b*q 1] := by
    filter_upwards [(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hp)] with q hq
    simpa [b,div_eq_mul_inv,mul_comm] using scale q hq
  exact (calibrated_mark_listed m hp ha germ).choose_spec

end
end Ericksen.Plane
