import Ericksen.MaterialSphereMarks

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Actual spatial reciprocal pulled back by the placement and read along a material curve. -/
def materialSphereReading {d} (c : MaterialCircleBand) (f : BasedFrame d) (C : ℝ → V) : ℝ → ℝ :=
  properCartesianReciprocal (inverseCoord f.chart) c.spatial c.material ∘ placed f.chart ∘ C

/-- At a positive marked reading the actual physical observable is C².
Local matching transfers nonvanishing of the material velocity to the spatial velocity. -/
theorem material_sphere_regular {d} (c : MaterialCircleBand) (f : BasedFrame d) (C : ℝ → V)
    (h : MaterialCircleMark c f C) (pos : 0<materialSphereReading c f C 0) : ContDiffAt ℝ 2 (materialSphereReading c f C) 0 := by
  have src : f.chart.base.coords-c.sourceCenter≠0:=by
    intro e;exact c.off_axis _ h.material_band (by rw [e,map_zero])
  have nv {G : Generator 1} {q x : V} (cen : G.field q=0) (ne : x-q≠0) : G.field x≠0:=by
    rw [proper_center_increment G q x cen];intro zero
    exact ne (proper_increment_injective G (zero.trans (map_zero _).symm))
  have base : inverseCoord f.chart f.point=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have inv : ContDiffAt ℝ 3 (inverseCoord f.chart) f.point:=(f.chart.smoothInverse.contDiffAt
    (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (WithTop.coe_le_coe.mpr (show (3:ℕ∞)≤⊤ from le_top))
  have cp : 0<properCartesianReciprocal (inverseCoord f.chart) c.spatial c.material f.point:=by
    simpa only [materialSphereReading,Function.comp_apply,h.based] using pos
  have ns:=nv c.source_zero src
  have nt : c.spatial.field f.point≠0:=by
    intro e
    have df:=inverse_proper_match f.chart c.material c.spatial h.matched
    have z:=df.self_of_nhds
    change fderiv ℝ (inverseCoord f.chart) f.point (c.spatial.field f.point)=c.material.field (inverseCoord f.chart f.point) at z
    rw [e,map_zero,base] at z
    exact ns z.symm
  have sm:=proper_cartesian_regular _ _ _ _ inv nt (base.symm ▸ ns) cp
  have forward : ContDiffAt ℝ 2 (placed f.chart) f.chart.base.coords:=(f.chart.smooth.contDiffAt
    (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  change ContDiffAt ℝ 2 (properCartesianReciprocal (inverseCoord f.chart) c.spatial c.material) (placed f.chart f.chart.base.coords) at sm
  have joint:=sm.comp f.chart.base.coords forward
  exact (h.based.symm ▸ joint).comp 0 h.regular

/-- Every divergent sequence of physical sphere marks admits a subsequence
where the reciprocal diverges, its square divided by the brackets vanishes,
and eventual physical stationarity forces positive second derivative. -/
theorem material_sphere_sequence {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (g : ℕ → BasedFrame d) (C : ℕ → ℝ → V) (ok : ∀ n,MaterialCircleMark c (g n) (C n))
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop) :
    ∃ ι : ℕ → ℕ,StrictMono ι ∧
      let F:=fun n=>materialSphereReading c (g (ι n)) (C (ι n))
      Tendsto (fun n=>F n 0) atTop atTop ∧ Tendsto (fun n=>(g (ι n)).scale*(F n 0)^2) atTop (𝓝 0) ∧
      ((∀ᶠ n in atTop,deriv (F n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (F n)) 0) := by
  obtain ⟨α,ma,u₀,w,cv₀,cw,trans⟩:=material_sphere_subsequence c g C ok
  obtain ⟨box,extract⟩:=proper_band_spiral pos inj
  let g₀:=g ∘ α
  obtain ⟨φ,mi,u,v,spin,cu,cv,Q,qu,qv,charts⟩:=extract g₀ c.material c.spatial c.sourceCenter c.band
    c.source_zero c.compact_band c.off_axis (fun n=>(ok (α n)).material_band) (fun n=>nz _)
    (high.comp ma.tendsto_atTop) (fun n=>(ok (α n)).matched)
  obtain ⟨a,⟨m⟩⟩:=charts 0 (mem_ball_self box.flow.time_pos)
  let β:=α ∘ φ ∘ Q.index
  have mb : StrictMono β:=ma.comp (mi.comp Q.increasing)
  have base (f : BasedFrame d) : inverseCoord f.chart f.point=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have su : Tendsto (fun n=>c.material.field (inverseCoord (g (β n)).chart (g (β n)).point)) atTop (𝓝 Q.u):=by
    simpa only [base,qu,β,g₀,Function.comp_apply] using cu.comp Q.increasing.tendsto_atTop
  have tv : Tendsto (fun n=>c.spatial.field (g (β n)).point) atTop (𝓝 Q.v):=by
    simpa only [qv,β,g₀,Function.comp_apply] using cv.comp Q.increasing.tendsto_atTop
  have uq : Q.u=u₀:=tendsto_nhds_unique (by simpa only [base] using su : Tendsto (fun n=>c.material.field (g (β n)).chart.base.coords) atTop (𝓝 Q.u)) (cv₀.comp (mi.comp Q.increasing).tendsto_atTop)
  have large:=high.comp mb.tendsto_atTop
  have small:=tendsto_inv_atTop_zero.comp large
  have rows n := And.intro (ok (β n)).matched (And.intro (ok (β n)).forward (ok (β n)).inverse)
  have radial:=proper_tangent_radial_phase Q pos inj (fun n=>nz _) a m c.material c.spatial c.forwardSlope c.inverseSlope
    (qu.symm ▸ spin) large su tv rows
  obtain ⟨B⟩:=slice_disk_exists Q pos inj (fun n=>nz _) a m.toMarkedCylinder
  obtain ⟨ψ,ms,raw,rate,station⟩:=material_physical_curve_test m B c.material c.spatial (fun n=>nz _) small su tv
    (fun n=>(ok (β n)).matched) radial
  let ι:=β ∘ ψ
  have mono : StrictMono ι:=mb.comp ms
  have zero : Tendsto (fun n=>(g (ι n)).scale • deriv (deriv (C (ι n))) 0) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (g:=fun n=>‖(g (ι n)).scale‖*c.accelerationBound) (fun _=>norm_nonneg _) (fun n=>by rw [norm_smul];exact mul_le_mul_of_nonneg_left (ok (ι n)).acceleration (norm_nonneg _))
    have smallι : Tendsto (fun n=>(g (ι n)).scale) atTop (𝓝 0):=small.comp ms.tendsto_atTop
    simpa only [norm_zero,zero_mul] using smallι.norm.mul_const c.accelerationBound
  have atMark n : materialSphereReading c (g (ι n)) (C (ι n)) 0 =
      properCartesianReciprocal (inverseCoord (g (ι n)).chart) c.spatial c.material (placed (g (ι n)).chart (inverseCoord (g (ι n)).chart (g (ι n)).point)):=by
    simp only [materialSphereReading,Function.comp_apply,(ok _).based,base]
  exact ⟨ι,mono,raw.congr (fun n=>(atMark n).symm),rate.congr (fun n=>congrArg (fun r=>(g (ι n)).scale*r^2) (atMark n).symm),
    station (C ∘ ι) w (fun n=>(ok _).based.trans (base _).symm) (fun n=>(ok _).regular) (uq.symm ▸ trans)
      (cw.comp (mi.comp (Q.increasing.comp ms)).tendsto_atTop) zero⟩

/-- A single bracket threshold works for all physical marks and unit-speed
curve germs on the fixed compact off-axis material band. The reciprocal
can be required to exceed any prescribed value. -/
theorem material_sphere_threshold {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) (H : ℝ) :
    ∃ L : ℝ,0<L ∧ ∀ (f : BasedFrame d) (C : ℝ → V),MaterialCircleMark c f C → L≤‖brackets f.state‖ →
      let F:=materialSphereReading c f C
      H<F 0 ∧ 0<F 0 ∧ (F 0)^2≤‖brackets f.state‖ ∧ (deriv F 0=0 → 0<deriv (deriv F) 0) := by
  classical
  let Good (f : BasedFrame d) (C : ℝ → V):=let F:=materialSphereReading c f C
    H<F 0 ∧ 0<F 0 ∧ (F 0)^2≤‖brackets f.state‖ ∧ (deriv F 0=0 → 0<deriv (deriv F) 0)
  by_contra fail
  have bad (n : ℕ) : ∃ f : BasedFrame d,∃ C : ℝ → V,MaterialCircleMark c f C ∧ (n:ℝ)+1≤‖brackets f.state‖ ∧ ¬Good f C:=by
    by_contra! all
    exact fail ⟨(n:ℝ)+1,by positivity,fun f C h hi=>all f C h hi⟩
  choose g C ok big wrong using bad
  have nz n : brackets (g n).state≠0:=norm_pos_iff.mp ((by positivity : 0<(n:ℝ)+1).trans_le (big n))
  have high : Tendsto (fun n=>‖brackets (g n).state‖) atTop atTop:=
    tendsto_atTop_mono big (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  obtain ⟨ι,mi,raw,rate,sign⟩:=material_sphere_sequence pos inj c g C ok nz high
  let F n:=materialSphereReading c (g (ι n)) (C (ι n))
  have good : ∀ᶠ n in atTop,H<F n 0 ∧ 0<F n 0 ∧ (F n 0)^2≤‖brackets (g (ι n)).state‖:=by
    filter_upwards [raw.eventually_gt_atTop H,raw.eventually_gt_atTop 0,rate.eventually (gt_mem_nhds zero_lt_one)] with n h p b
    change ‖brackets (g (ι n)).state‖⁻¹*(F n 0)^2<1 at b
    rw [←div_eq_inv_mul] at b
    exact ⟨h,p,by simpa using ((div_lt_iff₀ (norm_pos_iff.mpr (nz _))).mp b).le⟩
  have violates:=good.mono fun n hn=>show ¬(deriv (F n) 0=0 → 0<deriv (deriv (F n)) 0) from
    fun h=>wrong (ι n) ⟨hn.1,hn.2.1,hn.2.2,h⟩
  have crit:=violates.mono (fun n h=>Classical.byContradiction (fun ne=>h (fun eq=>(ne eq).elim)))
  exact ((sign crit).and violates).exists.elim (fun _ h=>h.2 (fun _=>h.1))

end
end Ericksen.Plane.Dilation
