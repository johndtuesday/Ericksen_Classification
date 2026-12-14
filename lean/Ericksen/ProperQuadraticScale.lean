import Ericksen.ProperPhysicalSchur

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At an interior point, pointwise phase decay and uniform second jets on
one tail give decay of every measured first derivative on the original sequence. -/
theorem proper_phase_jac_vanishes {U : Set P} (op : IsOpen U) (b : ℕ → P → P) (N : ℕ)
    (jets : UniformJets 2 U (fun n=>b (n+N))) (lim : ∀ x∈U,Tendsto (fun n=>b n x) atTop (𝓝 0))
    {x : P} (hx : x∈U) : Tendsto (fun n=>phaseJac (b n) x) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
  have comp (y) (hy : y∈U) : Tendsto (fun n=>b (n+N) y j) atTop (𝓝 (0:ℝ)):=
    (tendsto_pi_nhds.mp (lim y hy) j).comp (tendsto_add_atTop_nat N)
  have d:=derivative_limit_of_jets op (f₀:=fun _=>0) (jets.map op (ContinuousLinearMap.proj (R:=ℝ) j)) comp hx
  have v:=((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).continuous.continuousAt.tendsto).comp d
  simpa only [fderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.apply_apply] using v

/-- The measured free derivative decays if the two symbols have independent
limits and the first jet tends to zero. -/
theorem proper_free_part_vanishes {a b : ℕ → Sym} {A B : Sym} {J : ℕ → Rows}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hj : Tendsto J atTop (𝓝 0))
    (ind : normal A B≠0) : Tendsto (fun n=>freePart (a n) (b n) (J n)) atTop (𝓝 0) := by
  have nc : Continuous (fun p : Sym × Sym=>normal p.1 p.2):=by
    apply continuous_pi;intro i;fin_cases i <;> simp [normal,symbol,crossProduct] <;> fun_prop
  have nlim:=nc.continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  have ns (i : Fin 3):=tendsto_pi_nhds.mp nlim i
  have js (i j : Fin 2) : Tendsto (fun n=>J n i j) atTop (𝓝 0):=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hj i) j
  have den : dot (normal A B) (normal A B)≠0:=fun e=>ind (dotProduct_self_eq_zero.mp e)
  have dl : Tendsto (fun n=>dot (normal (a n) (b n)) (normal (a n) (b n))) atTop (𝓝 (dot (normal A B) (normal A B))):=
    tendsto_finset_sum _ fun i _=>(ns i).mul (ns i)
  have num:=(((ns 0).mul (js 0 0)).add ((ns 1).mul (js 0 1))).add ((ns 2).mul (js 1 1))
  simpa [freePart,dot,Fin.sum_univ_three,Function.comp_def,add_assoc] using num.div dl den

/-- The measured amplitude tends to zero on the actual tangent indices,
including the free first derivative in its definition. -/
theorem proper_physical_amplitude_vanishes {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    Tendsto (properJetAmplitude Q m.toMarkedCylinder Y D) atTop (𝓝 0) := by
  obtain ⟨r,pr,lim,J,_,jets⟩:=proper_tangent_three_equations Q pos inj nz a m Y D kp km small cu cv physical
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  have hx:=Metric.mem_ball_self (x:=m.label) pr
  have dj:=proper_phase_jac_vanishes isOpen_ball b J (jets 2).1 lim hx
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let w:=sourceSectionDevelopment m B 0 0 nz
  let h:=targetSectionDevelopment m B 0 0
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  have mark : m.label∈ball m.label B.radius:=Metric.mem_ball_self B.positive
  have f:=proper_free_part_vanishes (proper_symbol_converges w h Y D cu cv small small Q.material_nonzero one_ne_zero mark)
    (proper_symbol_converges h w D Y cv cu small small Q.spatial_nonzero mn mark) dj
    (spiral_normal_regular w h Q.material_nonzero Q.spatial_nonzero mn m.nonaffine).1
  simpa only [properJetAmplitude,norm_zero,abs_zero,zero_add] using (((lim _ hx).norm.add f.abs).add small)

/-- Away from a rotating pole the physical zoom scale is bounded by the
square of the actual measured amplitude. Consequently the normalized
inhomogeneities carry a scale factor tending to zero. -/
theorem proper_physical_quadratic_scale {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (spin : Y.rotation Q.u≠0)
    (high : Tendsto (fun n=>‖brackets (g (Q.index n)).state‖) atTop atTop)
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    let ε:=fun n=>(g (Q.index n)).scale
    let η:=properJetAmplitude Q m.toMarkedCylinder Y D
    (∃ C : ℝ,0<C ∧ ∀ᶠ n in atTop,ε n≤C*(η n)^2) ∧ Tendsto (fun n=>ε n/η n) atTop (𝓝 0) := by
  dsimp only
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let β:=properDiskQuotient Q m.toMarkedCylinder Y D
  have small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨r,pr,N,rate⟩:=proper_physical_schur_rate Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨M,pM,bd⟩:=(rate 0).values
  have amp n:=proper_amplitude_positive Q m.toMarkedCylinder Y D n (nz _)
  have pη n : 0<η n:=(amp n).1.trans_le (amp n).2
  have bound (n) (hn : n≥N) (x) (hx : x∈ball m.label r) : |β n x-m.E^2|≤M*(η n)^2:=by
    have b:=bd (n-N) x hx
    change |(β (n-N+N) x-m.E^2)/(η (n-N+N))^2|≤M at b
    rw [Nat.sub_add_cancel hn,abs_div,abs_of_nonneg (sq_nonneg (η n))] at b
    exact (div_le_iff₀ (pow_pos (pη n) _)).mp b
  obtain ⟨x,hx,gap,comp⟩:=proper_disk_scale_bound Q a m Y D spin (fun n=>nz _) high cu cv
    (ball m.label r) (ball_mem_nhds _ pr)
  have sq:=comp η (fun _=>m.E^2) M ((eventually_ge_atTop N).mono fun n hn=>⟨bound n hn x hx,bound n hn _ (mem_ball_self pr)⟩)
  let C:=4*M/|properSpiralProfile m Y D x|+1
  have prior : 0≤4*M/|properSpiralProfile m Y D x|:=by positivity
  have pC : 0<C:=by dsimp [C];linarith
  have major : ∀ᶠ n in atTop,(g (Q.index n)).scale≤C*η n^2:=
    sq.mono fun n hn=>hn.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (sq_nonneg _))
  refine ⟨⟨C,pC,major⟩,?_⟩
  have vanish:=proper_physical_amplitude_vanishes Q pos inj nz a m Y D kp km small cu cv physical
  apply squeeze_zero' (g:=fun n=>C*η n) (Eventually.of_forall fun n=>div_nonneg (amp n).1.le (pη n).le)
    (major.mono fun n hn=>(div_le_iff₀ (pη n)).mpr (by simpa only [pow_two,mul_assoc] using hn))
  simpa only [mul_zero] using vanish.const_mul C

end
end Ericksen.Plane.Dilation
