import Ericksen.ProperAffineSchurRigidity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The physical off-pole phase has a nonzero constant null limit in C².
On the same subsequence the axial stretch has strict middle rank, the
zoom divided by squared amplitude tends to zero, and the squared based
phase divided by zoom tends to infinity. -/
theorem proper_physical_null_phase {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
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
    let b:=properDiskPhase Q m.toMarkedCylinder Y D
    let η:=properJetAmplitude Q m.toMarkedCylinder Y D
    let ε:=fun n=>(g (Q.index n)).scale
    let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
    ∃ r : ℝ,0<r ∧ ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ ∃ e : P,e≠0 ∧ quad (inverseForm G) e=0 ∧
      C2Converges (fun n z=>(η (ψ n))⁻¹ • b (ψ n) z) (fun _=>e) (ball m.label r) ∧
      Tendsto (fun n=>ε (ψ n)/η (ψ n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n=>‖b (ψ n) m.label‖^2/ε (ψ n)) atTop atTop ∧
      ∃ i j k : Fin 3,d i=m.E^2 ∧ d j<d i ∧ d i<d k := by
  dsimp only
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let ε:=fun n=>(g (Q.index n)).scale
  let β:=properDiskQuotient Q m.toMarkedCylinder Y D
  let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
  let H:=normal (![1,0,1]:Sym) (![m.M^2,-(m.K*m.M),1+m.K^2]:Sym)
  let k:=(dot Q.v Q.v)^2/dot Q.u Q.u
  have nk : k≠0:=div_ne_zero (pow_ne_zero _ (fun eq=>Q.spatial_nonzero (dotProduct_self_eq_zero.mp eq)))
    (fun eq=>Q.material_nonzero (dotProduct_self_eq_zero.mp eq))
  obtain ⟨R,pR,φ,inc,w,reg,cvw,ng,laws⟩:=proper_physical_frozen_phase Q pos inj nz a m Y D kp km spin high cu cv physical
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  obtain ⟨nd,j,e,aff⟩:=proper_frozen_affine pR mn m.nonaffine w reg laws
  have small : Tendsto ε atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨s,ps,sc⟩:=proper_quotient_schur_limit Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨t,pt,first⟩:=proper_disk_first_variation Q a m Y D (fun n=>nz _) high cu cv
  obtain ⟨C,_,bound⟩:=(proper_physical_quadratic_scale Q pos inj nz a m Y D kp km spin high cu cv physical).1
  have pos0 n:=proper_amplitude_positive Q m.toMarkedCylinder Y D n (nz _)
  have pη n : 0<η n:=(pos0 n).1.trans_le (pos0 n).2
  let ratio:=fun n=>ε n/η n^2
  have ev : ∀ᶠ n in atTop,ratio (φ n)∈Icc 0 C:=by
    filter_upwards [inc.tendsto_atTop.eventually bound] with n hn
    exact ⟨div_nonneg (pos0 _).1.le (sq_nonneg _),(div_le_iff₀ (pow_pos (pη _) _)).mpr hn⟩
  obtain ⟨ρ,_,γ,mono,lim⟩:=isCompact_Icc.tendsto_subseq' ev.frequently
  let ψ:=φ ∘ γ
  have mi : StrictMono ψ:=inc.comp mono
  have c:=phase_subsequence cvw mono
  let L:=fun z : P=>Real.exp (-(2*z 0))*(k*quad (inverseForm G) (affinePhase j H e z))
  have data : ∀ᶠ z in 𝓝 m.label,Tendsto (fun n=>(β (ψ n) z-m.E^2)/η (ψ n)^2) atTop (𝓝 (L z)):=by
    filter_upwards [ball_mem_nhds m.label ps,ball_mem_nhds m.label pR] with z hz hr
    exact sc z hz ψ mi _ ((aff z hr) ▸ c.value.tendsto_at hr)
  have law : ∀ᶠ z in 𝓝 m.label,L z-L m.label=ρ*properSpiralProfile m Y D z:=by
    filter_upwards [data,closedBall_mem_nhds m.label pt] with z hz ht
    exact proper_centered_rate (β:=fun n=>β (ψ n)) (Eventually.of_forall fun n=>(pos0 (ψ n)).1.ne') lim
      hz data.self_of_nhds ((first z ht).comp mi.tendsto_atTop)
  obtain ⟨r0,j0,null⟩:=proper_affine_speed_rigidity m Y D spin Q.spatial_nonzero G H e j k ρ
    (proper_axial_pencil_regular a.frame _ inj) nd.ne nk law
  have constant z (hz : z∈ball m.label R) : w z=e:=by
    rw [aff z hz];funext i;fin_cases i <;> simp [affinePhase,j0]
  have germ z (hz : z∈ball m.label R) : w =ᶠ[𝓝 z] fun _=>e:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) constant
  have ne : e≠0:=fun he=>ng (he ▸ germ _ (mem_ball_self pR))
  have con : C2Converges (fun n z=>(η (ψ n))⁻¹ • b (ψ n) z) (fun _=>e) (ball m.label R):=
    ⟨c.value.congr_right constant,c.first.congr_right (fun z hz=>(germ z hz).fderiv_eq),
      c.second.congr_right (fun z hz=>((germ z hz).fderiv (𝕜:=ℝ)).fderiv_eq)⟩
  have rat : Tendsto (fun n=>ε (ψ n)/η (ψ n)^2) atTop (𝓝 0):=r0 ▸ lim
  have gt : ∀ᶠ n in atTop,0<ε (ψ n)/η (ψ n)^2:=Eventually.of_forall fun n=>div_pos (pos0 _).1 (pow_pos (pη _) _)
  have inf : Tendsto (fun n=>η (ψ n)^2/ε (ψ n)) atTop atTop:=by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨rat,gt⟩)
  have val:=(con.value.tendsto_at (mem_ball_self pR)).norm.pow 2
  refine ⟨R,pR,ψ,mi,e,ne,null,con,rat,?_,proper_axial_strict_middle a.frame _ inj e ne null⟩
  apply (inf.atTop_mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ne)) val).congr
  intro n;dsimp only [Function.comp_apply];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pη _))]
  change η (ψ n)^2/ε (ψ n)*((η (ψ n))⁻¹*‖b (ψ n) m.label‖)^2=‖b (ψ n) m.label‖^2/ε (ψ n)
  rw [mul_pow,inv_pow,div_eq_mul_inv,show η (ψ n)^2*(ε (ψ n))⁻¹*((η (ψ n)^2)⁻¹*‖b (ψ n) m.label‖^2)=
    (η (ψ n)^2*(η (ψ n)^2)⁻¹)*(‖b (ψ n) m.label‖^2/ε (ψ n)) by ring,
    mul_inv_cancel₀ (pow_ne_zero _ (pη _).ne'),one_mul]

end
end Ericksen.Plane.Dilation
