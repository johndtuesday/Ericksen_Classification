import Ericksen.ProperReciprocalProfile
import Ericksen.PhysicalStationarity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The unnormalized reciprocal diverges at the mark. Its square times
the zoom tends to zero if the normalized reciprocal has a positive limit
and the zoom is little-o of the squared phase amplitude. -/
theorem proper_mark_reciprocal_rates (R η ε : ℕ → ℝ) (c : ℝ) (pc : 0<c) (pη : ∀ n,0<η n)
    (small : Tendsto η atTop (𝓝 0)) (ratio : Tendsto (fun n=>ε n/η n^2) atTop (𝓝 0))
    (profile : Tendsto (fun n=>η n*R n) atTop (𝓝 c)) :
    Tendsto R atTop atTop ∧ Tendsto (fun n=>ε n*(R n)^2) atTop (𝓝 0) := by
  have inf : Tendsto (fun n=>(η n)⁻¹) atTop atTop:=tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨small,Eventually.of_forall pη⟩)
  constructor
  · apply (inf.atTop_mul_pos pc profile).congr;intro n
    change (η n)⁻¹*(η n*R n)=R n;rw [←mul_assoc,inv_mul_cancel₀ (pη n).ne',one_mul]
  · have l:=ratio.mul (profile.pow 2);rw [zero_mul] at l
    apply l.congr;intro n
    change ε n/η n^2*(η n*R n)^2=ε n*R n^2
    rw [mul_pow,div_eq_mul_inv,mul_assoc,←mul_assoc (η n^2)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ (pη n).ne'),one_mul]

/-- Conclusions of the off-pole physical phase estimate on one extracted
sequence: all logarithmic label derivatives, a constant null form, strict
middle stretch, the reciprocal radial profile, and its stationary tests. -/
def properRadialPhaseLimit {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c Q.u Q.v) (Y D : Generator 1) : Prop :=
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let ε:=fun n=>(g (Q.index n)).scale
  let G:=planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0
  let recp:=properDiskReciprocal Q m.toMarkedCylinder Y D
  ∃ r : ℝ,0<r ∧ ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ ∃ e : P,e≠0 ∧ quad (inverseForm G) e=0 ∧
    let f:=fun n x=>(η (ψ n))⁻¹ • b (ψ n) x
    let S:=ball m.label r
    let A:=fun n x=>η (ψ n)*recp (ψ n) x
    C2Converges f (fun _=>e) S ∧
    (∀ word : List (Fin 2),TendstoUniformlyOn (fun n=>properLabelDerivative (f n) word)
      (properLabelDerivative (fun _=>e) word) atTop S) ∧
    Tendsto (fun n=>ε (ψ n)/η (ψ n)^2) atTop (𝓝 0) ∧
    Tendsto (fun n=>‖b (ψ n) m.label‖^2/ε (ψ n)) atTop atTop ∧
    (∃ i j k : Fin 3,d i=m.E^2 ∧ d j<d i ∧ d i<d k) ∧
    Tendsto (fun n=>recp (ψ n) m.label) atTop atTop ∧
    Tendsto (fun n=>ε (ψ n)*(recp (ψ n) m.label)^2) atTop (𝓝 0) ∧
    ∃ k : ℝ,0<k ∧ (∀ K : Set P,IsCompact K → K⊆S → ScalarC2Converges A (fun x=>k*Real.exp (x 0)) K) ∧
      StationarySectionLaw A (planar 1 0) m.label k ∧ StationarySectionLaw A (planar m.M m.K) m.label k

/-- The physical tangent with its positive simple spectrum, matching laws,
fixed longitudinal slopes and off-axis velocity satisfies the entire radial
phase conclusion, including the two stationary section tests. -/
theorem proper_tangent_radial_phase {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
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
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) : properRadialPhaseLimit Q m Y D := by
  obtain ⟨R,hR,φ,inc,e,ne,null,conv,rat,large,middle⟩:=proper_physical_null_phase Q pos inj nz a m Y D kp km spin high cu cv physical
  have small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp high
  obtain ⟨F,hF,J,jets⟩:=proper_physical_free_jet_bound Q pos inj nz a m Y D kp km small cu cv physical
  obtain ⟨B⟩:=slice_disk_exists Q pos inj nz a m.toMarkedCylinder
  let r:=min R (min F B.radius)
  have sR : ball m.label r⊆ball m.label R:=ball_subset_ball (min_le_left ..)
  have sF : ball m.label r⊆ball m.label F:=ball_subset_ball ((min_le_right ..).trans (min_le_left ..))
  have sB : ball m.label r⊆ball m.label B.radius:=ball_subset_ball ((min_le_right ..).trans (min_le_right ..))
  have pr : 0<r:=lt_min hR (lt_min hF B.positive)
  let ψ:=fun n=>φ (n+J)
  let η:=properJetAmplitude Q m.toMarkedCylinder Y D
  let b:=properDiskPhase Q m.toMarkedCylinder Y D
  let f:=fun n z=>(η (ψ n))⁻¹ • b (ψ n) z
  let R₀:=properDiskReciprocal Q m.toMarkedCylinder Y D
  let A:=fun n z=>η (ψ n)*R₀ (ψ n) z
  have shift : StrictMono (fun n : ℕ=>n+J):=fun _ _ lt=>Nat.add_lt_add_right lt J
  have mi : StrictMono ψ:=inc.comp shift
  have after n : J≤ψ n:=(Nat.le_add_left ..).trans (inc.id_le (n+J))
  have allJets (k) : UniformJets k (ball m.label r) f:=by
    have smallJets:=proper_jet_restriction (f:=fun n z=>(η n)⁻¹ • b n z) sF (le_refl J) (jets k)
    simpa only [Nat.sub_add_cancel (after _)] using smallJets.reindex (fun n=>ψ n-J)
  have C:=phase_subsequence conv shift
  have c : C2Converges f (fun _=>e) (ball m.label r):=⟨C.value.mono sR,C.first.mono sR,C.second.mono sR⟩
  obtain ⟨k,pk,profiles⟩:=proper_reciprocal_profile Q m B Y D nz small cv ψ mi e ne r sB c (Eventually.of_forall (allJets 2).regular)
  have sub : ({m.label}:Set P)⊆ball m.label r:=singleton_subset_iff.mpr (mem_ball_self pr)
  obtain ⟨atMark,reg⟩:=profiles _ isCompact_singleton sub
  have pη n:=let h:=proper_amplitude_positive Q m.toMarkedCylinder Y D (ψ n) (nz _);h.1.trans_le h.2
  have ratio:=rat.comp shift.tendsto_atTop
  have rr:=proper_mark_reciprocal_rates (fun n=>R₀ (ψ n) m.label) _ _ _
    (mul_pos pk (Real.exp_pos _)) pη ((proper_physical_amplitude_vanishes Q pos inj nz a m Y D kp km small cu cv physical).comp mi.tendsto_atTop)
    ratio (atMark.value.tendsto_at (mem_singleton m.label))
  have law (M L : ℝ) (mn : M≠0) : StationarySectionLaw A (planar M L) m.label k:=by
    intro γ based curves v nv vel acc crit
    exact stationary_radial_sections M L mn m.label k pk A γ based curves (reg _ (mem_singleton _)) atMark v nv vel acc crit
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  exact ⟨r,pr,ψ,mi,e,ne,null,c,(fun word=>proper_smooth_constant word f e allJets (fun x hx=>c.value.tendsto_at hx)),
    ratio,large.comp shift.tendsto_atTop,middle,rr.1,rr.2,k,pk,fun K cp sub=>(profiles K cp sub).1,
    law 1 0 one_ne_zero,law m.M m.K mn⟩

end
end Ericksen.Plane.Dilation
