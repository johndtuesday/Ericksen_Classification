import Ericksen.ProperSmoothPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Plane.readReciprocal Ericksen.Plane.readSpeed Ericksen.Plane.readGram
  Ericksen.Plane.readVelocity Ericksen.Plane.targetColumn Ericksen.Plane.read_gram_regular
  Ericksen.Plane.read_reciprocal_regular from Ericksen.SectionReciprocal

/-- Reciprocal of the target speed times the dual horizontal phase norm,
formed from the actual unit-rate generator and restored section. -/
def properDiskReciprocal {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (Y D : Generator 1) (n : ℕ) (z : P) :=
  let T:=properOrbitReading D (targetOrbitSlice Q m n) z
  reciprocalSpeedNorm (T.speed z) (T.metric z) (properDiskPhase Q m Y D n z)

private abbrev Arg := (V × ℝ) × P × P
private def properArg {c : Chart} (m : MarkedCylinder c) (D : Generator 1) (z : Arg) : Arg :=
  ((properSectionVelocity D z.1.1 z.1.2 m.targetOffset z.2.1,0),z.2)

private theorem arg_smooth {c} (m : MarkedCylinder c) (D : Generator 1) :
    ContDiff ℝ 2 (properArg m D) := by
  have v : ContDiff ℝ 2 (fun z : Arg=>properSectionVelocity D z.1.1 z.1.2 m.targetOffset z.2.1):=
    (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).smul
      ((properIncrement D).contDiff.comp ((m.offsets_smooth.2.of_le (by decide)).comp (contDiff_fst.comp contDiff_snd))))
  exact (v.prodMk contDiff_const).prodMk contDiff_snd

private theorem read_actual {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) (D : Generator 1) (n : ℕ) (x v : P) :
    let f:=g (Q.index n);let T:=properOrbitReading D (targetOrbitSlice Q m n) x
    let z:=properArg m D ((D.field f.point,f.scale),x,v)
    Ericksen.Plane.readSpeed m t z=T.speed x ∧ Ericksen.Plane.readGram m t z=T.metric x := by
  dsimp only
  let T:=properOrbitReading D (targetOrbitSlice Q m n) x
  let z:=properArg m D ((D.field (g (Q.index n)).point,(g (Q.index n)).scale),x,v)
  have vel : Ericksen.Plane.readVelocity m t z=T.velocity x:=by
    simp [Ericksen.Plane.readVelocity,z,properArg,T,properOrbitReading,OrbitSection.velocity,Generator.field,targetOrbitSlice]
  change dot (Ericksen.Plane.readVelocity m t z) (Ericksen.Plane.readVelocity m t z)=T.speed x ∧ Ericksen.Plane.readGram m t z=T.metric x
  simp only [Ericksen.Plane.readGram,Ericksen.Plane.readSpeed,vel,OrbitSection.metric,OrbitSection.gramEntry,OrbitSection.mixed,OrbitSection.speed]
  exact ⟨True.intro,rfl⟩

/-- Multiplying the physical reciprocal by a positive amplitude is exactly
the observation evaluated on the phase divided by that amplitude. -/
theorem proper_reciprocal_rescale (v : ℝ) (N : Sym) (b : P) {η : ℝ} (pη : 0<η) :
    reciprocalSpeedNorm v N (η⁻¹ • b)=η*reciprocalSpeedNorm v N b := by
  have eq : quad (inverseForm N) (η⁻¹ • b)=η⁻¹^2*quad (inverseForm N) b:=by simp [quad];ring
  unfold reciprocalSpeedNorm
  rw [eq,←mul_assoc,mul_comm v,mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_pos.mpr pη).le,
    _root_.mul_inv_rev,inv_inv,mul_comm]

/-- On every compact subset of the chosen disk the normalized physical
reciprocal converges, through both full derivatives, to a positive multiple
of exp(log-radius) on the same constant-phase subsequence. -/
theorem proper_reciprocal_profile {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y D : Generator 1)
    (nz : ∀ n,brackets (g n).state≠0) (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (φ : ℕ → ℕ) (mi : StrictMono φ) (e : P) (ne : e≠0) (r : ℝ) (sub : ball m.label r⊆ball m.label B.radius)
    (phase : C2Converges (fun n z=>(properJetAmplitude Q m.toMarkedCylinder Y D (φ n))⁻¹ •
      properDiskPhase Q m.toMarkedCylinder Y D (φ n) z) (fun _=>e) (ball m.label r))
    (regular : ∀ᶠ n in atTop,∀ z∈ball m.label r,ContDiffAt ℝ 2 (fun y=>(properJetAmplitude Q m.toMarkedCylinder Y D (φ n))⁻¹ •
      properDiskPhase Q m.toMarkedCylinder Y D (φ n) y) z) :
    ∃ k : ℝ,0<k ∧ ∀ K : Set P,IsCompact K → K⊆ball m.label r →
      ScalarC2Converges (fun n z=>properJetAmplitude Q m.toMarkedCylinder Y D (φ n)*
        properDiskReciprocal Q m.toMarkedCylinder Y D (φ n) z) (fun z=>k*Real.exp (z 0)) K ∧
      ∀ z∈K,∀ᶠ n in atTop,ContDiffAt ℝ 2 (fun y=>properJetAmplitude Q m.toMarkedCylinder Y D (φ n)*
        properDiskReciprocal Q m.toMarkedCylinder Y D (φ n) y) z := by
  let M:=m.toMarkedCylinder
  let par n : V×ℝ:=(D.field (g (Q.index n)).point,(g (Q.index n)).scale)
  let p₀ : V×ℝ:=(Q.v,0)
  let U:=dot Q.v Q.v
  let a:=(m.A*m.R)^2
  let G:=planeMetric a m.M m.K
  let b:=fun n z=>(properJetAmplitude Q M Y D (φ n))⁻¹ • properDiskPhase Q M Y D (φ n) z
  let F:=Ericksen.Plane.readReciprocal M t ∘ properArg M D
  have pu : 0<U:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>Q.spatial_nonzero (dotProduct_self_eq_zero.mp eq.symm))
  have pa : 0<a:=sq_pos_of_pos (mul_pos m.positive m.radius)
  have mn : m.M≠0:=by intro eq;have vv:=m.volume;rw [eq,mul_zero,zero_mul] at vv;norm_num at vv
  have pars : Tendsto par atTop (𝓝 p₀):=cv.prodMk_nhds small
  let w:=targetSectionDevelopment m B 0 0
  have prof x (hx : x∈ball m.label r) : ContDiffAt ℝ 2 F (p₀,x,e) ∧ F (p₀,x,e)=reciprocalSpeedNorm U G e*Real.exp (x 0):=by
    let z : Arg:=(p₀,x,e)
    have fix : properArg M D z=z:=by simp [properArg,properSectionVelocity,z,p₀]
    have vel : Ericksen.Plane.readSpeed M t z=U:=by simp [Ericksen.Plane.readSpeed,Ericksen.Plane.readVelocity,z,p₀,U]
    have nv:=vel.trans_ne pu.ne'
    have path : Tendsto (fun n=>properArg M D (par n,x,e)) atTop (𝓝 z):=by
      rw [←fix];exact (arg_smooth M D).continuous.continuousAt.tendsto.comp (pars.prodMk_nhds tendsto_const_nhds)
    have gram:=((Ericksen.Plane.read_gram_regular M t z nv).2.continuousAt.tendsto.comp path).congr
      (fun n=>(read_actual Q M D n x e).2)
    have eq : Ericksen.Plane.readGram M t z=Real.exp (2*x 0) • G:=tendsto_nhds_unique gram
      (proper_metric_converges w D cv small Q.spatial_nonzero (sub hx)).2
    have sc : Real.exp (2*x 0) • G=planeMetric (Real.exp (2*x 0)*a) m.M m.K:=by unfold G planeMetric;rw [smul_smul]
    have ps:=mul_pos (Real.exp_pos (2*x 0)) pa
    have dg : discr (Ericksen.Plane.readGram M t z)≠0:=by
      rw [eq,sc];have dd (u : ℝ) : discr (planeMetric u m.M m.K)=u^2*m.M^2:=by simp [planeMetric,discr];ring
      rw [dd];exact mul_ne_zero (pow_ne_zero _ ps.ne') (pow_ne_zero _ mn)
    have pq : 0<Ericksen.Plane.readSpeed M t z*quad (inverseForm (Ericksen.Plane.readGram M t z)) e:=by
      rw [vel,eq,sc];exact mul_pos pu (plane_dual_positive ps mn _ ne)
    constructor
    · exact ((show ContDiffAt ℝ 2 (Ericksen.Plane.readReciprocal M t) (properArg M D z) by rw [fix];exact Ericksen.Plane.read_reciprocal_regular M t z nv dg pq)).comp z (arg_smooth M D).contDiffAt
    · change Ericksen.Plane.readReciprocal M t (properArg M D z)=_
      rw [fix];change reciprocalSpeedNorm (Ericksen.Plane.readSpeed M t z) (Ericksen.Plane.readGram M t z) e=_
      rw [vel,eq];exact (reciprocal_log_profile U a m.M m.K pu pa mn e ne _).1
  refine ⟨reciprocalSpeedNorm U G e,(reciprocal_log_profile U a m.M m.K pu pa mn e ne 0).2,?_⟩
  intro K comp incl
  have C : C2Converges b (fun _=>e) K:=⟨phase.value.mono incl,phase.first.mono incl,phase.second.mono incl⟩
  have reg:=regular.mono (fun n hn z (hz : z∈K)=>hn z (incl hz))
  have obs:=scalar_observation_C2 comp (par ∘ φ) (pars.comp mi.tendsto_atTop) b C reg F (fun x hx=>(prof x (incl hx)).1)
  have maps : (fun n z=>F (par (φ n),z,b n z))=fun n z=>properJetAmplitude Q M Y D (φ n)*properDiskReciprocal Q M Y D (φ n) z:=by
    funext n z
    obtain ⟨sp,gr⟩:=read_actual Q M D (φ n) z (b n z)
    change reciprocalSpeedNorm _ _ (b n z)=_
    rw [sp,gr];exact proper_reciprocal_rescale _ _ _ (let a:=proper_amplitude_positive Q M Y D (φ n) (nz _);a.1.trans_le a.2)
  change ScalarC2Converges (fun n z=>F (par (φ n),z,b n z)) _ K at obs
  rw [maps] at obs
  have eq z (hz : z∈K) : (fun x=>F (p₀,x,e)) =ᶠ[𝓝 z] fun x=>reciprocalSpeedNorm U G e*Real.exp (x 0):=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (incl hz)) (fun x hx=>(prof x hx).2)
  refine ⟨⟨obs.value.congr_right (fun z hz=>(eq z hz).self_of_nhds),obs.first.congr_right (fun z hz=>(eq z hz).fderiv_eq),
    obs.second.congr_right (fun z hz=>((eq z hz).fderiv (𝕜:=ℝ)).fderiv_eq)⟩,?_⟩
  intro z hz
  have path : Tendsto (fun n=>(par (φ n),z,b n z)) atTop (𝓝 (p₀,z,e)):=
    (pars.comp mi.tendsto_atTop).prodMk_nhds (tendsto_const_nhds.prodMk_nhds (C.value.tendsto_at hz))
  filter_upwards [reg,path.eventually ((prof z (incl hz)).1.eventually (by norm_num))] with n rn fn
  rw [←congrFun maps n]
  have graph : ContDiffAt ℝ 2 (fun y : P=>(par (φ n),y,b n y)) z:=contDiffAt_const.prodMk (contDiffAt_id.prodMk (rn z hz))
  change ContDiffAt ℝ 2 F (par (φ n),z,b n z) at fn
  have composed:=fn.comp z graph
  exact composed

end
end Ericksen.Plane.Dilation
