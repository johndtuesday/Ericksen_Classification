import Ericksen.PhysicalRotationQuotient
import Ericksen.RotationPressureAlternative

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian ScrewExterior MvPolynomial Compatibility

/-- The inverse of a chart in two rigid poses agrees locally with the original
inverse placement in the exchanged poses. Only equality of the forward
placements and alignment of their marked source points are required. -/
theorem paired_pose_inverse_germ (a b : Chart) (p q : SourcePose)
    (base : p.act b.base.coords=a.base.coords) (row : placed b=posedPlacement p q (placed a)) :
    inverseCoord b =ᶠ[𝓝 (placed b b.base.coords)] posedPlacement q p (inverseCoord a) := by
  let y := placed b b.base.coords
  have atBase : inverseCoord b y=b.base.coords := congrArg Material.coords (b.leftInv _ b.hasBase)
  have target : y∈b.target := b.mapsTo _ b.hasBase
  have ct : ContinuousAt (inverseCoord b) y := (b.smoothInverse.contDiffAt (b.openTarget.mem_nhds target)).continuousAt
  have move : ContinuousAt p.act (inverseCoord b y) := ((Cartesian.linear p.Q).hasFDerivAt.add_const p.shift).continuousAt
  have toA : Tendsto (p.act ∘ inverseCoord b) (𝓝 y) (𝓝 a.base.coords) := by
    have cont := (move.comp ct).tendsto
    simpa only [Function.comp_apply,atBase,base] using cont
  filter_upwards [toA.eventually (a.openSource.mem_nhds a.hasBase),b.openTarget.mem_nhds target] with z hz hzb
  have back : placed b (inverseCoord b z)=z := congrArg Current.coords (b.rightInv _ hzb)
  have forward := congrArg q.act back
  rw [row] at forward
  change q.act (q.back (placed a (p.act (inverseCoord b z))))=q.act z at forward
  rw [q.act_back] at forward
  have inv : inverseCoord a (q.act z)=p.act (inverseCoord b z) := by
    rw [←forward]
    exact congrArg Material.coords (a.leftInv _ hz)
  change inverseCoord b z=p.back (inverseCoord a (q.act z))
  rw [inv,p.back_act]

/-- An actual local pure pair admits proper aligned poses preserving both
measured pressure slopes, including the inverse reading in the target ruler. -/
theorem rotation_poses_both_pressures {d : V} (m : RotationMark d) :
    ∃ b : RotationPoses m,forceSlope (inverseCoord b.frame.chart) (axisRotation b.v) b.frame.point=
      forceSlope (inverseCoord m.frame.chart) m.target m.frame.point := by
  obtain ⟨p,w,r,hw,hr,base,sp⟩ := pure_generator_axial_pose m.source _ m.sourceSpin m.sourcePure m.sourceOff
  obtain ⟨q,v,a,hv,ha,image,tp⟩ := pure_generator_axial_pose m.target _ m.targetSpin m.targetPure m.targetOff
  obtain ⟨f,mk,row⟩ := based_paired_pose m.frame m.positive m.simple p q _ base
  have atBase : f.point=meridianEmbedding ![a,0] := by
    change placed f.chart f.chart.base.coords=_
    rw [mk,row]; change q.back (placed m.frame.chart (p.act _))=_
    rw [base]; change q.back m.frame.point=_; rw [←image,q.back_act]
  have out : q.act f.point=m.frame.point := atBase ▸ image
  have src : p.act f.chart.base.coords=m.frame.chart.base.coords := mk ▸ base
  let b : RotationPoses m := {
    source := p, target := q, w := w, v := v, radius := r, targetRadius := a, sourceRate := hw,
    targetRate := hv, off := hr, targetOff := ha, frame := f, base := mk, original := base,
    image := atBase, placement := row
    matched := by
      unfold forwardMatch; rw [mk,row]
      exact paired_pose_matches m.frame m.source m.target p q w v _ base sp tp m.motionMatch
    pressure := by
      rw [row,←src]; apply paired_pose_force_slope p q _ _ _ _ _ (sp _)
      rw [src]
      exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).of_le (by decide) }
  refine ⟨b,?_⟩
  change forceSlope (inverseCoord f.chart) (axisRotation v) f.point=_
  have germ : inverseCoord f.chart =ᶠ[𝓝 f.point] posedPlacement q p (inverseCoord m.frame.chart) :=
    paired_pose_inverse_germ _ _ p q src row
  rw [forceSlope_of_germ germ _,←out]
  apply paired_pose_force_slope q p _ _ _ _ _ (tp _)
  rw [out]
  exact (m.frame.chart.smoothInverse.contDiffAt
    (m.frame.chart.openTarget.mem_nhds (m.frame.chart.mapsTo _ m.frame.chart.hasBase))).of_le (by decide)

/-- At every positive simple spectrum, without any compatible-state dimension
bound, the two pressures of the original physical germ both vanish or else
they have opposite signs and the negative ratio lies in the spectral interval. -/
theorem local_rotation_pressure_alternative {d : V} (m : RotationMark d) :
    let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
    let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
    (k=0 ∧ l=0) ∨ (k≠0 ∧ l≠0 ∧ k*l<0 ∧
      -l/k∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d)) := by
  obtain ⟨b,inverse⟩ := rotation_poses_both_pressures m
  obtain ⟨R,Z,ψ,aR,aZ,aψ,pr,agree⟩ := physical_rotation_quotient b.frame m.positive m.simple b.sourceRate
    b.targetRate.ne' b.off b.base b.matched
  let L := Finset.univ.inf' Finset.univ_nonempty d
  let H := Finset.univ.sup' Finset.univ_nonempty d
  have pL : 0<L := (Finset.lt_inf'_iff _).mpr fun i _ => m.positive i
  have stretch (i) : d i∈Icc L H :=
    ⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  let o := meridianEmbedding (![b.radius,0]:P)
  have mark : F3.source o=b.frame.chart.base.coords :=
    (source_meridian_section (![b.radius,0]:P)).trans b.base.symm
  have pos : 0<R (radiusHeight o) := by
    rw [show radiusHeight o=(![b.radius,0]:P) from radius_height_meridian _]
    exact pr _ b.off
  have cases := physical_rotation_pressure_alternative b.frame pL stretch b.off mark b.sourceRate.ne'
    b.targetRate.ne' pos aR aZ aψ agree
  dsimp only at cases
  rw [b.pressure,inverse] at cases
  rcases cases with h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr h.2

/-- The two zero-slope conditions are equivalent on the original physical germ
even when the compatible-state ring has unrestricted dimension. -/
theorem local_rotation_zero_slopes_iff {d : V} (m : RotationMark d) :
    forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords=0 ↔
      forceSlope (inverseCoord m.frame.chart) m.target m.frame.point=0 := by
  rcases local_rotation_pressure_alternative m with h | h
  · exact ⟨fun _ => h.2,fun _ => h.1⟩
  · exact ⟨fun eq => (h.1 eq).elim,fun eq => (h.2.1 eq).elim⟩

/-- Vanishing of the inverse pressure slope alone yields a shear-free
logarithmic cylinder on the original chart, with its attained circumferential
squared stretch and the original ratio of the two angular rates. -/
theorem local_zero_inverse_rotation_diagonal {d : V} (m : RotationMark d)
    (zero : forceSlope (inverseCoord m.frame.chart) m.target m.frame.point=0) :
    ∃ (b : RotationPoses m) (c : MarkedCylinder m.frame.chart) (i : Fin 3),
      c.K=0 ∧ c.M=b.v/b.w ∧ c.R=1 ∧ (c.M*c.A)^2=d i :=
  local_zero_forward_rotation_diagonal m ((local_rotation_zero_slopes_iff m).mpr zero)

/-- Even one nonzero spatial principal twist at the physical mark forces the
two pressure readings to be nonzero and oppositely signed, with ratio in
the closed spectral interval, independently of a dimension hypothesis. -/
theorem local_rotation_twist_pressure_interval {d : V} (m : RotationMark d)
    (twist : ∃ i,principalTwist m.frame.axes i m.frame.point≠0) :
    let k := forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords
    let l := forceSlope (inverseCoord m.frame.chart) m.target m.frame.point
    k≠0 ∧ l≠0 ∧ k*l<0 ∧
      -l/k∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d) := by
  rcases local_rotation_pressure_alternative m with ⟨zero,_⟩ | pressure
  · obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal m zero
    obtain ⟨i,ne⟩ := twist
    exact (ne ((listed_logCylinder_twists_germ m.frame m.simple c.listed).self_of_nhds i)).elim
  · exact pressure

/-- A nonzero principal twist of an actual local off-axis pure pair gives a
compact complete normalized meridian through that mark for which the complex
Zariski closure has dimension above two. Both original meridian equations
hold. Neither pressure nor algebraic dimension is an assumption. -/
theorem local_rotation_twist_large_meridian {d : V} (m : RotationMark d)
    (twist : ∃ i,principalTwist m.frame.axes i m.frame.point≠0) :
    let G := dot m.source.spin m.source.spin
    ∃ (r : ℝ) (z : ℝ → ℝ → AugmentedIndex → ℝ),0<r ∧
      speedSq m.source m.frame.chart.base.coords=r^2*G ∧ z 0 r=normMark m.frame m.target r ∧
      IsCompact (meridianStateClosure z) ∧
      2<ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage (meridianStateClosure z))) ∧
      (∀ a : ℝ,0<a → ∀ i,HasDerivAt (z i) (a⁻¹ • stateField d G 0 (z i a)) a) ∧
      (∀ a : ℝ,0<a → ∀ i,HasDerivAt (fun t => z t a) (a⁻¹ • stateField d G 1 (z i a)) i) := by
  have nz : measuredSlope m := Or.inl (local_rotation_twist_pressure_interval m twist).1
  have nc : ¬Nonempty (MarkedCylinder m.frame.chart) := by
    rintro ⟨c⟩
    obtain ⟨i,ne⟩ := twist
    exact ne ((listed_logCylinder_twists_germ m.frame m.simple c.listed).self_of_nhds i)
  obtain ⟨r,z,pr,speed,eq,comp,_,dim,rad,ax⟩ := local_noncylinder_large_meridian m nz nc
  exact ⟨r,z,pr,speed,eq,comp,dim,rad,ax⟩

end
end Ericksen.Plane.CylinderModes
