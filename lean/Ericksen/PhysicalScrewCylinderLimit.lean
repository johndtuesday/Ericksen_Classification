import Ericksen.MatchedAngularAlternatives

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix Compatibility ScrewExterior AmbientGerm

/-- A physically realized section of the whole positive target meridian
has labels of arbitrarily large source radius. Uniformity in the choice
of representative follows from the fixed-spectrum upper speed inequality. -/
theorem exterior_section_escapes_material {d : V} (g : BasedFrame d) (pos : ∀ i,0<d i)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q c : V}
    (qa : t.rotation (t.field q)=0) (ca : s.rotation (s.field c)=0)
    (m : PhysicalMeridian t q g.point) (S : C(Domain 0,AmbientGerm (meridianMark m (r:=0))))
    (sec_ : ∀ u,(S u).base=u) (phys : ∀ u,PhysicallyRepresented g s t m (S u)) :
    ∃ (u : ℕ → Domain 0) (h : ℕ → BasedFrame d) (δ : ℕ → ℝ),
      (∀ n,ExteriorWitness g s t m S (u n) (h n)) ∧ (∀ n,0<δ n) ∧ Tendsto δ atTop atTop ∧
      (∀ n,orbitRadiusSq s c (h n).chart.base.coords=(δ n)^2) := by
  let H := Finset.univ.sup' Finset.univ_nonempty d
  have hh : 0<H := (pos 0).trans_le (Finset.le_sup' _ (Finset.mem_univ 0))
  have spinpos (p : Generator 0) (ns : p.spin≠0) : 0<dot p.spin p.spin :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => ns (dotProduct_self_eq_zero.mp e.symm))
  let A := dot s.spin s.spin
  let D := dot t.spin t.spin
  have pA : 0<A := spinpos s ss
  have pD : 0<D := spinpos t ts
  have pick (N : ℝ) (n0 : 0≤N) : ∃ (u : Domain 0) (h : BasedFrame d) (δ : ℝ),
      ExteriorWitness g s t m S u h ∧ N<δ ∧ orbitRadiusSq s c h.chart.base.coords=δ^2 := by
    let M := (H*(pitchSquare s+A*N^2)-pitchSquare t)/D
    let a := Real.sqrt (max 0 M)+1
    have pa : 0<a := by dsimp [a]; positivity
    have large : M<a^2 := calc
      M ≤ max 0 M := le_max_right _ _
      _ = (Real.sqrt (max 0 M))^2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ < a^2 := by dsimp [a]; nlinarith only [Real.sqrt_nonneg (max 0 M)]
    let u : Domain 0 := ⟨![a,0],pa⟩
    obtain ⟨h,wit⟩ := exterior_witness_exists g s t m S sec_ phys u
    have speed := (matched_square_bounds pos
      (fun i => ⟨(pos i).le,Finset.le_sup' _ (Finset.mem_univ i)⟩) h s t wit.2.1).2
    rw [axis_speed_profile s ss ca,axis_speed_profile t ts qa,wit.1] at speed
    have rt : orbitRadiusSq t q (meridianMark m u)=a^2 := (m.coordinate_readings pa 0).2
    rw [rt] at speed
    let δ := Real.sqrt (orbitRadiusSq s c h.chart.base.coords)
    have nn : 0≤orbitRadiusSq s c h.chart.base.coords := by unfold orbitRadiusSq dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have sq : δ^2=orbitRadiusSq s c h.chart.base.coords := Real.sq_sqrt nn
    have lower := (div_lt_iff₀ pD).mp large
    have strict : H*(pitchSquare s+A*N^2)<pitchSquare t+D*a^2 := by linarith only [lower,mul_comm (a^2) D]
    have gap : N^2<δ^2 := by
      rw [sq]
      exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (lt_of_mul_lt_mul_left (strict.trans_le speed) hh.le)) pA.le
    exact ⟨u,h,δ,wit,(sq_lt_sq₀ n0 (Real.sqrt_nonneg _)).mp gap,sq.symm⟩
  choose u h δ reps above radial using fun n : ℕ => pick n (Nat.cast_nonneg n)
  exact ⟨u,h,δ,reps,fun n => (Nat.cast_nonneg n).trans_lt (above n),
    tendsto_atTop_mono (fun n => (above n).le) tendsto_natCast_atTop_atTop,radial⟩

/-- Measured data of a real physical limit at infinity. The source radii,
original generators, both original pressure readings and the convergence
of all Cartesian ruler jets refer to one common sequence and limit chart. -/
structure AngularBlowdown (d : V) (s t : Generator 0) (k l : ℝ) where
  frames : ℕ → BasedFrame d
  radius : ℕ → ℝ
  positive : ∀ n,0<radius n
  escape : Tendsto radius atTop atTop
  sourceCenter : V
  axis : s.rotation (s.field sourceCenter)=0
  radial : ∀ n,orbitRadiusSq s sourceCenter (frames n).chart.base.coords=(radius n)^2
  tracked : ∀ n,forwardMatch (frames n) s t ∧
    forceSlope (placed (frames n).chart) s (frames n).chart.base.coords=k ∧
    forceSlope (inverseCoord (frames n).chart) t (frames n).point=l
  ballRadius : ℝ
  ballPositive : 0<ballRadius
  rulers : V → RulerData
  jets : RulerJetLimit d ballRadius (fun n => radiusRulers (frames n) (radius n)) rulers
  mark : RotationMark d
  spatialBase : mark.frame.point=0
  materialBase : mark.frame.chart.base.coords=0
  state : mark.frame.state=(rulers 0).1
  inverse : inverseCoord mark.frame.chart=inverseProjection ∘ rulers
  axes : mark.frame.axes=stateAxes d ∘ rulers
  analytic : AnalyticOnNhd ℝ (placed mark.frame.chart) mark.frame.chart.source
  materialRotation : mark.source.rotation=s.rotation
  spatialRotation : mark.target.rotation=t.rotation
  forwardPressure : forceSlope (placed mark.frame.chart) mark.source mark.frame.chart.base.coords=k
  inversePressure : forceSlope (inverseCoord mark.frame.chart) mark.target mark.frame.point=l

/-- With a target meridian through the given point, a doubly angular
matched germ has an actual off-axis pure-rotation limit at infinity with
the same angular parts and both original pressure slopes. -/
theorem based_angular_blowdown {d : V} (g : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) (push : forwardMatch g s t)
    {q : V} (axis : t.rotation (t.field q)=0) (m : PhysicalMeridian t q g.point) :
    Nonempty (AngularBlowdown d s t (forceSlope (placed g.chart) s g.chart.base.coords)
      (forceSlope (inverseCoord g.chart) t g.point)) := by
  obtain ⟨S,_,sec_,phys,_,c,ρ,ca,pr,compact⟩ := based_exterior_compactness pos inj g s t ss ts m axis push (r:=0) le_rfl m.positive
  obtain ⟨u,h,δ,reps,pd,far,rad⟩ := exterior_section_escapes_material g pos s t ss ts axis ca m S sec_ phys
  obtain ⟨φ,T,f,a,b,mono,jets,pt,base,state,inv,axes,an,ar,br,ns,nt,ps,pt',sa,tb,match_,plus,minus⟩ :=
    compact u h δ reps pd far rad
  let o : RotationMark d := ⟨f,a,b,pos,inj,ns,nt,ps,pt',base ▸ sa,pt ▸ tb,match_⟩
  exact ⟨⟨h ∘ φ,δ ∘ φ,fun n => pd _,far.comp mono.tendsto_atTop,c,ca,fun n=>rad _,
    fun n => ⟨(reps (φ n)).2.1,(reps (φ n)).2.2.1,(reps (φ n)).2.2.2.1⟩,
    ρ,pr,T,jets,o,pt,base,state,inv,axes,an,ar,br,plus,minus⟩⟩

end
end Ericksen.Plane.CylinderModes
