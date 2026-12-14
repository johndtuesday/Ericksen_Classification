import Ericksen.RotationCylinderObligations

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility Matrix AmbientGerm

/-- A smooth based blow-down of an actual screw pair, with both normalized Cartesian
velocities converging along precisely the subsequence used for the ruler jets.
The radius-one measurement and both pressures refer to this same realized chart. -/
structure ScrewVelocityLimit {d : V} (g : ℕ → BasedFrame d) (r : ℕ → ℝ)
    (s t : Generator 0) (k l ρ : ℝ) where
  index : ℕ → ℕ
  rulers : V → RulerData
  mark : CylinderModes.RotationMark d
  subsequence : StrictMono index
  jets : RulerJetLimit d ρ (fun n => radiusRulers (g (index n)) (r (index n))) rulers
  spatialOrigin : mark.frame.point = 0
  sourceOrigin : mark.frame.chart.base.coords = 0
  state : mark.frame.state = (rulers 0).1
  inverse : inverseCoord mark.frame.chart = inverseProjection ∘ rulers
  axes : mark.frame.axes = stateAxes d ∘ rulers
  analytic : AnalyticOnNhd ℝ (placed mark.frame.chart) mark.frame.chart.source
  unitRulers : radiusRulers mark.frame 1 0 = rulers 0
  sourceRotation : mark.source.rotation = s.rotation
  targetRotation : mark.target.rotation = t.rotation
  sourceSpin : mark.source.spin = s.spin
  targetSpin : mark.target.spin = t.spin
  sourceVelocity : Tendsto (fun n =>
    (radiusGenerator s (g (index n)).chart.base.coords (r (index n))).translation) atTop (𝓝 mark.source.translation)
  targetVelocity : Tendsto (fun n =>
    (radiusGenerator t (g (index n)).point (r (index n))).translation) atTop (𝓝 mark.target.translation)
  unitSpeed : speedSq mark.source mark.frame.chart.base.coords = dot s.spin s.spin
  forwardSlope : forceSlope (placed mark.frame.chart) mark.source mark.frame.chart.base.coords = k
  inverseSlope : forceSlope (inverseCoord mark.frame.chart) mark.target mark.frame.point = l

/-- At a fixed bracket cap, all sequences of physical screw germs escaping to
infinite measured source radius admit a simultaneous pure-rotation limit of
the two normalized velocities and every ruler jet on one common ball. An
eventual cap suffices, so finitely many initial marks can be arbitrary. -/
theorem escaping_screw_velocity_limit {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {M : ℝ} (hm : 0≤M) :
    ∃ ρ : ℝ,0<ρ ∧ ∀ (g : ℕ → BasedFrame d) (r : ℕ → ℝ) (k l : ℝ),
      (∀ n,0<r n) → Tendsto r atTop atTop →
      (∀ n,speedSq s (g n).chart.base.coords=pitchSquare s+dot s.spin s.spin*(r n)^2) →
      (∀ᶠ n in atTop,r n*‖brackets (g n).state‖≤M) →
      (∀ n,forwardMatch (g n) s t ∧ forceSlope (placed (g n).chart) s (g n).chart.base.coords=k ∧
        forceSlope (inverseCoord (g n).chart) t (g n).point=l) →
      Nonempty (ScrewVelocityLimit g r s t k l ρ) := by
  obtain ⟨ρ,pr,ext⟩ := physical_radius_jet_limit iso pos inj hm
  refine ⟨ρ,pr,?_⟩
  intro g r k l pd far speed band physical
  obtain ⟨ψ,u,v,mono,uc,vc,sq⟩ := normalized_velocity_subsequence pos s t g (fun n=>(physical n).1) pd far speed
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mono.tendsto_atTop.eventually band)
  let shift := fun n : ℕ => n+N
  have inc : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  let η := ψ ∘ shift
  have bounded (n : ℕ) : r (η n)*‖brackets (g (η n)).state‖≤M := hN (n+N) (Nat.le_add_left ..)
  obtain ⟨χ,incr,T,mem,jets,f,at0,base,state,inv,ax,reg⟩ := ext (g ∘ η) (r ∘ η) (fun n=>pd _) bounded
  let φ := η ∘ χ
  let S := fun n=>radiusRulers (g (φ n)) (r (φ n))
  let a : Generator 0 := {s with translation:=u}
  let b : Generator 0 := {t with translation:=v}
  have initial : Tendsto (fun n=>S n 0) atTop (𝓝 (T 0)) := jets.at_mark pr
  have sub : StrictMono φ := (mono.comp inc).comp incr
  have large : Tendsto (r ∘ φ) atTop atTop := far.comp sub.tendsto_atTop
  have lA : Tendsto (fun n=>(radiusGenerator s (g (φ n)).chart.base.coords (r (φ n))).translation) atTop (𝓝 u) :=
    uc.comp (inc.comp incr).tendsto_atTop
  have lB : Tendsto (fun n=>(radiusGenerator t (g (φ n)).point (r (φ n))).translation) atTop (𝓝 v) :=
    vc.comp (inc.comp incr).tendsto_atTop
  have law : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x :=
    mem_of_superset (ball_mem_nhds 0 pr) jets.law
  have germs n := (radius_ruler_mark (g (φ n)) (pd (φ n)) pos inj).2.2
  have pushI := rotation_push_at_limit germs law initial s.rotation t.rotation lA lB (by
    intro n
    simpa only [Generator.field,zero_smul,zero_add] using radius_inverse_push (g (φ n)) s t (pd _) (physical _).1)
  have rev : ∀ᶠ x in 𝓝 f.point,fderiv ℝ (inverseCoord f.chart) x (b.field x)=a.field (inverseCoord f.chart x) := by
    rw [at0,inv]; simpa only [Generator.field,zero_smul,zero_add] using pushI
  have forward := forward_push_of_inverse_germ f.chart a b rev
  have nonzero : a.field 0≠0 := by
    intro h
    have hu : u=0 := by simpa [a,Generator.field] using h
    apply ss
    apply dotProduct_self_eq_zero.mp
    change dot s.spin s.spin=0
    simpa [hu,dot] using sq.symm
  have target : b.field 0≠0 := by
    intro h
    have eq := rev.self_of_nhds
    have ib : inverseCoord f.chart f.point=f.chart.base.coords := congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    rw [ib,base,at0,h,map_zero] at eq
    exact nonzero eq.symm
  let mark : CylinderModes.RotationMark d :=
    ⟨f,a,b,pos,inj,ss,ts,normalized_pitch_limit s _ large lA,normalized_pitch_limit t _ large lB,
      base ▸ nonzero,at0 ▸ target,forward⟩
  have columns := realized_mark_columns pos f at0 inv ax law.self_of_nhds
  have center : inverseProjection (T 0)=0 := mem.2.2.2
  have same : radiusRulers f 1 0=T 0 := by
    refine Prod.ext ?_ (Prod.ext columns.1 (Prod.ext columns.2 ?_))
    · rw [(radius_ruler_mark f zero_lt_one pos inj).1,state]; funext i; simp [dilation]
    · change (radiusRulers f 1 0).2.2.2=inverseProjection (T 0)
      simp [center,radiusRulers,chartReading]
  have slope n := radius_mark_slopes pos inj (g (φ n)) (pd (φ n)) s t (physical _).1
  have kEq := marked_state_force_limit (d:=d) (B:=stateStrain d) (fun i j=>(strain_entries_analytic d i j).1)
    initial lB (fun n=>(slope n).1.trans (physical _).2.1)
  have lEq := marked_state_force_limit (d:=d) (B:=fun X=>(stateStrain d X).adjugate)
    (fun i j=>(strain_entries_analytic d i j).2) initial lB (fun n=>(slope n).2.trans (physical _).2.2)
  have limitSlopes := radius_mark_slopes pos inj f zero_lt_one a b forward
  simp only [same,at0,inv_one,one_smul,Generator.field,smul_zero,map_zero,zero_add] at limitSlopes
  refine ⟨⟨φ,T,mark,sub,jets,at0,base,state,inv,ax,reg,same,rfl,rfl,rfl,rfl,lA,lB,?_,
    limitSlopes.1.symm.trans kEq,?_⟩⟩
  · change speedSq a f.chart.base.coords=_
    simpa [base,speedSq,a,Generator.field] using sq
  · change forceSlope (inverseCoord f.chart) b f.point=l
    simpa only [at0] using limitSlopes.2.symm.trans lEq

/-- From the original off-axis physical mark, the exterior continuation admits
a common ball for all escaping sequences: the same realized pure-rotation
limit retains its Cartesian ruler jets, both velocities and both force slopes. -/
theorem based_screw_velocity_limit {d r} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) :
    ∃ S : C(Domain r,AmbientGerm (meridianMark m (r:=r))),
      S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base) ∧
      (∀ x,(S x).base=x) ∧ (∀ x,PhysicallyRepresented g s t m (S x)) ∧
      ExteriorTailBound g s t m S ∧ ∃ (c : V) (ρ : ℝ),s.rotation (s.field c)=0 ∧ 0<ρ ∧
      ∀ (u : ℕ → Domain r) (h : ℕ → BasedFrame d) (δ : ℕ → ℝ),
      (∀ n,ExteriorWitness g s t m S (u n) (h n)) → (∀ n,0<δ n) → Tendsto δ atTop atTop →
      (∀ n,orbitRadiusSq s c (h n).chart.base.coords=(δ n)^2) →
      Nonempty (ScrewVelocityLimit h δ s t
        (forceSlope (placed g.chart) s g.chart.base.coords) (forceSlope (inverseCoord g.chart) t g.point) ρ) := by
  have spec : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  have iso := fixed_spectrum_isolated_brackets d spec
  obtain ⟨S,first,section_,represented,_⟩ := physical_inverse_section iso pos inj g s t ts axis push m hr base
  obtain ⟨M,R,hm,band⟩ := physical_exterior_tail_bound iso pos inj g s t ss ts axis m hr S section_ represented
  obtain ⟨c,center,_,profile⟩ := angular_speed_profile s ss
  obtain ⟨ρ,pr,extract⟩ := escaping_screw_velocity_limit iso pos inj s t ss ts hm
  refine ⟨S,first,section_,represented,⟨M,R,hm,band⟩,c,ρ,center,pr,?_⟩
  intro u h δ member pd far radial
  have measured (n) : speedSq s (h n).chart.base.coords=pitchSquare s+dot s.spin s.spin*(δ n)^2 := by rw [profile,radial]
  apply extract h δ _ _ pd far measured
  · filter_upwards [far.eventually (eventually_gt_atTop R)] with n hn
    exact band _ _ _ (member n) hn (pd n) (measured n)
  · exact fun n => ⟨(member n).2.1,(member n).2.2.1,(member n).2.2.2.1⟩

end
end Ericksen.Plane.ScrewExterior
