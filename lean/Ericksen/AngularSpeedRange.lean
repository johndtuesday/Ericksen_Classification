import Ericksen.AngularPitchFloor

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian

/-- Squared axial component of an angular Euclidean Killing generator. -/
def pitchSquare (t : Generator 0) : ℝ := (dot t.spin t.translation)^2/dot t.spin t.spin

/-- The squared speed profile is its axial minimum plus squared angular rate
times squared Euclidean distance from the axis. The minimum is attained. -/
theorem angular_speed_profile (t : Generator 0) (spin : t.spin≠0) :
    ∃ q : V,t.rotation (t.field q)=0 ∧ speedSq t q=pitchSquare t ∧
      ∀ y,speedSq t y=pitchSquare t+dot t.spin t.spin*orbitRadiusSq t q y := by
  obtain ⟨q,h,val,form⟩ := t.killing_forms.2 spin
  have sq : dot t.spin t.spin≠0 := fun he => spin (dotProduct_self_eq_zero.mp he)
  have start : t.field q=h • t.spin := by simpa using form 0
  have length : dot (h • t.spin) (h • t.spin)=pitchSquare t := by
    change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul]
    change h*(h*dot t.spin t.spin)=_; rw [val]; unfold pitchSquare; field_simp [sq]; ring
  refine ⟨q,by rw [start,map_smul,t.rotation_eq_cross,cross_self,smul_zero],by simpa [speedSq,start] using length,?_⟩
  intro y
  let u := foot t.spin (y-q)
  have norm := foot_normal t.spin (y-q) spin
  have split : y-q=u+height t.spin (y-q) • t.spin := by
    change y-q=((y-q)-height t.spin (y-q) • t.spin)+height t.spin (y-q) • t.spin
    abel
  have cross : crossProduct t.spin (y-q)=crossProduct t.spin u := by
    conv_lhs => rw [split]
    rw [map_add,map_smul,cross_self,smul_zero,add_zero]
  have field : t.field y=h • t.spin+crossProduct t.spin u := by
    calc
      t.field y=t.field (q+(y-q)) := by exact congrArg t.field (show y=q+(y-q) by abel)
      _=_ := (form (y-q)).trans (by rw [cross])
  change dotProduct (t.field y) (t.field y)=_
  change dotProduct (h • t.spin) (h • t.spin)=pitchSquare t at length
  rw [field,add_dotProduct,dotProduct_add,dotProduct_add,length,
    smul_dotProduct,dot_self_cross,dotProduct_smul,dotProduct_comm (crossProduct t.spin u) t.spin,dot_self_cross,
    cross_dot_cross,show dotProduct t.spin u=0 from norm]
  change _=pitchSquare t+dotProduct t.spin t.spin*dotProduct u u
  simp [smul_eq_mul]

/-- A source screw's nonzero axial component gives a strictly positive speed
floor everywhere; the bound is attained on its axis. -/
theorem pitch_square_minimum (s : Generator 0) (spin : s.spin≠0) :
    (∀ x,pitchSquare s≤speedSq s x) ∧ ∃ x,speedSq s x=pitchSquare s := by
  obtain ⟨q,_,base,profile⟩ := angular_speed_profile s spin
  refine ⟨fun x => ?_,q,base⟩
  rw [profile]; exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (show 0≤dot (foot s.spin (x-q)) (foot s.spin (x-q)) from Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The manuscript's source-pitch/target-pitch inequality, with the exact
lower squared stretch and no condition on the initial target radius. -/
theorem pitch_floor_comparison {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {l h : ℝ} (pl : 0≤l) (bounds : ∀ i,d i∈Icc l h) (g : BasedFrame d)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) (push : forwardMatch g s t) :
    l*pitchSquare s≤pitchSquare t := by
  obtain ⟨q,axis,base,_⟩ := angular_speed_profile t ts
  exact base ▸ angular_target_speed_floor iso pos inj pl bounds g s t push q ts axis (pitch_square_minimum s ss).1

/-- A nonzero source screw pitch excludes a pure target rotation on the
actual local germ, including an initial mark on its target axis. -/
theorem screw_pure_rotation_exclusion {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (pitch : dot s.spin s.translation≠0)
    (ts : t.spin≠0) {q : V} (rest : t.field q=0) : ¬forwardMatch g s t := by
  have den : 0<dot s.spin s.spin := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => ss (dotProduct_self_eq_zero.mp h.symm))
  exact one_pitch_exclusion iso pos inj g s t q ts rest (div_pos (sq_pos_of_ne_zero pitch) den) (pitch_square_minimum s ss).1

/-- An original chart on the rotation axis always supplies a nearby off-axis
actual chart for the same forward intertwining law. -/
theorem matched_off_axis_frame {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame d) (s t : Generator 0) (push : forwardMatch g s t) (q : V) (spin : t.spin≠0) :
    ∃ f : BasedFrame d, forwardMatch f s t ∧ foot t.spin (f.point-q)≠0 := by
  by_cases base : foot t.spin (g.point-q)=0
  · obtain ⟨r,pr,boxes⟩ := uniform_inverse_frame_patch d iso pos inj ‖brackets g.state‖ (norm_nonneg _)
    obtain ⟨P⟩ := boxes g le_rfl
    have v : ∃ v : V,foot t.spin v≠0 := by
      by_contra! all
      have zero (v : V) : t.rotation v=0 := by
        have eq : v=height t.spin v • t.spin := sub_eq_zero.mp (all v)
        conv_lhs => rw [eq,map_smul,t.rotation_eq_cross,cross_self,smul_zero]
      exact spin (by simp [Generator.spin,zero])
    obtain ⟨v,nv⟩ := v
    let y (a : ℝ) := g.point+a • v
    have near : ∀ᶠ a in 𝓝 (0:ℝ),y a∈ball g.point r := by
      have ct : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
      exact ct.continuousAt.tendsto.eventually (by simpa [y] using ball_mem_nhds g.point pr)
    obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp near
    let a := δ/2
    have pa : 0<a := half_pos pδ
    have mem : y a∈ball g.point r := sub (by simpa [mem_ball,Real.dist_eq,abs_of_pos pa,abs_of_pos pδ,a] using half_lt_self pδ)
    obtain ⟨f,mark,_,inside,inv,_,_⟩ := P.frame_at pr mem
    have motion := P.motion pr s t push
    have fwd := forward_motion_of_inverse f.chart s t (fun z hz => inv ▸ motion z (inside hz))
    refine ⟨f,Filter.mem_of_superset (f.chart.openSource.mem_nhds f.chart.hasBase) fwd,?_⟩
    rw [mark,show y a-q=g.point-q+a • v by dsimp [y]; abel,map_add,base,zero_add,map_smul]
    exact smul_ne_zero pa.ne' nv
  · exact ⟨g,push,base⟩

/-- An angular target has no globally bounded source speed compatible with its
marked physical germ; outward continuation makes the squared target speed
arbitrarily large even for nonzero target pitch. -/
theorem bounded_source_angular_exclusion {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame d) (s t : Generator 0) (ts : t.spin≠0) {M : ℝ} (bounded : ∀ x,speedSq s x≤M) :
    ¬forwardMatch g s t := by
  intro push
  obtain ⟨q,axis,_,profile⟩ := angular_speed_profile t ts
  obtain ⟨f,matched,off⟩ := matched_off_axis_frame iso pos inj g s t push q ts
  obtain ⟨m⟩ := physical_meridian_exists t q f.point ts off
  let h := Finset.univ.sup' Finset.univ_nonempty d
  have bounds (i) : d i∈Icc 0 h := ⟨(pos i).le,Finset.le_sup' _ (Finset.mem_univ i)⟩
  have ph : 0≤h := (pos 0).le.trans (bounds 0).2
  let ω := dot t.spin t.spin
  have pw : 0<ω := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun e => ts (dotProduct_self_eq_zero.mp e.symm))
  let r := 1+Real.sqrt (max 0 ((h*M-pitchSquare t)/ω))
  have sq := Real.sq_sqrt (le_max_left 0 ((h*M-pitchSquare t)/ω))
  have high : h*M<pitchSquare t+ω*r^2 := by
    have b := (div_le_iff₀ pw).mp (le_max_right 0 ((h*M-pitchSquare t)/ω))
    have k : max 0 ((h*M-pitchSquare t)/ω)<r^2 := by dsimp [r]; nlinarith only [sq,Real.sqrt_nonneg (max 0 ((h*M-pitchSquare t)/ω))]
    have compare : h*M-pitchSquare t<ω*r^2 := b.trans_lt ((mul_comm _ ω).trans_lt (mul_lt_mul_of_pos_left k pw))
    linarith only [compare]
  have pr : 0<r := by dsimp [r]; positivity
  obtain ⟨a,mark,law,_,_⟩ := m.access iso pos inj f s t ts axis matched pr 0
  have bad := ((matched_square_bounds pos bounds a s t law).2).trans (mul_le_mul_of_nonneg_left (bounded _) ph)
  rw [mark,profile,(m.coordinate_readings pr 0).2] at bad
  exact (not_le_of_gt high) bad

/-- A source translation cannot match an angular target at fixed positive
simple spectrum with isolated brackets. -/
theorem translation_angular_exclusion {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : BasedFrame d) (s t : Generator 0) (source : s.spin=0) (target : t.spin≠0) :
    ¬forwardMatch g s t := by
  exact bounded_source_angular_exclusion iso pos inj g s t target
    (M:=dot s.translation s.translation) (fun y => by simp [speedSq,s.killing_forms.1 source y])

end
end Ericksen.Plane
