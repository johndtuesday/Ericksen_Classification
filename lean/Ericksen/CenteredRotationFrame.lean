import Ericksen.TranslatedPhysicalFrame

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- The pure rotation with the specified Cartesian spin about the origin. -/
def centeredRotation (S : V) : Generator 0 := KillingData.generator (S,0)

/-- A nonzero pure generator has a Cartesian center where its field vanishes. -/
theorem pure_rotation_has_center (s : Generator 0) (ns : s.spin≠0) (pure : dot s.spin s.translation=0) :
    ∃ a,s.field a=0 := by
  obtain ⟨a,_,speed,_⟩ := angular_speed_profile s ns
  exact ⟨a,dotProduct_self_eq_zero.mp (by simpa only [pitchSquare,pure,zero_pow (by decide : 2≠0),zero_div] using speed)⟩

/-- Translation to a center gives the specified pure spin at every point. -/
theorem centered_rotation_field (s : Generator 0) {a : V} (center : s.field a=0) (x : V) :
    s.field (x+a)=(centeredRotation s.spin).field x := by
  have eq : s.rotation a+s.translation=0 := by simpa only [Generator.field,zero_smul,zero_add] using center
  simp only [Generator.field,map_add,zero_smul,zero_add,add_assoc,eq,add_zero]
  rw [s.rotation_eq_cross]; change _=crossProduct s.spin x+0; rw [add_zero]

/-- The marked point in the translated target ruler. -/
theorem shifted_frame_point {d : V} (f : BasedFrame d) (a b : V) :
    (shiftedFrame f a b).point=f.point-b := by
  change placed f.chart (f.chart.base.coords-a+a)-b=_; rw [sub_add_cancel]; rfl

/-- Moving Cartesian origins preserves all nine signed brackets at the mark. -/
theorem shifted_frame_brackets {d : V} (f : BasedFrame d) (a b : V) :
    brackets (shiftedFrame f a b).state=brackets f.state := by
  let e := eigenFrame d f.axes
  let y := (shiftedFrame f a b).point
  have back : y+b=f.point := by simp [y,shifted_frame_point]
  have mark (h : BasedFrame d) : brackets h.state=measured (eigenFrame d h.axes) d h.point := by
    ext i; simp [BasedFrame.state,brackets,into17,into15,state17,state15]
  rw [mark,mark]
  funext k
  let p:=unpack (m:=3) (n:=3) k
  change dot (bracket (fun z => e (lo p.1) (z+b)) (fun z => e (hi p.1) (z+b)) y) (e p.2 (y+b))/d p.2=_
  simp only [bracket,fderiv_comp_add_right,back]; rfl

/-- The measured force slope of the translated placement is the original
force slope, with its generator referred to its own rotation center. -/
theorem shifted_force_slope (F : V → V) (s : Generator 0) (a b : V) (center : s.field a=0) (x : V) :
    forceSlope (shiftPlacement a b F) (centeredRotation s.spin) x=forceSlope F s (x+a) := by
  have met : pullMetric (shiftPlacement a b F)=fun y=>pullMetric F (y+a) := by
    funext y; unfold pullMetric
    have j : chartJac (shiftPlacement a b F) y=chartJac F (y+a) := by
      ext i k
      change fderiv ℝ (fun z => F (z+a) i-b i) y _=_
      rw [fderiv_sub_const,fderiv_comp_add_right (f:=fun z => F z i)]; rfl
    rw [j]
  unfold forceSlope; rw [centered_rotation_field s center,met]
  congr 1
  funext i; unfold divergence
  apply Finset.sum_congr rfl; intro j _
  rw [fderiv_comp_add_right (f:=fun q => pullMetric F q i j)]

/-- Recenter a matched physical pair in both Cartesian rulers. The original
two pressure slopes, signed bracket reading and generator values are retained. -/
theorem centered_pair_frame {d : V} (f : BasedFrame d) (s t : Generator 0) (a b : V)
    (sa : s.field a=0) (tb : t.field b=0) (push : forwardMatch f s t) :
    let h := shiftedFrame f a b
    let S := centeredRotation s.spin
    let T := centeredRotation t.spin
    forwardMatch h S T ∧ forceSlope (placed h.chart) S h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) T h.point=forceSlope (inverseCoord f.chart) t f.point ∧
      T.field h.point=t.field f.point ∧ brackets h.state=brackets f.state := by
  intro h S T
  have base : h.chart.base.coords+a=f.chart.base.coords := sub_add_cancel ..
  have point : h.point+b=f.point := by simp [h,shifted_frame_point]
  refine ⟨?_,?_,?_,?_,shifted_frame_brackets ..⟩
  · have cv := (continuous_id.add (continuous_const (y:=a))).tendsto' _ _ base
    filter_upwards [cv.eventually push] with x hx
    change fderiv ℝ (shiftPlacement a b (placed f.chart)) x (S.field x)=T.field (placed f.chart (x+a)-b)
    rw [shift_placement_derivative,←centered_rotation_field s sa,←centered_rotation_field t tb,sub_add_cancel]
    exact hx
  · exact (shifted_force_slope _ s a b sa _).trans (congrArg (forceSlope (placed f.chart) s) base)
  · exact (shifted_force_slope _ t b a tb _).trans (congrArg (forceSlope (inverseCoord f.chart) t) point)
  · rw [←point,centered_rotation_field t tb]

end
end Ericksen.Plane.CylinderModes
