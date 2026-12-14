import Ericksen.LocalChartIndexReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- The poles are exchanged by a smooth linear half-turn. -/
theorem stereo_turn_smooth (s : Bool) : ContDiff ℝ 1 (poleTurn s) := by
  cases s
  · exact contDiff_id
  · apply contDiff_pi.mpr;intro i;fin_cases i <;> simp [poleTurn]
    · exact contDiff_apply ℝ ℝ 0
    · exact (contDiff_apply ℝ ℝ 1).neg
    · exact (contDiff_apply ℝ ℝ 2).neg

/-- Both inverse stereographic parametrizations are C¹ on the whole plane. -/
theorem stereo_mark_smooth (s : Bool) : ContDiff ℝ 1 (stereoMark s) := by
  apply (stereo_turn_smooth s).comp
  apply contDiff_pi.mpr;intro i
  have pos (z : ℂ) : stereoDen z≠0:=by unfold stereoDen;positivity
  have den : ContDiff ℝ 1 stereoDen:=contDiff_const.add (Complex.reCLM.contDiff.pow 2) |>.add (Complex.imCLM.contDiff.pow 2)
  fin_cases i <;> simp <;> apply ContDiff.div _ den pos
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact contDiff_const.sub den

/-- The ambient stereographic coordinate is C¹ wherever its actual
denominator does not vanish, in particular at a positive-height mark. -/
theorem stereo_coord_smooth_at (s : Bool) (x : V) (good : 1+stereoHeight s x≠0) :
    ContDiffAt ℝ 1 (stereoCoord s) x := by
  let u:=poleTurn s
  have c (i : Fin 3) : ContDiff ℝ 1 (fun y=>u y i):=(contDiff_apply ℝ ℝ i).comp (stereo_turn_smooth s)
  have top := Complex.equivRealProdCLM.symm.contDiff.comp ((c 0).prodMk (c 1))
  change ContDiffAt ℝ 1 (fun y=>(Complex.equivRealProdCLM.symm (u y 0,u y 1))/(1+(u y 2:ℂ))) x
  have bot : ContDiffAt ℝ 1 (fun y=>1+(u y 2:ℂ)) x:=
    contDiffAt_const.add (Complex.ofRealCLM.contDiff.comp (c 2)).contDiffAt
  have non : (1:ℂ)+(u x 2:ℂ)≠0:=by exact_mod_cast (show (1:ℝ)+u x 2≠0 from good)
  simpa only [div_eq_mul_inv,Function.comp_apply] using (top.contDiffAt (x:=x)).mul (bot.inv non)


/-- The ambient coordinate derivative applied to any Cartesian vector is
the exact stereographic velocity at the parameter point, on either chart. -/
theorem stereo_ambient_velocity (s : Bool) (z : ℂ) (v : V) :
    fderiv ℝ (stereoCoord s) (stereoMark s z) v=stereoVelocity s (fun _=>v) z := by
  let x:=stereoMark s z
  have val : stereoHeight s x=(2-stereoDen z)/stereoDen z:=by
    cases s <;> simp [x,stereoHeight,stereoMark,poleTurn]
  have nz : stereoDen z≠0:=by unfold stereoDen;positivity
  have good : 1+stereoHeight s x≠0:=by rw [val];field_simp [nz]
  have line : HasDerivAt (fun t : ℝ=>x+t • v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have D:=((stereo_coord_smooth_at s x good).differentiableAt le_rfl).hasFDerivAt
  exact (D.comp_hasDerivAt_of_eq 0 line (by simp)).unique (stereo_coordinate_line_derivative s (fun _=>v) z)

/-- Evaluate the stereographic velocity by differentiating the physical
coordinate after rotating the ruler. This identity uses the actual field
at the rotated mark and permits every Cartesian vector. -/
theorem rotated_stereo_velocity_derivative (s : Bool) (U : Mat) (o : U.transpose*U=1)
    (A : V → V) (z : ℂ) :
    let mark:=U.mulVec (stereoMark s z)
    let read:=fun y=>stereoCoord s (U.transpose.mulVec y)
    fderiv ℝ read mark (A mark)=stereoVelocity s (sphereFieldInRuler U A) z := by
  intro mark read
  have atx : U.transpose.mulVec mark=stereoMark s z:=by dsimp [mark];rw [mulVec_mulVec,o,one_mulVec]
  have height : stereoHeight s (stereoMark s z)=(2-stereoDen z)/stereoDen z:=by
    cases s <;> simp [stereoHeight,stereoMark,poleTurn]
  have nz : stereoDen z≠0:=by unfold stereoDen;positivity
  have good : 1+stereoHeight s (U.transpose.mulVec mark)≠0:=by rw [atx,height];field_simp [nz]
  have derivative:=((stereo_coord_smooth_at s _ good).differentiableAt le_rfl).hasFDerivAt.comp mark (Cartesian.linear U.transpose).hasFDerivAt
  change fderiv ℝ (stereoCoord s ∘ U.transpose.mulVec) mark _=_
  rw [derivative.fderiv,ContinuousLinearMap.comp_apply,Cartesian.linear_apply,atx,stereo_ambient_velocity]
  rfl

end
end Ericksen.Plane.Dilation
