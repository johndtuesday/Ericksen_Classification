import Ericksen.TerminalBracketEscape
import Ericksen.EquatorialRuler

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix CylinderModes
open scoped unitInterval NNReal ComplexConjugate
local notation "𝕊" => {x : V // dot x x=1}

/-- An orthogonal Cartesian ruler acts homeomorphically on the actual
unit sphere. The inverse ruler is its transpose. -/
def sphereRulerHomeomorph (U : Mat) (orth : U.transpose*U=1) : 𝕊 ≃ₜ 𝕊 := by
  have good (Q : Mat) (h : Q.transpose*Q=1) (x : 𝕊) : dot (Q.mulVec x.1) (Q.mulVec x.1)=1:=by
    change dotProduct _ _=_
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,h,one_mulVec];exact x.2
  have ot : U.transpose.transpose*U.transpose=1:=by rw [transpose_transpose];exact mul_eq_one_comm.mp orth
  exact { toFun:=fun x=>⟨U.mulVec x.1,good U orth x⟩
          invFun:=fun x=>⟨U.transpose.mulVec x.1,good _ ot x⟩
          left_inv:=fun x=>Subtype.ext (by simp only [mulVec_mulVec,orth,one_mulVec])
          right_inv:=fun x=>Subtype.ext (by simp only [mulVec_mulVec,mul_eq_one_comm.mp orth,one_mulVec])
          continuous_toFun:=(continuous_const.matrix_mulVec continuous_subtype_val).subtype_mk _
          continuous_invFun:=(continuous_const.matrix_mulVec continuous_subtype_val).subtype_mk _ }

/-- A unit stereographic sphere parametrization bundled as a continuous map. -/
def stereoSphereMap (s : Bool) : C(ℂ,𝕊) :=
  ⟨fun z=>⟨stereoMark s z,stereo_mark_unit s z⟩,(stereo_mark_continuous s).subtype_mk _⟩

/-- Rotate the common equatorial start of the two charts to any prescribed
sphere mark. Both stereographic coordinates of the initial point are one. -/
theorem stereo_ruler_at_mark (x : 𝕊) : ∃ (U : Mat) (h : U.transpose*U=1),U.det=1 ∧
    ∀ s : Bool,sphereRulerHomeomorph U h (stereoSphereMap s 1)=x := by
  obtain ⟨U,h,det,mark⟩:=equatorial_ruler_at_unit x.1 x.2
  have rim:=stereo_equator_marks (z:=(1:ℂ)) (by simp)
  have v (s : Bool) : stereoMark s 1= ![1,0,0]:=by
    cases s
    · simpa using rim.1
    · simpa using rim.2
  refine ⟨U,h,det,fun s=>Subtype.ext ?_⟩
  change U.mulVec (stereoMark s 1)=x.1
  rw [v,←mark]
  change U.mulVec _=0+(1:ℝ) • U.mulVec (polarDirections (Real.pi/2) 0 0)
  rw [one_smul,zero_add]
  apply congrArg U.mulVec
  ext i;fin_cases i <;> norm_num [polarDirections,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

/-- The based path is the rotated stereographic image of the planar segment
from one to z, parameterized affinely on the closed unit time interval. -/
def stereoContinuationArc (U : Mat) (h : U.transpose*U=1) (s : Bool) (z : ℂ) : C(I,𝕊) :=
  ⟨fun t=>sphereRulerHomeomorph U h (stereoSphereMap s (1+(t:ℝ) • (z-1))),
    (sphereRulerHomeomorph U h).continuous.comp ((stereoSphereMap s).continuous.comp
      (continuous_const.add (continuous_subtype_val.smul continuous_const)))⟩

/-- The stereographic arc begins at its common equatorial mark and ends at
the requested rotated chart coordinate. -/
theorem stereo_continuation_endpoints (U : Mat) (h : U.transpose*U=1) (s : Bool) (z : ℂ) :
    stereoContinuationArc U h s z 0=sphereRulerHomeomorph U h (stereoSphereMap s 1) ∧
    stereoContinuationArc U h s z 1=sphereRulerHomeomorph U h (stereoSphereMap s z) := by
  simp [stereoContinuationArc,add_comm]

/-- Each arc is Lipschitz in the physical Cartesian metric. A maximum
of the norm of its actual derivative on [0,1] supplies its speed bound. -/
theorem stereo_continuation_lipschitz (U : Mat) (h : U.transpose*U=1) (s : Bool) (z : ℂ) :
    ∃ K : ℝ≥0,LipschitzWith K (stereoContinuationArc U h s z) := by
  let F (t : ℝ):=U.mulVec (stereoMark s (1+t • (z-1)))
  have reg : ContDiff ℝ 1 F:=(Cartesian.linear U).contDiff.comp ((stereo_mark_smooth s).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have cont : Continuous (fun t=>‖fderiv ℝ F t‖₊):=(reg.continuous_fderiv le_rfl).nnnorm
  obtain ⟨t,_,peak⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) cont.continuousOn
  have lip : LipschitzOnWith ‖fderiv ℝ F t‖₊ F (Icc 0 1):=
    (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _=>reg.differentiable le_rfl x) (fun x hx=>peak hx)
  exact ⟨_,fun a b=>lip a.2 b.2⟩
end
end Ericksen.Plane.Dilation
