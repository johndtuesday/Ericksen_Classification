import Ericksen.LeafOrbitRegularMarks
import Ericksen.PhysicalScrewPolarPose
import Ericksen.PairedScrewSections

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The original transverse surface obtained by fixing the third adapted coordinate. -/
def leafSlice (z : V) (p : P) : V := ![p 0,p 1,z 2]

/-- The marked slice passes through the original full-dimensional point. -/
theorem leaf_slice_mark (z : V) : leafSlice z ![z 0,z 1]=z := by
  funext i;fin_cases i <;> rfl

/-- The transverse slice is smooth and its two coordinate columns are the
actual first two adapted coordinate fields. -/
theorem leaf_slice_columns (z : V) (p : P) : ContDiffAt ℝ ∞ (leafSlice z) p ∧
    ∀ i : Fin 2,fderiv ℝ (leafSlice z) p (basisVector i)=basisVector i.castSucc := by
  let pr := fun i : Fin 2 => (ContinuousLinearMap.proj i : P →L[ℝ] ℝ)
  let A : P →L[ℝ] V := ContinuousLinearMap.pi (![pr 0,pr 1,0] : Fin 3 → P →L[ℝ] ℝ)
  have df : HasFDerivAt (leafSlice z) A p := by
    apply hasFDerivAt_pi.mpr;intro j;fin_cases j
    · exact (pr 0).hasFDerivAt
    · exact (pr 1).hasFDerivAt
    · exact hasFDerivAt_const _ _
  constructor
  · apply contDiffAt_pi.mpr;intro j;fin_cases j
    · exact (pr 0).contDiff.contDiffAt
    · exact (pr 1).contDiff.contDiffAt
    · exact contDiffAt_const
  · intro i;rw [df.fderiv];funext j;fin_cases i <;> fin_cases j <;> simp [A,pr,basisVector]

/-- A smooth Cartesian section through an off-axis mark has actual radius,
angle, and height coordinates in a fixed Euclidean motion. The screw rate
and pitch in this pose apply to every Cartesian vector. -/
theorem cylindrical_leaf_coordinates {f : P → V} {p : P} (sf : ContDiffAt ℝ 2 f p)
    (S : Generator 0) (off : S.rotation (S.field (f p))≠0) :
    ∃ (g : Motion) (r θ h : P → ℝ) (speed τ : ℝ),0<speed ∧ 0<r p ∧
      ContDiffAt ℝ 2 r p ∧ ContDiffAt ℝ 2 θ p ∧ ContDiffAt ℝ 2 h p ∧
      (∀ a,S.field (g.act a)=g.Q.mulVec (speed • crossProduct (basisVector 2) a+τ • basisVector 2)) ∧
      (∀ᶠ y in 𝓝 p,f y=g.act (cyl (r y) (θ y) (h y))) := by
  have spin : S.spin≠0 := by intro zero;apply off;simp [S.rotation_eq_cross,zero]
  obtain ⟨c,axis,_,_⟩:=angular_speed_profile S spin
  have radial : foot S.spin (f p-c)≠0 := by
    intro zero;apply off;rw [centripetal_vector S c (f p) spin axis,zero,smul_zero]
  obtain ⟨m⟩:=physical_meridian_exists S c (f p) spin radial
  let g:=screwPolarPose spin axis m
  have center : f p=g.act (cyl m.radius 0 0) := by
    rw [screw_pose_section];simpa only [PhysicalMeridian.atCoord,zero_smul,add_zero] using m.based
  let cart := g.undo ∘ f
  have dotC : ContDiffAt ℝ 2 cart p := by
    change ContDiffAt ℝ 2 (fun x => g.Q.transpose.mulVec (f x-g.offset)) p
    change ContDiffAt ℝ 2 ((linear g.Q.transpose) ∘ fun x => f x-g.offset) p
    exact (linear _).contDiff.contDiffAt.comp _ (sf.sub contDiffAt_const)
  have sm (i : Fin 3) : ContDiffAt ℝ 2 (fun y => cart y i) p := (contDiffAt_pi.mp dotC) i
  have front : 0<cart p 0 := by
    change 0<g.undo (f p) 0
    rw [center,Motion.undo_act];simpa [cyl] using m.positive
  let θ:=fun y => Real.arctan (cart y 1/cart y 0)
  let r:=fun y => cart y 0/Real.cos (θ y)
  have th : ContDiffAt ℝ 2 θ p := Real.contDiff_arctan.contDiffAt.comp p ((sm 1).div (sm 0) front.ne')
  have cospos (y : P) : 0<Real.cos (θ y) := Real.cos_arctan_pos _
  have sr : ContDiffAt ℝ 2 r p := (sm 0).div (Real.contDiff_cos.contDiffAt.comp _ th) (cospos p).ne'
  refine ⟨g,r,θ,fun y => cart y 2,_,_,(screw_pose_spin spin axis m).1,div_pos front (cospos p),
    sr,th,sm 2,screw_pose_field spin axis m,?_⟩
  filter_upwards [(sm 0).continuousAt.eventually (lt_mem_nhds front)] with y hy
  have C : r y*Real.cos (θ y)=cart y 0 := div_mul_cancel₀ _ (cospos y).ne'
  have T : r y*Real.sin (θ y)=cart y 1 := by
    dsimp only [r];rw [div_mul_eq_mul_div,mul_div_assoc,←Real.tan_eq_sin_div_cos,Real.tan_arctan]
    field_simp [hy.ne']
  have eq : cyl (r y) (θ y) (cart y 2)=cart y := by
    funext i;fin_cases i;exact C;exact T;rfl
  rw [eq];exact (g.act_undo _).symm

end
end Ericksen.OneTwist
