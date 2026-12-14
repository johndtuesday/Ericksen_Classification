import Ericksen.PolarStrainPhase

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- In the classified spiral the physical axial vector is an eigenvector
of the entire Cartesian strain on the cover, with eigenvalue E squared.
The proof retains the possible axis reversal of the centered rigid pose. -/
theorem pole_spiral_axial_eigen {c : Chart} {u v : V} (m : AlignedCylinder c u v)
    (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (o : V) (base : placed c c.base.coords=0)
    (germ : L =ᶠ[𝓝 o] fun y=>spatialB c (tubeLogPosition y-tubeLogPosition o)) (x : V) :
    Matrix.mulVec (L x : Mat) (basisVector 2)=m.E^2 • basisVector 2 := by
  let g:=poleCenteredPose m.h o
  let A:=logShearBlock m.A m.M m.K m.E
  have axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}:=by
    have act (y) : g.act y=m.h.act y+tubeLogPosition o:=by simp only [g,poleCenteredPose,Motion.act,add_assoc]
    simp only [act];exact recentered_spatial_centerline m L an o base germ
  have Z:=(pole_axis_pose_entries g axis).2.2.2.2.2.2
  have form : L=poleCoverTensor g (A*A.transpose):=recentered_spiral_tensor m L an o base germ
  let Q:=poleCoverAxes g x
  have qe : Q.mulVec (basisVector 2)=g.Q 2 2 • basisVector 2:=by
    rw [show Q=_ from pole_physical_frame g axis x]
    ext i;fin_cases i <;> simp [F3.rotation,poleOrientation,Matrix.diagonal,vecMul,basisVector,mulVec,dotProduct,mul_apply,Fin.sum_univ_three,Matrix.cons_val_two,vecHead,vecTail]
  have qt : Q.transpose.mulVec (basisVector 2)=g.Q 2 2 • basisVector 2:=by
    rw [show Q=_ from pole_physical_frame g axis x]
    ext i;fin_cases i <;> simp [F3.rotation,poleOrientation,Matrix.diagonal,vecMul,basisVector,mulVec,dotProduct,mul_apply,Fin.sum_univ_three,Matrix.cons_val_two,vecHead,vecTail]
  have be : (A*A.transpose).mulVec (basisVector 2)=m.E^2 • basisVector 2:=by
    ext i;fin_cases i <;> simp [A,logShearBlock,mul_apply,mulVec,dotProduct,Fin.sum_univ_three,basisVector,pow_two]
  rw [form]
  change (Q*(A*A.transpose)*Q.transpose).mulVec _=_
  rw [←mulVec_mulVec,qt,mulVec_smul,←mulVec_mulVec,be,mulVec_smul,qe,smul_smul,smul_smul]
  congr 1;nlinarith only [congrArg (fun t : ℝ=>t*m.E^2) Z]

/-- The inverse strain has the reciprocal axial eigenvalue whenever the
strain has unit determinant and its axial eigenvalue is nonzero. -/
theorem pole_inverse_axial_eigen (L : Mat) {a : ℝ} (na : a≠0) (vol : L.det=1)
    (axis : L.mulVec (basisVector 2)=a • basisVector 2) :
    L⁻¹.mulVec (basisVector 2)=a⁻¹ • basisVector 2 := by
  have eq:=congrArg (fun v : V=>L⁻¹.mulVec v) axis
  change L⁻¹.mulVec (L.mulVec _)=L⁻¹.mulVec (a • _) at eq
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (vol ▸ isUnit_one),one_mulVec,mulVec_smul] at eq
  calc
    _ = a⁻¹ • (a • L⁻¹.mulVec (basisVector 2)):=by rw [smul_smul,inv_mul_cancel₀ na,one_smul]
    _ = _:=congrArg (fun v : V=>a⁻¹ • v) eq.symm

/-- At unit-section points approaching either pole the posed source velocity
converges to the signed axial translation, without any longitude convergence. -/
theorem pole_unit_velocity_limit (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (z : ℕ→shellStrip) (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e)) :
    Tendsto (fun n=>(polarRulerGenerator Y U).field (tubeLogPosition (poleUnitLabel (z n)))) atTop
      (𝓝 (Real.cos e • basisVector 2)) := by
  have sn : Real.sin e=0:=by rcases pole with rfl|rfl <;> simp
  have rad:=Real.continuous_sin.continuousAt.tendsto.comp near
  rw [sn] at rad
  have prod (f : ℕ→ℝ) (bd : ∀ n,|f n|≤1) :
      Tendsto (fun n=>Real.sin (z n).val.1*f n) atTop (𝓝 0):=by
    apply squeeze_zero_norm _ rad;intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2)]
    exact mul_le_of_le_one_right (Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2).le (bd n)
  let co:=fun n=>Real.cos (z n).val.2
  let si:=fun n=>Real.sin (z n).val.2
  have b0:=prod co (fun _=>Real.abs_cos_le_one _)
  have b1:=prod si (fun _=>Real.abs_sin_le_one _)
  have pt : Tendsto (fun n=>tubeLogPosition (poleUnitLabel (z n))) atTop (𝓝 (Real.cos e • basisVector 2)):=by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    all_goals simp only [tubeLogPosition,poleUnitLabel,cyl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Real.exp_log (Real.sin_pos_of_pos_of_lt_pi (z _).property.1.1 (z _).property.1.2)]
    · simpa [basisVector,co] using b0
    · simpa [basisVector,si] using b1
    · simpa [basisVector] using Real.continuous_cos.continuousAt.tendsto.comp near
  have field : Continuous (polarRulerGenerator Y U).field:=by unfold Generator.field;fun_prop
  have lim:=field.continuousAt.tendsto.comp pt
  have eq : (polarRulerGenerator Y U).field (Real.cos e • basisVector 2)=Real.cos e • basisVector 2:=by
    rw [pole_posed_velocity Y U ort det ω spin cen];ext i;fin_cases i <;> simp [basisVector]
  rwa [eq] at lim

end
end Ericksen.Plane.Dilation
