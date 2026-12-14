import Ericksen.RegularSphereFiniteIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology
open scoped ComplexConjugate

/-- A half-turn about the first axis exchanges the poles and preserves orientation. -/
def poleTurn (south : Bool) (v : V) : V :=
  if south then ![v 0,-v 1,-v 2] else v

/-- Positive denominator of the inverse stereographic parametrization. -/
def stereoDen (z : ℂ) := 1+z.re^2+z.im^2

/-- Inverse stereographic parametrization of either hemisphere on the
closed unit disk. The south disk uses the half-turn about the first axis. -/
def stereoMark (south : Bool) (z : ℂ) : V :=
  poleTurn south ![2*z.re/stereoDen z,2*z.im/stereoDen z,(2-stereoDen z)/stereoDen z]

/-- Stereographic coordinate of a Cartesian vector away from the excluded pole. -/
def stereoCoord (south : Bool) (x : V) : ℂ :=
  let u:=poleTurn south x
  (⟨u 0,u 1⟩:ℂ)/(1+(u 2:ℂ))

/-- Actual coordinate velocity of the Cartesian field in the specified disk. -/
def stereoVelocity (south : Bool) (A : V → V) (z : ℂ) : ℂ :=
  let u:=poleTurn south (A (stereoMark south z))
  (stereoDen z/2:ℝ) • ((⟨u 0,u 1⟩:ℂ)-z*(u 2:ℂ))

private theorem turn_twice (s : Bool) (v : V) : poleTurn s (poleTurn s v)=v := by
  cases s <;> ext i <;> fin_cases i <;> simp [poleTurn]

private theorem turn_pair (s : Bool) (x y : V) : dot (poleTurn s x) (poleTurn s y)=dot x y := by
  cases s <;> simp [poleTurn,dot,Fin.sum_univ_three]

private theorem den_pos (z : ℂ) : 0<stereoDen z := by unfold stereoDen; positivity

private theorem cont_turn (s : Bool) : Continuous (poleTurn s) := by
  cases s
  · exact continuous_id
  · apply continuous_pi; intro i; fin_cases i <;> change Continuous _ <;> simp [poleTurn] <;> fun_prop

/-- Both charts land on the physical unit sphere at every plane coordinate. -/
theorem stereo_mark_unit (s : Bool) (z : ℂ) : dot (stereoMark s z) (stereoMark s z)=1 := by
  rw [stereoMark,turn_pair]
  simp only [dot,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  field_simp [(den_pos z).ne'];unfold stereoDen;ring

/-- The inverse stereographic mark is continuous on the entire plane. -/
theorem stereo_mark_continuous (s : Bool) : Continuous (stereoMark s) := by
  apply (cont_turn s).comp
  apply continuous_pi; intro i
  have d : Continuous stereoDen := by unfold stereoDen;fun_prop
  fin_cases i <;> simp <;> apply Continuous.div _ d (fun z=>(den_pos z).ne') <;> fun_prop

/-- A field continuous relative to the sphere gives continuous actual
coordinate velocities throughout either stereographic plane. -/
theorem stereo_velocity_continuous (s : Bool) (A : V → V)
    (c : ContinuousOn A {x | dot x x=1}) : Continuous (stereoVelocity s A) := by
  have ca:=c.comp_continuous (stereo_mark_continuous s) (stereo_mark_unit s)
  have u:= (cont_turn s).comp ca
  have coord (i : Fin 3) := (continuous_apply i).comp u
  have d : Continuous stereoDen := by unfold stereoDen;fun_prop
  exact (d.div_const 2).smul ((Complex.equivRealProdCLM.symm.continuous.comp ((coord 0).prodMk (coord 1))).sub
    (continuous_id.mul (Complex.continuous_ofReal.comp (coord 2))))

/-- At a tangent vector a zero of either chart velocity is exactly a
Cartesian zero. This also applies at the disk center and the equator. -/
theorem stereo_velocity_zero_iff (s : Bool) (A : V → V) (z : ℂ)
    (tan : dot (stereoMark s z) (A (stereoMark s z))=0) :
    stereoVelocity s A z=0 ↔ A (stereoMark s z)=0 := by
  let v:=A (stereoMark s z)
  let u:=poleTurn s v
  have h : dot ![2*z.re/stereoDen z,2*z.im/stereoDen z,(2-stereoDen z)/stereoDen z] u=0 := by
    change dot _ (poleTurn s v)=0
    rw [←turn_twice s ![_,_,_],turn_pair];exact tan
  simp [dot,Fin.sum_univ_three] at h
  field_simp [(den_pos z).ne'] at h
  change (stereoDen z/2:ℝ) • ((⟨u 0,u 1⟩:ℂ)-z*(u 2:ℂ))=0 ↔ v=0
  rw [smul_eq_zero,or_iff_right (ne_of_gt (div_pos (den_pos _) (by norm_num))),sub_eq_zero]
  constructor
  · intro eq
    have re := congrArg Complex.re eq
    have im := congrArg Complex.im eq
    simp at re im
    rw [re,im] at h
    have zero : u 2=0 := by
      have p:=den_pos z
      apply (mul_eq_zero.mp (show stereoDen z*u 2=0 by
        unfold stereoDen at *;linear_combination h)).resolve_left p.ne'
    have uz : u=0 := by
      ext i; fin_cases i
      · simpa [zero] using re
      · simpa [zero] using im
      · exact zero
    rw [←turn_twice s v,show poleTurn s v=0 from uz]
    cases s <;> ext i <;> fin_cases i <;> simp [poleTurn]
  · intro hv;cases s <;> simp [u,hv,poleTurn] <;> rfl

end
end Ericksen.Plane.Dilation
