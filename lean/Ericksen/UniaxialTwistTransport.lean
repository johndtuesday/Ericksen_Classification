import Ericksen.UniaxialMeasurements
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Phase
noncomputable section

/-- The two Codazzi rows, Jacobi, and the commutator of the measured
pressure recover all three derivatives of the normal bracket coefficient. -/
theorem normal_bracket_rates {e : Fin 3 → V → V} {b : V → Vec 9} {p : V → ℝ} {x : V} {q : ℝ}
    (distinct : q≠1) (de : ∀ i,DifferentiableAt ℝ (e i) x) (sp : ContDiffAt ℝ 2 p x)
    (br : bracket (e 0) (e 1) x=∑ k,coeff (b x) 0 1 k • e k x)
    (flat : uniaxialFlat q (b x) (jet e b x))
    (pressure : ∀ᶠ y in 𝓝 x,∀ j,along (e j) p y=(![b y 5,b y 8,b y 3+b y 7] : V) j) :
    let C:=fun y=>b y 2
    along (e 0) C x=2*C x*b x 5 ∧ along (e 1) C x=2*C x*b x 8 ∧
      along (e 2) C x= -2*C x*(b x 3+b x 7) := by
  intro C
  obtain ⟨h,k⟩:=uniaxial_horizontal_rows distinct flat
  refine ⟨h,k,?_⟩
  have c:=frame_comm e p x 0 1 _ br sp (de 0) (de 1)
  rw [Tilt.along_eq (pressure.mono fun y h=>h 1),Tilt.along_eq (pressure.mono fun y h=>h 0)] at c
  simp only [Fin.sum_univ_three,pressure.self_of_nhds] at c
  change along (e 0) (fun y=>b y 8) x-along (e 1) (fun y=>b y 5) x=
    b x 0*b x 5+b x 1*b x 8+b x 2*(b x 3+b x 7) at c
  have J:=uniaxial_normal_jacobi flat
  change along (e 0) (fun y=>b y 8) x-along (e 1) (fun y=>b y 5) x+along (e 2) C x-
    b x 0*b x 5-b x 1*b x 8+C x*(b x 3+b x 7)=0 at J
  dsimp only [C] at *;linear_combination J-c

/-- Actual derivative of the pressure-weighted normal bracket. This formula
also applies at a zero of the bracket. -/
theorem pressure_weighted_rate (X : V → V) {C p : V → ℝ} {x : V}
    (dc : DifferentiableAt ℝ C x) (dp : DifferentiableAt ℝ p x) :
    along X (fun y=>C y*Real.exp (-2*p y)) x =
      Real.exp (-2*p x)*(along X C x-2*C x*along X p x) := by
  have d:=dc.hasFDerivAt.mul ((dp.hasFDerivAt.const_mul (-2)).exp)
  unfold along;rw [d.fderiv]
  simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul];ring

/-- On the nonzero-twist locus the bracket of two horizontal derivatives of
C exp(-2p) forces zero divergence. The argument uses the actual Hessian of
this scalar, so no logarithm or sign choice is needed. -/
theorem normal_twist_times_divergence {e : Fin 3 → V → V} {b : V → Vec 9} {p : V → ℝ} {x : V}
    (de : ∀ i,DifferentiableAt ℝ (e i) x) (sc : ContDiffAt ℝ 2 (fun y=>b y 2) x)
    (sp : ContDiffAt ℝ 2 p x) (br : bracket (e 0) (e 1) x=∑ k,coeff (b x) 0 1 k • e k x)
    (rates : ∀ᶠ y in 𝓝 x,let C:=fun u=>b u 2
      along (e 0) C y=2*C y*along (e 0) p y ∧ along (e 1) C y=2*C y*along (e 1) p y ∧
      along (e 2) C y= -2*C y*along (e 2) p y) :
    b x 2=0 ∨ along (e 2) p x=0 := by
  let C:=fun u=>b u 2
  let W:=fun u=>C u*Real.exp (-2*p u)
  have sw : ContDiffAt ℝ 2 W x:=sc.mul (contDiffAt_const.mul sp).exp
  have laws : ∀ᶠ y in 𝓝 x,along (e 0) W y=0 ∧ along (e 1) W y=0 ∧
      along (e 2) W y= -4*Real.exp (-2*p y)*C y*along (e 2) p y := by
    filter_upwards [sc.eventually (by decide),sp.eventually (by decide),rates] with y a d R
    have rate (j : Fin 3):=pressure_weighted_rate (e j) (a.differentiableAt (by decide)) (d.differentiableAt (by decide))
    dsimp only [W,C]
    rw [rate,rate,rate,R.1,R.2.1,R.2.2];exact ⟨by ring,by ring,by ring⟩
  have comm:=frame_comm e W x 0 1 _ br sw (de 0) (de 1)
  have zero (j : Fin 3) : along (e j) (fun _=>0) x=0 := by simp [along]
  rw [Tilt.along_eq (laws.mono fun _ h=>h.2.1),Tilt.along_eq (laws.mono fun _ h=>h.1),zero,zero] at comm
  simp only [Fin.sum_univ_three,laws.self_of_nhds.1,laws.self_of_nhds.2.1,laws.self_of_nhds.2.2,
    mul_zero,zero_add,sub_self] at comm
  change 0=b x 2*(-4*Real.exp (-2*p x)*b x 2*along (e 2) p x) at comm
  by_cases cn : b x 2=0
  · exact Or.inl cn
  right
  by_contra dn
  exact (mul_ne_zero cn (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) cn) dn)) comm.symm

end
end Ericksen.Repeated
