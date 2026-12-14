import Ericksen.PrincipalPhysicalWork
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Displacement for a scalar affine velocity, including constant velocity. -/
def principalClockShift (a b t : ℝ) := if b=0 then a*t else (a/b)*(Real.exp (b*t)-1)

/-- Each material clock has zero displacement at time zero. -/
theorem principal_clock_shift_zero (a b : ℝ) : principalClockShift a b 0=0 := by
  simp [principalClockShift]

/-- The derivative of a clock is its affine velocity at its current location. -/
theorem principal_clock_shift_derivative (a b t : ℝ) :
    HasDerivAt (principalClockShift a b) (a+b*principalClockShift a b t) t := by
  change HasDerivAt (fun x=>principalClockShift a b x) _ t
  by_cases h : b=0
  · subst b
    simpa [principalClockShift] using (hasDerivAt_id t).const_mul a
  · simp only [principalClockShift,if_neg h]
    convert ((((hasDerivAt_id t).const_mul b).exp.sub_const 1).const_mul (a/b)) using 1
    simp
    field_simp
    ring

/-- Coordinates reached by two affine material increments in a normalized
principal chart. The third material coordinate stays at its initial value. -/
def principalClockPoint (o v A : V) (p : ℝ × ℝ) : V :=
  o + principalClockShift (v 0) (A 0) p.1 • basisVector 0 +
    principalClockShift (v 1) (A 1) p.2 • basisVector 1

/-- The physical base point corresponds to the zero parameter pair. -/
theorem principal_clock_point_zero (o v A : V) : principalClockPoint o v A 0=o := by
  simp [principalClockPoint,principal_clock_shift_zero]

/-- The parameterization sends a parameter neighborhood into any prescribed
neighborhood of the material base point. -/
theorem principal_clock_point_tendsto (o v A : V) :
    Tendsto (principalClockPoint o v A) (𝓝 0) (𝓝 o) := by
  have cont : ContinuousAt (principalClockPoint o v A) 0 :=
    (continuousAt_const.add (((principal_clock_shift_derivative _ _ _).continuousAt.comp continuousAt_fst).smul continuousAt_const)).add
      (((principal_clock_shift_derivative _ _ _).continuousAt.comp continuousAt_snd).smul continuousAt_const)
  simpa only [principal_clock_point_zero] using cont.tendsto

/-- For the supplied physical common similarity, both clock derivatives
are its actual principal component fields on a common neighborhood. -/
theorem physical_clock_derivatives {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let C:=principalClockPoint F.base.coords (X F.base.coords) (fun i=>netAxisRate L X γ i F.base.coords)
    ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      HasDerivAt (fun s=>C (s,p.2)) (netComponentField X 0 (C p)) p.1 ∧
      HasDerivAt (fun t=>C (p.1,t)) (netComponentField X 1 (C p)) p.2 := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let C:=principalClockPoint o (X o) A
  filter_upwards [(principal_clock_point_tendsto o (X o) A).eventually (physical_common_field_affine inj net law)] with p hp
  have axis0 : X (C p) 0=X o 0+A 0*principalClockShift (X o 0) (A 0) p.1 := by
    rw [hp 0];simp [C,principalClockPoint,basisVector,Pi.add_apply,Pi.smul_apply,A,o]
  have axis1 : X (C p) 1=X o 1+A 1*principalClockShift (X o 1) (A 1) p.2 := by
    rw [hp 1];simp [C,principalClockPoint,basisVector,Pi.add_apply,Pi.smul_apply,A,o]
  constructor
  · change HasDerivAt _ (X (C p) 0 • basisVector 0) _
    rw [axis0]
    exact (((principal_clock_shift_derivative (X o 0) (A 0) p.1).smul_const (basisVector 0 : V)).const_add o).add_const (principalClockShift (X o 1) (A 1) p.2 • basisVector 1)
  · change HasDerivAt _ (X (C p) 1 • basisVector 1) _
    rw [axis1]
    exact ((principal_clock_shift_derivative (X o 1) (A 1) p.2).smul_const (basisVector 1 : V)).const_add (o+principalClockShift (X o 0) (A 0) p.1 • basisVector 0)
end
end Ericksen.OneTwist
