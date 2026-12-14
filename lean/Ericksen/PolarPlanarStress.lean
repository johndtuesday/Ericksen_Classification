import Ericksen.PolarPlanarBalance

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- The model stress of §I.7.2 in fixed physical Cartesian components.
Its constant axial entry can be chosen independently. -/
def planarAngleStress (c q k : ℝ) (E : V → ℂ) (x : V) : Mat :=
  !![c+q*(E x).re,q*(E x).im,0; q*(E x).im,c-q*(E x).re,0; 0,0,k]

/-- The divergence of the model stress is exactly q times the first
horizontal complex derivative of the line angle; its axial row has zero force. -/
theorem planar_angle_stress_force (c q k : ℝ) {E : V → ℂ} {x : V} (reg : DifferentiableAt ℝ E x) :
    planarForce (planarAngleStress c q k E) x = (q:ℂ)*poleHorizontalD E x ∧
    divergence (planarAngleStress c q k E) x 2 = 0 := by
  have rr := Complex.reCLM.differentiableAt.comp x reg
  have ri := Complex.imCLM.differentiableAt.comp x reg
  change DifferentiableAt ℝ (fun z => (E z).re) x at rr
  change DifferentiableAt ℝ (fun z => (E z).im) x at ri
  obtain ⟨r,i⟩ := pole_horizontal_readings reg
  simp only [planarForce,planarAngleStress,divergence,Fin.sum_univ_three,
    of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons]
  constructor
  · apply Complex.ext <;> simp [r,i,Complex.mul_re,Complex.mul_im,partialD,
      fderiv_const_mul rr,fderiv_const_mul ri,fderiv_const_sub,
      ((differentiableAt_const q).mul rr),((differentiableAt_const q).mul ri)] <;> ring
  · simp

/-- Two physical derivatives of a C² angle suffice for differentiating
its first horizontal complex derivative. -/
theorem pole_horizontal_derivative_regular {E : V → ℂ} {x : V} (h : ContDiffAt ℝ 2 E x) :
    DifferentiableAt ℝ (poleHorizontalD E) x := by
  have d (j : Fin 3) := ((h.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiffAt_const (c := basisVector j))).differentiableAt le_rfl
  exact (d 0).sub ((differentiableAt_const Complex.I).mul (d 1))

/-- Subtracting the horizontal angle block from a C² balanced stress leaves
a remainder force. Its horizontal derivative and the axial force derivative
account for every term omitted from the planar equation. -/
theorem pole_planar_second_identity {T R : V → Mat} {p : V → ℝ} {E : V → ℂ} {x : V} (c q k : ℝ)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun y => T y a b) x)
    (rr : ∀ a b, ContDiffAt ℝ 2 (fun y => R y a b) x) (hE : ContDiffAt ℝ 2 E x)
    (shape : T =ᶠ[𝓝 x] fun z => R z + planarAngleStress c q k E z)
    (bal : pressureBalances T p x) :
    (q:ℂ)*poleHorizontalD (poleHorizontalD E) x =
      (vectorDiv (divergence T) x - partialD 2 (fun y => divergence T y 2) x : ℝ) -
        poleHorizontalD (planarForce R) x := by
  have model (y : V) (hy : DifferentiableAt ℝ E y) (a b : Fin 3) :
      DifferentiableAt ℝ (fun z => planarAngleStress c q k E z a b) y := by
    have r := Complex.reCLM.differentiableAt.comp y hy
    have i := Complex.imCLM.differentiableAt.comp y hy
    change DifferentiableAt ℝ (fun z => (E z).re) y at r
    change DifferentiableAt ℝ (fun z => (E z).im) y at i
    fin_cases a <;> fin_cases b <;> simp [planarAngleStress] <;> fun_prop (disch := assumption)
  have forces : planarForce T =ᶠ[𝓝 x] fun z => planarForce R z + (q:ℂ)*poleHorizontalD E z := by
    have all := (Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (rr a b).eventually (by decide))
    filter_upwards [eventually_eventually_nhds.mpr shape,hE.eventually (by decide),all] with y sh he hr
    have dy := he.differentiableAt (by decide)
    have row (a : Fin 3) : divergence T y a = divergence R y a + divergence (planarAngleStress c q k E) y a := by
      unfold divergence
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      have ent : (fun z => T z a b) =ᶠ[𝓝 y] fun z => R z a b + planarAngleStress c q k E z a b :=
        sh.mono fun z eq => congrArg (fun M : Mat => M a b) eq
      rw [ent.fderiv_eq,fderiv_add ((hr a b).differentiableAt (by decide)) (model y dy a b)]
      rfl
    rw [←(planar_angle_stress_force c q k dy).1]
    exact Complex.ext (row 0) (row 1)
  have dr : DifferentiableAt ℝ (planarForce R) x :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp x
      (((polar_row_regular rr 0).differentiableAt le_rfl).prodMk ((polar_row_regular rr 1).differentiableAt le_rfl))
  have de := pole_horizontal_derivative_regular hE
  have calcD : poleHorizontalD (planarForce T) x =
      poleHorizontalD (planarForce R) x + (q:ℂ)*poleHorizontalD (poleHorizontalD E) x := by
    have read (a : Fin 3) : fderiv ℝ (planarForce T) x (basisVector a) =
        fderiv ℝ (planarForce R) x (basisVector a) + (q:ℂ)*fderiv ℝ (poleHorizontalD E) x (basisVector a) := by
      rw [forces.fderiv_eq, fderiv_add dr ((differentiableAt_const (q:ℂ)).mul de), fderiv_const_mul de]
      rfl
    change fderiv ℝ (planarForce T) x _ - _ * fderiv ℝ (planarForce T) x _ = _
    rw [read,read]; unfold poleHorizontalD; ring
  rw [planar_force_pressure_identity reg bal] at calcD
  linear_combination calcD.symm

end
end Ericksen.Plane.Dilation
