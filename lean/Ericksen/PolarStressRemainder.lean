import Ericksen.PolarPlanarStress
import Ericksen.PolarInverseDyads

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- The actual inverse material stress at every point of a based physical chart. -/
def poleInverseStress {d} (f : BasedFrame d) (x : V) : Mat :=
  (pullMetric (placed f.chart) x).adjugate

/-- Subtract the constant diagonal and the traceless angle block of the two
specified transverse labels. The index i denotes the axial label. -/
def poleAngleRemainder {d} (f : BasedFrame d) (i j k : Fin 3) (x : V) : Mat :=
  poleInverseStress f x - planarAngleStress (((d j)⁻¹+(d k)⁻¹)/2) (((d j)⁻¹-(d k)⁻¹)/2)
    (d i)⁻¹ (horizontalLineAngle (poleDirector f j)) x

/-- The signed physical director is C² at its own chart mark. -/
theorem pole_director_two {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d) (i : Fin 3) :
    ContDiffAt ℝ 2 (poleDirector f i) f.chart.base.coords := by
  obtain ⟨P,mark,sub,_,h⟩ := f.system pos inj
  have three : ContDiffAt ℝ 3 (inverseCoord f.chart) f.point :=
    (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (sub mark))).of_le (by decide)
  have sm : ContDiffAt ℝ 2 (fun z => materialColumns f z i) f.point :=
    (three.fderiv_right (m := 2) (by decide)).clm_apply ((h.he _ mark i).of_le (by decide))
  exact sm.comp f.chart.base.coords ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide))

/-- On the domain where the horizontal projection is nonzero the normalized
square inherits two derivatives from the signed director. -/
theorem horizontal_line_angle_two {a : V → V} {x : V} (reg : ContDiffAt ℝ 2 a x)
    (nz : 0 < horizontalLengthSq (a x)) : ContDiffAt ℝ 2 (horizontalLineAngle a) x := by
  have h (i) := contDiffAt_pi.mp reg i
  have hc (i) : ContDiffAt ℝ 2 (fun z => (a z i : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x (h i)
  have den : ContDiffAt ℝ 2 (fun z => (horizontalLengthSq (a z) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (((h 0).pow 2).add ((h 1).pow 2))
  have num : ContDiffAt ℝ 2 (fun z => ((a z 0 : ℂ) + Complex.I*(a z 1 : ℂ))^2) x :=
    ((hc 0).add (contDiffAt_const.mul (hc 1))).pow 2
  simpa only [horizontalLineAngle,div_eq_mul_inv] using num.mul (den.inv (Complex.ofReal_ne_zero.mpr nz.ne'))

/-- Inverse-strain entries inherit C² regularity from the actual placement. -/
theorem pole_inverse_stress_two {d} (f : BasedFrame d) (a b : Fin 3) :
    ContDiffAt ℝ 2 (fun z => poleInverseStress f z a b) f.chart.base.coords := by
  have reg : ContDiffAt ℝ 3 (placed f.chart) f.chart.base.coords :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  simp only [poleInverseStress,pullMetric,adjugate_mul_distrib,←adjugate_transpose,mul_apply,transpose_apply]
  exact ContDiffAt.sum fun j _ => (cofactor_entry_two reg a j).mul (cofactor_entry_two reg b j)

/-- A nonvanishing horizontal projection gives two derivatives of every
entry of the actual stress remainder at the marked point. -/
theorem pole_remainder_two {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (nz : 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords)) :
    ∀ a b, ContDiffAt ℝ 2 (fun z => poleAngleRemainder f i j k z a b) f.chart.base.coords := by
  let x := f.chart.base.coords
  let E := horizontalLineAngle (poleDirector f j)
  have he := horizontal_line_angle_two (pole_director_two pos inj f j) nz
  intro a b
  apply (pole_inverse_stress_two f a b).sub
  have re := Complex.reCLM.contDiff.contDiffAt.comp x he
  have im := Complex.imCLM.contDiff.contDiffAt.comp x he
  change ContDiffAt ℝ 2 (fun z => (E z).re) x at re
  change ContDiffAt ℝ 2 (fun z => (E z).im) x at im
  fin_cases a <;> fin_cases b <;> simp [planarAngleStress] <;>
    first | exact contDiffAt_const | exact contDiffAt_const.mul im |
      exact contDiffAt_const.add (contDiffAt_const.mul re) | exact contDiffAt_const.sub (contDiffAt_const.mul re)

/-- For any choice of labels the actual pressure equation gives the exact
complex second derivative, with only an axial force derivative and the
divergence of the explicit stress remainder left over. -/
theorem pole_physical_second_identity {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (nz : 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords)) :
    let x := f.chart.base.coords
    let E := horizontalLineAngle (poleDirector f j)
    ((((d j)⁻¹-(d k)⁻¹)/2 : ℝ) : ℂ)*poleHorizontalD (poleHorizontalD E) x =
      (vectorDiv (divergence (poleInverseStress f)) x - partialD 2 (fun y => divergence (poleInverseStress f) y 2) x : ℝ) -
        poleHorizontalD (planarForce (poleAngleRemainder f i j k)) x := by
  intro x E
  have he := horizontal_line_angle_two (pole_director_two pos inj f j) nz
  obtain ⟨_,p,_,hp⟩ := paired_material_gram_pressures f.chart f.inc
  apply pole_planar_second_identity (((d j)⁻¹+(d k)⁻¹)/2) _ (d i)⁻¹ (pole_inverse_stress_two f)
    (pole_remainder_two pos inj f i j k nz) he _ hp
  · exact Filter.Eventually.of_forall fun y => (sub_add_cancel _ _).symm

end
end Ericksen.Plane.Dilation
