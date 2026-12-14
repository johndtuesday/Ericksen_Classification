import Ericksen.CylinderAxialPressureZero
import Ericksen.CylinderFlatTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
open scoped ContDiff

/-- The angular-axial Gauss identity evaluated in the fixed Cartesian
third jet at the prescribed determinant. The three highest terms are
ordered Hessian entries of the material strain. -/
def screwGaussRow (d : V) (J : StrainThree) : ℝ :=
  2*(∏ i,d i)*(wordProbe none (some 1) (some 1) 2 2 J+wordProbe none (some 2) (some 2) 1 1 J
    -2*wordProbe none (some 1) (some 2) 1 2 J)-gaussFirstJet J.1.1

/-- The angular-axial flatness row is analytic in the measured jet. -/
theorem screw_gauss_row_analytic (d : V) (J : StrainThree) : AnalyticAt ℝ (screwGaussRow d) J := by
  have w (a b i j : Fin 3) := (wordProbe none (some a) (some b) i j).analyticAt J
  exact (analyticAt_const.mul (((w 1 1 2 2).add (w 2 2 1 1)).sub (analyticAt_const.mul (w 1 2 1 2)))).sub
    ((gauss_first_analytic J.1.1).comp (f:=fun x : StrainThree=>x.1.1) (x:=J) (analyticAt_fst.comp analyticAt_fst))

/-- The angular-axial Gauss equation follows from the actual smooth
Euclidean placement for every signed screw mark, before passing to its tangent. -/
theorem actual_pitched_gauss_row {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) :
    screwGaussRow d (screwCartesianJet d G 1 x)=0 := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let F := cartesianPlacement f r D
  let C := placementStrain F
  have smooth := normalized_gram_smooth f pr.ne' D
  have word (a b i j : Fin 3) : wordProbe none (some a) (some b) i j (measuredThirdJet C 0)=pd a (pd b (metricEntry F i j)) 0 :=
    measured_cartesian_word_probe _ smooth none (some a) (some b) i j
  have det := (normalized_placement_spectral_germ f pos inj pr D ((gram_unit_matrix _).mpr
    (physical_screw_basis_proper s ss axis pr rad).1) 0).self_of_nhds
  have determinant : (show Mat from C 0).det=∏ i,d i := by simpa only [zero_smul,sub_zero] using det
  rw [pitched_placement_third_jet f pos inj s t ss push axis pr rad]
  apply sub_eq_zero.mpr
  change 2*(∏ i,d i)*(_+_-2*_)=gaussFirstJet (measuredThirdJet C 0).1.1
  rw [word,word,word,←determinant]
  exact measured_gauss_identity (placement_smooth_near f D r)

/-- The angular-axial linearized flatness equation holds on the entire
pitched ideal tangent. Both pressures and both pitch directions are allowed. -/
theorem pitched_gauss_first_variation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (v : AugmentedIndex → ℝ) (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let J := screwCartesianJet d G 1
    fderiv ℝ (screwGaussRow d) (J o) (fderiv ℝ J o u.val)=0 := by
  intro o J
  have reg : AnalyticAt ℝ J o := analyticAt_fst.comp (pitched_jet_reading_analytic d G o)
  have a := screw_gauss_row_analytic d (J o)
  have id := scalar_tangent_identity u.property (a.comp (f:=J) (x:=o) reg) analyticAt_const
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_pitched_gauss_row pos inj hx)
  rw [fderiv_comp o a.differentiableAt reg.differentiableAt,fderiv_const] at id; exact id

end
end Ericksen.Plane.CylinderModes
