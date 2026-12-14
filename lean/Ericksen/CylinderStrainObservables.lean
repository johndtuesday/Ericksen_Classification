import Ericksen.CylinderPhysicalBracket

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian Compatibility

/-- Principal components of the radial, angular and axial source directions as
polynomials in the actual normalized state. Their order is r, θ, z. -/
def basisPoly (G : ℝ) (i j : Fin 3) : MvPolynomial AugmentedIndex ℝ :=
  ![(-C G⁻¹)*crossProduct principalSpinPoly (fun k => X (.inr k)) j,
    C (Real.sqrt G)⁻¹*X (.inr j),C (Real.sqrt G)⁻¹*principalSpinPoly j] i

/-- The six independent entries of the measured cylindrical strain have
polynomial extensions to all 20 ambient state coordinates. -/
def strainPoly (d : V) (G : ℝ) (i j : Fin 3) : MvPolynomial AugmentedIndex ℝ :=
  ∑ a, C (d a)*basisPoly G i a*basisPoly G j a

def stateStrain (d : V) (G : ℝ) (i j : Fin 3) (x : AugmentedIndex → ℝ) :=
  eval x (strainPoly d G i j)

/-- Every scalar normalized polynomial is analytic, even away from actual states. -/
theorem scalar_poly_analytic (p : MvPolynomial AugmentedIndex ℝ) (x : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (fun z => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : AugmentedIndex → ℝ => c) x)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul ((ContinuousLinearMap.proj j : (AugmentedIndex → ℝ) →L[ℝ] ℝ).analyticAt x)

/-- Evaluation of the radial, angular and axial polynomial columns recovers
the explicit meridian components and normalized orbit velocity. -/
theorem basis_poly_value (G : ℝ) (S : Vec 17) (u : V) (i j : Fin 3) :
    eval (Sum.elim S u) (basisPoly G i j) =
    (![meridianComponents G (Real.sqrt G) 0 (S,u),(Real.sqrt G)⁻¹ • u,
      meridianComponents G (Real.sqrt G) 1 (S,u)] : Fin 3 → V) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [basisPoly,meridianComponents,crossProduct,principal_spin_poly_eval]

/-- The corresponding material Cartesian vectors based at an actual radius. -/
def physicalDirections {d : V} (f : BasedFrame d) (s : Generator 0) (r : ℝ) : Fin 3 → V :=
  let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
  ![sourceMeridianDirection s f.chart.base.coords r σ 0,
    (Real.sqrt (dot s.spin s.spin))⁻¹ • r⁻¹ • s.field f.chart.base.coords,
    sourceMeridianDirection s f.chart.base.coords r σ 1]

/-- All three columns are the components of the actual Cartesian directions
in the signed material ruler of the specified matched germ. -/
theorem material_basis_reading {d : V} (f : BasedFrame d) (s t : Generator 0)
    {r : ℝ} (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (i j : Fin 3) :
    eval (normMark f t r) (basisPoly (dot s.spin s.spin) i j)=
      Matrix.mulVec (radiusRulers f r 0).2.2.1 (physicalDirections f s r i) j := by
  let u := chartMeridianVelocity f t f.point
  let A : Mat := (radiusRulers f r 0).2.2.1
  have vel := chart_velocity_material_value f s t r pr pos inj push
  rw [normMark,basis_poly_value]
  fin_cases i
  · exact (congrFun (physical_meridian_components f s t u r pr pos inj push vel 0) j).symm
  · have unit := (radius_ruler_mark f pr pos inj).2.1.2.2.1
    have speed : A.mulVec (s.field f.chart.base.coords)=u := by
      funext k
      rw [vel]
      change dotProduct (A k) (∑ i,u i • A i)=u k
      rw [dotProduct_comm]
      simpa only [smul_eq_mul,dotProduct,Finset.sum_apply,Pi.smul_apply,mul_one] using dot_combination unit u k
    change _*(u j/r)=(A.mulVec (_ • r⁻¹ • s.field f.chart.base.coords)) j
    rw [mulVec_smul,mulVec_smul,speed]; simp [div_eq_mul_inv,mul_comm]
  · exact (congrFun (physical_meridian_components f s t u r pr pos inj push vel 1) j).symm

/-- Expansion of the placed derivative in the spatial principal ruler from
the components measured in the material unit ruler. -/
theorem placed_direction_expansion {d : V} (f : BasedFrame d) {r : ℝ} (pr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (v : V) :
    fderiv ℝ (placed f.chart) f.chart.base.coords v=
      ∑ i,Matrix.mulVec (radiusRulers f r 0).2.2.1 v i • eigenFrame d f.axes i f.point := by
  let A : Mat := (radiusRulers f r 0).2.2.1
  have measure := ruler_expansion (fun _ => 1) A (radius_ruler_mark f pr pos inj).2.1.2.2.1 (fun _ => one_ne_zero) v
  have coords (i : Fin 3) : rulerCoords (fun _ => 1) A v i=A.mulVec v i := by
    simp [rulerCoords,mulVec,dotProduct,mul_comm]
  simp_rw [coords] at measure
  conv_lhs => rw [←measure,map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (A.mulVec v i • ·) (placed_material_column f r i)

/-- The ambient polynomial gives the physical relative tensor of the actual
deformation in the cylindrical ruler, including the mixed angular entries. -/
theorem physical_strain_reading {d : V} (f : BasedFrame d) (s t : Generator 0)
    {r : ℝ} (pr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : forwardMatch f s t) (i j : Fin 3) :
    let J := fderiv ℝ (placed f.chart) f.chart.base.coords
    let e := physicalDirections f s r
    stateStrain d (dot s.spin s.spin) i j (normMark f t r)=dot (J (e i)) (J (e j)) := by
  intro J e
  let A : Mat := (radiusRulers f r 0).2.2.1
  let E := eigenFrame d f.axes
  have unit : gram (fun k => E k f.point) d := by
    simpa [E,radiusRulers,chartReading] using (radius_ruler_mark f pr pos inj).2.1.2.1
  have expand (a : V) : J a=∑ k,A.mulVec a k • E k f.point := placed_direction_expansion f pr pos inj a
  simp only [stateStrain,strainPoly,map_sum,map_mul,eval_C,material_basis_reading f s t pr pos inj push,expand]
  change _ = dotProduct (∑ k,A.mulVec (e i) k • E k f.point) (∑ k,A.mulVec (e j) k • E k f.point)
  let a := A.mulVec (e i)
  let b := A.mulVec (e j)
  change ∑ k,d k*a k*b k=∑ n,(∑ k,a k • E k f.point) n*(∑ k,b k • E k f.point) n
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro k _
  have term (n : Fin 3) : (∑ j,a j*E j f.point n)*(b k*E k f.point n)=
      b k*((∑ j,a j*E j f.point n)*E k f.point n) := by ring
  simp_rw [term,←Finset.mul_sum,dot_combination unit a k]
  ring

end
end Ericksen.Plane.CylinderModes
