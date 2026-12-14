import Ericksen.PhysicalRotationQuotient

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior

/-- The constant component of a screw velocity along its rotation axis. -/
def screwAxialDrift (s : Generator 0) : V := (dot s.spin s.translation/dot s.spin s.spin) • s.spin

/-- Tangential velocity with the axial drift removed, in the specified length unit. -/
def screwTangentialVelocity (s : Generator 0) (x : V) (δ : ℝ) : V := δ⁻¹ • (s.field x-screwAxialDrift s)

/-- Radial, tangential and axial Cartesian directions with axial orientation
fixed by the source spin. The input is the drift-free, radius-normalized velocity. -/
def screwBasis (s : Generator 0) (u : V) : Mat :=
  let G := dot s.spin s.spin
  ![(-G⁻¹) • s.rotation u,(Real.sqrt G)⁻¹ • u,(Real.sqrt G)⁻¹ • s.spin]

/-- Actual material Gram entries in these oriented directions at the marked
point of the representative. -/
def physicalScrewGram {d : V} (f : BasedFrame d) (s : Generator 0) (δ : ℝ) : Mat :=
  fun i j => sourceGram f (screwBasis s (screwTangentialVelocity s f.chart.base.coords δ)) f.chart.base.coords i j

/-- The physical Gram applied to prescribed directions is a polynomial in
the material principal ruler and the direction vectors at that mark. -/
def rulerDirectionalGram (d : V) (A D : Mat) : Mat :=
  fun i j => ∑ k,d k*(A.mulVec (D i) k)*(A.mulVec (D j) k)

/-- The physical placement and the original material ruler give the same
tensor reading in every prescribed Cartesian triad at the base point. -/
theorem actual_ruler_directional_gram {d : V} (f : BasedFrame d) {r : ℝ} (pr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D : Mat) :
    (fun i j => sourceGram f D f.chart.base.coords i j)=rulerDirectionalGram d (radiusRulers f r 0).2.2.1 D := by
  let E := eigenFrame d f.axes
  let A : Mat := (radiusRulers f r 0).2.2.1
  have unit : gram (fun k=>E k f.point) d := by
    simpa [E,radiusRulers,chartReading] using (radius_ruler_mark f pr pos inj).2.1.2.1
  ext i j
  unfold sourceGram
  rw [placed_direction_expansion f pr pos inj,placed_direction_expansion f pr pos inj]
  let a := A.mulVec (D i)
  let b := A.mulVec (D j)
  change dotProduct (∑ k,a k • E k f.point) (∑ k,b k • E k f.point)=∑ k,d k*a k*b k
  simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl; intro k _
  have term (n : Fin 3) : (∑ j,a j*E j f.point n)*(b k*E k f.point n)=b k*((∑ j,a j*E j f.point n)*E k f.point n) := by ring
  simp_rw [term,←Finset.mul_sum,dot_combination unit a k]
  ring

/-- The normalized directions and the corresponding principal-ruler Gram are
continuous in the normalized velocity and in every material-ruler entry. -/
theorem screw_gram_continuous (d : V) (s : Generator 0) :
    Continuous (fun p : Mat × V => rulerDirectionalGram d p.1 (screwBasis s p.2)) := by
  have bd (i : Fin 3) : Continuous (fun p : Mat × V => screwBasis s p.2 i) := by
    fin_cases i
    · exact continuous_const.smul (s.rotation.continuous.comp continuous_snd)
    · exact continuous_const.smul continuous_snd
    · exact continuous_const
  have c (i k : Fin 3) : Continuous (fun p : Mat × V => (p.1.mulVec (screwBasis s p.2 i)) k) := by
    change Continuous (fun p : Mat × V => ∑ a : Fin 3,p.1 k a*screwBasis s p.2 i a)
    exact continuous_finset_sum _ fun a _ =>
      (((continuous_apply a).comp ((continuous_apply k).comp continuous_fst)).mul ((continuous_apply a).comp (bd i)))
  apply continuous_pi; intro i; apply continuous_pi; intro j
  exact continuous_finset_sum _ fun k _ => (continuous_const.mul (c i k)).mul (c j k)

end
end Ericksen.Plane.CylinderModes
