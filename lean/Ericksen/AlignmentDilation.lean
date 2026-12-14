import Ericksen.AlignmentReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Push a Cartesian similarity to length unit t and multiply the generator by a.
The common rate is multiplied by a and its translation by a/t. -/
def rulerSimilarity {k : ℝ} (g : Generator k) (t a : ℝ) : Generator (a*k) where
  translation:=a • t⁻¹ • g.translation
  rotation:=a • g.rotation
  skew:=by
    intro v w
    change dotProduct (a • g.rotation v) w + dotProduct v (a • g.rotation w)=0
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_add]
    exact mul_eq_zero_of_right _ (g.skew v w)

/-- The transformed field agrees at every Cartesian point with the pushed and scaled field. -/
theorem rulerSimilarity_field {k : ℝ} (g : Generator k) {t : ℝ} (ht : t≠0) (a : ℝ) (x : V) :
    (rulerSimilarity g t a).field x=a • t⁻¹ • g.field (t • x) := by
  simp [rulerSimilarity,Generator.field,map_smul,smul_add,smul_smul,ht,mul_comm,mul_left_comm,mul_assoc]

/-- The Hilbert–Schmidt norm picks up only the multiplier of the field. -/
theorem rulerSimilarity_hs {k : ℝ} (g : Generator k) (t : ℝ) {a : ℝ} (pa : 0≤a) :
    similarityHS (rulerSimilarity g t a)=a*similarityHS g := by
  have col (i : Fin 3) : (a*k) • basisVector i+(rulerSimilarity g t a).rotation (basisVector i)=
      a • (k • basisVector i+g.rotation (basisVector i)) := by rw [smul_add,smul_smul];rfl
  simp only [similarityHS,col]
  change Real.sqrt (∑ i : Fin 3,dotProduct (a • _) (a • _))=_
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_assoc,←pow_two,←Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pa];rfl

/-- Simultaneous change of units carries a matched pair on an actual open germ to
a matched pair of the new rate on the dilated physical germ. -/
theorem rulerSimilarity_match {d : V} (f : BasedFrame d) {k t : ℝ} (ht : t≠0) (a : ℝ)
    (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) :
    let h:=dilationFrame f t ht
    ∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y ((rulerSimilarity Y t a).field y)=
      (rulerSimilarity D t a).field (placed h.chart y) := by
  intro h
  have cv : Tendsto (fun x : V=>t • x) (𝓝 h.chart.base.coords) (𝓝 f.chart.base.coords) := by
    change Tendsto _ (𝓝 (t⁻¹ • f.chart.base.coords)) _
    simpa only [smul_inv_smul₀ ht] using (continuous_const.smul continuous_id : Continuous (fun x:V=>t • x)).continuousAt
      (x:=t⁻¹ • f.chart.base.coords) |>.tendsto
  filter_upwards [cv.eventually law] with x hx
  change fderiv ℝ (dilationConjugate t (placed f.chart)) x _=(rulerSimilarity D t a).field (t⁻¹ • placed f.chart (t • x))
  rw [dilation_conjugate_derivative t ht,rulerSimilarity_field _ ht,rulerSimilarity_field _ ht,smul_inv_smul₀ ht,map_smul,map_smul,hx]

/-- Both the signed material directors and their ordering survive the length change. -/
theorem dilation_material_directors {d : V} (f : BasedFrame d) {t : ℝ} (ht : t≠0) :
    let h:=dilationFrame f t ht
    materialColumns h h.point=materialColumns f f.point := by
  intro h
  have y : t • h.point=f.point:=by rw [show h.point=t⁻¹ • f.point from dilationFrame_point f ht,smul_inv_smul₀ ht]
  funext i
  change fderiv ℝ (dilationConjugate t (inverseCoord f.chart)) h.point
    (eigenFrame d (fun z=>f.axes (t • z)) i h.point)=_
  rw [dilation_conjugate_derivative t ht]
  change fderiv ℝ (inverseCoord f.chart) (t • h.point) (eigenFrame d f.axes i (t • h.point))=_
  rw [y];rfl

end
end Ericksen.Plane.Dilation
