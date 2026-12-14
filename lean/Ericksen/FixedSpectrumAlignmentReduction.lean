import Ericksen.AlignmentPolynomialReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior MvPolynomial

/-- A single two-polynomial inequality on the compact normalized real incidence.
All constants are chosen at the fixed spectrum. This predicate carries no geometric data. -/
def incidencePowerAtSpectrum (d : V) (C : ℝ) (n : ℕ) : Prop :=
  ∀ (s : Vec 17) (v : V) (k : ℝ),(s,Fin.snoc v k)∈stateKernelSet d →
    let x:=Sum.elim s (Fin.snoc v k)
    (eval x alignmentAnglePoly)^n≤C*eval x (alignmentDerivativePoly d)

/-- The smallest of three nonnegative sines to the power six is bounded by
the product of their squares. All three labels, including ties, are covered. -/
theorem least_line_product (a : V) (nn : ∀ i,0≤a i) (n : ℕ) :
    ∃ i : Fin 3,(a i)^(6*n)≤(∏ j,(a j)^2)^n := by
  obtain ⟨i,_,least⟩:=Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have sq (j : Fin 3) : (a i)^2≤(a j)^2:=pow_le_pow_left₀ (nn i) (least j (Finset.mem_univ j)) 2
  have p:=Finset.prod_le_prod (f:=fun _ : Fin 3=>(a i)^2) (g:=fun j=>(a j)^2)
    (s:=Finset.univ) (fun j _=>sq_nonneg _) (fun j _=>sq j)
  have small : a i^6≤∏ j,a j^2:=by simpa [←pow_mul] using p
  exact ⟨i,by rw [pow_mul];exact pow_le_pow_left₀ (pow_nonneg (nn i) _) small n⟩

/-- A power estimate for the two explicit real polynomials gives the normalized
geometric estimate with exponent 6n and constant max C 1. The small derivative
case converts the squared Hilbert–Schmidt sum into the unsquared sum. -/
theorem normalized_alignment_of_polynomial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {C : ℝ} (pc : 0≤C) {n : ℕ} (bound : incidencePowerAtSpectrum d C n) :
    normalizedPowerAtSpectrum d (max C 1) (6*n) := by
  intro f k Y D law b unit rate
  let a:=directorSine f (Y.field f.chart.base.coords)
  have ranges:=directorSine_bounds f pos inj (unit ▸ zero_lt_one)
  have nnY : 0≤similarityHS Y:=Real.sqrt_nonneg _
  have nnD : 0≤similarityHS D:=Real.sqrt_nonneg _
  obtain ⟨v,inc,angle,energy⟩:=measured_alignment_polynomials f pos inj Y D law b unit rate
  obtain ⟨i,least⟩:=least_line_product a (fun j=>(ranges j).1) n
  have alg:=bound _ _ _ inc
  dsimp only at alg
  rw [angle,energy] at alg
  by_cases small : similarityHS Y+similarityHS D≤1
  · have e : similarityHS Y^2+similarityHS D^2≤similarityHS Y+similarityHS D:=by
      nlinarith [mul_nonneg nnY nnD,mul_nonneg (add_nonneg nnY nnD) (sub_nonneg.mpr small)]
    exact ⟨i,least.trans (alg.trans ((mul_le_mul_of_nonneg_left e pc).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg nnY nnD))))⟩
  · exact ⟨i,(pow_le_one₀ (ranges i).1 (ranges i).2).trans ((le_of_not_ge small).trans
      (le_mul_of_one_le_left (add_nonneg nnY nnD) (le_max_right ..)))⟩

/-- The full fixed-spectrum physical conclusion follows from the stated compact
polynomial inequality, with constants uniform over all local germs and all longitudes. -/
theorem physical_alignment_of_polynomial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {C : ℝ} (pc : 0≤C) {n : ℕ} (bound : incidencePowerAtSpectrum d C n)
    (f : BasedFrame d) {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (pL : 0<readingLength (Y.field f.chart.base.coords)) :
    ∃ i : Fin 3,readingLength (brackets f.state)*readingLength (Y.field f.chart.base.coords)*
      directorSine f (Y.field f.chart.base.coords) i^(6*n) ≤ max C 1*(similarityHS Y+similarityHS D) := by
  simpa only [max_assoc,max_self] using restore_alignment_at_spectrum pos inj
    (normalized_alignment_of_polynomial pos inj pc bound) f Y D law pL

/-- To prove polynomial zero-set inclusion on the entire incidence it suffices
to reconstruct the state only on its derivative-zero fiber. The prescribed
vector is realized afterwards on the supplied frame. -/
theorem incidence_zero_of_zero_fiber_realization {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (rep : ∀ (s : Vec 17) (v : V) (k : ℝ),(s,Fin.snoc v k)∈stateKernelSet d →
      eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d)=0 →
      ∃ f : BasedFrame d,f.state=s)
    (s : Vec 17) (v : V) (k : ℝ) (inc : (s,Fin.snoc v k)∈stateKernelSet d)
    (zero : eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d)=0) :
    eval (Sum.elim s (Fin.snoc v k)) alignmentAnglePoly=0 := by
  obtain ⟨f,h⟩:=rep s v k inc zero
  exact represented_alignment_polynomial_zero pos inj inc f h zero

end
end Ericksen.Plane.Dilation
