import Ericksen.AlignmentKoszulReadings
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior MvPolynomial

/-- On the unit material sphere this polynomial is the product of the three
squared sines to the measured lines. Its zero set is the union of the principal axes. -/
def alignmentAnglePoly : MvPolynomial (Fin 17 ⊕ Fin 4) ℝ :=
  ∏ i : Fin 3,(1-(X (.inr i.castSucc))^2)

/-- The squared skew part of either ruler derivative as a polynomial in
state and kernel slots. The orthonormalization factors are fixed real coefficients. -/
def alignmentSkewPoly (w : V) : MvPolynomial (Fin 17 ⊕ Fin 4) ℝ :=
  ∑ j : Fin 3,∑ m : Fin 3,(C (Real.sqrt (w m)/Real.sqrt (w j))*
    ∑ i : Fin 3,X (.inr i.castSucc)*rename (fun a=>Sum.inl (into17 (into15 a)))
      (gamma w (X : Fin 9 → Poly 9) i j m))^2

/-- The sum of the two squared Hilbert–Schmidt norms, as one polynomial on the incidence.
Both dilations contribute three diagonal entries. -/
def alignmentDerivativePoly (d : V) : MvPolynomial (Fin 17 ⊕ Fin 4) ℝ :=
  C 6*X (.inr 3)^2+alignmentSkewPoly (fun _=>1)+alignmentSkewPoly d

/-- Exact evaluation of the angle and derivative polynomials at arbitrary real
state and velocity coordinates before imposing any compatibility equations. -/
theorem alignment_polynomial_evaluation (d : V) (s : Vec 17) (v : V) (k : ℝ) :
    let x:=Sum.elim s (Fin.snoc v k)
    eval x alignmentAnglePoly=(∏ i : Fin 3,(1-(v i)^2)) ∧
    eval x (alignmentDerivativePoly d)=6*k^2+rulerSkewSquare (fun _=>1) (brackets s) v+rulerSkewSquare d (brackets s) v := by
  intro x
  have co (i j l) : eval (brackets s) (Frame.coeff (X : Fin 9→Poly 9) i j l)=Frame.coeff (brackets s) i j l:=by
    fin_cases i <;> fin_cases j <;> simp [Frame.coeff]
  have ga (w i j l) : eval (brackets s) (gamma w (X : Fin 9→Poly 9) i j l)=gamma w (brackets s) i j l:=by
    simp [gamma,Algebra.smul_def,co]
  have sk (w) : eval x (alignmentSkewPoly w)=rulerSkewSquare w (brackets s) v:=by
    have base : x ∘ (fun a : Fin 9=>Sum.inl (into17 (into15 a)))=brackets s:=rfl
    simp only [alignmentSkewPoly,rulerSkewSquare,map_sum,map_pow,map_mul,eval_C,eval_X,eval_rename,base,ga];rfl
  constructor
  · simp [alignmentAnglePoly,x]
  · simp only [alignmentDerivativePoly,map_add,map_mul,map_pow,eval_C,eval_X,sk]
    dsimp only [x,Sum.elim_inr]
    rw [show (3:Fin 4)=Fin.last 3 from rfl]
    rw [Fin.snoc_last]

/-- At every normalized physical point on the incidence, polynomial evaluation gives
the product of the squared physical sines and the exact sum of the two squared physical derivatives. -/
theorem measured_alignment_polynomials {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (b : readingLength (brackets f.state)=1) (unit : readingLength (Y.field f.chart.base.coords)=1) (rate : |k|≤1) :
    let u:=Y.field f.chart.base.coords
    ∃ v : V,(f.state,Fin.snoc v k)∈stateKernelSet d ∧
      eval (Sum.elim f.state (Fin.snoc v k)) alignmentAnglePoly=∏ i,directorSine f u i^2 ∧
      eval (Sum.elim f.state (Fin.snoc v k)) (alignmentDerivativePoly d)=similarityHS Y^2+similarityHS D^2 := by
  intro u
  let v:=fun i=>dotProduct u (materialColumns f f.point i)
  obtain ⟨inc,vel,angles⟩:=normalized_physical_incidence f pos inj Y D law b unit rate
  obtain ⟨py,pd⟩:=physical_alignment_hs_squares f pos inj Y D v law vel
  obtain ⟨a,e⟩:=alignment_polynomial_evaluation d f.state v k
  exact ⟨v,inc,a.trans (Finset.prod_congr rfl fun i _=>(angles i).symm),
    by rw [e,py,pd];ring⟩

/-- The polynomial zero-set inclusion on every represented normalized fiber,
for any specified kernel vector. A frame realizing the state is the only realization input. -/
theorem represented_alignment_polynomial_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s : Vec 17} {v : V} {k : ℝ} (inc : (s,Fin.snoc v k)∈stateKernelSet d)
    (f : BasedFrame d) (rep : f.state=s)
    (zero : eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d)=0) :
    eval (Sum.elim s (Fin.snoc v k)) alignmentAnglePoly=0 := by
  subst s
  obtain ⟨Y,D,law,vel,_,_,test⟩:=prescribed_normalized_incidence pos inj inc f rfl
  obtain ⟨a,e⟩:=alignment_polynomial_evaluation d f.state v k
  obtain ⟨py,pd⟩:=physical_alignment_hs_squares f pos inj Y D v law vel
  rw [e] at zero
  have z : similarityHS Y^2+similarityHS D^2=0:=by rw [py,pd];linarith
  obtain ⟨i,axis⟩:=test (by nlinarith [sq_nonneg (similarityHS Y-similarityHS D),sq_nonneg (similarityHS Y+similarityHS D)])
  rw [a]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr axis.symm)

end
end Ericksen.Plane.Dilation
