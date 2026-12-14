import Ericksen.PhysicalAngularRate

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian MvPolynomial

/-- Coordinates on the normalized complex augmented space. The three
velocity coordinates stay fixed when the seventeen state slots dilate. -/
abbrev AugmentedIndex := Fin 17 ⊕ Fin 3
abbrev AugmentedRing := MvPolynomial AugmentedIndex ℂ

def augmentedWeight : AugmentedIndex → ℕ := Sum.elim weight (fun _=>0)

/-- The coefficients come from the same real Koszul linear map used in
the physical theorem. The polynomial uses the bilinear squared norm. -/
def angularExpression {A : Type*} [CommRing A] [Algebra ℂ A] (v : AugmentedIndex → A) : A :=
  algebraMap ℂ A (2:ℂ)⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3,
    (∑ i : Fin 3,v (.inr i)*∑ n : Fin 9,
      algebraMap ℂ A ((connectionForm (fun _=>1) i j k (Pi.single n 1) : ℝ) : ℂ) *
        v (.inl (into17 (into15 n))))^2

def angularPolynomial : AugmentedRing := angularExpression X

/-- Evaluation commutes with the explicit twenty-coordinate polynomial
over any commutative complex algebra. -/
theorem angular_polynomial_aeval {A : Type*} [CommRing A] [Algebra ℂ A] (v : AugmentedIndex → A) :
    aeval v angularPolynomial=angularExpression v := by
  simp [angularPolynomial,angularExpression,Algebra.smul_def]

/-- On real coordinates the polynomial recovers the physical real reading,
including its factor of one half. -/
theorem angular_polynomial_real (S : Vec 17) (u : V) :
    angularExpression (Sum.elim (fun i=>(S i : ℂ)) (fun j=>(u j : ℂ)))=(angularRateSq S u : ℂ) := by
  have expand (L : Vec 9 →L[ℝ] ℝ) (b : Vec 9) : ∑ n,L (Pi.single n 1)*b n=L b := by
    have h : ∑ n,b n • (Pi.single n (1:ℝ) : Vec 9)=b := by ext j; simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [←h,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  simp only [angularExpression,angularRateSq,show ∀ z : ℂ,algebraMap ℂ ℂ z=z from fun _=>rfl,
    Sum.elim_inl,Sum.elim_inr,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_mul,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  congr 1
  apply Finset.sum_congr rfl; intro i _
  congr 1
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,brackets] using
    congrArg Complex.ofReal (expand (connectionForm (fun _=>1) i j k) (brackets S))

/-- The angular polynomial has weight two for the complex scaling, with
arbitrary scalar including zero and with the velocity held fixed. -/
theorem angular_expression_weight {A : Type*} [CommRing A] [Algebra ℂ A]
    (v : AugmentedIndex → A) (t : A) :
    angularExpression (fun i=>t^(augmentedWeight i)*v i)=t^2*angularExpression v := by
  have wb (n : Fin 9) : augmentedWeight (.inl (into17 (into15 n)))=1 := by
    simp [augmentedWeight,weight,into17,into15]
  have wu (i : Fin 3) : augmentedWeight (.inr i)=0 := rfl
  simp only [angularExpression,wb,wu,pow_one,pow_zero,one_mul]
  have lin (b : Fin 3 → A) (c : Fin 3 → Fin 9 → A) (x : Fin 9 → A) :
      (∑ i,b i*(∑ n,c i n*(t*x n)))=t*(∑ i,b i*∑ n,c i n*x n) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro n _; ring
  simp_rw [lin,mul_pow,←Finset.mul_sum]; ring

/-- Physical points of the normalized real closure satisfy the same
complex polynomial equation after the standard real embedding. -/
theorem closure_complex_angular_level {d : V} (g : P → BasedFrame d) (u : P → V) (s t : Generator 0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (measure : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i)
    {z : Vec 17 × V} (mem : z∈closure (rotationReading (fun y=>(g y).state) u '' {y|0<y 0})) :
    aeval (Sum.elim (fun i=>(z.1 i : ℂ)) (fun i=>(z.2 i : ℂ))) angularPolynomial=(dot s.spin s.spin : ℂ) := by
  rw [angular_polynomial_aeval,angular_polynomial_real,closure_physical_angular_rate g u s t pos inj measure mem]

end
end Ericksen.Plane
