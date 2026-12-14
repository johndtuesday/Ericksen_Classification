import Ericksen.AffineSurfaceTangent

namespace Ericksen.Plane
noncomputable section
open Set Matrix MvPolynomial Local Phase Frame Cartesian

/-- Source rotation entries, in the ordered principal frame. -/
def principalSpinEntry (S : Vec 17) (u : V) (j k : Fin 3) : ℝ :=
  ∑ i, u i * connectionForm (fun _ => 1) i j k (brackets S)

/-- Axial vector of the skew matrix in these component coordinates. -/
def principalSpinVector (S : Vec 17) (u : V) : V :=
  ![principalSpinEntry S u 1 2,principalSpinEntry S u 2 0,principalSpinEntry S u 0 1]

/-- Coordinate polynomial for a single spin entry. -/
def principalSpinEntryPoly (j k : Fin 3) : MvPolynomial AugmentedIndex ℝ :=
  ∑ i : Fin 3, X (.inr i) * ∑ n : Fin 9,
    C (connectionForm (fun _ => 1) i j k (Pi.single n 1)) * X (.inl (into17 (into15 n)))

def principalSpinPoly : Fin 3 → MvPolynomial AugmentedIndex ℝ :=
  ![principalSpinEntryPoly 1 2,principalSpinEntryPoly 2 0,principalSpinEntryPoly 0 1]

theorem principal_spin_entry_eval (S : Vec 17) (u : V) (j k : Fin 3) :
    eval (Sum.elim S u) (principalSpinEntryPoly j k) = principalSpinEntry S u j k := by
  have expand (L : Vec 9 →L[ℝ] ℝ) : ∑ n,L (Pi.single n 1)*brackets S n = L (brackets S) := by
    have eq : ∑ n,brackets S n • (Pi.single n (1:ℝ) : Vec 9) = brackets S := by
      ext a; simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [←eq,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  simp only [principalSpinEntryPoly,principalSpinEntry,map_sum,map_mul,eval_X,eval_C,Sum.elim_inl,Sum.elim_inr]
  exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (expand _)

theorem principal_spin_poly_eval (S : Vec 17) (u : V) (i : Fin 3) :
    eval (Sum.elim S u) (principalSpinPoly i) = principalSpinVector S u i := by
  fin_cases i <;> apply principal_spin_entry_eval

/-- Dᵢ sends the state slots to the determining derivatives and sends the
generator components to the bracket contraction dictated by [Y,eᵢ]=0. -/
def liftedFramePoly (d : V) (i : Fin 3) : AugmentedIndex → MvPolynomial AugmentedIndex ℝ :=
  Sum.elim (fun n => rename Sum.inl (circuit d (geometricRhs d) i n))
    (fun k => ∑ j : Fin 3, X (.inr j) * rename Sum.inl (bracketPoly j i k))

theorem lifted_frame_poly_state (d : V) (S : Vec 17) (u : V) (i : Fin 3) (n : Fin 17) :
    eval (Sum.elim S u) (liftedFramePoly d i (.inl n)) = eval S (circuit d (geometricRhs d) i n) := by
  simp [liftedFramePoly,eval_rename,Function.comp_def]

theorem lifted_frame_poly_velocity (d : V) (S : Vec 17) (u : V) (i k : Fin 3) :
    eval (Sum.elim S u) (liftedFramePoly d i (.inr k)) = ∑ j, u j * coeff (brackets S) j i k := by
  simp only [liftedFramePoly,Sum.elim_inr,map_sum,map_mul,eval_X,eval_rename]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  fin_cases j <;> fin_cases i <;> simp [Frame.coeff,bracketPoly,brackets,eval_rename,Function.comp_def]

/-- The Euler correction for normalizing the length unit at radius r. -/
def meridianEulerPoly : AugmentedIndex → MvPolynomial AugmentedIndex ℝ :=
  Sum.elim (fun n => C (weight n : ℝ) * X (.inl n)) (fun k => -X (.inr k))

/-- R = aⁱDᵢ + L, with a = −(o × u)/G. -/
def normalizedRadialPoly (d : V) (G : ℝ) (n : AugmentedIndex) : MvPolynomial AugmentedIndex ℝ :=
  (∑ i, (-C G⁻¹ * crossProduct principalSpinPoly (fun k => X (.inr k)) i) * liftedFramePoly d i n) +
    meridianEulerPoly n

/-- Z = cⁱDᵢ, with c = o/ω. The branch only uses nonzero physical ω. -/
def normalizedAxialPoly (d : V) (ω : ℝ) (n : AugmentedIndex) : MvPolynomial AugmentedIndex ℝ :=
  ∑ i, (C ω⁻¹ * principalSpinPoly i) * liftedFramePoly d i n

theorem normalized_axial_evaluation (d : V) (ω : ℝ) (S : Vec 17) (u : V) (n : AugmentedIndex) :
    polynomialVelocity (normalizedAxialPoly d ω) (Sum.elim S u) n =
      ∑ i, (ω⁻¹ • principalSpinVector S u) i * eval (Sum.elim S u) (liftedFramePoly d i n) := by
  simp [polynomialVelocity,normalizedAxialPoly,principal_spin_poly_eval,smul_eq_mul]

theorem normalized_radial_evaluation (d : V) (G : ℝ) (S : Vec 17) (u : V) (n : AugmentedIndex) :
    polynomialVelocity (normalizedRadialPoly d G) (Sum.elim S u) n =
      (∑ i, (-G⁻¹ * crossProduct (principalSpinVector S u) u i) * eval (Sum.elim S u) (liftedFramePoly d i n)) +
      Sum.elim (fun k => (weight k : ℝ) * S k) (fun k => -u k) n := by
  have cross (i : Fin 3) : eval (Sum.elim S u) (crossProduct principalSpinPoly (fun k => X (.inr k)) i) =
      crossProduct (principalSpinVector S u) u i := by
    fin_cases i <;> simp [crossProduct,principal_spin_poly_eval]
  cases n <;> simp [polynomialVelocity,normalizedRadialPoly,meridianEulerPoly,cross]

/-- The state block of the concrete axial polynomial is exactly B(S)c. -/
theorem physical_axial_state_columns (d : V) (ω : ℝ) (S : Vec 17) (u : V) (j : Fin 17) :
    polynomialVelocity (normalizedAxialPoly d ω) (Sum.elim S u) (.inl j) =
      killingColumns d S (ω⁻¹ • principalSpinVector S u) j := by
  rw [normalized_axial_evaluation]
  change _ = motionColumns d S (Fin.snoc (ω⁻¹ • principalSpinVector S u) 0) j
  simp only [lifted_frame_poly_state,motionColumns,Fin.snoc_castSucc,show (3 : Fin 4) = Fin.last 3 from rfl,
    Fin.snoc_last,zero_mul,add_zero]

end
end Ericksen.Plane
