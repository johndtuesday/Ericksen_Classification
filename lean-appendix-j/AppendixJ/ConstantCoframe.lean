import AppendixJ.ConstantBracket

set_option maxHeartbeats 1200000

namespace Ericksen.AppendixJ

/-- The original pair order 01, 02, 12 in the first nine slots. -/
def constantCoeff (v : Fin 17 → ℂ) (i j k : Fin 3) : ℂ :=
  match i.val, j.val with
  | 0,1 => ![v 0,v 1,v 2] k
  | 0,2 => ![v 3,v 4,v 5] k
  | 1,2 => ![v 6,v 7,v 8] k
  | 1,0 => -(![v 0,v 1,v 2] k)
  | 2,0 => -(![v 3,v 4,v 5] k)
  | 2,1 => -(![v 6,v 7,v 8] k)
  | _,_ => 0

def constantForce (v : Fin 17 → ℂ) (a : Fin 2) : Fin 3 → ℂ :=
  ![![-v 1-v 5,-v 0,-v 3], ![v 1,v 0-v 8,-v 7]] a

noncomputable def constantJacobi (v : Fin 17 → ℂ) (j : Fin 3) : ℂ :=
  let c := constantCoeff v
  ∑ n, (c 1 2 n*c 0 n j + c 2 0 n*c 1 n j + c 0 1 n*c 2 n j)

noncomputable def constantCurl (v : Fin 17 → ℂ) (a : Fin 2) (i j : Fin 3) : ℂ :=
  ∑ n, constantCoeff v i j n * constantForce v a n

def ConstantCharacters (v : Fin 17 → ℂ) : Prop :=
  (∀ j, constantJacobi v j = 0) ∧
  ∀ a, constantCurl v a 0 1 = 0 ∧ constantCurl v a 0 2 = 0 ∧ constantCurl v a 1 2 = 0

theorem constant_characters_iff (v : Fin 17 → ℂ) :
    ConstantCharacters v ↔ ConstantClosure (readConstant v) := by
  constructor
  · rintro ⟨jac,curl⟩
    obtain ⟨a,b,c⟩ := curl 0
    obtain ⟨d,e,f⟩ := curl 1
    have x := jac 0
    have y := jac 1
    have z := jac 2
    simp [constantJacobi,constantCurl,Fin.sum_univ_three,constantCoeff,constantForce] at a b c d e f x y z
    constructor <;> simp only [readConstant]
    · linear_combination x
    · linear_combination y
    · linear_combination z
    · linear_combination a
    · linear_combination d
    · linear_combination b
    · linear_combination e
    · linear_combination c
    · linear_combination f
  · rintro ⟨x,y,z,a,d,b,e,c,f⟩
    simp only [readConstant] at *
    constructor
    · intro i
      fin_cases i <;> simp [constantJacobi,Fin.sum_univ_three,constantCoeff]
      · linear_combination x
      · linear_combination y
      · linear_combination z
    · intro i
      fin_cases i <;> simp [constantCurl,Fin.sum_univ_three,constantCoeff,constantForce]
      · exact ⟨by linear_combination a,by linear_combination b,by linear_combination c⟩
      · exact ⟨by linear_combination d,by linear_combination e,by linear_combination f⟩

/-- The algebraic Koszul formula in the same labeled frame for both rulers. -/
noncomputable def constantGamma (v : Fin 17 → ℂ) (w : Fin 3 → ℂ) (i j k : Fin 3) : ℂ :=
  let c := constantCoeff v
  (2*w k)⁻¹ * (w k*c i j k - w i*c j k i + w j*c k i j)

noncomputable def constantCurvature (v : Fin 17 → ℂ) (w : Fin 3 → ℂ) (i j k l : Fin 3) : ℂ :=
  let G := constantGamma v w
  ∑ n, (G j k n*G i n l - G i k n*G j n l - constantCoeff v i j n*G n k l)

/-- The six curvature slots in the order used in the original coframe. -/
def ConstantCurvatureZero (v : Fin 17 → ℂ) (w : Fin 3 → ℂ) : Prop :=
  let R := constantCurvature v w
  R 0 1 1 0 = 0 ∧ R 0 2 2 0 = 0 ∧ R 1 2 2 1 = 0 ∧
  R 0 1 2 0 = 0 ∧ R 0 1 2 1 = 0 ∧ R 0 2 1 2 = 0

/-- Clear only the diagonal metric units. The second mixed component
differs from the rotated convention by the middle Jacobi entry. -/
theorem constant_curvature_numerators (v : Fin 17 → ℂ) {A B C : ℂ}
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    let R := constantCurvature v ![A,B,C]
    let b := readConstant v
    let c := turnBracket b
    let d := turnBracket c
    4*A*C*R 0 1 1 0 = fixedSection d C A B ∧
    4*A*B*R 0 2 2 0 = fixedSection c B C A ∧
    4*A*B*R 1 2 2 1 = fixedSection b A B C ∧
    A*R 0 1 2 0 = fixedMixed b A B C ∧
    -B*R 0 1 2 1 = fixedMixed c B C A - B*constantJacobi v 1 ∧
    -C*R 0 2 1 2 = fixedMixed d C A B := by
  simp [constantCurvature,constantGamma,constantJacobi,Fin.sum_univ_three,constantCoeff,
    fixedSection,fixedMixed,turnBracket,readConstant]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp [ha,hb,hc] <;> ring

theorem constant_flat_iff (v : Fin 17 → ℂ) {A B C : ℂ}
    (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) (jac : constantJacobi v 1 = 0) :
    ConstantCurvatureZero v ![A,B,C] ↔ FixedFlat (readConstant v) A B C := by
  obtain ⟨a,b,c,d,e,f⟩ := constant_curvature_numerators v ha hb hc
  rw [jac,mul_zero,sub_zero] at e
  constructor
  · rintro ⟨j,k,l,m,n,o⟩
    constructor
    · rw [← c,l,mul_zero]
    · rw [← b,k,mul_zero]
    · rw [← a,j,mul_zero]
    · rw [← d,m,mul_zero]
    · rw [← e,n,mul_zero]
    · rw [← f,o,mul_zero]
  · rintro ⟨j,k,l,m,n,o⟩
    rw [l] at a
    rw [k] at b
    rw [j] at c
    rw [m] at d
    rw [n] at e
    rw [o] at f
    simp [ha,hb,hc] at a b c d e f
    exact ⟨a,b,c,d,e,f⟩

end Ericksen.AppendixJ
