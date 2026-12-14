import AppendixJ.ScaleImmersion

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- The nine signed bracket slots, over the polynomial ring. -/
noncomputable def bracketRow (v : Fin 17 → P) (i j k : Fin 3) : P :=
  match i.val, j.val with
  | 0,1 => ![v 0,v 1,v 2] k
  | 0,2 => ![v 3,v 4,v 5] k
  | 1,2 => ![v 6,v 7,v 8] k
  | 1,0 => -(![v 0,v 1,v 2] k)
  | 2,0 => -(![v 3,v 4,v 5] k)
  | 2,1 => -(![v 6,v 7,v 8] k)
  | _,_ => 0

noncomputable def gammaRow (v : Fin 17 → P) (w : Fin 3 → ℂ) (i j k : Fin 3) : P :=
  C ((2*w k)⁻¹) * (C (w k)*bracketRow v i j k - C (w i)*bracketRow v j k i +
    C (w j)*bracketRow v k i j)

noncomputable def jacobiRow (B : Matrix (Fin 17) (Fin 3) P) (k : Fin 3) : P :=
  let b := bracketRow X
  bracketRow (B.col 0) 1 2 k + bracketRow (B.col 1) 2 0 k + bracketRow (B.col 2) 0 1 k +
    ∑ n, (b 1 2 n*b 0 n k + b 2 0 n*b 1 n k + b 0 1 n*b 2 n k)

noncomputable def curvatureRow (B : Matrix (Fin 17) (Fin 3) P)
    (w : Fin 3 → ℂ) (i j k l : Fin 3) : P :=
  let G := gammaRow X w
  gammaRow (B.col i) w j k l - gammaRow (B.col j) w i k l +
    ∑ n, (G j k n * G i n l - G i k n * G j n l - bracketRow X i j n * G n k l)

theorem bracket_row_eval (x : Fin 17 → ℂ) (v : Fin 17 → P) (i j k : Fin 3) :
    eval x (bracketRow v i j k) = constantCoeff (eval x ∘ v) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bracketRow,constantCoeff]

theorem gamma_row_eval (x : Fin 17 → ℂ) (v : Fin 17 → P) (w : Fin 3 → ℂ) (i j k : Fin 3) :
    eval x (gammaRow v w i j k) = constantGamma (eval x ∘ v) w i j k := by
  simp [constantGamma,gammaRow,bracket_row_eval]

theorem jacobi_row_eval (x : Fin 17 → ℂ) (B : Matrix (Fin 17) (Fin 3) P)
    {s u : ℂ} (co : SpatialCoframe s u x (B.map (eval x))) (k : Fin 3) :
    eval x (jacobiRow B k) = 0 := by
  have e : (eval x ∘ X) = x := funext fun _ => eval_X _
  simp only [jacobiRow,map_add,map_sum,map_mul,bracket_row_eval,e]
  exact co.jacobi k

theorem curvature_row_eval (x : Fin 17 → ℂ) (B : Matrix (Fin 17) (Fin 3) P)
    (w : Fin 3 → ℂ) (i j k l : Fin 3) :
    eval x (curvatureRow B w i j k l) = spatialCurvature x (B.map (eval x)) w i j k l := by
  have e : (eval x ∘ X) = x := funext fun _ => eval_X _
  simp only [curvatureRow,map_add,map_sub,map_sum,map_mul,bracket_row_eval,gamma_row_eval,e]
  rfl

variable {K : Type*} [Field K]

theorem punctured_equation {I : Ideal P} (φ : P →+* K)
    (hit : I ≤ RingHom.ker φ) (off : ∃ i, φ (X i) ≠ 0) (a : P)
    (zero : ∀ x ∈ zeroLocus I, x ≠ 0 → eval x a = 0) : φ a = 0 := by
  by_contra nz
  obtain ⟨i,ni⟩ := off
  obtain ⟨y,sp,r⟩ := closed_specialization φ (X i * a) (by rw [map_mul]; exact mul_ne_zero ni nz)
  rw [map_mul,eval_X] at r
  obtain ⟨n,t⟩ := mul_ne_zero_iff.mp r
  exact t (zero y (fun _ hp => (hit.trans sp) hp) (fun e => n (congrFun e i)))

end Ericksen.AppendixJ
