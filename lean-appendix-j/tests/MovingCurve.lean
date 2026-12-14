import AppendixJ.CurveExclusion
import AppendixJ.CurvePressure

open Ericksen.AppendixJ Matrix Complex

/-- At λ = −1 the two determinants have opposite signs. The angular
eigenvector (1,−i,0) is null, with eigenvalue −2. -/
example :
    let G := rotor ![1,1,1] ![0,0,2*I]
    let w := ![1,-I,0]
    w ⬝ᵥ w = 0 ∧ G *ᵥ w = (-2 : ℂ) • w ∧
      (G-1).det = 3 ∧ (G+1).det = -3 := by
  intro G w
  have h : (2*I : ℂ)*I = -2 := by rw [mul_assoc,I_mul_I]; ring
  refine ⟨?_,?_,?_,?_⟩
  · simp [w,dotProduct,Fin.sum_univ_three]
  · funext j
    fin_cases j <;> simp [G,w,rotor,mulVec,dotProduct,Fin.sum_univ_three,h]
  · simp [G,det_fin_three,rotor,Matrix.one_apply,mul_assoc,I_mul_I]
    ring_nf
    norm_num [I_sq]
  · simp [G,det_fin_three,rotor,Matrix.one_apply,mul_assoc,I_mul_I]
    ring_nf
    norm_num [I_sq]

/-- The proper lift may have an arbitrary pole in the Killing
coordinate. Its contribution disappears after the local correction. -/
example {K : Type*} [Field K] (O : Subring K) (s t : K) (ns : s ≠ 0) :
    ∃ u : K, ∀ i : Fin 3, s⁻¹ * (![0,s,t] + u • (![0,0,1] : Fin 3 → K)) i ∈ O := by
  have P : CurvePivot O ![1,0,0] ![0,1,0] 0 1 2 := by
    constructor
    · intro i; fin_cases i <;> simp
    · decide
    · intro i; fin_cases i <;> simp [O.one_mem,O.zero_mem]
    · intro i; fin_cases i <;> simp [O.one_mem,O.zero_mem]
    · simp
    · simp [O.one_mem]
  refine pivot_regular_lift P ?_ ?_ ?_ ?_ ?_ ns <;> simp [dotProduct,Fin.sum_univ_three]

/-- The two resonances 1/2 and 2 cannot enter the inverse proof. -/
example : ¬ CenterRate (1/2 : ℂ) ∧ ¬ CenterRate (2 : ℂ) := by
  constructor
  · intro h; exact h.shifted (by norm_num)
  · intro h; exact h.proper (by norm_num)
