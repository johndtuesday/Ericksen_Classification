import Ericksen.PureTauProlongation
import Ericksen.TerminalCoefficients

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Restrict an actual twice-prolonged polynomial to its two terminal slots. -/
def tauWord (d : V) (i : Fin 3) (j : Fin 45) : Poly 2 :=
  aeval (tauPoint (X : Fin 2 → Poly 2))
    (word (circuit d (geometricRhs d)) [i,i] (thirdDebt d (geometricRhs d) (thirdComplement j)))

theorem tau_word_eval (d : V) (t : Fin 2 → A) (i : Fin 3) (j : Fin 45) :
    aeval t (tauWord d i j)=aeval (tauPoint t)
      (word (circuit d (geometricRhs d)) [i,i] (thirdDebt d (geometricRhs d) (thirdComplement j))) := by
  rw [tauWord,fibre_substitute]
  have h : (fun j => aeval t (tauPoint (X : Fin 2 → Poly 2) j))=tauPoint t := by
    funext k; induction k using @Fin.addCases 15 2 <;> simp [tauPoint]
  rw [h]

/-- Both terminal equations are identities of real polynomials, hence valid
also on complex and nonreduced coefficient algebras. -/
theorem terminal_word_polynomials (d : V) (spec : Spectrum d) :
    (C (ratio d)+1)*tauWord d 1 14=24*X 0^2 ∧ tauWord d 2 22=6*C (ratio d)*X 1^2 := by
  constructor <;> apply MvPolynomial.funext <;> intro t <;> change aeval t _=aeval t _ <;>
    simp only [map_add,map_mul,map_ofNat,map_one,map_pow,aeval_X,aeval_C,tau_word_eval,tau_ambient_prolongation]
  · exact terminal_coefficient_14 d spec t
  · apply mul_left_cancel₀ (ratio_units spec).2
    convert terminal_coefficient_22 d spec t using 1 <;> simp <;> ring

/-- On the complex pure-tau plane the two *original ambient derivatives*
recover independent nonzero multiples of the two coordinate squares. -/
theorem complex_tau_square_readings (d : V) (spec : Spectrum d) (t : Fin 2 → ℂ) :
    ((ratio d:ℂ)+1)*complexSliceReading d (tauPoint t) [1,1] 14=24*t 0^2 ∧
      complexSliceReading d (tauPoint t) [2,2] 22=6*(ratio d:ℂ)*t 1^2 := by
  obtain ⟨h,g⟩:=terminal_word_polynomials d spec
  constructor
  · simpa only [map_add,map_mul,map_ofNat,map_one,map_pow,aeval_X,aeval_C,tau_word_eval] using congrArg (aeval t) h
  · simpa only [map_add,map_mul,map_ofNat,map_one,map_pow,aeval_X,aeval_C,tau_word_eval] using congrArg (aeval t) g

/-- The entire zero-bracket fiber of the full seventeen-coordinate complex
compatibility ideal is the vertex at every simple, nonzero spectrum. -/
theorem compatible_zero_brackets {d : V} (spec : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) (br : complexBrackets x=0) : x=0 := by
  have q:=central_free_block_zero spec hx br
  let t:=complexTau x
  have point : x=tauPoint t := by
    funext k; induction k using @Fin.addCases 15 2 with
    | right k => simp [tauPoint,t,complexTau,tIndex]
    | left k =>
      induction k using @Fin.addCases 9 6 with
      | left k => simpa [tauPoint,complexBrackets,into17,into15] using congrFun br k
      | right k => simpa [tauPoint,complexQ,into17,qIndex] using congrFun q k
  have first:=complex_slice_reading_zero hx [1,1] 14
  have last:=complex_slice_reading_zero hx [2,2] 22
  rw [point] at first last
  obtain ⟨h,g⟩:=complex_tau_square_readings d spec t
  rw [first,mul_zero] at h
  rw [last] at g
  have nr : (ratio d:ℂ)≠0 := by exact_mod_cast (ratio_units spec).1
  have t0 : t 0=0 := by simpa using (mul_eq_zero.mp h.symm).resolve_left (by norm_num : (24:ℂ)≠0)
  have t1 : t 1=0 := by simpa using (mul_eq_zero.mp g.symm).resolve_left (mul_ne_zero (by norm_num) nr)
  have z : t=0 := by funext k; fin_cases k <;> assumption
  rw [point,z]; funext k; induction k using @Fin.addCases 15 2 <;> simp [tauPoint]


end
end Ericksen.Plane
