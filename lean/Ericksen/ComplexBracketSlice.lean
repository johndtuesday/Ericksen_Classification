import Ericksen.ComplexSignedSections
import Ericksen.BracketSlice

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial

/-- The actual complementary residual, differentiated in the ambient seventeen
coordinates before evaluation at a complex state. -/
def complexSliceReading (d : V) (x : Fin 17 → ℂ) (w : List (Fin 3)) (j : Fin 45) : ℂ :=
  eval₂ Complex.ofRealHom x (word (circuit d (geometricRhs d)) w
    (thirdDebt d (geometricRhs d) (thirdComplement j)))

/-- Compatibility supplies every ordered derivative of every complementary row,
at singular points as well as at smooth points. -/
theorem complex_slice_reading_zero {d : V} {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) (w : List (Fin 3)) (j : Fin 45) :
    complexSliceReading d x w j=0 := by
  apply (eval_map ..).symm.trans
  exact hx _ (Ideal.le_radical (Ideal.subset_span
    ⟨_,Or.inl (Or.inr ⟨j,rfl⟩),w,rfl⟩))

/-- Crossing a complex chart restriction never differentiates an added
chart equation: membership here uses only the original lower seed. -/
theorem complex_lower_reading_zero {d : V} {x : Fin 17 → ℂ}
    (hx : x∈zeroLocus (paperIdeal d)) (w : List (Fin 3)) (j : Fin 3) :
    eval₂ Complex.ofRealHom x (word (circuit d (geometricRhs d)) w
      (lowerDebt d (geometricRhs d) (retainedLower j)))=0 := by
  apply (eval_map ..).symm.trans
  exact hx _ (Ideal.le_radical (Ideal.subset_span
    ⟨_,Or.inl (Or.inl ⟨j,rfl⟩),w,rfl⟩))

/-- The first nine bracket coordinates in a complex state. -/
def complexBrackets (x : Fin 17 → ℂ) (j : Fin 9) := x (into17 (into15 j))

/-- The six free first-derivative readings in the complex state. -/
def complexQ (x : Fin 17 → ℂ) (j : Fin 6) := x (into17 (qIndex j))

/-- The last two free readings in the complex state. -/
def complexTau (x : Fin 17 → ℂ) (j : Fin 2) := x (tIndex j)

/-- A complex state is determined by the three consecutive blocks. -/
theorem complex_state_zero_of_blocks {x : Fin 17 → ℂ} (b : complexBrackets x=0)
    (q : complexQ x=0) (t : complexTau x=0) : x=0 := by
  funext i
  induction i using @Fin.addCases 15 2 with
  | right j => exact congrFun t j
  | left j =>
    induction j using @Fin.addCases 9 6 with
    | left a => exact congrFun b a
    | right a => exact congrFun q a

/-- The seven unprolonged and two prolonged identities needed on the complex
zero-bracket fiber. The last pair is evaluated after two ambient derivatives. -/
structure CentralRowIdentities (d : V) : Prop where
  first : ∀ x, complexBrackets x=0 →
    let q:=complexQ x
    let r:ℂ:=ratio d
    let B:=complexSliceReading d x []
    B 0= -2*q 1*(6*q 0-r*q 4) ∧ (r+1)*B 11=4*q 2*(3*q 0-r*q 4) ∧
      B 8= -r*(r+1)*q 4^2+8*(r+1)*q 1^2+4*q 2^2 ∧
      (r+1)*B 14=r*(r+1)*q 4^2+4*(r+1)*q 1^2+8*q 2^2
  squares : ∀ x, complexBrackets x=0 → complexQ x 1=0 → complexQ x 2=0 → complexQ x 4=0 →
    let q:=complexQ x
    let B:=complexSliceReading d x []
    B 33=8*q 0^2 ∧ B 37=8*q 3^2 ∧ B 44=8*q 5^2
  prolonged : ∀ x, complexBrackets x=0 → complexQ x=0 →
    ((ratio d:ℂ)+1)*complexSliceReading d x [1,1] 14=24*complexTau x 0^2 ∧
      complexSliceReading d x [2,2] 22=6*(ratio d:ℂ)*complexTau x 1^2

/-- On the singular complex fiber, the nine identified circuit formulas
suffice to eliminate all eight remaining readings. Only the two ratio units enter. -/
theorem central_zero_of_row_identities {d : V} (nz : ratio d≠0) (gap : ratio d+1≠0)
    (rows : CentralRowIdentities d) {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d))
    (br : complexBrackets x=0) : x=0 := by
  let q:=complexQ x
  let r:ℂ:=ratio d
  have nr : r≠0 := by dsimp [r]; exact_mod_cast nz
  have ng : r+1≠0 := by dsimp [r]; exact_mod_cast gap
  have z:=complex_slice_reading_zero hx
  obtain ⟨a,b,c,e⟩:=rows.first x br
  simp only [z,mul_zero] at a b c e
  obtain ⟨q4,q1,q2⟩:=Ericksen.G.zeroBracketRows r (q 0) (q 1) (q 2) (q 4) nr ng
    (by dsimp [q,r]; linear_combination a/2) (by dsimp [q,r]; linear_combination -b/4) c.symm e.symm
  obtain ⟨f,g,h⟩:=rows.squares x br q1 q2 q4
  simp only [z] at f g h
  have kill (v c : ℂ) (hc : c≠0) (e : 0=c*v^2) : v=0 :=
    pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_left hc)
  have qz : complexQ x=0 := by
    funext j; fin_cases j <;> first | exact q1 | exact q2 | exact q4 |
      exact kill _ _ (by norm_num) f | exact kill _ _ (by norm_num) g | exact kill _ _ (by norm_num) h
  obtain ⟨u,v⟩:=rows.prolonged x br qz
  simp only [z,mul_zero] at u v
  apply complex_state_zero_of_blocks br qz
  funext j; fin_cases j
  · exact kill _ _ (by norm_num) u
  · exact kill _ _ (mul_ne_zero (by norm_num) nr) v

end
end Ericksen.Plane
