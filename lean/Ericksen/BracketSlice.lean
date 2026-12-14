import Ericksen.WeightedStates
import Ericksen.Slice

namespace Ericksen.Frame
noncomputable section
open Set Local Compatibility MvPolynomial

/-- A real evaluation of a full, possibly differentiated, complementary row. -/
def sliceReading (d : Vec 3) (s : Vec 17) (w : List (Fin 3)) (j : Fin 45) :=
  eval s (word (circuit d (geometricRhs d)) w (thirdDebt d (geometricRhs d) (thirdComplement j)))

theorem sliceReading_zero {s d} (mem : s∈realStates d) (w : List (Fin 3)) (j : Fin 45) :
    sliceReading d s w j=0 := by
  let B := thirdDebt d (geometricRhs d) (thirdComplement j)
  let P := word (circuit d (geometricRhs d)) w B
  have member : MvPolynomial.map Complex.ofRealHom P ∈ paperIdeal d := by
    apply Ideal.le_radical
    apply Ideal.subset_span
    exact ⟨B,Or.inl (Or.inr ⟨j,rfl⟩),w,rfl⟩
  have eq := mem _ member
  rw [MvPolynomial.eval_map] at eq
  change eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ s) P=0 at eq
  rw [← MvPolynomial.eval₂_comp] at eq
  change (eval s P : ℂ)=0 at eq
  change eval s P=0
  exact_mod_cast eq

/-- The nine restricted residual identities in G.S1, specified independently of
their vanishing. Directions 1 and 2 here are the paper's second and third directions. -/
structure BracketSliceRows (d : Vec 3) : Prop where
  on_bracket : ∀ s, brackets s=0 →
    let q := secondBlock s
    let r := ratio d
    let B := sliceReading d s []
    B 0 = -2*q 1*(6*q 0-r*q 4) ∧ (r+1)*B 11=4*q 2*(3*q 0-r*q 4) ∧
    B 8= -r*(r+1)*(q 4)^2+8*(r+1)*(q 1)^2+4*(q 2)^2 ∧
    (r+1)*B 14 = r*(r+1)*(q 4)^2+4*(r+1)*(q 1)^2+8*(q 2)^2
  after_three : ∀ s, brackets s=0 → secondBlock s 1=0 → secondBlock s 2=0 → secondBlock s 4=0 →
    let q := secondBlock s
    let B := sliceReading d s []
    B 33=8*(q 0)^2 ∧ B 37=8*(q 3)^2 ∧ B 44=8*(q 5)^2
  differentiated : ∀ s, brackets s=0 → secondBlock s=0 →
    (ratio d+1)*sliceReading d s [1,1] 14=24*(thirdBlock s 0)^2 ∧
    sliceReading d s [2,2] 22=6*ratio d*(thirdBlock s 1)^2

theorem isolated_of_slice_rows (d : Vec 3) (spec : Spectrum d) (rows : BracketSliceRows d) :
    IsolatedBrackets d := by
  intro s hs br
  let q := secondBlock s
  let r := ratio d
  have z := sliceReading_zero hs
  obtain ⟨a,b,c,e⟩ := rows.on_bracket s br
  simp only [z,mul_zero] at a b c e
  obtain ⟨r0,r1⟩ := ratio_units spec
  obtain ⟨q4,q1,q2⟩ := Ericksen.G.zeroBracketRows r (q 0) (q 1) (q 2) (q 4) r0 r1
    (by dsimp [q,r]; linarith only [a]) (by dsimp [q,r]; linarith only [b]) c.symm e.symm
  obtain ⟨f,g,h⟩ := rows.after_three s br q1 q2 q4
  simp only [z] at f g h
  have qz : secondBlock s=0 := by
    funext j; change q j=0
    change 0=8*(q 0)^2 at f
    change 0=8*(q 3)^2 at g
    change 0=8*(q 5)^2 at h
    have kill (x : ℝ) (eq : 0=8*x^2) : x=0 := pow_eq_zero ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))
    fin_cases j <;> first | exact q4 | exact q1 | exact q2 | exact kill _ f | exact kill _ g | exact kill _ h
  obtain ⟨u,v⟩ := rows.differentiated s br qz
  simp only [z,mul_zero] at u v
  have t0 : thirdBlock s 0=0 := by nlinarith only [u]
  have t1 : thirdBlock s 1=0 := by
    have nz : 6*ratio d≠0 := mul_ne_zero (by norm_num) r0
    exact pow_eq_zero ((mul_eq_zero.mp v.symm).resolve_left nz)
  funext j
  induction j using @Fin.addCases 15 2
  · rename_i j; induction j using @Fin.addCases 9 6
    · exact congrFun br _
    · exact congrFun qz _
  · rename_i j; change thirdBlock s j=0; fin_cases j <;> assumption

end
end Ericksen.Frame
