import Ericksen.Cartesian
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Operations

namespace Ericksen.Compatibility
noncomputable section
open Set Filter Topology MvPolynomial Local
variable {n : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Fields (n : ℕ) := Fin 3 → Fin n → Poly n

def act (F : Fields n) (i : Fin 3) : Derivation ℝ (Poly n) (Poly n) := mkDerivation ℝ (F i)
def readout (S : V → Fin n → ℝ) (P : Poly n) (x : V) : ℝ := eval (S x) P
def along (e : V → V) (f : V → ℝ) (x : V) := fderiv ℝ f x (e x)

/-- Coordinate transport of the real state in each of the three physical frame fields. -/
def follows (U : Set V) (S : V → Fin n → ℝ) (e : Fin 3 → V → V) (F : Fields n) : Prop :=
  ∀ x ∈ U, ∀ i j, along (e i) (fun y => S y j) x = readout S (F i j) x

/-- Transport of coordinate readings implies the chain rule for every real
polynomial, including residuals that are to be differentiated again. -/
theorem polynomial_chain (S : V → Fin n → ℝ) (e : V → V) (A : Fin n → Poly n)
    (x : V) (hs : ∀ j, DifferentiableAt ℝ (fun y => S y j) x)
    (h : ∀ j, along e (fun y => S y j) x = readout S (A j) x) (P : Poly n) :
    DifferentiableAt ℝ (readout S P) x ∧ along e (readout S P) x =
      readout S (mkDerivation ℝ A P) x := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have eq : readout S (C r) = fun _ => r := by funext y; simp [readout]
    rw [eq]
    exact ⟨differentiableAt_const _,by simp [along,readout]⟩
  | add p q hp hq =>
    have eq : readout S (p+q) = fun y => readout S p y+readout S q y := by funext y; simp [readout]
    rw [eq]
    refine ⟨hp.1.add hq.1,?_⟩
    calc
      _ = along e (readout S p) x + along e (readout S q) x := by
        unfold along
        rw [fderiv_add hp.1 hq.1,ContinuousLinearMap.add_apply]
      _ = _ := by rw [hp.2,hq.2]; simp [readout]
  | mul_X p j hp =>
    have eq : readout S (p*X j) = fun y => readout S p y*S y j := by funext y; simp [readout]
    rw [eq]
    refine ⟨hp.1.mul (hs j),?_⟩
    have hd := (hp.1.hasFDerivAt.mul (hs j).hasFDerivAt).fderiv
    have v := congrArg (fun L : V →L[ℝ] ℝ => L (e x)) hd
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at v
    change along e (fun y => readout S p y*S y j) x =
      readout S p x * along e (fun y => S y j) x + S x j * along e (readout S p) x at v
    rw [v,h j,hp.2]
    simp [readout,Derivation.leibniz,smul_eq_mul]

def word (F : Fields n) : List (Fin 3) → Poly n → Poly n
  | [], P => P
  | i :: w, P => act F i (word F w P)

/-- Vanishing on an open real patch propagates through every finite word
of the polynomial determining fields. -/
theorem words_vanish (U : Set V) (op : IsOpen U) (S : V → Fin n → ℝ) (e : Fin 3 → V → V)
    (F : Fields n) (hs : ∀ x ∈ U, ∀ j, DifferentiableAt ℝ (fun y => S y j) x)
    (h : follows U S e F) (P : Poly n) (zero : ∀ x ∈ U, readout S P x = 0)
    (w : List (Fin 3)) : ∀ x ∈ U, readout S (word F w P) x = 0 := by
  induction w with
  | nil => exact zero
  | cons i w ih =>
    intro x hx
    have eq : readout S (word F w P) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => ih y hy)
    have hder := (polynomial_chain S (e i) (F i) x (hs x hx) (h x hx i) (word F w P)).2
    change readout S (mkDerivation ℝ (F i) (word F w P)) x = 0
    rw [← hder]
    simp [along,eq.fderiv_eq]

def bracket (u v : V → V) (x : V) := fderiv ℝ v x (u x) - fderiv ℝ u x (v x)

theorem commutes_on_scalar (u v : V → V) (f : V → ℝ) (x : V) (hf : ContDiffAt ℝ 2 f x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    along u (along v f) x - along v (along u f) x = fderiv ℝ f x (bracket u v x) := by
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have sym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (u x) (v x)
  unfold along bracket
  simp only [fderiv_clm_apply df hv,fderiv_clm_apply df hu,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [sym]
  abel

def defect (F : Fields n) (b : Fin 3 → Fin 3 → Fin 3 → Poly n) (i j : Fin 3) (l : Fin n) :
    Poly n := act F i (F j l) - act F j (F i l) - ∑ k, b i j k * F k l

/-- The actual Lie brackets and coordinate determining equations imply the
polynomial commutator defects on the real patch. -/
theorem defects_vanish (U : Set V) (op : IsOpen U) (S : V → Fin n → ℝ) (e : Fin 3 → V → V)
    (F : Fields n) (b : Fin 3 → Fin 3 → Fin 3 → Poly n)
    (hs : ∀ x ∈ U, ∀ l, ContDiffAt ℝ 2 (fun y => S y l) x)
    (he : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (e i) x) (h : follows U S e F)
    (hb : ∀ x ∈ U, ∀ i j, bracket (e i) (e j) x = ∑ k, readout S (b i j k) x • e k x)
    (x : V) (hx : x ∈ U) (i j : Fin 3) (l : Fin n) :
    readout S (defect F b i j l) x = 0 := by
  let f := fun y => S y l
  have eq (k : Fin 3) : along (e k) f =ᶠ[𝓝 x] readout S (F k l) :=
    Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => h y hy k l)
  have two (a k : Fin 3) : along (e a) (along (e k) f) x = readout S (act F a (F k l)) x := by
    have eqd := congrArg (fun L : V →L[ℝ] ℝ => L (e a x)) (eq k).fderiv_eq
    exact eqd.trans (polynomial_chain _ _ _ _ (fun m => (hs x hx m).differentiableAt (by norm_num))
      (h x hx a) (F k l)).2
  have comm := commutes_on_scalar (e i) (e j) f x (hs x hx l) (he x hx i) (he x hx j)
  rw [two,two,hb x hx] at comm
  simp only [map_sum,map_smul,smul_eq_mul] at comm
  change _ = ∑ k, readout S (b i j k) x * along (e k) f x at comm
  simp only [defect,readout,map_sub,map_sum,map_mul]
  apply sub_eq_zero.mpr
  simpa only [f, h x hx, readout] using comm

/-- Complexification at fixed real coefficients, with all differentiated
residuals and ordinary radical taken in the complex polynomial ring. -/
def reducedIdeal (F : Fields n) (R : Set (Poly n)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  (Ideal.span {Q | ∃ P ∈ R, ∃ w : List (Fin 3), Q = MvPolynomial.map Complex.ofRealHom (word F w P)}).radical

theorem complex_vanishing (U : Set V) (op : IsOpen U) (S : V → Fin n → ℝ) (e : Fin 3 → V → V)
    (F : Fields n) (hs : ∀ x ∈ U, ∀ j, DifferentiableAt ℝ (fun y => S y j) x)
    (h : follows U S e F) (R : Set (Poly n)) (seeds : ∀ P ∈ R, ∀ x ∈ U, readout S P x=0)
    (x : V) (hx : x ∈ U) (Q : MvPolynomial (Fin n) ℂ) (hQ : Q ∈ reducedIdeal F R) :
    eval (fun j => (S x j : ℂ)) Q = 0 := by
  let E := eval (fun j => (S x j : ℂ))
  have incl : Ideal.span {q | ∃ P ∈ R, ∃ w : List (Fin 3), q = MvPolynomial.map Complex.ofRealHom (word F w P)} ≤
      RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨P,hP,w,rfl⟩
    change eval (fun j => (S x j : ℂ)) (MvPolynomial.map Complex.ofRealHom _) = 0
    rw [MvPolynomial.eval_map]
    change eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ S x) (word F w P) = 0
    rw [← MvPolynomial.eval₂_comp]
    have hz := words_vanish U op S e F hs h P (seeds P hP) w x hx
    change eval (S x) _ = 0 at hz
    rw [hz,map_zero]
  obtain ⟨k,hk⟩ := hQ
  have eq : E (Q^k)=0 := incl hk
  rw [map_pow] at eq
  exact (pow_eq_zero eq)

/-- Membership of the complex zero set follows for every actual real state
obeying the determining equations, the bracket laws and the other seed rows
on an open patch. This argument applies at singular states as well. -/
theorem actual_state_mem (U : Set V) (op : IsOpen U) (S : V → Fin n → ℝ)
    (e : Fin 3 → V → V) (F : Fields n) (b : Fin 3 → Fin 3 → Fin 3 → Poly n)
    (hs : ∀ x ∈ U, ∀ l, ContDiffAt ℝ 2 (fun y => S y l) x)
    (he : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (e i) x) (h : follows U S e F)
    (hb : ∀ x ∈ U, ∀ i j, bracket (e i) (e j) x = ∑ k, readout S (b i j k) x • e k x)
    (R : Set (Poly n)) (seeds : ∀ P ∈ R, ∀ x ∈ U, readout S P x = 0)
    (x : V) (hx : x ∈ U) (Q : MvPolynomial (Fin n) ℂ)
    (hQ : Q ∈ reducedIdeal F (R ∪ {P | ∃ i j l, P = defect F b i j l})) :
    eval (fun j => (S x j : ℂ)) Q = 0 := by
  apply complex_vanishing U op S e F (fun y hy l => (hs y hy l).differentiableAt (by norm_num))
    h _ _ x hx Q hQ
  rintro P (hP | ⟨i,j,l,rfl⟩)
  · exact seeds P hP
  · exact fun y hy => defects_vanish U op S e F b hs he h hb y hy i j l

/-- The third-lift linear solve in Appendix G. An actual 54-vector solving
all 99 equations equals the pivot reconstruction, and every projected
compatibility row, including the 45 unused rows, vanishes. -/
theorem third_lift_residual (H : Matrix (Fin 99) (Fin 54) ℝ)
    (A : Matrix (Fin 54) (Fin 99) ℝ) (leftInv : A*H=1)
    (K : Fin 99 → ℝ) (W : Fin 54 → ℝ) (actual : H.mulVec W = K)
    (L : Matrix (Fin 45) (Fin 99) ℝ) :
    A.mulVec K = W ∧ L.mulVec (K - H.mulVec (A.mulVec K)) = 0 := by
  have eq : A.mulVec K = W := by rw [← actual,Matrix.mulVec_mulVec,leftInv,Matrix.one_mulVec]
  exact ⟨eq,by rw [eq,actual,sub_self,Matrix.mulVec_zero]⟩

end
end Ericksen.Compatibility
