import Ericksen.PhaseSymbol

namespace Ericksen.Phase
open Matrix Filter Topology
noncomputable section

def inverseForm (S : Sym) : Sym := ![S 2/discr S,-S 1/discr S,S 0/discr S]

def horizontal (N K : Sym) (d V : ℝ) (b : P) : Sym :=
  ![N 0-d*K 0+V*b 0^2, N 1-d*K 1+V*b 0*b 1, N 2-d*K 2+V*b 1^2]

/-- The relative three-metric h−d g in the source horizontal splitting. -/
def relativeBlock (A : Sym) (b : P) (U V d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0,A 1,V*b 0; A 1,A 2,V*b 1; V*b 0,V*b 1,V-d*U]

theorem inverseForm_left (A : Sym) (hA : discr A ≠ 0) :
    Matrix.of (symRows (inverseForm A)) * Matrix.of (symRows A) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symRows,inverseForm,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;>
    field_simp [hA] <;> (try unfold discr) <;> ring

/-- An exact eigenvalue and an invertible horizontal block imply the scalar
Schur identity, even with a nonzero relative connection. -/
theorem schur_identity (A : Sym) (b : P) (U V d : ℝ)
    (sing : (relativeBlock A b U V d).det = 0) (inv : discr A ≠ 0) :
    V-d*U = V^2*quad (inverseForm A) b := by
  simp [relativeBlock,Matrix.det_fin_three] at sing
  simp [quad,inverseForm]
  field_simp [inv]; unfold discr; linear_combination sing

private lemma tendsto_inverse_quad {A : ℕ → Sym} {x : ℕ → P} {B : Sym} {y : P}
    (hA : Tendsto A atTop (𝓝 B)) (hx : Tendsto x atTop (𝓝 y)) (inv : discr B ≠ 0) :
    Tendsto (fun n => quad (inverseForm (A n)) (x n)) atTop (𝓝 (quad (inverseForm B) y)) := by
  have ac := tendsto_pi_nhds.mp hA
  have xc := tendsto_pi_nhds.mp hx
  have det : Tendsto (fun n => discr (A n)) atTop (𝓝 (discr B)) :=
    ((ac 0).mul (ac 2)).sub ((ac 1).pow 2)
  unfold quad; simp only [inverseForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.cons_val_fin_one]
  exact (((ac 2).div det inv |>.mul ((xc 0).pow 2)).add ((((ac 1).neg.div det inv).const_mul 2 |>.mul (xc 0)).mul (xc 1))).add
    (((ac 0).div det inv).mul ((xc 1).pow 2))

/-- Pointwise normalized Schur limit at a fixed logarithmic radius. The
nonsingularity is required only of the limiting transverse block. -/
theorem schur_limit (A : ℕ → Sym) (b : ℕ → P) (U V m : ℕ → ℝ) (d l s : ℝ)
    (G : Sym) (y : P) (inv : discr G ≠ 0) (hm : ∀ᶠ n in atTop, m n ≠ 0)
    (eig : ∀ᶠ n in atTop, (relativeBlock (A n) (b n) (U n) (V n) d).det=0)
    (hA : Tendsto A atTop (𝓝 (Real.exp (2*l) • G)))
    (hb : Tendsto (fun n => (m n)⁻¹ • b n) atTop (𝓝 y))
    (hV : Tendsto V atTop (𝓝 s)) :
    Tendsto (fun n => (V n-d*U n)/m n^2) atTop
      (𝓝 (Real.exp (-(2*l)) * (s^2*quad (inverseForm G) y))) := by
  let t := Real.exp (2*l)
  have tn : t ≠ 0 := Real.exp_ne_zero _
  have ds : discr (t • G) = t^2 * discr G := by simp [discr]; ring
  have non := ds.trans_ne (mul_ne_zero (pow_ne_zero _ tn) inv)
  have ac := tendsto_pi_nhds.mp hA
  have dc : Tendsto (fun n => discr (A n)) atTop (𝓝 (discr (t • G))) :=
    ((ac 0).mul (ac 2)).sub ((ac 1).pow 2)
  have lim := (hV.pow 2).mul (tendsto_inverse_quad hA hb non)
  have eq : (fun n => (V n-d*U n)/m n^2) =ᶠ[atTop]
      fun n => V n^2*quad (inverseForm (A n)) ((m n)⁻¹ • b n) := by
    filter_upwards [eig,hm,dc.eventually_ne non] with n h mpos adet
    rw [schur_identity _ _ _ _ _ h adet]; simp [quad]; field_simp; ring
  apply (tendsto_congr' eq).mpr
  convert lim using 2
  rw [Real.exp_neg]
  change t⁻¹ * (s^2*quad (inverseForm G) y) = s^2*quad (inverseForm (t • G)) y
  simp [quad,inverseForm,ds]; field_simp; ring

theorem inverse_discr (A : Sym) (h : discr A ≠ 0) : discr (inverseForm A) = (discr A)⁻¹ := by
  simp [inverseForm,discr]; field_simp [discr] at h ⊢; ring

/-- For the relative transverse generalized eigenvalues, a nonzero null
direction of the inverse pencil places the axial squared stretch strictly between them. -/
theorem middle_of_null (N K : Sym) (lo hi d : ℝ) (x : P)
    (ordered : lo ≤ hi) (positive : 0 < discr K)
    (roots : ∀ s : ℝ, discr (N-s • K) = discr K * ((lo-s)*(hi-s)))
    (inv : discr (N-d • K) ≠ 0) (nonzero : x ≠ 0)
    (null : quad (inverseForm (N-d • K)) x=0) : lo < d ∧ d < hi := by
  have e := inverse_discr (N-d • K) inv
  have neg := indefinite_of_null _ x nonzero (e.trans_ne (inv_ne_zero inv)) null
  rw [e,inv_lt_zero,roots] at neg
  have product : (lo-d)*(hi-d)<0 := lt_of_not_ge (fun ge => (not_le_of_gt neg) (mul_nonneg positive.le ge))
  rcases mul_neg_iff.mp product with h | h
  · exfalso; linarith [h.1,h.2]
  · constructor <;> linarith [h.1,h.2]

end
end Ericksen.Phase
