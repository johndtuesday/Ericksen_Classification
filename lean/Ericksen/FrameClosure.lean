import Ericksen.FrameEvolution
import Ericksen.FrameGeometry

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility
open scoped ContDiff

private lemma row_add {n : ℕ} (A : Row n) (u v : Vec n) :
    row A (u+v) = row A u + row A v := by
  induction A with
  | nil => simp [row]
  | cons h t ih =>
    obtain ⟨j,w⟩ := h
    simp only [row,Pi.add_apply,smul_add,ih]
    abel

private lemma second_add (ρ : ℝ) (u v : Vec 18) :
    secondRows ρ (u+v) = secondRows ρ u + secondRows ρ v := by
  funext s
  unfold secondRows
  simp only [Pi.add_apply]
  change row _ ((fun j => u _) + (fun j => v _)) - row _ ((fun j => u _) + (fun j => v _)) = _
  rw [row_add,row_add]
  abel

private lemma eval_second {m : ℕ} (v : Vec m) (ρ : ℝ) (E : Fin 18 → Poly m) (s : Fin 27) :
    eval v (secondRows ρ E s) = secondRows ρ (fun j => eval v (E j)) s := by
  simp only [secondRows,map_sub,eval_row]

private lemma eval_third {m : ℕ} (v : Vec m) (ρ : ℝ) (W : Fin 54 → Poly m) (s : Fin 99) :
    eval v (thirdRows ρ W s) = thirdRows ρ (fun j => eval v (W j)) s := by
  induction s using @Fin.addCases 81 18
  · simp [thirdRows,eval_second]
  · simp [thirdRows]

/-- R−TT⁺R and K−HH⁺K before selecting complementary rows. All 27 and
99 components are included. Pivot components vanish as well. -/
def lowerDebt (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 27) : Poly 17 :=
  rename into17 (Rpoly d r s -
    secondRows (ratio d) (fun k => row (tRight (ratio d) k) (Rpoly d r)) s)
def thirdDebt (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 99) : Poly 17 :=
  Kpoly d r s - thirdRows (ratio d) (thirdSolve (ratio d) (Kpoly d r)) s

variable {U : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3} {r : Fin 21 → Poly 9}

theorem debts_vanish (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) :
    (∀ s, eval (state17 e x y) (lowerDebt d r s) = 0) ∧
    (∀ s, eval (state17 e x y) (thirdDebt d r s) = 0) := by
  let E := jet e (qValue e x) y
  let W := jet e (jet e (qValue e x)) y
  let ρ := ratio d
  obtain ⟨hn,hg⟩ := ratio_units a.spec
  have rec := second_recovery ρ hn hg E
  have eq := congrArg (secondRows ρ) rec
  change secondRows ρ ((fun j => row (tRight ρ j) (secondRows ρ E)) +
    (fun j => row (zRow ρ j) (fun k => E (tSlot k)))) = secondRows ρ E at eq
  rw [second_add,second_kernel,add_zero] at eq
  have he : secondRows ρ E = _ := second_equations a hy
  have hw : thirdRows ρ W = _ := third_equations a hy
  constructor
  · intro s
    simp only [lowerDebt,eval_rename,state17,Function.comp_def,into17,Fin.append_left,
      map_sub,eval_second,eval_row,sub_eq_zero]
    exact (congrFun (by rwa [he] at eq : secondRows ρ (fun j => row (tRight ρ j)
      (fun k => eval (state15 e x y) (Rpoly d r k))) =
        fun k => eval (state15 e x y) (Rpoly d r k)) s).symm
  · intro s
    simp only [thirdDebt,map_sub,sub_eq_zero,eval_third,thirdSolve,eval_row]
    have inv := third_recovery ρ hn hg W
    rw [hw] at inv
    exact (congrFun hw s).symm.trans (congrFun (congrArg (thirdRows ρ) inv.symm) s)

def bracketPoly (i j k : Fin 3) : Poly 17 := rename into17 (rename into15 (coeff X i j k))
def seeds (d : Vec 3) (r : Fin 21 → Poly 9) : Set (Poly 17) :=
  Set.range (lowerDebt d r) ∪ Set.range (thirdDebt d r)

private lemma coeff_at (i j k : Fin 3) (y : V) :
    eval (state17 e x y) (bracketPoly i j k) = coeff (x y) i j k := by
  fin_cases i <;> fin_cases j <;> simp [bracketPoly,eval_rename,coeff,state17,state15,
    Function.comp_def,into15,into17]

private lemma brackets_all (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) (i j : Fin 3) :
    bracket (e i) (e j) y = ∑ k, coeff (x y) i j k • e k y := by
  have neg (u v : V → V) : bracket u v y = -bracket v u y := by simp [bracket]
  have pos (p : Fin 3) := a.brackets y hy p
  have rev (p : Fin 3) : bracket (e (hi p)) (e (lo p)) y =
      ∑ k, (-x y (idx p k)) • e k y := by
    rw [neg _ _,pos]
    simp [Finset.sum_neg_distrib]
  fin_cases i <;> fin_cases j
  · simp [coeff,bracket]
  · exact pos 0
  · exact pos 1
  · exact rev 0
  · simp [coeff,bracket]
  · exact pos 2
  · exact rev 1
  · exact rev 2
  · simp [coeff,bracket]

/-- On any smooth patch satisfying the actual 21 initial equations, the
reconstructed 17 readings satisfy the full complex compatibility ideal,
including every ambient prolongation, at each point. -/
theorem complex_compatibility (a : FirstSystem U e x d r)
    (hs : ∀ y ∈ U, ∀ j, ContDiffAt ℝ 2 (fun z => state17 e x z j) y)
    {y : V} (hy : y ∈ U) (Q : MvPolynomial (Fin 17) ℂ)
    (hQ : Q ∈ reducedIdeal (circuit d r)
      (seeds d r ∪ {P | ∃ i j l, P = defect (circuit d r) bracketPoly i j l})) :
    eval (fun j => (state17 e x y j : ℂ)) Q = 0 := by
  apply actual_state_mem U a.op (state17 e x) e _ bracketPoly hs a.de (state_follows a)
    _ _ _ y hy Q hQ
  · intro z hz i j
    simpa only [readout,coeff_at] using brackets_all a hz i j
  · rintro P (⟨s,rfl⟩ | ⟨s,rfl⟩) z hz
    · exact (debts_vanish a hz).1 s
    · exact (debts_vanish a hz).2 s

lemma jet_smooth {n : ℕ} (f : V → Vec n) (z : V)
    (hs : ∀ j, ContDiffAt ℝ ∞ (fun y => f y j) z)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) z) (k : Fin (3*n)) :
    ContDiffAt ℝ ∞ (fun y => jet e f y k) z := by
  exact ((hs (unpack k).2).fderiv_right (m := ∞) (by simp)).clm_apply (he (unpack k).1)

/-- Specialization to the 21 Jacobi, curvature and force equations of Appendix G.
Every auxiliary coordinate is a derivative of the supplied bracket readings. -/
theorem geometric_compatibility (op : IsOpen U) (spec : Spectrum d)
    (hx : ∀ z ∈ U, ∀ j, ContDiffAt ℝ ∞ (fun y => x y j) z)
    (he : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (e i) z)
    (hb : ∀ z ∈ U, ∀ p, bracket (e (lo p)) (e (hi p)) z = ∑ k, x z (idx p k) • e k z)
    (raw : ∀ z ∈ U, principal d (jet e x z) = fun j => eval (x z) (geometricRhs d j))
    {y : V} (hy : y ∈ U) (Q : MvPolynomial (Fin 17) ℂ)
    (hQ : Q ∈ reducedIdeal (circuit d (geometricRhs d))
      (seeds d (geometricRhs d) ∪ {P | ∃ i j l, P = defect (circuit d (geometricRhs d)) bracketPoly i j l})) :
    eval (fun j => (state17 e x y j : ℂ)) Q = 0 := by
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have qsm (z) (hz : z ∈ U) (j) : ContDiffAt ℝ ∞ (fun t => qValue e x t j) z :=
    jet_smooth x z (hx z hz) (he z hz) (qSlot j)
  have tsm (z) (hz : z ∈ U) (j) : ContDiffAt ℝ ∞ (fun t => tauValue e x t j) z :=
    jet_smooth (qValue e x) z (qsm z hz) (he z hz) (tSlot j)
  have a : FirstSystem U e x d (geometricRhs d) := ⟨op,spec,
    fun z hz j => (hx z hz j).of_le le2,fun z hz j => (qsm z hz j).of_le le2,
    fun z hz i => (he z hz i).differentiableAt (by simp),hb,
    fun z hz => (principal_eq d spec _).symm.trans (raw z hz)⟩
  apply complex_compatibility a _ hy Q hQ
  intro z hz j
  induction j using @Fin.addCases 15 2
  · rename_i l
    induction l using @Fin.addCases 9 6
    · rename_i k; simpa [state17,state15] using (hx z hz k).of_le le2
    · rename_i k; simpa [state17,state15] using (qsm z hz k).of_le le2
  · rename_i k; simpa [state17] using (tsm z hz k).of_le le2

end
end Ericksen.Frame
