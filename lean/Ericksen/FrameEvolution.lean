import Ericksen.FrameRecovery
import Ericksen.FrameCalculus

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility

/-- Direction-major readings of an actual Cartesian derivative. -/
def jet {n : ℕ} (e : Fin 3 → V → V) (f : V → Vec n) (z : V) (s : Fin (3*n)) :=
  let ij := unpack (m := 3) (n := n) s
  along (e ij.1) (fun y => f y ij.2) z

@[simp] theorem jet_idx {n : ℕ} (e : Fin 3 → V → V) (f : V → Vec n) (z : V)
    (i : Fin 3) (j : Fin n) :
    jet e f z (idx i j) = along (e i) (fun y => f y j) z := by simp [jet]

def qValue (e : Fin 3 → V → V) (x : V → Vec 9) (y : V) (j : Fin 6) := jet e x y (qSlot j)
def tauValue (e : Fin 3 → V → V) (x : V → Vec 9) (y : V) (j : Fin 2) :=
  jet e (qValue e x) y (tSlot j)
def state15 (e : Fin 3 → V → V) (x : V → Vec 9) (y : V) := Fin.append (x y) (qValue e x y)
def state17 (e : Fin 3 → V → V) (x : V → Vec 9) (y : V) :=
  Fin.append (state15 e x y) (tauValue e x y)

abbrev into15 (j : Fin 9) : Fin 15 := Fin.castAdd 6 j
abbrev into17 (j : Fin 15) : Fin 17 := Fin.castAdd 2 j
abbrev qIndex (j : Fin 6) : Fin 15 := Fin.natAdd 9 j
abbrev tIndex (j : Fin 2) : Fin 17 := Fin.natAdd 15 j

def firstPart (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 27) := row (aRight d s) r
def Ypoly (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 27) : Poly 15 :=
  rename into15 (firstPart d r s) + row (nRow (ratio d) s) (fun j => X (qIndex j))

/-- Express the actual bracket on the nine x coordinates after first reconstruction. -/
def Rpoly (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 27) : Poly 15 :=
  let pk := unpack (m := 3) (n := 9) s
  let i := lo pk.1
  let j := hi pk.1
  let D := fun (a b : Fin 3) => push into15 (firstPart d r (idx b pk.2)) (fun k => Ypoly d r (idx a k))
  D i j - D j i - ∑ m : Fin 3, X (into15 (idx pk.1 m : Fin 9)) * Ypoly d r (idx m pk.2)

def Epoly (d : Vec 3) (r : Fin 21 → Poly 9) (s : Fin 18) : Poly 17 :=
  rename into17 (row (tRight (ratio d) s) (Rpoly d r)) +
    row (zRow (ratio d) s) (fun l => X (tIndex l))

def lowField (d : Vec 3) (r : Fin 21 → Poly 9) (i : Fin 3) : Fin 15 → Poly 17 :=
  Fin.append (fun j : Fin 9 => rename into17 (Ypoly d r (idx i j))) (fun j : Fin 6 => Epoly d r (idx i j))

def Kpoly (d : Vec 3) (r : Fin 21 → Poly 9) : Fin 99 → Poly 17 :=
  Fin.append (fun a : Fin 81 =>
    let ij := unpack (m := 3) (n := 27) a
    push into17 (Rpoly d r ij.2) (lowField d r ij.1))
    (fun a : Fin 18 =>
      let pj := unpack (m := 3) (n := 6) a
      ∑ m : Fin 3, X (into17 (into15 (idx pj.1 m : Fin 9))) * Epoly d r (idx m pj.2))

def circuit (d : Vec 3) (r : Fin 21 → Poly 9) (i : Fin 3) : Fin 17 → Poly 17 :=
  Fin.append (lowField d r i) (fun j => thirdSolve (ratio d) (Kpoly d r) (idx i (tSlot j)))

/-- Data on a real patch before either prolongation. The x entries are the
actual three ordered Lie brackets. The 21 first equations have no higher slots. -/
structure FirstSystem (U : Set V) (e : Fin 3 → V → V) (x : V → Vec 9)
    (d : Vec 3) (r : Fin 21 → Poly 9) : Prop where
  op : IsOpen U
  spec : Spectrum d
  dx : ∀ y ∈ U, ∀ j, ContDiffAt ℝ 2 (fun z => x z j) y
  dq : ∀ y ∈ U, ∀ j, ContDiffAt ℝ 2 (fun z => qValue e x z j) y
  de : ∀ y ∈ U, ∀ i, DifferentiableAt ℝ (e i) y
  brackets : ∀ y ∈ U, ∀ p, bracket (e (lo p)) (e (hi p)) y = ∑ m, x y (idx p m) • e m y
  rows : ∀ y ∈ U, firstRows d (jet e x y) = fun s => eval (x y) (r s)

variable {U : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3} {r : Fin 21 → Poly 9}

theorem first_evolution (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) (s : Fin 27) :
    jet e x y s = eval (state15 e x y) (Ypoly d r s) := by
  have h := congrFun (first_recovery d a.spec (jet e x y)) s
  rw [a.rows y hy] at h
  symm
  simpa [Ypoly,firstPart,firstSolve,eval_rename,eval_row,state15,Function.comp_def,
    into15,qIndex,Fin.append_left,Fin.append_right,qValue] using h

private lemma congr_along {f g : V → ℝ} {y : V} (eq : f =ᶠ[𝓝 y] g) (b : V → V) :
    along b f y = along b g y := congrArg (fun L : V →L[ℝ] ℝ => L (b y)) eq.fderiv_eq

theorem second_equations (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) :
    secondRows (ratio d) (jet e (qValue e x) y) = fun s => eval (state15 e x y) (Rpoly d r s) := by
  funext s
  obtain ⟨⟨p,k⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 9)).surjective s
  change secondRows _ _ (idx p k) = eval _ (Rpoly _ _ (idx p k))
  have dir (i j : Fin 3) :
      along (e i) (along (e j) (fun z => x z k)) y =
      eval (state15 e x y) (push into15 (firstPart d r (idx j k)) (fun l => Ypoly d r (idx i l))) +
      row (nRow (ratio d) (idx j k)) (fun l => jet e (qValue e x) y (idx i l)) := by
    let P := firstPart d r (idx j k)
    let N := nRow (ratio d) (idx j k)
    have rep : along (e j) (fun z => x z k) =ᶠ[𝓝 y] fun z =>
        readout x P z + row N (qValue e x z) := by
      filter_upwards [a.op.mem_nhds hy] with z hz
      simpa [Ypoly,P,N,readout,eval_row,eval_rename,state15,Function.comp_def,
        into15,qIndex,Fin.append_left,Fin.append_right] using first_evolution a hz (idx j k)
    have dp := push_chain into15 x (state15 e x y) y (e i) (by funext l; simp [state15,into15])
      (fun l => (a.dx y hy l).differentiableAt (by norm_num)) (fun l => Ypoly d r (idx i l))
      (fun l => by simpa using first_evolution a hy (idx i l)) P
    have dn := row_deriv N (qValue e x) y (e i) (fun l => (a.dq y hy l).differentiableAt (by norm_num))
    rw [congr_along rep,along,fderiv_add dp.1 dn.1,ContinuousLinearMap.add_apply]
    exact congrArg₂ (· + ·) dp.2 (by simpa using dn.2)
  have h := frame_comm e (fun z => x z k) y (lo p) (hi p) _ (a.brackets y hy p)
    (a.dx y hy k) (a.de y hy _) (a.de y hy _)
  rw [dir,dir] at h
  have ev (i : Fin 3) : along (e i) (fun z => x z k) y = eval _ (Ypoly d r (idx i k)) :=
    (jet_idx e x y i k).symm.trans (first_evolution a hy _)
  simp only [ev] at h
  simp [secondRows,Rpoly,unpack_idx,map_sum,state15,into15,Fin.append_left] at h ⊢
  linarith only [h]

theorem second_evolution (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) (s : Fin 18) :
    jet e (qValue e x) y s = eval (state17 e x y) (Epoly d r s) := by
  obtain ⟨hn,hg⟩ := ratio_units a.spec
  have h := congrFun (second_recovery _ hn hg (jet e (qValue e x) y)) s
  rw [second_equations a hy] at h
  symm
  simpa [secondSolve,Epoly,eval_rename,eval_row,state17,tIndex,into17,Function.comp_def,
    Fin.append_left,Fin.append_right,tauValue] using h

private lemma low_evolution (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) (i : Fin 3) (j : Fin 15) :
    along (e i) (fun z => state15 e x z j) y = eval (state17 e x y) (lowField d r i j) := by
  induction j using @Fin.addCases 9 6
  · rename_i l
    simpa [state15,state17,lowField,eval_rename,Function.comp_def,into17] using
      first_evolution a hy (idx i l)
  · rename_i l
    simpa [state15,lowField] using second_evolution a hy (idx i l)

private lemma second_row_deriv (ρ : ℝ) (f : V → Vec 18) (u : V → V) (y : V)
    (df : ∀ l, DifferentiableAt ℝ (fun z => f z l) y) (s : Fin 27) :
    along u (fun z => secondRows ρ (f z) s) y =
      secondRows ρ (fun l => along u (fun z => f z l) y) s := by
  let p := (unpack (m := 3) (n := 9) s).1
  let k := (unpack (m := 3) (n := 9) s).2
  have part (i j : Fin 3) := row_deriv (nRow ρ (idx i k)) (fun z l => f z (idx j l)) y u
    (fun l => df (idx j l))
  have h := part (lo p) (hi p)
  have g := part (hi p) (lo p)
  unfold secondRows along
  rw [fderiv_sub h.1 g.1,ContinuousLinearMap.sub_apply]
  exact congrArg₂ (· - ·) h.2 g.2

/-- Differentiate all 27 actual second equations along each of the three
fields, and use the scalar commutator on q for the final 18 rows. -/
theorem third_equations (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) :
    thirdRows (ratio d) (jet e (jet e (qValue e x)) y) =
      fun s => eval (state17 e x y) (Kpoly d r s) := by
  funext s
  induction s using @Fin.addCases 81 18
  · rename_i b
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 27)).surjective b
    let S := state15 e x
    have hs (l : Fin 15) : DifferentiableAt ℝ (fun z => S z l) y := by
      induction l using @Fin.addCases 9 6
      · rename_i k
        simpa [S,state15] using (a.dx y hy k).differentiableAt (by norm_num)
      · rename_i k
        simpa [S,state15] using (a.dq y hy k).differentiableAt (by norm_num)
    have h := (push_chain into17 S (state17 e x y) y (e i) (by funext k; simp [state17,into17,S])
      hs (lowField d r i) (low_evolution a hy i) (Rpoly d r j)).2
    have eq : (fun z => secondRows (ratio d) (jet e (qValue e x) z) j) =ᶠ[𝓝 y] readout S (Rpoly d r j) :=
      Filter.mem_of_superset (a.op.mem_nhds hy) (fun z hz => congrFun (second_equations a hz) j)
    have df (l : Fin 18) : DifferentiableAt ℝ (fun z => jet e (qValue e x) z l) y := by
      obtain ⟨⟨k,m⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 6)).surjective l
      have hd := ((a.dq y hy m).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
      change DifferentiableAt ℝ (fun z => jet e (qValue e x) z (idx k m)) y
      simp only [jet_idx,along]
      exact hd.clm_apply (a.de y hy k)
    have sol := (second_row_deriv _ _ _ _ df j).symm.trans ((congr_along eq (e i)).trans h)
    simpa [thirdRows,Kpoly,unpack,Fin.append_left,jet_idx] using sol
  · rename_i b
    obtain ⟨⟨p,k⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 6)).surjective b
    have h := frame_comm e (fun z => qValue e x z k) y (lo p) (hi p) _
      (a.brackets y hy p) (a.dq y hy k) (a.de y hy _) (a.de y hy _)
    have ev (i : Fin 3) : along (e i) (fun z => qValue e x z k) y =
        eval (state17 e x y) (Epoly d r (idx i k)) := by simpa using second_evolution a hy (idx i k)
    simp only [ev] at h
    simpa [thirdRows,Kpoly,unpack,state17,state15,into15,into17,map_sum] using h

/-- All 17 coordinate evolution equations, with τ literally read at 12 and 16. -/
theorem state_follows (a : FirstSystem U e x d r) :
    follows U (state17 e x) e (circuit d r) := by
  intro y hy i k
  induction k using @Fin.addCases 15 2
  · rename_i l
    simpa [state17,circuit,readout] using low_evolution a hy i l
  · rename_i j
    obtain ⟨hn,hg⟩ := ratio_units a.spec
    have h := congrFun (third_recovery _ hn hg (jet e (jet e (qValue e x)) y)) (idx i (tSlot j))
    rw [third_equations a hy] at h
    simpa [circuit,state17,readout,thirdSolve,eval_row,tauValue] using h.symm

end
end Ericksen.Frame
