import Ericksen.QuotientPhase

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local
noncomputable section

abbrev State := P × ℝ
abbrev Row := Fin 4 → ℝ

/-- Coefficients of an affine scalar function on the augmented state (b₀,b₁,v). -/
def evaluate (r : Row) (s : State) := r 0*s.1 0+r 1*s.1 1+r 2*s.2+r 3

structure SplitRows where
  coeff : Fin 2 → Fin 2 → Fin 3 → P → ℝ
  H : P → Sym

def SplitRows.row (T : SplitRows) (i j : Fin 2) (z : P) : Row :=
  ![T.coeff i j 0 z,T.coeff i j 1 z,symRows (T.H z) i j,T.coeff i j 2 z]

def SplitRows.drow (T : SplitRows) (k i j : Fin 2) (z : P) : Row :=
  fun a => partial₂ k (fun x => T.row i j x a) z

/-- Right side after commuting the two derivatives of component j, with all
derivatives of b replaced using the split equations. -/
def SplitRows.rhs (T : SplitRows) (j : Fin 2) (z : P) : Row :=
  T.drow 1 0 j z - T.drow 0 1 j z +
    T.coeff 0 j 0 z • T.row 1 0 z + T.coeff 0 j 1 z • T.row 1 1 z -
    T.coeff 1 j 0 z • T.row 0 0 z - T.coeff 1 j 1 z • T.row 0 1 z

def SplitRows.vrow (T : SplitRows) (i : Fin 2) (z : P) : Row :=
  let h := T.H z
  (discr h)⁻¹ • (![h 0 • T.rhs 1 z - h 1 • T.rhs 0 z,
    h 1 • T.rhs 1 z - h 2 • T.rhs 0 z] i)

/-- The three augmented equations in an arbitrary fixed direction. -/
def SplitRows.rows (T : SplitRows) (u z : P) (j : Fin 3) : Row :=
  u 0 • ![T.row 0 0 z,T.row 0 1 z,T.vrow 0 z] j +
  u 1 • ![T.row 1 0 z,T.row 1 1 z,T.vrow 1 z] j

def rowLinear (r : Row) : State →L[ℝ] ℝ :=
  r 0 • (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ P ℝ) +
  r 1 • (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ P ℝ) +
  r 2 • ContinuousLinearMap.snd ℝ P ℝ

def SplitRows.linear (T : SplitRows) (u z : P) : State →L[ℝ] State :=
  (ContinuousLinearMap.pi (fun i : Fin 2 => rowLinear (T.rows u z i.castSucc))).prod (rowLinear (T.rows u z 2))

def SplitRows.force (T : SplitRows) (u z : P) : State :=
  (fun i : Fin 2 => T.rows u z i.castSucc 3,T.rows u z 2 3)

private lemma ev_add (a b : Row) (s : State) : evaluate (a+b) s=evaluate a s+evaluate b s := by simp [evaluate]; ring
private lemma ev_sub (a b : Row) (s : State) : evaluate (a-b) s=evaluate a s-evaluate b s := by simp [evaluate]; ring
private lemma ev_smul (t : ℝ) (a : Row) (s : State) : evaluate (t • a) s=t*evaluate a s := by simp [evaluate]; ring

private lemma symm (b : P → P) {z : P} (sb : ContDiffAt ℝ 2 b z) (j : Fin 2) :
    partial₂ 0 (fun x => phaseJac b x 1 j) z=partial₂ 1 (fun x => phaseJac b x 0 j) z := by
  let f := fun x => b x j
  have sf := contDiffAt_pi.mp sb j
  have dd := (sf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have comm := sf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (basisVector 0) (basisVector 1)
  simpa [phaseJac,partial₂,fderiv_clm_apply dd (differentiableAt_const _)] using comm

/-- The two variable-coefficient rows for the free scalar are computed from
the original Jacobian equations at a real germ. -/
theorem split_gradient (T : SplitRows) (b : P → P) (v : P → ℝ) (z : P)
    (sb : ContDiffAt ℝ 2 b z) (dv : DifferentiableAt ℝ v z)
    (dr : ∀ i j a, DifferentiableAt ℝ (fun x => T.row i j x a) z)
    (inv : discr (T.H z) ≠ 0)
    (measured : ∀ᶠ x in 𝓝 z, ∀ i j, phaseJac b x i j = evaluate (T.row i j x) (b x,v x)) :
    ∀ i, partial₂ i v z=evaluate (T.vrow i z) (b z,v z) := by
  let s : State := (b z,v z)
  have df (i) := (contDiffAt_pi.mp sb i).differentiableAt (by norm_num)
  have deriv (k i j : Fin 2) : partial₂ k (fun x => phaseJac b x i j) z =
      evaluate (T.drow k i j z) s + T.coeff i j 0 z*phaseJac b z k 0 +
      T.coeff i j 1 z*phaseJac b z k 1 + symRows (T.H z) i j*partial₂ k v z := by
    have eq : (fun x => phaseJac b x i j) =ᶠ[𝓝 z] fun x => evaluate (T.row i j x) (b x,v x) :=
      measured.mono (fun x hx => hx i j)
    unfold partial₂
    rw [eq.fderiv_eq]
    simp only [evaluate]
    rw [fderiv_add ((((dr i j 0).mul (df 0)).add ((dr i j 1).mul (df 1))).add ((dr i j 2).mul dv)) (dr i j 3),
      fderiv_add (((dr i j 0).mul (df 0)).add ((dr i j 1).mul (df 1))) ((dr i j 2).mul dv),
      fderiv_add ((dr i j 0).mul (df 0)) ((dr i j 1).mul (df 1)),
      fderiv_mul (dr i j 0) (df 0),fderiv_mul (dr i j 1) (df 1),fderiv_mul (dr i j 2) dv]
    simp [SplitRows.drow,phaseJac,partial₂,s,SplitRows.row]; ring
  have commuting (j : Fin 2) :
      symRows (T.H z) 1 j*partial₂ 0 v z-symRows (T.H z) 0 j*partial₂ 1 v z =
        evaluate (T.rhs j z) s := by
    have eq := symm b sb j
    rw [deriv,deriv] at eq
    simp only [measured.self_of_nhds] at eq
    simp only [SplitRows.rhs,ev_add,ev_sub,ev_smul,s]
    dsimp [s] at eq; linarith
  have sol := solve_phase_gradient (T.H z) (fun i => partial₂ i v z) (fun j => evaluate (T.rhs j z) s) inv commuting
  intro i; have e := congrFun sol i
  fin_cases i <;> simpa [SplitRows.vrow,ev_smul,ev_sub,div_eq_inv_mul,s] using e

private lemma directional (g : P → ℝ) (u z : P) :
    dir u g z = u 0*partial₂ 0 g z+u 1*partial₂ 1 g z := by
  have eq : u=u 0 • basisVector 0 + u 1 • basisVector 1 := by funext i; fin_cases i <;> simp [basisVector]
  change fderiv ℝ g z u=_
  conv_lhs => rw [eq,map_add,map_smul,map_smul]
  rfl

/-- Explicit affine first-order system on both phase components and the free
scalar. Every coefficient involves only split rows, their first derivatives
and the inverse of the nonzero symbol determinant. -/
theorem split_prolongation (T : SplitRows) (b : P → P) (v : P → ℝ) (z : P)
    (sb : ContDiffAt ℝ 2 b z) (dv : DifferentiableAt ℝ v z)
    (dr : ∀ i j a, DifferentiableAt ℝ (fun x => T.row i j x a) z)
    (inv : discr (T.H z) ≠ 0)
    (measured : ∀ᶠ x in 𝓝 z, ∀ i j, phaseJac b x i j = evaluate (T.row i j x) (b x,v x)) (u : P) :
    dir u (fun x => (b x,v x)) z = T.linear u z (b z,v z)+T.force u z := by
  have vg := split_gradient T b v z sb dv dr inv measured
  have db := sb.differentiableAt (by norm_num)
  have deriv := DFunLike.congr_fun (db.hasFDerivAt.prodMk dv.hasFDerivAt).fderiv u
  change fderiv ℝ (fun x => (b x,v x)) z u=_
  rw [deriv]
  have value (r : Row) : rowLinear r (b z,v z)+r 3=evaluate r (b z,v z) := by
    simp [rowLinear,evaluate]
  apply Prod.ext
  · funext j
    change fderiv ℝ b z u j = rowLinear (T.rows u z j.castSucc) (b z,v z)+T.rows u z j.castSucc 3
    rw [value]
    have component := DFunLike.congr_fun ((hasFDerivAt_pi'.mp db.hasFDerivAt j).fderiv) u
    change dir u (fun x => b x j) z = fderiv ℝ b z u j at component
    rw [← component,directional]
    change u 0*phaseJac b z 0 j+u 1*phaseJac b z 1 j=_
    rw [measured.self_of_nhds 0 j,measured.self_of_nhds 1 j]
    fin_cases j <;> simp [SplitRows.rows,ev_add,ev_smul]
  · change dir u v z=rowLinear (T.rows u z 2) (b z,v z)+T.rows u z 2 3
    rw [value,directional,vg,vg]; simp [SplitRows.rows,ev_add,ev_smul]

/-- The actual unnormalized curl and divergence readings yield split rows for
the normalized phase by a fixed explicit right inverse, linear in the source terms. -/
def measuredRows (a c : P → Sym) (l k : P → P) (source : P → Sym) (m : ℝ) : SplitRows where
  coeff i j h z := ![particular (a z) (c z) 0 (-l z 0) (-k z 0) i j,
    particular (a z) (c z) 0 (-l z 1) (-k z 1) i j,
    particular (a z) (c z) (m⁻¹*source z 0) (m⁻¹*source z 1) (m⁻¹*source z 2) i j] h
  H z := normal (a z) (c z)

private lemma particular_superpose (a c : Sym) (s t r : ℝ) (l k x : P) (i j : Fin 2) :
    particular a c s (t-(l 0*x 0+l 1*x 1)) (r-(k 0*x 0+k 1*x 1)) i j =
    particular a c 0 (-l 0) (-k 0) i j*x 0 + particular a c 0 (-l 1) (-k 1) i j*x 1 + particular a c s t r i j := by
  fin_cases i <;> fin_cases j <;> simp [particular,div_eq_mul_inv] <;> ring

theorem measured_split (a c : P → Sym) (l k : P → P) (src : P → Sym) (m : ℝ) (b : P → P)
    (z : P) (db : DifferentiableAt ℝ b z) (indep : independent (a z) (c z))
    (cr : curl (phaseJac b z)=src z 0)
    (d₀ : contraction (a z) (phaseJac b z)=src z 1-(l z 0*b z 0+l z 1*b z 1))
    (d₁ : contraction (c z) (phaseJac b z)=src z 2-(k z 0*b z 0+k z 1*b z 1)) :
    let f := fun y => m⁻¹ • b y
    let v := freePart (a z) (c z) (phaseJac f z)
    ∀ i j, phaseJac f z i j=evaluate ((measuredRows a c l k src m).row i j z) (f z,v) := by
  dsimp only
  let f := fun y => m⁻¹ • b y
  have entry (i j : Fin 2) : phaseJac f z i j=m⁻¹*phaseJac b z i j :=
    DFunLike.congr_fun (((differentiableAt_pi.mp db j).hasFDerivAt.const_mul m⁻¹).fderiv) (basisVector i)
  have curl' : curl (phaseJac f z)=m⁻¹*src z 0 := by
    simp only [curl,entry] at cr ⊢; linear_combination m⁻¹*cr
  have div' (A : Sym) (L : P) (s : ℝ) (eq : contraction A (phaseJac b z)=s-(L 0*b z 0+L 1*b z 1)) :
      contraction A (phaseJac f z)=m⁻¹*s-(L 0*f z 0+L 1*f z 1) := by
    simp only [contraction,entry,f,Pi.smul_apply,smul_eq_mul] at eq ⊢; linear_combination m⁻¹*eq
  have split := reconstruct (a z) (c z) indep (phaseJac f z)
  rw [curl',div' _ _ _ d₀,div' _ _ _ d₁] at split
  intro i j; have eq := congrFun (congrFun split i) j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,particular_superpose] at eq
  change phaseJac f z i j=_
  simp [evaluate,SplitRows.row,measuredRows]
  dsimp [f] at eq
  linear_combination eq

end
end Ericksen.Phase
