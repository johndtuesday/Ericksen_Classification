import Ericksen.PhaseSymbol

namespace Ericksen.Phase
open Filter Topology Set Matrix Ericksen.Local
open scoped ContDiff
noncomputable section

def partial₂ (i : Fin 2) (f : P → ℝ) (z : P) := fderiv ℝ f z (basisVector i)
def phaseJac (b : P → P) (z : P) : Rows := fun i j => partial₂ i (fun y => b y j) z

private lemma mixed {f : P → ℝ} {z : P} (h : ContDiffAt ℝ 2 f z) (i j : Fin 2) :
    partial₂ i (partial₂ j f) z = partial₂ j (partial₂ i f) z := by
  have dd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have both (a b : Fin 2) : partial₂ a (partial₂ b f) z =
      fderiv ℝ (fderiv ℝ f) z (basisVector a) (basisVector b) := by
    unfold partial₂
    rw [fderiv_clm_apply dd (differentiableAt_const (basisVector b))]
    simp
  rw [both,both]
  exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Differentiate the measured decomposition on an actual neighborhood. The
right side uses derivatives of the particular field and of the symbol. -/
theorem commute_phase {b : P → P} {F : P → Rows} {H : P → Sym} {v : P → ℝ} {z : P}
    (sb : ContDiffAt ℝ 2 b z) (dv : DifferentiableAt ℝ v z)
    (dF : DifferentiableAt ℝ F z) (dH : DifferentiableAt ℝ H z)
    (jet : ∀ᶠ y in 𝓝 z, phaseJac b y = F y + v y • symRows (H y)) (j : Fin 2) :
    symRows (H z) 1 j*partial₂ 0 v z - symRows (H z) 0 j*partial₂ 1 v z =
      partial₂ 1 (fun y => F y 0 j) z - partial₂ 0 (fun y => F y 1 j) z +
      v z*(partial₂ 1 (fun y => symRows (H y) 0 j) z - partial₂ 0 (fun y => symRows (H y) 1 j) z) := by
  have differentiated (i k : Fin 2) :
      partial₂ k (fun y => phaseJac b y i j) z =
        partial₂ k (fun y => F y i j) z +
        (v z * partial₂ k (fun y => symRows (H y) i j) z + symRows (H z) i j * partial₂ k v z) := by
    have f := differentiableAt_pi.mp (differentiableAt_pi.mp dF i) j
    have h : DifferentiableAt ℝ (fun y => symRows (H y) i j) z := by
      fin_cases i <;> fin_cases j <;> exact differentiableAt_pi.mp dH _
    have eq : (fun y => phaseJac b y i j) =ᶠ[𝓝 z] fun y => F y i j + v y * symRows (H y) i j := by
      filter_upwards [jet] with y hy using congrFun (congrFun hy i) j
    unfold partial₂
    rw [eq.fderiv_eq, fderiv_add f (dv.mul h),fderiv_mul dv h]
    simp
  have symmetry := mixed (contDiffAt_pi.mp sb j) 0 1
  change partial₂ 0 (fun y => phaseJac b y 1 j) z = partial₂ 1 (fun y => phaseJac b y 0 j) z at symmetry
  linarith only [symmetry,differentiated 1 0,differentiated 0 1]

/-- Inversion of the two commuting-partials equations, with determinant
h00*h11−h01². -/
theorem solve_phase_gradient (H : Sym) (w R : P) (h : discr H ≠ 0)
    (eq : ∀ j, symRows H 1 j * w 0 - symRows H 0 j * w 1 = R j) :
    w = ![(H 0*R 1-H 1*R 0)/discr H,(H 1*R 1-H 2*R 0)/discr H] := by
  have a := eq 0; have b := eq 1
  simp [symRows] at a b
  funext i; fin_cases i <;> simp <;> field_simp [h] <;> unfold discr
  · linear_combination H 0*b-H 1*a
  · linear_combination H 1*b-H 2*a

private lemma particular_zero (a c : Sym) : particular a c 0 0 0 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [particular]

/-- On the limiting constant-coefficient quotient the free scalar has zero
Cartesian differential. Its differentiability follows from the measured C² covector. -/
theorem frozen_gradient {b : P → P} (a c : Sym) (ell : 0 < a 0) (pos : 0 < discr a)
    (indep : independent a c) {z : P} (sb : ContDiffAt ℝ 2 b z)
    (laws : ∀ᶠ y in 𝓝 z, curl (phaseJac b y)=0 ∧ contraction a (phaseJac b y)=0 ∧
      contraction c (phaseJac b y)=0) :
    (DifferentiableAt ℝ (fun y => freePart a c (phaseJac b y)) z) ∧
      fderiv ℝ (fun y => freePart a c (phaseJac b y)) z=0 := by
  let v := fun y => freePart a c (phaseJac b y)
  have entries (i j : Fin 2) : DifferentiableAt ℝ (fun y => phaseJac b y i j) z :=
    (((contDiffAt_pi.mp sb j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have dv : DifferentiableAt ℝ v z := by
    simp [v,freePart,dot,Fin.sum_univ_three]
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul_const
    exact (((entries 0 0).const_mul _).add ((entries 0 1).const_mul _)).add ((entries 1 1).const_mul _)
  have jet : ∀ᶠ y in 𝓝 z, phaseJac b y = (0 : Rows)+v y • symRows (normal a c) := by
    filter_upwards [laws] with y hy
    simpa only [hy.1,hy.2.1,hy.2.2,particular_zero,v] using reconstruct a c indep (phaseJac b y)
  have w := solve_phase_gradient (normal a c) (fun i => partial₂ i v z) 0
    (normal_det_neg a c ell pos indep).ne (fun j => by
      simpa [partial₂] using commute_phase sb dv (F := fun _ => 0) (H := fun _ => normal a c)
        (differentiableAt_const _) (differentiableAt_const _) jet j)
  refine ⟨dv,?_⟩
  apply ContinuousLinearMap.ext; intro u
  have coordinates : u = u 0 • basisVector 0 + u 1 • basisVector 1 := by
    funext i; fin_cases i <;> simp [basisVector]
  change fderiv ℝ v z u = 0
  rw [coordinates,map_add,map_smul,map_smul]
  have d₀ := congrFun w 0; have d₁ := congrFun w 1
  change _ • partial₂ 0 v z + _ • partial₂ 1 v z = _
  simp only [Pi.zero_apply,mul_zero,sub_self,zero_div,cons_val_zero,cons_val_one,head_cons] at d₀ d₁
  rw [d₀,d₁]; simp

/-- The homogeneous divergence and curl equations on an open connected real
patch force an affine phase covector with a single constant free scalar. -/
theorem frozen_affine (B : Set P) (op : IsOpen B) (pc : IsPreconnected B) (p : P) (hp : p ∈ B)
    (b : P → P) (a c : Sym) (ell : 0<a 0) (pos : 0<discr a) (indep : independent a c)
    (smooth : ∀ z ∈ B, ContDiffAt ℝ 2 b z)
    (laws : ∀ z ∈ B, curl (phaseJac b z)=0 ∧ contraction a (phaseJac b z)=0 ∧ contraction c (phaseJac b z)=0) :
    ∃ v : ℝ, ∀ z ∈ B, b z = b p + v • ((Matrix.of (symRows (normal a c))) *ᵥ (z-p)) := by
  let v := fun y => freePart a c (phaseJac b y)
  have grad (z) (hz : z ∈ B) := frozen_gradient a c ell pos indep (smooth z hz)
    (Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => laws y hy))
  have constancy (z) (hz : z ∈ B) : v z = v p :=
    op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) pc (fun y hy => (grad y hy).1.differentiableWithinAt)
      (fun y hy => (grad y hy).2) hz hp
  let A : P →L[ℝ] P := (Matrix.of (symRows (normal a c))).mulVecLin.toContinuousLinearMap
  have linear (y) (hy : y ∈ B) : fderiv ℝ b y = v p • A := by
    have J := reconstruct a c indep (phaseJac b y)
    have facts := laws y hy
    rw [facts.1,facts.2.1,facts.2.2,particular_zero,zero_add] at J
    change phaseJac b y = v y • symRows (normal a c) at J
    rw [constancy y hy] at J
    have df := ((smooth y hy).differentiableAt (by norm_num)).hasFDerivAt
    have columns (i j : Fin 2) : fderiv ℝ b y (basisVector i) j = v p * symRows (normal a c) i j := by
      have entry := (hasFDerivAt_pi'.mp df j).fderiv
      exact (DFunLike.congr_fun entry (basisVector i)).symm.trans (congrFun (congrFun J i) j)
    apply ContinuousLinearMap.ext; intro u
    have coordinates : u = u 0 • basisVector 0 + u 1 • basisVector 1 := by
      funext i; fin_cases i <;> simp [basisVector]
    rw [coordinates,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    funext j; fin_cases j <;> simp [A,Matrix.mulVec,Fin.sum_univ_two,dotProduct,basisVector,symRows,columns,Matrix.vecHead,Matrix.vecTail]
  refine ⟨v p,?_⟩
  intro z hz
  let g := fun y => b y - v p • A y
  have derivative (y) (hy : y ∈ B) : HasFDerivAt g (0 : P →L[ℝ] P) y := by
    have db := ((smooth y hy).differentiableAt (by norm_num)).hasFDerivAt
    simpa [g,linear y hy] using db.sub (A.hasFDerivAt.const_smul (v p))
  have eq : g z = g p := op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) pc
    (fun y hy => (derivative y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (derivative y hy).fderiv) hz hp
  change b z = b p + v p • A (z-p)
  rw [map_sub,smul_sub]
  change b z - v p • A z = b p - v p • A p at eq
  have rel := sub_eq_iff_eq_add.mp eq
  rw [rel]; abel

end
end Ericksen.Phase
