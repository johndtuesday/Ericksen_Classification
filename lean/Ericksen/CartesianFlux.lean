import Ericksen.QuotientBalance
import Ericksen.Compressible

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility
noncomputable section

/-- Scalar divergence of a Cartesian vector. The existing tensor divergence
sums over the second matrix index. -/
def vectorDiv (v : V → V) (y : V) := ∑ i, partialD i (fun z => v z i) y

def killingFlux (T : V → Mat) (g : Generator 0) (y : V) : V :=
  (T y).mulVec (g.field y)

private theorem sum_product_derivative {a b : Fin 3 → V → ℝ} {y : V}
    (da : ∀ j, DifferentiableAt ℝ (a j) y) (db : ∀ j, DifferentiableAt ℝ (b j) y) (i : Fin 3) :
    partialD i (fun z => ∑ j, a j z*b j z) y =
      ∑ j, (a j y*partialD i (b j) y+b j y*partialD i (a j) y) := by
  simp [partialD,fderiv_sum (fun j _ => (da j).mul (db j)),ContinuousLinearMap.sum_apply,fderiv_mul (da _) (db _)]

/-- Contracting a symmetric stress with an actual Cartesian Killing field
commutes with divergence on a germ where the stress is symmetric. -/
theorem killing_flux_div (T : V → Mat) (g : Generator 0) {y : V}
    (reg : ∀ i j, DifferentiableAt ℝ (fun z => T z i j) y) (sym : ∀ᶠ z in 𝓝 y, ∀ i j, T z i j=T z j i) :
    vectorDiv (killingFlux T g) y=dot (divergence T y) (g.field y) := by
  have hd : HasFDerivAt g.field g.rotation y := by simpa [Generator.field] using g.rotation.hasFDerivAt.add_const g.translation
  have dg := differentiableAt_pi.mp hd.differentiableAt
  have dy (i j) : partialD i (fun z => g.field z j) y=g.rotation (basisVector i) j :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp hd j).fderiv) _
  have ds (i j) : partialD i (fun z => T z i j) y=partialD i (fun z => T z j i) y :=
    DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (sym.mono fun _ h => h i j)) _
  have symy (i j) : T y i j=T y j i := sym.self_of_nhds i j
  have neg (i j : Fin 3) : g.rotation (basisVector i) j = -g.rotation (basisVector j) i := by
    have k := g.skew (basisVector i) (basisVector j)
    simpa [dot,basisVector,eq_neg_iff_add_eq_zero] using k
  have cancel : ∑ i, ∑ j, T y i j * g.rotation (basisVector i) j=0 := by
    have e : (∑ i, ∑ j, T y i j*g.rotation (basisVector i) j) = -(∑ i, ∑ j, T y i j*g.rotation (basisVector i) j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [symy j i,neg j i,mul_neg]
    linarith
  unfold vectorDiv killingFlux
  simp only [mulVec,dotProduct,sum_product_derivative (fun j => reg _ j) dg,dy,ds,
    Finset.sum_add_distrib,cancel,zero_add]
  rw [Finset.sum_comm]
  simp only [dot,divergence,Finset.sum_mul,← mul_comm (g.field y _) (_ : ℝ)]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [ds i j]; rfl

/-- Scalar-coordinate Jacobian. On a differentiable germ this is the
ordinary Cartesian Jacobian, and its cofactor rows have zero divergence. -/
def chartJac (F : V → V) (y : V) : Mat := fun i j => partialD j (fun z => F z i) y

theorem chartJac_eq {F : V → V} {y : V} (d : DifferentiableAt ℝ F y) : chartJac F y=Cartesian.jac F y := by
  ext i j; exact DFunLike.congr_fun ((hasFDerivAt_pi'.mp d.hasFDerivAt i).fderiv) _

private lemma entry_reg {F : V → V} {y : V} (h : ContDiffAt ℝ 2 F y) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => chartJac F z i j) y :=
  (((contDiffAt_pi.mp h i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

theorem cofactor_entry_diff {F : V → V} {y : V} (h : ContDiffAt ℝ 2 F y) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => (chartJac F z).adjugate i j) y := by
  have e := entry_reg h
  fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_three,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
    repeat first | apply DifferentiableAt.add | apply DifferentiableAt.sub | apply DifferentiableAt.neg | apply DifferentiableAt.mul | exact e _ _

/-- The Piola identity in dimension three, from commuting the true second
partials of the coordinate map, valid also at a singular Jacobian. -/
theorem cofactor_div_zero {F : V → V} {y : V} (h : ContDiffAt ℝ 2 F y) (j : Fin 3) :
    ∑ i, partialD i (fun z => (chartJac F z).adjugate i j) y=0 := by
  let J := chartJac F
  let d := fun i j k => partialD k (fun z => J z i j) y
  have sym (a i j) : d a i j=d a j i := by
    have coord := contDiffAt_pi.mp h a
    have cv := commutes_on_scalar (fun _ => basisVector i) (fun _ => basisVector j) (fun z => F z a) y
      coord (differentiableAt_const _) (differentiableAt_const _)
    exact (show d a j i=d a i j by simpa [d,J,chartJac,partialD,along,bracket,sub_eq_zero] using cv).symm
  have e := entry_reg h
  have prod (i a b c l : Fin 3) : partialD i (fun z => J z a b*J z c l) y =
      J y a b*d c l i + J y c l*d a b i := by simp [partialD,d,fderiv_mul (e a b) (e c l),J]
  have diff (a b c l : Fin 3) := (e a b).mul (e c l)
  have sub (i a b c l u v w t : Fin 3) :
      partialD i (fun z => J z a b*J z c l-J z u v*J z w t) y =
      (J y a b*d c l i+J y c l*d a b i)-(J y u v*d w t i+J y w t*d u v i) := by
    rw [← prod,← prod]; simp [partialD,J,fderiv_sub (diff a b c l) (diff u v w t)]
  change ∑ i, partialD i (fun z => (J z).adjugate i j) y=0
  simp only [Fin.sum_univ_three,adjugate_fin_three]
  fin_cases j
  · change partialD 0 (fun z => J z 1 1*J z 2 2-J z 1 2*J z 2 1) y+
      partialD 1 (fun z => -(J z 1 0*J z 2 2)+J z 1 2*J z 2 0) y+
      partialD 2 (fun z => J z 1 0*J z 2 1-J z 1 1*J z 2 0) y=0
    simp only [neg_add_eq_sub,sub,sym _ 1 0,sym _ 2 0,sym _ 2 1]; ring
  · change partialD 0 (fun z => -(J z 0 1*J z 2 2)+J z 0 2*J z 2 1) y+
      partialD 1 (fun z => J z 0 0*J z 2 2-J z 0 2*J z 2 0) y+
      partialD 2 (fun z => -(J z 0 0*J z 2 1)+J z 0 1*J z 2 0) y=0
    simp only [neg_add_eq_sub,sub,sym _ 1 0,sym _ 2 0,sym _ 2 1]; ring
  · change partialD 0 (fun z => J z 0 1*J z 1 2-J z 0 2*J z 1 1) y+
      partialD 1 (fun z => -(J z 0 0*J z 1 2)+J z 0 2*J z 1 0) y+
      partialD 2 (fun z => J z 0 0*J z 1 1-J z 0 1*J z 1 0) y=0
    simp only [neg_add_eq_sub,sub,sym _ 1 0,sym _ 2 0,sym _ 2 1]; ring

def piolaFlux (F v : V → V) (y : V) : V := (chartJac F y).adjugate.mulVec (v (F y))

/-- Changing coordinates in a divergence law. No assumption on the sign or
invertibility of the Jacobian occurs in this cofactor form. -/
theorem piola_divergence {F v : V → V} {y : V} (h : ContDiffAt ℝ 2 F y) (dv : DifferentiableAt ℝ v (F y)) :
    vectorDiv (piolaFlux F v) y=(chartJac F y).det*vectorDiv v (F y) := by
  let J := chartJac F y
  let D := chartJac v (F y)
  have df := h.differentiableAt (by norm_num)
  have chain := Cartesian.jac_comp v F y dv df
  rw [← chartJac_eq (dv.comp y df),← chartJac_eq dv,← chartJac_eq df] at chain
  have cp (i j) : partialD i (fun z => v (F z) j) y=(D*J) j i := congrFun (congrFun chain j) i
  have zer (j : Fin 3) : ∑ i, v (F y) j * partialD i (fun z => (chartJac F z).adjugate i j) y=0 := by
    rw [← Finset.mul_sum,cofactor_div_zero h,mul_zero]
  have product (i) : partialD i (fun z => piolaFlux F v z i) y =
      ∑ j, (J.adjugate i j*(D*J) j i+v (F y) j*partialD i (fun z => (chartJac F z).adjugate i j) y) := by
    simpa only [piolaFlux,mulVec,dotProduct,Function.comp_def,cp] using sum_product_derivative
      (fun j => cofactor_entry_diff h i j) (fun j => (differentiableAt_pi.mp dv j).comp y df) i
  change ∑ i, partialD i (fun z => piolaFlux F v z i) y=_
  simp only [product,Finset.sum_add_distrib]
  have z : (∑ i, ∑ j, v (F y) j * partialD i (fun z => (chartJac F z).adjugate i j) y)=0 := by
    rw [Finset.sum_comm]; simp only [zer,Finset.sum_const_zero]
  rw [z,add_zero]
  change (J.adjugate*(D*J)).trace = J.det*D.trace
  rw [trace_mul_comm,Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul]

end
end Ericksen.Phase
