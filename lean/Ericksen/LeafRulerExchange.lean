import Ericksen.RemovableLeafShift
import Ericksen.SourceRigidChart

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.OrbitPair
open scoped ContDiff
noncomputable section

/-- The proper quarter turn interchanges the two transverse labels and
retains the orientation required of each Cartesian development. -/
def leafQuarterTurn : SourcePose :=
  ⟨!![1,0,0;0,0,-1;0,1,0],by ext i j;fin_cases i <;> fin_cases j <;> norm_num [mul_apply,Fin.sum_univ_succ,one_apply,transpose_apply],by simp [Matrix.det_fin_three],0⟩

/-- The three columns of the label exchange, including the sign of the
new y column. -/
theorem leaf_turn_action (v : V) : leafQuarterTurn.Q.mulVec v=![v 0,-v 2,v 1] := by
  funext i;fin_cases i <;> simp [leafQuarterTurn,mulVec,dotProduct,Fin.sum_univ_three]

/-- Smoothness and derivative of the proper change of transverse labels. -/
theorem leaf_turn_derivative : ContDiff ℝ ∞ leafQuarterTurn.act ∧
    ∀ y,HasFDerivAt leafQuarterTurn.act (linear leafQuarterTurn.Q) y := by
  have eq : leafQuarterTurn.act=(linear leafQuarterTurn.Q : V → V) := by
    funext y;simp [SourcePose.act,linear_apply,leafQuarterTurn]
  rw [eq];exact ⟨(linear _).contDiff,fun _=>(linear _).hasFDerivAt⟩

/-- Swapping the two principal leaf rulers changes the second logarithmic
length to −u−v, interchanges the two weights, and takes (P,Q) to (Q,−P). -/
theorem leaf_turn_metric (u v P Q : V → ℝ) (d : V) (y A B : V) :
    let R:=leafQuarterTurn
    fullLeafMetric u v P Q d (R.act y) (R.Q.mulVec A) (R.Q.mulVec B)=
      fullLeafMetric (u ∘ R.act) (fun x=> -(u (R.act x)+v (R.act x))) (Q ∘ R.act)
        (fun x=> -P (R.act x)) ![d 0,d 2,d 1] y A B := by
  intro R
  rw [show R.Q.mulVec A=_ from leaf_turn_action A,show R.Q.mulVec B=_ from leaf_turn_action B]
  simp only [fullLeafMetric,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_fin_one,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
  rw [show -(2*u (R.act y)+2* -(u (R.act y)+v (R.act y)))=2*v (R.act y) by ring,
    show 2* -(u (R.act y)+v (R.act y))= -(2*u (R.act y)+2*v (R.act y)) by ring]
  ring

/-- The x derivative after the exchange reads the old y derivative; the
y derivative reads the negative old x derivative. -/
theorem leaf_turn_partials {f : V → ℝ} {y : V} (df : DifferentiableAt ℝ f (leafQuarterTurn.act y)) :
    pd 1 (f ∘ leafQuarterTurn.act) y=pd 2 f (leafQuarterTurn.act y) ∧
    pd 2 (f ∘ leafQuarterTurn.act) y= -pd 1 f (leafQuarterTurn.act y) := by
  have a : leafQuarterTurn.Q.mulVec (basisVector 1)=basisVector 2 := by
    rw [leaf_turn_action];funext i;fin_cases i <;> simp [basisVector]
  have b : leafQuarterTurn.Q.mulVec (basisVector 2)= -(basisVector 1) := by
    rw [leaf_turn_action];funext i;fin_cases i <;> simp [basisVector]
  simp [pd,(df.hasFDerivAt.comp y (leaf_turn_derivative.2 y)).fderiv,linear_apply,a,b]

/-- Both squared rulers in the original one-foliation chart rule out the
other isolated shear as well. Q_x=0 on a neighborhood forces P_y=0 at the
original mark, for every ordering of the positive simple unit spectrum. -/
theorem other_single_shear_full_chart {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords) (smooth : ∀ᶠ y in 𝓝 F.base.coords,
      ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃) (n₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1)
    (shifts : ∀ᶠ y in 𝓝 F.base.coords,pd 1 P y=0 ∧ pd 2 Q y=0 ∧ pd 1 Q y=0)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=fullLeafMetric u v P Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=fullLeafMetric u v P Q ![d₃,d₁,d₂] y A B) : pd 2 P F.base.coords=0 := by
  let R:=leafQuarterTurn
  let o:=R.back F.base.coords
  have here : R.act o=F.base.coords := R.act_back _
  let U:=u ∘ R.act
  let W:=fun x=> -(u (R.act x)+v (R.act x))
  let P':=Q ∘ R.act
  let Q':=fun x=> -P (R.act x)
  have lim : Tendsto R.act (𝓝 o) (𝓝 F.base.coords) := by
    have t : Tendsto R.act (𝓝 o) (𝓝 (R.act o)) := leaf_turn_derivative.1.continuous.continuousAt.tendsto
    rwa [here] at t
  have ss := lim.eventually smooth
  have reg (f : V → ℝ) {y : V} (sm : ContDiffAt ℝ ∞ f (R.act y)) : ContDiffAt ℝ ∞ (f ∘ R.act) y := sm.comp y leaf_turn_derivative.1.contDiffAt
  have shift : ∀ᶠ y in 𝓝 o,pd 1 P' y=0 ∧ pd 2 Q' y=0 ∧ pd 2 P' y=0 := by
    filter_upwards [ss,lim.eventually shifts] with y s h
    have df:=(s.2.2.1.differentiableAt (by decide))
    have dg:=(s.2.2.2.differentiableAt (by decide))
    have a:=leaf_turn_partials df;have b:=leaf_turn_partials dg
    have neg (i) : pd i Q' y= -pd i (P ∘ R.act) y := by
      unfold pd;exact DFunLike.congr_fun ((df.comp y (leaf_turn_derivative.2 y).differentiableAt).hasFDerivAt.neg.fderiv) _
    exact ⟨b.1.trans h.2.1,by rw [neg,a.2,h.1,neg_zero,neg_zero],b.2.trans (by rw [show pd 1 Q (leafQuarterTurn.act y)=0 from h.2.2,neg_zero])⟩
  have full (C : Chart) (pt : R.act o=C.base.coords) (d : V)
      (m : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,Tilt.derivativeMetric (placed C) y A B=fullLeafMetric u v P Q d y A B) :
      ∀ᶠ y in 𝓝 o,∀ A B,Tilt.derivativeMetric (placed (R.chart C o pt)) y A B=fullLeafMetric U W P' Q' ![d 0,d 2,d 1] y A B := by
    have mem : R.act o∈C.source := pt ▸ C.hasBase
    have src := (leaf_turn_derivative.1.continuous.continuousAt (x:=o)).tendsto.eventually (C.openSource.mem_nhds mem)
    filter_upwards [src,lim.eventually m] with y h eq
    intro A B
    simp only [Tilt.derivativeMetric,SourcePose.chart_derivative (p:=R) (mark:=pt) (c:=C) h]
    exact (eq _ _).trans (leaf_turn_metric u v P Q d y A B)
  have bF:=ss.self_of_nhds
  have canon : (![1,1,1]:V)=fun _=>1 := by funext i;fin_cases i <;> rfl
  have m₁:=full F here (fun _=>1) (meters.mono fun _ h A B=>(h A B).1)
  have m₂:=full J (here.trans base.symm) ![d₃,d₁,d₂] (meters.mono fun _ h A B=>(h A B).2)
  rw [canon] at m₁
  have out:=single_shear_full_chart (u:=U) (v:=W) (P:=P') (Q:=Q') (R.chart F o here) (R.chart J o (here.trans base.symm))
    rfl (reg _ bF.1) ((reg _ bF.1).add (reg _ bF.2.1)).neg (reg _ bF.2.2.1).neg
    (ss.mono fun _ h=>reg _ h.2.2.2) p₂ p₁ p₃ n₂₁.symm n₃₁.symm n₂₃.symm
    (by linear_combination unit) shift ((m₁.and m₂).mono fun _ ⟨a,b⟩ A B=>⟨a A B,b A B⟩)
  change pd 1 Q' o=0 at out
  have df:=bF.2.2.1.differentiableAt (by decide)
  have neg : pd 1 Q' o= -pd 1 (P ∘ R.act) o := DFunLike.congr_fun ((df.comp o (leaf_turn_derivative.2 o).differentiableAt).hasFDerivAt.neg.fderiv) _
  have read : pd 1 (P ∘ R.act) o=pd 2 P (R.act o) := (leaf_turn_partials df).1
  simpa only [neg,read,here,neg_eq_zero] using out
end
end Ericksen.OneTwist
