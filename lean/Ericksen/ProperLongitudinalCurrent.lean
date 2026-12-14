import Ericksen.ProperTimeDifferential

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- Ratio of the two squared speeds at corresponding physical points. -/
def properSpeedRatio (F : V → V) (Y D : Generator 1) (x : V) :=
  properSpeedSq D (F x)/properSpeedSq Y x

/-- The Cartesian current obtained by removing the orbit-parallel part
from the action of the relative metric on the generator. -/
def properHorizontalCurrent (F : V → V) (Y D : Generator 1) (x : V) :=
  (pullMetric F x).mulVec (Y.field x)-properSpeedRatio F Y D x • Y.field x

private theorem gen_deriv (Y : Generator 1) (x : V) : HasFDerivAt Y.field (properIncrement Y) x:=by
  simpa only [properIncrement,one_smul] using similarity_field_derivative Y x

private theorem speed_reg (Y : Generator 1) (x : V) : DifferentiableAt ℝ (properSpeedSq Y) x:=by
  change DifferentiableAt ℝ (fun z=>∑ i,Y.field z i*Y.field z i) x
  exact DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp (gen_deriv Y x).differentiableAt i).mul
    (differentiableAt_pi.mp (gen_deriv Y x).differentiableAt i)

/-- A proper generator differentiates its own squared speed to twice
that speed, including at stationary points. -/
theorem proper_speed_euler (Y : Generator 1) (x : V) :
    fderiv ℝ (properSpeedSq Y) x (Y.field x)=2*properSpeedSq Y x := by
  have d:=gen_deriv Y x
  have h:=Tilt.dot_derivative Y.field Y.field Y.field d.differentiableAt d.differentiableAt
  change fderiv ℝ (properSpeedSq Y) x (Y.field x)=dot (fderiv ℝ Y.field x (Y.field x)) (Y.field x)+_ at h
  rw [h];change dot (fderiv ℝ Y.field x (Y.field x)) (Y.field x)+dot (Y.field x) (fderiv ℝ Y.field x (Y.field x))=_
  rw [d.fderiv];let u:=Y.field x
  change dotProduct (u+Y.rotation u) u+dotProduct u (u+Y.rotation u)=2*dotProduct u u
  rw [add_dotProduct,dotProduct_add]
  have sk:=Y.skew u u;change dotProduct _ _+dotProduct _ _=0 at sk;linarith

/-- Under actual matching the quotient of squared speeds is an orbit
first integral throughout the moving patch. -/
theorem proper_ratio_first_integral (F : V → V) (Y D : Generator 1) (x : V)
    (df : DifferentiableAt ℝ F x) (push : fderiv ℝ F x (Y.field x)=D.field (F x)) (moving : Y.field x≠0) :
    DifferentiableAt ℝ (properSpeedRatio F Y D) x ∧ fderiv ℝ (properSpeedRatio F Y D) x (Y.field x)=0 := by
  have nz : properSpeedSq Y x≠0:=fun e=>moving (dotProduct_self_eq_zero.mp e)
  have dv:=(speed_reg D (F x)).hasFDerivAt.comp x df.hasFDerivAt
  have du:=(speed_reg Y x).hasFDerivAt
  have ir:=(hasDerivAt_inv nz).hasFDerivAt.comp x du
  have prod:=dv.mul ir
  refine ⟨prod.differentiableAt,?_⟩
  change fderiv ℝ (fun z=>(properSpeedSq D ∘ F) z*(Inv.inv ∘ properSpeedSq Y) z) x (Y.field x)=0
  rw [prod.fderiv]
  simp [ContinuousLinearMap.comp_apply,push,proper_speed_euler,Function.comp_def]
  field_simp;ring

/-- The subtracted term is precisely the parallel component. Matching
alone gives Euclidean horizontality of the remaining vector. -/
theorem proper_current_horizontal (F : V → V) (Y D : Generator 1) (x : V)
    (df : DifferentiableAt ℝ F x) (push : fderiv ℝ F x (Y.field x)=D.field (F x)) :
    dot (Y.field x) (properHorizontalCurrent F Y D x)=0 := by
  by_cases zero : Y.field x=0
  · change dotProduct _ _=_;rw [zero,zero_dotProduct]
  have nz : properSpeedSq Y x≠0:=fun e=>zero (dotProduct_self_eq_zero.mp e)
  change dotProduct _ (_-_)=0
  rw [dotProduct_sub,dotProduct_smul]
  have eq : dotProduct (Y.field x) ((pullMetric F x).mulVec (Y.field x))=properSpeedSq D (F x):=by
    rw [pullMetric,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
    rw [chartJac_eq df,mat_action,push];rfl
  rw [eq];change properSpeedSq D (F x)-(_/properSpeedSq Y x)*properSpeedSq Y x=0
  field_simp

private theorem component_diff (T : V → Mat) (W : V → V) {x}
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) x) (dw : DifferentiableAt ℝ W x) :
    DifferentiableAt ℝ (fun z=>(T z).mulVec (W z)) x :=by
  apply differentiableAt_pi.mpr;intro i
  change DifferentiableAt ℝ (fun z=>∑ j,T z i j*W z j) x
  exact DifferentiableAt.sum fun j _=>(reg i j).mul (differentiableAt_pi.mp dw j)

private theorem div_add (F G : V → V) {x : V} (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G x) :
    vectorDiv (fun z=>F z+G z) x=vectorDiv F x+vectorDiv G x:=by
  simp only [vectorDiv,Pi.add_apply,partialD,fderiv_add (differentiableAt_pi.mp f _) (differentiableAt_pi.mp g _),
    ContinuousLinearMap.add_apply,Finset.sum_add_distrib]

/-- The divergence of a symmetric stress applied to a unit-rate proper
field gains its full trace; the spin drops out by symmetry. -/
theorem proper_stress_divergence (T : V → Mat) (Y : Generator 1) (x : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) x) (sym : ∀ᶠ z in 𝓝 x,∀ i j,T z i j=T z j i) :
    vectorDiv (fun z=>(T z).mulVec (Y.field z)) x=dot (divergence T x) (Y.field x)+(T x).trace := by
  let s : Generator 0:=⟨Y.translation,Y.rotation,Y.skew⟩
  have split (z) : Y.field z=z+s.field z:=by simp [Generator.field,s,add_assoc]
  simp_rw [split,mulVec_add]
  erw [div_add _ _ (component_diff T id reg differentiableAt_id) (component_diff T s.field reg (by
    exact (similarity_field_derivative s x).differentiableAt)),
    euler_metric_current_divergence T x reg sym,show vectorDiv (fun z=>(T z).mulVec (s.field z)) x=_ from killing_flux_div T s reg sym]
  change _=dotProduct _ (_+_)+_;rw [dotProduct_add];unfold dot dotProduct;ring

/-- Both the unit-rate field and its spin are retained in the current.
In Cartesian volume its horizontal divergence is k + trace(C) − 3β
whenever the specified pressure reads the divergence at that point. -/
theorem proper_current_divergence (F : V → V) (Y D : Generator 1) (x : V)
    (reg : ContDiffAt ℝ 2 F x) (push : fderiv ℝ F x (Y.field x)=D.field (F x)) (moving : Y.field x≠0) :
    DifferentiableAt ℝ (properHorizontalCurrent F Y D) x ∧
    vectorDiv (properHorizontalCurrent F Y D) x=
      dot (divergence (pullMetric F) x) (Y.field x)+(pullMetric F x).trace-3*properSpeedRatio F Y D x := by
  let T:=pullMetric F
  let β:=properSpeedRatio F Y D
  have dy:=(gen_deriv Y x).differentiableAt
  have regT:=pullMetric_diff F reg
  have col:=component_diff T Y.field regT dy
  obtain ⟨db,inv⟩:=proper_ratio_first_integral F Y D x (reg.differentiableAt (by decide)) push moving
  have sub : DifferentiableAt ℝ (properHorizontalCurrent F Y D) x:=col.sub (db.smul dy)
  have right:=div_add (properHorizontalCurrent F Y D) (fun z=>β z • Y.field z) sub (db.smul dy)
  have same : (fun z=>properHorizontalCurrent F Y D z+β z • Y.field z)=(fun z=>(T z).mulVec (Y.field z)):=
    funext fun z=>sub_add_cancel _ _
  have vd : vectorDiv Y.field x=3:=by
    have h:=proper_stress_divergence (fun _=>1) Y x (fun _ _=>differentiableAt_const _) (Eventually.of_forall fun _ i j=>by simp [one_apply,eq_comm])
    simpa [divergence,dot,Matrix.trace,Fin.sum_univ_three] using h
  rw [same,proper_stress_divergence T Y x regT (Eventually.of_forall (pullMetric_symmetric F)),Tilt.vdiv_smul db dy,vd] at right
  change _=vectorDiv _ x+(_*3+fderiv ℝ (properSpeedRatio F Y D) x (Y.field x)) at right
  rw [inv] at right
  exact ⟨sub,by dsimp only [β,T] at right;linarith⟩

end
end Ericksen.Plane.Dilation
