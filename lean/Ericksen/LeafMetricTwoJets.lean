import Ericksen.OneTwistChartExclusion

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The value, three first partials, and nine ordered second partials of a scalar. -/
@[ext] structure LeafJet where
  val : ℝ
  grad : Fin 3 → ℝ
  hess : Fin 3 → Fin 3 → ℝ

/-- The actual scalar two-jet at a coordinate mark. -/
def leafJet (f : V → ℝ) (x : V) : LeafJet := ⟨f x,fun i => pd i f x,fun i j => pd i (pd j f) x⟩

/-- The constant two-jet. -/
def LeafJet.const (a : ℝ) : LeafJet := ⟨a,fun _=>0,fun _ _=>0⟩

/-- Addition of measured two-jets. -/
def LeafJet.plus (a b : LeafJet) : LeafJet := ⟨a.val+b.val,fun i=>a.grad i+b.grad i,fun i j=>a.hess i j+b.hess i j⟩

/-- Multiplication with both crossed first-derivative terms retained. -/
def LeafJet.times (a b : LeafJet) : LeafJet :=
  ⟨a.val*b.val,fun i=>a.grad i*b.val+a.val*b.grad i,
   fun i j=>a.hess i j*b.val+a.grad j*b.grad i+a.grad i*b.grad j+a.val*b.hess i j⟩

/-- Exponential jets with an independently displayed positive zeroth-order reading. -/
def LeafJet.exponential (a : LeafJet) (E : ℝ) : LeafJet :=
  ⟨E,fun i=>E*a.grad i,fun i j=>E*(a.grad i*a.grad j+a.hess i j)⟩

/-- Germ agreement determines both orders of the measured jet. -/
theorem leaf_jet_congr {f g : V → ℝ} {x : V} (eq : f =ᶠ[𝓝 x] g) : leafJet f x=leafJet g x := by
  apply LeafJet.ext
  exact eq.self_of_nhds
  exact funext (pd_congr eq)
  exact funext fun i => funext fun j => pd_congr ((eventually_eventually_nhds.mpr eq).mono fun _ h=>pd_congr h j) i

/-- Constant scalar measurements have zero first and second partials. -/
theorem leaf_jet_const (c : ℝ) (x : V) : leafJet (fun _ => c) x=LeafJet.const c := by
  have eq (j : Fin 3) : pd j (fun _ : V=>c)=fun _=>0 := by funext y;simp [pd]
  apply LeafJet.ext
  · rfl
  · funext i;exact congrFun (eq i) x
  funext i j;change pd i (pd j (fun _ : V=>c)) x=0;rw [eq];simp [pd]

/-- The measured jet of a sum is the sum of its jets under local C² regularity. -/
theorem leaf_jet_add {f g : V → ℝ} {x : V} (sf : ContDiffAt ℝ 2 f x) (sg : ContDiffAt ℝ 2 g x) :
    leafJet (fun y=>f y+g y) x=(leafJet f x).plus (leafJet g x) := by
  have d {u v : V → ℝ} {y : V} (du : DifferentiableAt ℝ u y) (dv : DifferentiableAt ℝ v y) (k) :
      pd k (fun z=>u z+v z) y=pd k u y+pd k v y := by unfold pd;rw [fderiv_add du dv];rfl
  have reg {u : V → ℝ} (s : ContDiffAt ℝ 2 u x) (j) : DifferentiableAt ℝ (pd j u) x :=
    ((s.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  apply LeafJet.ext
  · rfl
  · exact funext (d (sf.differentiableAt (by decide)) (sg.differentiableAt (by decide)))
  · funext i j
    have eq : pd j (fun y=>f y+g y) =ᶠ[𝓝 x] fun y=>pd j f y+pd j g y := by
      filter_upwards [sf.eventually (by norm_num),sg.eventually (by norm_num)] with y a b using
        d (a.differentiableAt (by decide)) (b.differentiableAt (by decide)) j
    exact (pd_congr eq i).trans (d (reg sf j) (reg sg j) i)

/-- The measured jet of a product obeys the full second-order Leibniz rule. -/
theorem leaf_jet_mul {f g : V → ℝ} {x : V} (sf : ContDiffAt ℝ 2 f x) (sg : ContDiffAt ℝ 2 g x) :
    leafJet (fun y=>f y*g y) x=(leafJet f x).times (leafJet g x) := by
  have d {u v : V → ℝ} {y : V} (du : DifferentiableAt ℝ u y) (dv : DifferentiableAt ℝ v y) (k) :
      pd k (fun z=>u z*v z) y=pd k u y*v y+u y*pd k v y := by
    unfold pd;rw [fderiv_mul du dv];simp;ring
  have reg {u : V → ℝ} (s : ContDiffAt ℝ 2 u x) (j) : DifferentiableAt ℝ (pd j u) x :=
    ((s.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have df:=sf.differentiableAt (by decide);have dg:=sg.differentiableAt (by decide)
  apply LeafJet.ext
  · rfl
  · exact funext (d df dg)
  · funext i j
    have eq : pd j (fun y=>f y*g y) =ᶠ[𝓝 x] fun y=>pd j f y*g y+f y*pd j g y := by
      filter_upwards [sf.eventually (by norm_num),sg.eventually (by norm_num)] with y a b using
        d (a.differentiableAt (by decide)) (b.differentiableAt (by decide)) j
    change pd i _ x=_
    rw [pd_congr eq i]
    have plus := DFunLike.congr_fun ((((reg sf j).mul dg).hasFDerivAt.add (df.mul (reg sg j)).hasFDerivAt).fderiv) (basisVector i)
    change pd i (fun z=>pd j f z*g z+f z*pd j g z) x=pd i (fun z=>pd j f z*g z) x+pd i (fun z=>f z*pd j g z) x at plus
    rw [plus,d (reg sf j) dg,d df (reg sg j)];dsimp [leafJet,LeafJet.times];ring

/-- Both derivative orders of the exponential come from its actual chain rule. -/
theorem leaf_jet_exp {f : V → ℝ} {x : V} (sf : ContDiffAt ℝ 2 f x) :
    leafJet (fun y=>Real.exp (f y)) x=(leafJet f x).exponential (Real.exp (f x)) := by
  have d {y} (df : DifferentiableAt ℝ f y) (i) : pd i (fun z=>Real.exp (f z)) y=Real.exp (f y)*pd i f y := by
    unfold pd;rw [df.hasFDerivAt.exp.fderiv];rfl
  have df:=sf.differentiableAt (by decide)
  apply LeafJet.ext
  · rfl
  · exact funext (d df)
  · funext i j
    have eq := (sf.eventually (by norm_num)).mono fun y (h : ContDiffAt ℝ 2 f y) => d (h.differentiableAt (by decide)) j
    change pd i _ x=_
    rw [pd_congr eq i]
    have dj : DifferentiableAt ℝ (pd j f) x := ((sf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    have prod := DFunLike.congr_fun (df.exp.hasFDerivAt.mul dj.hasFDerivAt).fderiv (basisVector i)
    change pd i (fun y=>Real.exp (f y)*pd j f y) x= _ at prod
    rw [prod];simp [leafJet,LeafJet.exponential,pd,df.hasFDerivAt.exp.fderiv];ring
end
end Ericksen.OneTwist
