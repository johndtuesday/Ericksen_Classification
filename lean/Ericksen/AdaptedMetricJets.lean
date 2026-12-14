import Ericksen.DevelopedMetricCurvature

namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A constant multiple of a scalar two-jet. -/
def LeafJet.scale (s : ℝ) (a : LeafJet) : LeafJet := ⟨s*a.val,fun i=>s*a.grad i,fun i j=>s*a.hess i j⟩

/-- A constant ruler multiplier commutes with the two-jet measurement. -/
theorem leaf_jet_scale {f : V → ℝ} {x : V} (sf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    leafJet (fun y=>a*f y) x=(leafJet f x).scale a := by
  rw [leaf_jet_mul (f:=fun _ : V=>a) contDiffAt_const sf,leaf_jet_const]
  simp [LeafJet.times,LeafJet.const,LeafJet.scale]

/-- A fixed multiplier of exp(f) changes only the leading weight multiplying
the first and second logarithmic derivative expressions. -/
theorem leaf_jet_weighted_exp {f : V → ℝ} {x : V} (sf : ContDiffAt ℝ 2 f x) (a : ℝ) :
    leafJet (fun y=>a*Real.exp (f y)) x=(leafJet f x).exponential (a*Real.exp (f x)) := by
  rw [leaf_jet_scale sf.exp,leaf_jet_exp sf];simp [LeafJet.scale,LeafJet.exponential,mul_assoc]

/-- Full metric jet in the one-shear chart. A,C,B are the three weighted
squared lengths at the mark and q is the jet of the shift itself. -/
def oneShearJet (A C B : ℝ) (u v q : LeafJet) : Fin 3 → Fin 3 → LeafJet :=
  let a:=(u.scale 2).exponential A
  let c:=((u.scale (-2)).plus (v.scale (-2))).exponential C
  let b:=(v.scale 2).exponential B
  let o:=LeafJet.const 0
  !![a.plus ((b.times q).times q),o,b.times q; o,c,o; b.times q,o,b]

/-- Under local C² regularity the measured first and second derivatives of
the full adapted metric agree with every entry of the explicit jet matrix. -/
theorem adapted_metric_two_jet {u v Q : V → ℝ} {z : V}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z) (d : V) (i j : Fin 3) :
    leafJet (fun y=>adaptedLeafMetric u v Q d y (basisVector i) (basisVector j)) z=
      oneShearJet (d 0*Real.exp (2*u z)) (d 1*Real.exp (-(2*u z+2*v z))) (d 2*Real.exp (2*v z))
        (leafJet u z) (leafJet v z) (leafJet Q z) i j := by
  let a:=fun y=>d 0*Real.exp (2*u y)
  let c:=fun y=>d 1*Real.exp (-(2*u y+2*v y))
  let b:=fun y=>d 2*Real.exp (2*v y)
  have sa : ContDiffAt ℝ 2 a z := contDiffAt_const.mul (contDiffAt_const.mul su).exp
  have sb : ContDiffAt ℝ 2 b z := contDiffAt_const.mul (contDiffAt_const.mul sv).exp
  have aj : leafJet a z=((leafJet u z).scale 2).exponential (a z) := by
    rw [show leafJet a z=_ from leaf_jet_weighted_exp (contDiffAt_const.mul su) (d 0),leaf_jet_scale su]
  have bj : leafJet b z=((leafJet v z).scale 2).exponential (b z) := by
    rw [show leafJet b z=_ from leaf_jet_weighted_exp (contDiffAt_const.mul sv) (d 2),leaf_jet_scale sv]
  have cj : leafJet c z=(((leafJet u z).scale (-2)).plus ((leafJet v z).scale (-2))).exponential (c z) := by
    have e : (fun y=>-(2*u y+2*v y))=fun y=> -2*u y+ -2*v y := by funext y;ring
    rw [show leafJet c z=_ from leaf_jet_weighted_exp ((contDiffAt_const.mul su).add (contDiffAt_const.mul sv)).neg (d 1)]
    congr 1
    rw [e,leaf_jet_add (contDiffAt_const.mul su) (contDiffAt_const.mul sv),leaf_jet_scale su,leaf_jet_scale sv]
  have rows (y : V) (i j : Fin 3) :
      adaptedLeafMetric u v Q d y (basisVector i) (basisVector j)=
        (!![a y+b y*Q y*Q y,0,b y*Q y;0,c y,0;b y*Q y,0,b y] : Mat) i j := by
    fin_cases i <;> fin_cases j <;> simp [adaptedLeafMetric,a,b,c,basisVector]
  have off : leafJet (fun y=>b y*Q y) z=(((leafJet v z).scale 2).exponential (b z)).times (leafJet Q z) := by
    rw [leaf_jet_mul sb sq,bj]
  have top : leafJet (fun y=>a y+b y*Q y*Q y) z=
      (((leafJet u z).scale 2).exponential (a z)).plus
        (((((leafJet v z).scale 2).exponential (b z)).times (leafJet Q z)).times (leafJet Q z)) := by
    rw [leaf_jet_add sa ((sb.mul sq).mul sq),leaf_jet_mul (sb.mul sq) sq,off,aj]
  simp_rw [rows]
  fin_cases i <;> fin_cases j <;> first | exact top | exact off | exact cj | exact bj | exact leaf_jet_const 0 z

/-- Four-coordinate curvature evaluated on the measured jet of a developed
adapted metric. Only the value of the shift at the mark must be zero. -/
theorem centered_leaf_flat {f : V → V} {u v Q : V → ℝ} {z : V} (d : V)
    (pos : ∀ i,0<d i) (sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sq : ContDiffAt ℝ 2 Q z) (qz : Q z=0)
    (meter : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric f y A B=adaptedLeafMetric u v Q d y A B) :
    let A:=d 0*Real.exp (2*u z)
    let C:=d 1*Real.exp (-(2*u z+2*v z))
    let B:=d 2*Real.exp (2*v z)
    ∀ i j k l,leafCurvature (oneShearJet A C B (leafJet u z) (leafJet v z) (leafJet Q z)) ![A,C,B] i j k l=0 := by
  intro A C B i j k l
  let w : V := ![A,C,B]
  have frame : gram (fun i=>pd i f z) w := by
    intro m n
    have eq:=meter.self_of_nhds (basisVector m) (basisVector n)
    change dot (pd m f z) (pd n f z)=_ at eq
    change dot (pd m f z) (pd n f z)=_
    rw [eq];fin_cases m <;> fin_cases n <;> simp [adaptedLeafMetric,A,C,B,w,qz,basisVector]
  have nw (i : Fin 3) : w i≠0 := by fin_cases i <;> apply mul_ne_zero (pos _).ne' (Real.exp_ne_zero _)
  have eq (m n : Fin 3) : leafJet (metricEntry f m n) z=oneShearJet A C B (leafJet u z) (leafJet v z) (leafJet Q z) m n :=
    (leaf_jet_congr (meter.mono fun _ h=>h (basisVector m) (basisVector n))).trans (adapted_metric_two_jet su sv sq d m n)
  exact (funext fun m => funext (eq m)) ▸ developed_metric_curvature_rows sf frame nw i j k l
end
end Ericksen.OneTwist
