import Ericksen.MeasuredOneShearRows
import Ericksen.PhysicalOneTwistExclusion
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Full metric jet in the two-shear chart. A,C,B are the three weighted
squared lengths at the mark and p and q retain both shift jets. -/
def pairedShearJet (A C B : ℝ) (u v p q : LeafJet) : Fin 3 → Fin 3 → LeafJet :=
  let a:=(u.scale 2).exponential A
  let c:=((u.scale (-2)).plus (v.scale (-2))).exponential C
  let b:=(v.scale 2).exponential B
  let o:=LeafJet.const 0
  !![(a.plus ((c.times p).times p)).plus ((b.times q).times q),c.times p,b.times q; c.times p,c,o; b.times q,o,b]

/-- Under local C² regularity the measured first and second derivatives of
the full adapted metric agree with every entry of the explicit jet matrix. -/
theorem paired_metric_two_jet {u v P Q : V → ℝ} {z : V}
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z) (d : V) (i j : Fin 3) :
    leafJet (fun y=>fullLeafMetric u v P Q d y (basisVector i) (basisVector j)) z=
      pairedShearJet (d 0*Real.exp (2*u z)) (d 1*Real.exp (-(2*u z+2*v z))) (d 2*Real.exp (2*v z))
        (leafJet u z) (leafJet v z) (leafJet P z) (leafJet Q z) i j := by
  let a:=fun y=>d 0*Real.exp (2*u y)
  let c:=fun y=>d 1*Real.exp (-(2*u y+2*v y))
  let b:=fun y=>d 2*Real.exp (2*v y)
  have sa : ContDiffAt ℝ 2 a z := contDiffAt_const.mul (contDiffAt_const.mul su).exp
  have sb : ContDiffAt ℝ 2 b z := contDiffAt_const.mul (contDiffAt_const.mul sv).exp
  have sc : ContDiffAt ℝ 2 c z := contDiffAt_const.mul ((contDiffAt_const.mul su).add (contDiffAt_const.mul sv)).neg.exp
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
      fullLeafMetric u v P Q d y (basisVector i) (basisVector j)=
        (!![a y+c y*P y*P y+b y*Q y*Q y,c y*P y,b y*Q y;c y*P y,c y,0;b y*Q y,0,b y] : Mat) i j := by
    fin_cases i <;> fin_cases j <;> simp [fullLeafMetric,a,b,c,basisVector]
  have off : leafJet (fun y=>b y*Q y) z=(((leafJet v z).scale 2).exponential (b z)).times (leafJet Q z) := by
    rw [leaf_jet_mul sb sq,bj]
  have offP := (leaf_jet_mul sc sp)
  rw [cj] at offP
  have top := leaf_jet_add (sa.add ((sc.mul sp).mul sp)) ((sb.mul sq).mul sq)
  rw [leaf_jet_add sa ((sc.mul sp).mul sp),leaf_jet_mul (sc.mul sp) sp,leaf_jet_mul (sb.mul sq) sq,offP,off,aj] at top
  simp_rw [rows]
  fin_cases i <;> fin_cases j <;> first | exact top | exact off | exact offP | exact cj | exact bj | exact leaf_jet_const 0 z

/-- Four-coordinate curvature evaluated on the measured jet of a developed
adapted metric. Both shifts vanish at the evaluation point. Their derivatives may be nonzero. -/
theorem centered_pair_flat {f : V → V} {u v P Q : V → ℝ} {z : V} (d : V)
    (pos : ∀ i,0<d i) (sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y)
    (su : ContDiffAt ℝ 2 u z) (sv : ContDiffAt ℝ 2 v z) (sp : ContDiffAt ℝ 2 P z) (sq : ContDiffAt ℝ 2 Q z) (pz : P z=0) (qz : Q z=0)
    (meter : ∀ᶠ y in 𝓝 z,∀ A B,Tilt.derivativeMetric f y A B=fullLeafMetric u v P Q d y A B) :
    let A:=d 0*Real.exp (2*u z)
    let C:=d 1*Real.exp (-(2*u z+2*v z))
    let B:=d 2*Real.exp (2*v z)
    ∀ i j k l,leafCurvature (pairedShearJet A C B (leafJet u z) (leafJet v z) (leafJet P z) (leafJet Q z)) ![A,C,B] i j k l=0 := by
  intro A C B i j k l
  let w : V := ![A,C,B]
  have frame : gram (fun i=>pd i f z) w := by
    intro m n
    have eq:=meter.self_of_nhds (basisVector m) (basisVector n)
    change dot (pd m f z) (pd n f z)=_ at eq
    change dot (pd m f z) (pd n f z)=_
    rw [eq];fin_cases m <;> fin_cases n <;> simp [fullLeafMetric,A,C,B,w,pz,qz,basisVector]
  have nw (i : Fin 3) : w i≠0 := by fin_cases i <;> apply mul_ne_zero (pos _).ne' (Real.exp_ne_zero _)
  have eq (m n : Fin 3) : leafJet (metricEntry f m n) z=pairedShearJet A C B (leafJet u z) (leafJet v z) (leafJet P z) (leafJet Q z) m n :=
    (leaf_jet_congr (meter.mono fun _ h=>h (basisVector m) (basisVector n))).trans (paired_metric_two_jet su sv sp sq d m n)
  exact (funext fun m => funext (eq m)) ▸ developed_metric_curvature_rows sf frame nw i j k l
end
end Ericksen.OneTwist
