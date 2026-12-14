import Ericksen.ProperPoleCompanion
import Ericksen.NetNonnullPoleChart
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- One coordinate coefficient of the companion to the physical lapse form. -/
def poleCompanionEntry (L : Fin 3 → V → ℝ) (n a b : Fin 3) (c : ℝ) (y : V) :=
  c*(netLapseForm L n b y*netLapse L a y)

/-- The centered height is minus the companion covector on the proper field. -/
def properPoleHeight (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (X : V → V) (y : V) :=
  -(poleCompanionEntry L n i j (-t j) y*X y i+poleCompanionEntry L n j i (t i) y*X y j)

/-- Frame derivatives of an analytic lapse are analytic in the original
three principal coordinates, with the transverse parameter free. -/
theorem pole_lapse_reading_analytic {L : Fin 3 → V → ℝ} {p : V} (a : ∀ k,AnalyticAt ℝ (L k) p) (n i : Fin 3) :
    AnalyticAt ℝ (netLapseForm L n i) p := by
  rw [show netLapseForm L n i=_ from funext (netD_eq L i (netLapse L n))]
  exact (a i).neg.rexp'.mul (null_partial_analytic (a n).rexp' i)

/-- The two unnormalized companion entries are analytic in space and time. -/
theorem pole_companion_analytic {L : Fin 3 → V → ℝ} {p : V} (a : ∀ k,AnalyticAt ℝ (L k) p) (n i j : Fin 3) (c : ℝ) :
    AnalyticAt ℝ (poleCompanionEntry L n i j c) p :=
  analyticAt_const.mul ((pole_lapse_reading_analytic a n j).mul (a i).rexp')

/-- The diagonal similarity equation and the stationary frame lapse readings
give minus-one Lie weight to each companion coordinate covector. -/
theorem proper_companion_rate {L : Fin 3 → V → ℝ} {X : V → V} {w y : V} {n i j : Fin 3} (c : ℝ)
    (inj : Function.Injective w) (law : netCommonRate L w X 1 y)
    (reg : ∀ k,AnalyticAt ℝ (L k) y) (inv : along X (netLapseForm L n j) y=0) :
    along X (poleCompanionEntry L n i j c) y+poleCompanionEntry L n i j c y*pd i X y i= -poleCompanionEntry L n i j c y := by
  let a:=netLapseForm L n j
  let h:=netLapse L i
  have dh : along X h y=h y*along X (L i) y := by
    unfold along h netLapse;rw [(reg i).differentiableAt.hasFDerivAt.exp.fderiv];rfl
  have da : DifferentiableAt ℝ a y := (pole_lapse_reading_analytic reg n j).differentiableAt
  have dl : DifferentiableAt ℝ h y := (reg i).rexp'.differentiableAt
  have der : along X (poleCompanionEntry L n i j c) y=c*along X (fun z=>a z*h z) y := by
    change fderiv ℝ (fun z=>c*(a z*h z)) y (X y)=_
    rw [((da.mul dl).hasFDerivAt.const_mul c).fderiv]
    rfl
  have diag:=congrFun (net_common_axis_derivative (fun k=>(reg k).differentiableAt) inj law i) i
  simp only [Pi.smul_apply,basisVector,ite_true,smul_eq_mul,mul_one] at diag
  rw [der,net_rate_mul X da dl,dh,diag]
  change along X a y=0 at inv
  rw [inv];dsimp [poleCompanionEntry,a,h,netAxisRate];ring

/-- The explicit centered height has the two required spatial derivatives
and scales at rate minus one in the original physical coordinates. -/
theorem proper_height_readings {L : Fin 3 → V → ℝ} {t w p : V} {n i j : Fin 3} {X : V → V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) (inj : Function.Injective w)
    (reg : ∀ k,AnalyticAt ℝ (L k) p) (ax : AnalyticAt ℝ X p)
    (law : ∀ᶠ y in 𝓝 p,netCommonRate L w X 1 y) (tangent : ∀ᶠ y in 𝓝 p,X y n=0)
    (fixed : ∀ᶠ y in 𝓝 p,∀ k,along X (netLapseForm L n k) y=0)
    (hess : ∀ᶠ y in 𝓝 p,netPoleHessianZero L t n i j y) :
    let Z:=properPoleHeight L t n i j X
    AnalyticAt ℝ Z p ∧ ∀ᶠ y in 𝓝 p,
      pd i Z y=poleCompanionEntry L n i j (-t j) y ∧
      pd j Z y=poleCompanionEntry L n j i (t i) y ∧ along X Z y= -Z y := by
  intro Z
  let A:=poleCompanionEntry L n i j (-t j)
  let B:=poleCompanionEntry L n j i (t i)
  have az : AnalyticAt ℝ Z p := ((pole_companion_analytic reg n i j _).mul (analyticAt_pi_iff.mp ax i) |>.add
    ((pole_companion_analytic reg n j i _).mul (analyticAt_pi_iff.mp ax j))).neg
  refine ⟨az,?_⟩
  filter_upwards [eventually_all.mpr (fun k=>(reg k).eventually_analyticAt),law,tangent,fixed,hess] with y sm lr zero f par
  apply proper_centered_primitive ij ni nj zero lr.1 (pole_companion_analytic sm n i j _).differentiableAt
    (pole_companion_analytic sm n j i _).differentiableAt (net_lapse_companion_closed ij ni nj nz (fun k=>(sm k).contDiffAt) par).symm
  · rw [net_common_mixed_zero inj lr ij,mul_zero,add_zero]
    exact proper_companion_rate _ inj lr sm (f j)
  · rw [net_common_mixed_zero inj lr ij.symm,mul_zero,add_zero]
    exact proper_companion_rate _ inj lr sm (f i)
end
end Ericksen.OneTwist
