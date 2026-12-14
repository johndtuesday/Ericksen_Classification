import Ericksen.NetPolynomialFields
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame
  Ericksen.Phase Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A single actual frame bracket gives a scalar equation between derivatives of
two table entries. The first-order equations must hold on a neighborhood. -/
theorem net_table_commutator {e : Fin 3 → V → V} {B : Fin 6 → V → ℝ} {Z : Fin 3 → V → ℝ}
    {y : V} (se : ∀ i, DifferentiableAt ℝ (e i) y) (sb : ∀ k, ContDiffAt ℝ 2 (B k) y)
    (tab : ∀ᶠ t in 𝓝 y, ∀ i k, along (e i) (B k) t =
      netNormalizedTable (fun l => B l t) (fun l => Z l t) k i)
    (i j : Fin 3) (k : Fin 6) (s v : ℝ)
    (br : bracket (e i) (e j) y = s • e i y + v • e j y) :
    let R := fun dir t => netNormalizedTable (fun l => B l t) (fun l => Z l t) k dir
    along (e i) (R j) y - along (e j) (R i) y = s*R i y + v*R j y := by
  intro R
  have eq (dir : Fin 3) : along (e dir) (B k) =ᶠ[𝓝 y] R dir := tab.mono fun t h => h dir k
  have swap (dir dir' : Fin 3) : along (e dir) (along (e dir') (B k)) y = along (e dir) (R dir') y :=
    DFunLike.congr_fun ((eq dir').fderiv_eq (𝕜:=ℝ)) _
  have v' := commutes_on_scalar (e i) (e j) (B k) y (sb k) (se i) (se j)
  rw [br,map_add,map_smul,map_smul,swap,swap] at v'
  rw [←(eq i).self_of_nhds,←(eq j).self_of_nhds]
  exact v'

/-- The signed array following (F.2) determines each of the nine auxiliary
velocities. Its inputs are (F.1) on a germ, regularity at the mark, and
the three cyclic frame brackets at that mark. -/
theorem net_auxiliary_rates {e : Fin 3 → V → V} {B : Fin 6 → V → ℝ} {Z : Fin 3 → V → ℝ}
    {y : V} (se : ∀ i, DifferentiableAt ℝ (e i) y) (sb : ∀ k, ContDiffAt ℝ 2 (B k) y)
    (dz : ∀ l, DifferentiableAt ℝ (Z l) y)
    (tab : ∀ᶠ t in 𝓝 y, ∀ i k, along (e i) (B k) t =
      netNormalizedTable (fun l => B l t) (fun l => Z l t) k i)
    (br01 : bracket (e 0) (e 1) y = B 4 y • e 0 y + B 5 y • e 1 y)
    (br12 : bracket (e 1) (e 2) y = B 0 y • e 1 y + B 1 y • e 2 y)
    (br20 : bracket (e 2) (e 0) y = B 3 y • e 2 y + B 2 y • e 0 y)
    (l dir : Fin 3) :
    along (e dir) (Z l) y = netAuxRule (fun k => B k y) (fun k => Z k y) l dir := by
  have db (k : Fin 6) := (sb k).differentiableAt (by decide)
  have br02 : bracket (e 0) (e 2) y = (-B 2 y) • e 0 y + (-B 3 y) • e 2 y := by
    rw [show bracket (e 0) (e 2) y = -bracket (e 2) (e 0) y by unfold bracket; abel,br20]
    simp [neg_smul,add_comm]
  have neg (i : Fin 3) (f : V → ℝ) : along (e i) (fun t => -f t) y = -along (e i) f y := by simp [along,fderiv_neg]
  have sq (i : Fin 3) (f : V → ℝ) (df : DifferentiableAt ℝ f y) :
      along (e i) (fun t => f t ^ 2) y = 2*f y*along (e i) f y := by
    simp only [pow_two,net_rate_mul _ df df]; ring
  have const (i : Fin 3) (v : ℝ) : along (e i) (fun _ => v) y = 0 := by simp [along]
  have atMark := tab.self_of_nhds
  have rate00 : along (e 0) (B 0) y = B 5 y*(B 0 y+B 2 y) := atMark 0 0
  have rate01 : along (e 0) (B 1) y = -B 3 y*(B 1 y+B 4 y) := atMark 0 1
  have rate02 : along (e 0) (B 2) y = Z 2 y+(B 0 y-2*B 2 y)*(B 3 y+B 5 y)+3*B 2 y*B 5 y := atMark 0 2
  have rate03 : along (e 0) (B 3) y = -B 3 y^2+B 1 y*B 4 y := atMark 0 3
  have rate04 : along (e 0) (B 4) y = Z 0 y-3*B 1 y*B 5 y+3*B 5 y*(B 1 y+B 4 y)-(B 3 y+B 5 y)*(B 1 y+B 4 y) := atMark 0 4
  have rate05 : along (e 0) (B 5) y = B 5 y^2+B 0 y*B 2 y := atMark 0 5
  have rate10 : along (e 1) (B 0) y = Z 1 y+3*B 0 y*B 1 y-(B 0 y+B 2 y)*(B 1 y+B 4 y) := atMark 1 0
  have rate11 : along (e 1) (B 1) y = B 1 y^2-B 3 y*B 5 y := atMark 1 1
  have rate12 : along (e 1) (B 2) y = -B 4 y*(B 0 y+B 2 y) := atMark 1 2
  have rate13 : along (e 1) (B 3) y = B 1 y*(B 3 y+B 5 y) := atMark 1 3
  have rate14 : along (e 1) (B 4) y = -B 4 y^2+B 0 y*B 2 y := atMark 1 4
  have rate15 : along (e 1) (B 5) y = Z 0 y := atMark 1 5
  have rate20 : along (e 2) (B 0) y = -B 0 y^2-B 3 y*B 5 y := atMark 2 0
  have rate21 : along (e 2) (B 1) y = Z 1 y := atMark 2 1
  have rate22 : along (e 2) (B 2) y = B 2 y^2-B 1 y*B 4 y := atMark 2 2
  have rate23 : along (e 2) (B 3) y = Z 2 y := atMark 2 3
  have rate24 : along (e 2) (B 4) y = B 2 y*(B 1 y+B 4 y) := atMark 2 4
  have rate25 : along (e 2) (B 5) y = -B 0 y*(B 3 y+B 5 y) := atMark 2 5
  fin_cases l <;> fin_cases dir
  · -- [E1,E2] v isolates E1 a with coefficient +1.
    have h := net_table_commutator se sb tab 0 1 5 _ _ br01
    change along (e 0) (fun t => Z 0 t) y -
      along (e 1) (fun t => B 5 t^2+B 0 t*B 2 t) y =
      B 4 y*(B 5 y^2+B 0 y*B 2 y) + B 5 y*(Z 0 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 0) (Z 0) y = 3*Z 0 y*B 5 y + Z 1 y*B 2 y - B 0 y^2*B 4 y + 2*B 0 y*B 2 y*B 1 y - B 0 y*B 2 y*B 4 y - B 2 y^2*B 1 y - B 2 y^2*B 4 y + B 4 y*B 5 y^2
    linear_combination h
  · -- [E1,E2] s isolates E2 a with coefficient -1.
    have h := net_table_commutator se sb tab 0 1 4 _ _ br01
    change along (e 0) (fun t => -B 4 t^2+B 0 t*B 2 t) y -
      along (e 1) (fun t => Z 0 t-3*B 1 t*B 5 t+3*B 5 t*(B 1 t+B 4 t)-(B 3 t+B 5 t)*(B 1 t+B 4 t)) y =
      B 4 y*(Z 0 y-3*B 1 y*B 5 y+3*B 5 y*(B 1 y+B 4 y)-(B 3 y+B 5 y)*(B 1 y+B 4 y)) + B 5 y*(-B 4 y^2+B 0 y*B 2 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 1) (Z 0) y = Z 0 y*B 1 y - 5*Z 0 y*B 4 y + Z 2 y*B 0 y + B 0 y^2*B 3 y + B 0 y^2*B 5 y - B 0 y*B 2 y*B 3 y - B 0 y*B 2 y*B 5 y + B 2 y^2*B 5 y + 2*B 1 y^2*B 3 y + 2*B 1 y^2*B 5 y + 4*B 1 y*B 4 y*B 3 y + 4*B 1 y*B 4 y*B 5 y + 2*B 4 y^2*B 3 y - 3*B 4 y^2*B 5 y - B 3 y^2*B 5 y - B 3 y*B 5 y^2
    linear_combination -h
  · -- [E2,E3] v isolates E3 a with coefficient -1.
    have h := net_table_commutator se sb tab 1 2 5 _ _ br12
    change along (e 1) (fun t => -B 0 t*(B 3 t+B 5 t)) y -
      along (e 2) (fun t => Z 0 t) y =
      B 0 y*(Z 0 y) + B 1 y*(-B 0 y*(B 3 y+B 5 y)) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 2) (Z 0) y = -2*Z 0 y*B 0 y - Z 1 y*B 3 y - Z 1 y*B 5 y - 2*B 0 y*B 1 y*B 3 y - 2*B 0 y*B 1 y*B 5 y + B 0 y*B 4 y*B 3 y + B 0 y*B 4 y*B 5 y + B 2 y*B 1 y*B 3 y + B 2 y*B 1 y*B 5 y + B 2 y*B 4 y*B 3 y + B 2 y*B 4 y*B 5 y
    linear_combination -h
  · -- [E1,E3] r isolates E1 b with coefficient +1.
    have h := net_table_commutator se sb tab 0 2 1 _ _ br02
    change along (e 0) (fun t => Z 1 t) y -
      along (e 2) (fun t => -B 3 t*(B 1 t+B 4 t)) y =
      -B 2 y*(-B 3 y*(B 1 y+B 4 y)) + -B 3 y*(Z 1 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 0) (Z 1) y = -2*Z 1 y*B 3 y - Z 2 y*B 1 y - Z 2 y*B 4 y
    linear_combination h
  · -- [E2,E3] r isolates E2 b with coefficient +1.
    have h := net_table_commutator se sb tab 1 2 1 _ _ br12
    change along (e 1) (fun t => Z 1 t) y -
      along (e 2) (fun t => B 1 t^2-B 3 t*B 5 t) y =
      B 0 y*(B 1 y^2-B 3 y*B 5 y) + B 1 y*(Z 1 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 1) (Z 1) y = 3*Z 1 y*B 1 y - Z 2 y*B 5 y + B 0 y*B 1 y^2 + B 0 y*B 3 y^2
    linear_combination h
  · -- [E2,E3] p isolates E3 b with coefficient -1.
    have h := net_table_commutator se sb tab 1 2 0 _ _ br12
    change along (e 1) (fun t => -B 0 t^2-B 3 t*B 5 t) y -
      along (e 2) (fun t => Z 1 t+3*B 0 t*B 1 t-(B 0 t+B 2 t)*(B 1 t+B 4 t)) y =
      B 0 y*(Z 1 y+3*B 0 y*B 1 y-(B 0 y+B 2 y)*(B 1 y+B 4 y)) + B 1 y*(-B 0 y^2-B 3 y*B 5 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 2) (Z 1) y = -Z 0 y*B 3 y - 5*Z 1 y*B 0 y + Z 1 y*B 2 y - 3*B 0 y^2*B 1 y + 2*B 0 y^2*B 4 y + 4*B 0 y*B 2 y*B 1 y + 4*B 0 y*B 2 y*B 4 y + 2*B 2 y^2*B 1 y + 2*B 2 y^2*B 4 y - B 1 y^2*B 4 y - B 1 y*B 4 y^2 + 2*B 1 y*B 3 y*B 5 y - B 1 y*B 5 y^2 - B 4 y*B 3 y*B 5 y
    linear_combination -h
  · -- [E1,E3] u isolates E1 c with coefficient +1.
    have h := net_table_commutator se sb tab 0 2 3 _ _ br02
    change along (e 0) (fun t => Z 2 t) y -
      along (e 2) (fun t => -B 3 t^2+B 1 t*B 4 t) y =
      -B 2 y*(-B 3 y^2+B 1 y*B 4 y) + -B 3 y*(Z 2 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 0) (Z 2) y = Z 1 y*B 4 y - 3*Z 2 y*B 3 y + B 2 y*B 1 y^2 + B 2 y*B 3 y^2
    linear_combination h
  · -- [E2,E3] u isolates E2 c with coefficient +1.
    have h := net_table_commutator se sb tab 1 2 3 _ _ br12
    change along (e 1) (fun t => Z 2 t) y -
      along (e 2) (fun t => B 1 t*(B 3 t+B 5 t)) y =
      B 0 y*(B 1 y*(B 3 y+B 5 y)) + B 1 y*(Z 2 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 1) (Z 2) y = Z 1 y*B 3 y + Z 1 y*B 5 y + 2*Z 2 y*B 1 y
    linear_combination h
  · -- [E1,E3] q isolates E3 c with coefficient -1.
    have h := net_table_commutator se sb tab 0 2 2 _ _ br02
    change along (e 0) (fun t => B 2 t^2-B 1 t*B 4 t) y -
      along (e 2) (fun t => Z 2 t+(B 0 t-2*B 2 t)*(B 3 t+B 5 t)+3*B 2 t*B 5 t) y =
      -B 2 y*(Z 2 y+(B 0 y-2*B 2 y)*(B 3 y+B 5 y)+3*B 2 y*B 5 y) + -B 3 y*(B 2 y^2-B 1 y*B 4 y) at h
    simp (disch := fun_prop) only [net_rate_add,net_rate_sub,net_rate_mul,sq,neg,const] at h
    simp only [rate00,rate01,rate02,rate03,rate04,rate05,rate10,rate11,rate12,rate13,rate14,rate15,rate20,rate21,rate22,rate23,rate24,rate25] at h
    change along (e 2) (Z 2) y = -Z 0 y*B 1 y - Z 2 y*B 0 y + 5*Z 2 y*B 2 y + 2*B 0 y^2*B 3 y + 2*B 0 y^2*B 5 y + 4*B 0 y*B 2 y*B 3 y + 4*B 0 y*B 2 y*B 5 y - 3*B 2 y^2*B 3 y + 2*B 2 y^2*B 5 y + B 1 y^2*B 3 y + B 1 y^2*B 5 y - B 1 y*B 4 y*B 3 y - B 1 y*B 4 y*B 5 y + B 4 y^2*B 3 y + B 3 y^2*B 5 y + B 3 y*B 5 y^2
    linear_combination -h
end
end Ericksen.OneTwist
