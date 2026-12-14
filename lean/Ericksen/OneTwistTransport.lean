import Ericksen.PlaneMetricJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Ericksen.OneTwist
open Ericksen.Local Ericksen.Plane Ericksen.Local.Cartesian Filter Topology Metric Set
noncomputable section

private theorem coord_reg {f : V → ℝ} {z : V} (h : ContDiffAt ℝ 2 f z) (i : Fin 3) :
    DifferentiableAt ℝ (pd i f) z :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private theorem coord_commute {f : V → ℝ} {z : V} (h : ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    pd i (pd j f) z = pd j (pd i f) z := by
  have dd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have jet (a b : Fin 3) : pd a (pd b f) z = fderiv ℝ (fderiv ℝ f) z (basisVector a) (basisVector b) := by
    unfold pd; rw [fderiv_clm_apply dd (differentiableAt_const _)]; simp
  rw [jet,jet]; exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- Commuting Codazzi with the normal transport gives all three zero partials
at a marked point where q = Q_x is nonzero. The coordinates are (t,x,y). -/
theorem transported_shear_partials {G Q : V → ℝ} {z : V} (reg : ContDiffAt ℝ 2 G z)
    (dq : DifferentiableAt ℝ Q z) (shear : pd 1 Q z ≠ 0)
    (codazzi : pd 1 G =ᶠ[𝓝 z] fun _ => 0)
    (transport : pd 0 G =ᶠ[𝓝 z] fun y => Q y*pd 2 G y) : ∀ i, pd i G z=0 := by
  have zero (i : Fin 3) : pd i (pd 1 G) z=0 := by simpa [pd] using pd_congr codazzi i
  have mix := pd_congr transport 1
  rw [coord_commute reg 1 0,zero] at mix
  have prod : pd 1 (fun y => Q y*pd 2 G y) z=pd 1 Q z*pd 2 G z+Q z*pd 1 (pd 2 G) z := by
    change fderiv ℝ (fun y => Q y*pd 2 G y) z _ = _
    rw [fderiv_mul dq (coord_reg reg 2)]; simp [pd]; ring
  rw [prod,coord_commute reg 1 2,zero,mul_zero,add_zero] at mix
  have dy := (mul_eq_zero.mp mix.symm).resolve_left shear
  intro i
  fin_cases i
  · simpa [dy] using transport.self_of_nhds
  · exact codazzi.self_of_nhds
  · exact dy

/-- A single value of the transported shear represents the whole local germ;
no global connectedness or constancy in the transverse parameter is assumed. -/
theorem transported_shear_constant {G Q : V → ℝ} {z : V} (reg : ContDiffAt ℝ 2 G z)
    (sq : ContDiffAt ℝ 2 Q z) (shear : pd 1 Q z ≠ 0)
    (codazzi : pd 1 G =ᶠ[𝓝 z] fun _ => 0)
    (transport : pd 0 G =ᶠ[𝓝 z] fun y => Q y*pd 2 G y) : G =ᶠ[𝓝 z] fun _ => G z := by
  have near : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ G y ∧ fderiv ℝ G y=0 := by
    filter_upwards [reg.eventually (by norm_num),sq.eventually (by norm_num),
      (coord_reg sq 1).continuousAt.eventually_ne shear,eventually_eventually_nhds.mpr codazzi,
      eventually_eventually_nhds.mpr transport] with y rg rq nz c t
    refine ⟨rg.differentiableAt (by norm_num), ?_⟩
    have all := transported_shear_partials rg (rq.differentiableAt (by norm_num)) nz c t
    ext1 v
    conv_lhs => rw [← basis_sum v,map_sum]
    simp [map_smul,show ∀ i, fderiv ℝ G y (basisVector i)=0 from all]
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds z hr] with y hy
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun a ha => (ball ha).1.differentiableWithinAt) (fun a ha => (ball ha).2) hy (mem_ball_self hr)

/-- From G = B⁴Q_x constant and Q_y = 0 on the chart, the unscaled
orbit length has zero y derivative wherever B and Q_x are nonzero. -/
theorem leaf_length_y_zero {B Q : V → ℝ} {z : V} {G : ℝ} (sq : ContDiffAt ℝ 2 Q z)
    (db : DifferentiableAt ℝ B z) (nz : B z≠0) (shear : pd 1 Q z≠0)
    (shift : pd 2 Q =ᶠ[𝓝 z] fun _ => 0)
    (steady : (fun y => B y^4*pd 1 Q y) =ᶠ[𝓝 z] fun _ => G) : pd 2 B z=0 := by
  have qxy : pd 2 (pd 1 Q) z=0 := by rw [coord_commute sq]; simpa [pd] using pd_congr shift 1
  have jet := DFunLike.congr_fun ((((hasDerivAt_pow 4 (B z)).comp_hasFDerivAt z db.hasFDerivAt).mul (coord_reg sq 1).hasFDerivAt).fderiv)
    (basisVector (2:Fin 3))
  change pd 2 (fun y => B y^4*pd 1 Q y) z=_ at jet
  have right := pd_congr steady 2
  rw [jet] at right
  simp [pd,qxy,pd] at right
  change fderiv ℝ B z (basisVector (2:Fin 3))=0
  have nul : fderiv ℝ (pd 1 Q) z (basisVector (2:Fin 3))=0 := qxy
  simp only [pd] at nul
  rw [nul] at right
  rcases mul_eq_zero.mp (show (4*B z^3*pd 1 Q z)*fderiv ℝ B z (basisVector (2:Fin 3))=0 by
    unfold pd; linear_combination right) with h|h
  · exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)) shear) h)
  · exact h

/-- From the two shear transport laws in the D.1 chart, the physical
weight G = B⁴ Q_x has one nonzero constant value and B_y vanishes on a
smaller neighborhood. No condition on the transverse lapse is used. -/
theorem one_twist_initial_reduction {B G Q : V → ℝ} {z : V}
    (sb : ContDiffAt ℝ 2 B z) (sg : ContDiffAt ℝ 2 G z) (sq : ContDiffAt ℝ 2 Q z)
    (hb : 0<B z) (shear : pd 1 Q z≠0) (shift : pd 2 Q =ᶠ[𝓝 z] fun _ => 0)
    (weight : G =ᶠ[𝓝 z] fun y => B y^4*pd 1 Q y)
    (codazzi : pd 1 G =ᶠ[𝓝 z] fun _ => 0)
    (transport : pd 0 G =ᶠ[𝓝 z] fun y => Q y*pd 2 G y) :
    G z≠0 ∧ ∀ᶠ y in 𝓝 z, G y=G z ∧ pd 2 B y=0 := by
  have constant := transported_shear_constant sg sq shear codazzi transport
  have base := weight.self_of_nhds
  refine ⟨base ▸ mul_ne_zero (pow_ne_zero _ hb.ne') shear, ?_⟩
  have localWeight := eventually_eventually_nhds.mpr (weight.symm.trans constant)
  filter_upwards [constant,localWeight,eventually_eventually_nhds.mpr shift,
    sb.continuousAt.eventually_ne hb.ne', (coord_reg sq 1).continuousAt.eventually_ne shear,
    sq.eventually (by norm_num),sb.eventually (by norm_num)] with y c w s b nz qreg breg
  exact ⟨c,leaf_length_y_zero qreg (breg.differentiableAt (by norm_num)) b nz s w⟩

end
end Ericksen.OneTwist
