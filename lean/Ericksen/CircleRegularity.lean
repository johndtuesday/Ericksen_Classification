import Ericksen.CircleThreshold

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Where both original orbit speeds and the intrinsic reciprocal are
nonzero, the actual physical scalar is C² on a germ. Only three derivatives
of the inverse are used, because the scalar contains its first derivative. -/
theorem intrinsic_reciprocal_regular (c : Chart) (s t : Generator 0) (y : V)
    (reg : ContDiffAt ℝ 3 (inverseCoord c) y) (nt : t.field y≠0) (ns : s.field (inverseCoord c y)≠0)
    (pos : 0 < intrinsicReciprocal c s t y) : ContDiffAt ℝ 2 (intrinsicReciprocal c s t) y := by
  let F:=inverseCoord c
  have sv (g : Generator 0) : ContDiff ℝ 2 g.field:=by
    change ContDiff ℝ 2 (fun z => (0:ℝ) • z+g.rotation z+g.translation)
    simp only [zero_smul,zero_add]; exact g.rotation.contDiff.add contDiff_const
  have df : ContDiffAt ℝ 2 F y:=reg.of_le (by decide)
  have tg:=(sv t).contDiffAt (x:=y)
  have sg:=(sv s).contDiffAt.comp y df
  have dots {a b : V → V} (ha : ContDiffAt ℝ 2 a y) (hb : ContDiffAt ℝ 2 b y) :
      ContDiffAt ℝ 2 (fun u => dot (a u) (b u)) y :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hb i)
  have u:=dots sg sg
  have v:=dots tg tg
  have nu : dot (s.field (F y)) (s.field (F y))≠0:=fun h => ns (dotProduct_self_eq_zero.mp h)
  have nv : dot (t.field y) (t.field y)≠0:=fun h => nt (dotProduct_self_eq_zero.mp h)
  let b (z : V) (i : Fin 3):=orbitTime t z (basisVector i)-orbitTime s (F z) (fderiv ℝ F z (basisVector i))
  have db : ContDiffAt ℝ 2 b y:=by
    apply contDiffAt_pi.mpr; intro i
    have col : ContDiffAt ℝ 2 (fun z => fderiv ℝ F z (basisVector i)) y:=
      (reg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact ((dots tg (contDiffAt_const (c:=(basisVector i : V)))).div v nv).sub ((dots sg col).div u nu)
  have positive := Real.sqrt_pos.mp (inv_pos.mp pos)
  exact ((v.mul (dots db db)).sqrt positive.ne').inv (Real.sqrt_pos.mpr positive).ne'

/-- On an admissible actual circle, positivity of the reciprocal at the mark
implies C² regularity in original physical arclength near the mark. -/
theorem circle_reciprocal_regular {d} (c : CircleData) (f : BasedFrame d) (h : c.Admissible f) (θ : ℝ)
    (pr : 0<circleReciprocal f c.source c.target c.axisPoint c.radius θ 0) :
    ContDiffAt ℝ 2 (circleReciprocal f c.source c.target c.axisPoint c.radius θ) 0 := by
  let C:=markedMeridianCircle c.target c.axisPoint f.point c.radius θ
  have b : C 0=f.point:=markedMeridianCircle_based ..
  have df : ContDiffAt ℝ 3 (inverseCoord f.chart) f.point:=
    (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞)≤⊤ from le_top))
  have pos : 0 < intrinsicReciprocal f.chart c.source c.target f.point:=by
    change 0 < intrinsicReciprocal f.chart c.source c.target (C 0) at pr; rwa [b] at pr
  have scalar:=intrinsic_reciprocal_regular f.chart c.source c.target f.point df
    (norm_pos_iff.mp (c.speed_pos.trans_le h.speeds.2.1))
    (norm_pos_iff.mp (c.speed_pos.trans_le h.speeds.1.1)) pos
  have curve : ContDiff ℝ 2 C:=by
    let angle (r : ℝ):=θ+r/c.radius
    have ang : ContDiff ℝ 2 angle:=contDiff_const.add (contDiff_id.div_const _)
    exact (contDiff_const.add ((contDiff_const.mul ang.cos).smul contDiff_const)).add
      ((contDiff_const.mul ang.sin).smul contDiff_const)
  exact (b.symm ▸ scalar).comp 0 curve.contDiffAt

end
end Ericksen.Plane
