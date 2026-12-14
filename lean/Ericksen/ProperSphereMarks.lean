import Ericksen.ProperReciprocalGerm
import Ericksen.CircleRegularity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Fixed data for target-ruler curves on a centered sphere and a
compact off-axis band of material displacements at fixed force slopes. -/
structure ProperSphereBand where
  material : Generator 1
  spatial : Generator 1
  sourceCenter : V
  targetCenter : V
  source_zero : material.field sourceCenter=0
  target_zero : spatial.field targetCenter=0
  band : Set V
  compact_band : IsCompact band
  off_axis : ∀ z∈band,material.rotation z≠0
  radius : ℝ
  radius_pos : 0<radius
  accelerationBound : ℝ
  forwardSlope : ℝ
  inverseSlope : ℝ

/-- Physical data for a marked unit-speed target curve: sphere tangency,
bounded acceleration, membership of the material band and the two measured
force slopes. Only the position and tangent at the mark enter the sphere test. -/
structure ProperSphereMark {d} (c : ProperSphereBand) (f : BasedFrame d) (C : ℝ → V) : Prop where
  material_band : f.chart.base.coords-c.sourceCenter∈c.band
  matched : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (c.material.field x)=c.spatial.field (placed f.chart x)
  forward : dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (c.material.field f.chart.base.coords)=c.forwardSlope
  inverse : dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (c.spatial.field f.point)=c.inverseSlope
  based : C 0=f.point
  regular : ContDiffAt ℝ 2 C 0
  sphere : dot (f.point-c.targetCenter) (f.point-c.targetCenter)=c.radius^2
  unit : dot (deriv C 0) (deriv C 0)=1
  tangent : dot (f.point-c.targetCenter) (deriv C 0)=0
  acceleration : ‖deriv (deriv C) 0‖≤c.accelerationBound

/-- The radial component of a unit-rate proper generator is unchanged
by its rotation. Hence a nonzero sphere tangent cannot be parallel to it. -/
theorem proper_sphere_transverse (D : Generator 1) (x w : V) (nx : x≠0) (nw : w≠0) (orth : dot x w=0) :
    ∀ a : ℝ,w≠a • properIncrement D x := by
  have sym : dot (D.rotation x) x=dot x (D.rotation x):=by simp [dot,mul_comm]
  have perp:=D.skew x x;rw [sym] at perp
  have rad : dot x (properIncrement D x)=dot x x:=by
    change dotProduct x (x+D.rotation x)=_;rw [dotProduct_add];change dot x x + dot x (D.rotation x)=_;linarith
  intro a par
  rw [par] at orth
  change dotProduct x (a • properIncrement D x)=0 at orth
  rw [dotProduct_smul,smul_eq_mul] at orth
  have eq : a=0:=(mul_eq_zero.mp orth).resolve_right (rad.trans_ne (fun h=>nx (dotProduct_self_eq_zero.mp h)))
  exact nw (by simpa only [eq,zero_smul] using par)

/-- Sphere radii and unit tangents range in compact Euclidean levels. A
subsequence has a limiting physical velocity and tangent which are transverse,
including for a spatial generator with zero rotation. -/
theorem proper_sphere_subsequence {d} (c : ProperSphereBand) (g : ℕ → BasedFrame d) (C : ℕ → ℝ → V)
    (ok : ∀ n,ProperSphereMark c (g n) (C n)) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,
      Tendsto (fun n=>c.spatial.field (g (φ n)).point) atTop (𝓝 u) ∧
      Tendsto (fun n=>deriv (C (φ n)) 0) atTop (𝓝 v) ∧ ∀ a : ℝ,v≠a • u := by
  let x n:=(g n).point-c.targetCenter;let w n:=deriv (C n) 0
  have mem n : (x n,w n)∈{v : V | dot v v=c.radius^2} ×ˢ {v : V | dot v v=1}:=⟨(ok n).sphere,(ok n).unit⟩
  obtain ⟨⟨z,v⟩,⟨hz,hv⟩,φ,mi,lim⟩:=((compact_spin_level (c.radius^2)).prod (compact_spin_level 1)).tendsto_subseq mem
  have lz : Tendsto (fun n=>x (φ n)) atTop (𝓝 z):=continuous_fst.continuousAt.tendsto.comp lim
  have lv : Tendsto (fun n=>w (φ n)) atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp lim
  have ct : Continuous (fun y : V×V=>dot y.1 y.2):=by unfold dot;fun_prop
  have ort : dot z v=0:=tendsto_nhds_unique (ct.continuousAt.tendsto.comp lim) (tendsto_const_nhds.congr fun n=>(ok (φ n)).tangent.symm)
  have zn : z≠0:=by intro e;change dot z z=c.radius^2 at hz;rw [e] at hz;simp [dot] at hz;exact (sq_pos_of_pos c.radius_pos).ne' hz.symm
  have vn : v≠0:=by intro e;change dot v v=1 at hv;rw [e] at hv;norm_num [dot] at hv
  exact ⟨φ,mi,_,v,((properIncrement c.spatial).continuous.continuousAt.tendsto.comp lz).congr
    (fun n=>(proper_center_increment _ _ _ c.target_zero).symm),lv,proper_sphere_transverse _ _ _ zn vn ort⟩

/-- Where both original orbit speeds and the intrinsic reciprocal are
nonzero, the actual physical scalar is C² on a germ. Only three derivatives
of the inverse are used, because the scalar contains its first derivative. -/
theorem proper_cartesian_regular (F : V → V) (s t : Generator 1) (y : V)
    (reg : ContDiffAt ℝ 3 F y) (nt : t.field y≠0) (ns : s.field (F y)≠0)
    (pos : 0 < properCartesianReciprocal F t s y) : ContDiffAt ℝ 2 (properCartesianReciprocal F t s) y := by
  have sv (g : Generator 1) : ContDiff ℝ 2 g.field:=by
    change ContDiff ℝ 2 (fun z => (1:ℝ) • z+g.rotation z+g.translation)
    simp only [one_smul]; exact (contDiff_id.add g.rotation.contDiff).add contDiff_const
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
  let b (z : V) (i : Fin 3):=dot (t.field z) (basisVector i)/dot (t.field z) (t.field z)-dot (s.field (F z)) (fderiv ℝ F z (basisVector i))/dot (s.field (F z)) (s.field (F z))
  have db : ContDiffAt ℝ 2 b y:=by
    apply contDiffAt_pi.mpr; intro i
    have col : ContDiffAt ℝ 2 (fun z => fderiv ℝ F z (basisVector i)) y:=
      (reg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact ((dots tg (contDiffAt_const (c:=(basisVector i : V)))).div v nv).sub ((dots sg col).div u nu)
  have positive := Real.sqrt_pos.mp (inv_pos.mp pos)
  exact ((v.mul (dots db db)).sqrt positive.ne').inv (Real.sqrt_pos.mpr positive).ne'

end
end Ericksen.Plane.Dilation
