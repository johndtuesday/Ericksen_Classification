import Ericksen.PhysicalCramerSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A true two-parameter family of orthogonal sphere frames. Its two axes
through parameter zero are the great circles used for the angular Hessian. -/
def rankChartFrame (E : Mat) (z : ℝ × ℝ) := circleRuler (circleRuler E 0 z.1) 1 z.2

/-- The radius and squared gradient image of the actual two-angle chart. -/
def angularRankMap (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (z : ℝ × ℝ) :=
  rankCoordinates T p r (rankChartFrame E z)

/-- The spherical rank map is twice differentiable near the mark whenever
the Cartesian strain entries are. The scalar extensions are independent of the
chosen moving tangent ruler. -/
theorem angular_rank_map_smooth (T : V → Mat) (p : V) (r : ℝ) (nr : r≠0) (E : Mat) (ort : E.transpose*E=1)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) (p+r • E 0)) :
    ContDiffAt ℝ 2 (angularRankMap T p r E) 0 := by
  let path:=fun z : ℝ × ℝ=>p+r • (rankChartFrame E z 0)
  have sm : ContDiff ℝ 2 path := by
    change ContDiff ℝ 2 (fun z : ℝ × ℝ=>p+r • (Real.cos z.2 • (Real.cos z.1 • E 0+Real.sin z.1 • E 1)+Real.sin z.2 • E 2))
    exact contDiff_const.add (contDiff_const.smul ((contDiff_snd.cos.smul ((contDiff_fst.cos.smul contDiff_const).add (contDiff_fst.sin.smul contDiff_const))).add (contDiff_snd.sin.smul contDiff_const)))
  have at0 : path 0=p+r • E 0:=by simp [path,rankChartFrame,circle_ruler_zero]
  have vals:=sphere_scalars_smooth T p r 0 _ reg
  have equal : angularRankMap T p r E=fun z=>(radialValue T p r (path z),angularSquareField T p r (path z)):=by
    funext z
    have sq:=sphere_scalar_values T p r nr (rankChartFrame E z)
      (circle_ruler_orthogonal _ (circle_ruler_orthogonal E ort 0 z.1) 1 z.2)
    exact Prod.ext sq.1.symm sq.2.symm
  rw [equal]
  exact ((at0 ▸ vals.1).comp (0 : ℝ × ℝ) sm.contDiffAt).prodMk ((at0 ▸ vals.2.1).comp _ sm.contDiffAt)

/-- The differential of a two-variable C¹ observation with triangular
directional columns (v,c) and (0,d) is onto if v and d are nonzero. -/
theorem triangular_rank_map_open {F : ℝ × ℝ → ℝ × ℝ} {v c d : ℝ} (nv : v≠0) (nd : d≠0)
    (sm : ContDiffAt ℝ 1 F 0)
    (n : HasDerivAt (fun t=>F (t,0)) (v,c) 0) (t : HasDerivAt (fun h=>F (0,h)) (0,d) 0) :
    map F (𝓝 0)=𝓝 (F 0) := by
  let A:=fderiv ℝ F 0
  have dn : HasDerivAt (fun t : ℝ=>(t,(0:ℝ))) (1,0) 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have dt : HasDerivAt (fun t : ℝ=>((0:ℝ),t)) (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have der:=sm.differentiableAt (by norm_num)
  have col1 : A (1,0)=(v,c):=(der.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ=>(t,0)) 0 dn).unique n
  have col2 : A (0,1)=(0,d):=(der.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ=>(0,t)) 0 dt).unique t
  apply (sm.hasStrictFDerivAt le_rfl).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro w
  let h:=w.1/v
  let k:=(w.2-h*c)/d
  refine ⟨h • (1,0)+k • (0,1),?_⟩
  change A (_+_)=w
  rw [map_add,map_smul,map_smul,col1,col2]
  ext <;> simp [h,k,smul_eq_mul] <;> field_simp [nv,nd] <;> ring

/-- On an adapted physical ray the two observed scalar coordinates have open
joint image in every parameter neighborhood whenever the transverse derivative
b of the angular speed is nonzero. No rank or image hypothesis is added. -/
theorem physical_rank_two_image {F : V → V} (p q : V) (r : ℝ) (hr : 0<r) (E : Mat) (ort : E.transpose*E=1)
    (reg : ContDiffAt ℝ 2 F (p+r • E 0)) (met : ∀ i j,ContDiffAt ℝ 2 (fun x=>pullMetric F x i j) (p+r • E 0))
    (law : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q)
    (pos : 0<angularCovector (sphereGram (pullMetric F) p r E) 0)
    (zero : angularCovector (sphereGram (pullMetric F) p r E) 1=0)
    (nb : gradientSpeedRate (circleGram (pullMetric F) p r E 1)≠0) :
    map (angularRankMap (pullMetric F) p r E) (𝓝 0)=𝓝 (rankCoordinates (pullMetric F) p r E) := by
  let T:=pullMetric F
  let G:=sphereGram T p r E
  let g:=circleGram T p r E
  let v:=angularCovector G 0
  let w:=angularRankMap T p r E
  have base (i) : g i 0=G:=by simp [g,G,sphereGram,circleGram,circle_ruler_zero,coneCircle]
  have jet:=physical_radius_angular_jets p q r hr.ne' E reg law
  have ds (i) : HasDerivAt (fun t=>gradientSquare (g i t)) (2*v*gradientSpeedRate (g i)) 0 := by
    have dv (j : Fin 2) : DifferentiableAt ℝ (fun t=>angularCovector (g i t) j) 0 :=
      (differentiableAt_const _).mul (parallel_curve_differentiable T p r E i (pullMetric_diff F reg) j.succ 0)
    have h:=gradient_speed_derivative (g i) pos (by rw [base]) (by rw [base,zero]) (dv 0).hasDerivAt (dv 1).hasDerivAt
    exact h.2 ▸ h.1
  have eq (i : Fin 2) (t : ℝ) : sphereGram T p r (circleRuler E i t)=g i t:=rfl
  have n : HasDerivAt (fun t=>w (t,0)) (v,2*v*gradientSpeedRate (g 0)) 0 := by
    simpa only [w,angularRankMap,rankCoordinates,rankChartFrame,circle_ruler_zero,eq] using (jet.1 0).prodMk (ds 0)
  have t : HasDerivAt (fun t=>w (0,t)) (0,2*v*gradientSpeedRate (g 1)) 0 := by
    have ht : HasDerivAt (fun t=>g 1 t 0 0) (angularCovector G 1) 0:=jet.1 1
    change angularCovector G 1=0 at zero
    rw [zero] at ht
    simpa only [w,angularRankMap,rankCoordinates,rankChartFrame,circle_ruler_zero,eq] using ht.prodMk (ds 1)
  have start : w 0=rankCoordinates T p r E := by simp [w,angularRankMap,rankChartFrame,circle_ruler_zero]
  rw [←start]
  exact triangular_rank_map_open pos.ne' (mul_ne_zero (mul_ne_zero (by norm_num) pos.ne') nb)
    ((angular_rank_map_smooth T p r hr.ne' E ort met).of_le (by decide)) n t

end
end Ericksen.Plane.Dilation
