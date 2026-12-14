import Ericksen.NullCodazziCoordinates
namespace Ericksen.OneTwist
open Set Filter Topology Metric MeasureTheory Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The time-dependent anchor keeps the two spatial coordinates of the
marked point. It evaluates all integration constants on one fixed section. -/
def nullTimeAnchor (p : V) (t : ℝ) : V := ![t,p 1,p 2]

/-- The anchor is analytic and meets the marked point at its time. -/
theorem null_time_anchor_properties (p : V) :
    nullTimeAnchor p (p 0)=p ∧ AnalyticAt ℝ (nullTimeAnchor p) (p 0) := by
  constructor
  · funext i; fin_cases i <;> rfl
  · apply analyticAt_pi_iff.mpr; intro i; fin_cases i
    exact analyticAt_id
    exact analyticAt_const
    exact analyticAt_const

/-- A scalar with zero spatial gradient near a mark equals its value on
the fixed time section. This includes analytic dependence of that value on
time if the original field is jointly analytic. -/
theorem null_leaf_constant {f : V → ℝ} {p : V} (af : AnalyticAt ℝ f p)
    (dx : pd 1 f =ᶠ[𝓝 p] 0) (dz : pd 2 f =ᶠ[𝓝 p] 0) :
    AnalyticAt ℝ (f ∘ nullTimeAnchor p) (p 0) ∧
    ∀ᶠ y in 𝓝 p, f y=f (nullTimeAnchor p (y 0)) := by
  obtain ⟨base,anchor⟩ := null_time_anchor_properties p
  refine ⟨(base ▸ af : AnalyticAt ℝ f (nullTimeAnchor p (p 0))).comp anchor,?_⟩
  obtain ⟨r,pr,good⟩ := Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (dx.and dz))
  filter_upwards [Metric.ball_mem_nhds p pr] with y hy
  let w := leafHorizontal (y-p)
  let path := fun t : ℝ => y+(t-1) • w
  have first : w 0=0 := by simp [w,leafHorizontal,basisVector]
  have exp : w=w 1 • basisVector 1+w 2 • basisVector 2 := by
    funext i;fin_cases i <;> simp [basisVector,first]
  have rate (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) : HasDerivAt (fun t => f (path t)) 0 s := by
    have h : s∈Icc (0:ℝ) 1 := by rwa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at hs
    have mem : path s ∈ ball p r := by
      have e : leafRay p y ⟨s,h⟩ = path s := (leaf_ray_calculus p y).2 _
      rw [← e]; exact leaf_ray_mem_ball pr hy _
    obtain ⟨a,x,z⟩ := good mem
    have dp : HasDerivAt path w s := by
      simpa [path] using (((hasDerivAt_id' s).sub_const 1).smul_const w).const_add y
    apply (a.differentiableAt.hasFDerivAt.comp_hasDerivAt s dp).congr_deriv
    conv_lhs => rw [exp,map_add,map_smul,map_smul]
    change w 1*pd 1 f (path s)+w 2*pd 2 f (path s)=0
    rw [x,z];simp
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt rate (intervalIntegrable_const (μ:=volume))
  have h0 : path 0=nullTimeAnchor p (y 0) := by
    funext i;fin_cases i <;> simp [path,w,nullTimeAnchor,leafHorizontal,basisVector]
  simpa [path,h0] using (sub_eq_zero.mp (show f y-f (path 0)=0 by simpa [path] using ft.symm))

/-- Partial differentiation respects equality on a germ, also after a
subsequent restriction of the neighborhood. -/
theorem null_partial_congr {p : V} {f g : V → ℝ} (h : f =ᶠ[𝓝 p] g) (i : Fin 3) :
    pd i f =ᶠ[𝓝 p] pd i g := (eventually_eventually_nhds.mpr h).mono fun _ e => pd_congr e i

/-- The constant-time, lapse, and height readings differentiate to their
corresponding Cartesian basis entries. -/
theorem null_coordinate_partial (i j : Fin 3) (y : V) :
    pd i (fun v : V => v j) y = basisVector i j :=
  DFunLike.congr_fun ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt (x:=y)).fderiv _

/-- Differentiation rules for the spatial directional readings used in the
symmetric velocity equation and affine changes of the potential. -/
theorem null_partial_rules {y : V} {f g : V → ℝ} (df : DifferentiableAt ℝ f y)
    (dg : DifferentiableAt ℝ g y) (i : Fin 3) :
    pd i (fun z => f z+g z) y=pd i f y+pd i g y ∧
    pd i (fun z => f z-g z) y=pd i f y-pd i g y ∧
    pd i (fun z => f z*g z) y=pd i f y*g y+f y*pd i g y := by
  refine ⟨DFunLike.congr_fun (df.hasFDerivAt.add dg.hasFDerivAt).fderiv _,
    DFunLike.congr_fun (df.hasFDerivAt.sub dg.hasFDerivAt).fderiv _,?_⟩
  have h := DFunLike.congr_fun (df.hasFDerivAt.mul dg.hasFDerivAt).fderiv (basisVector i)
  simpa [pd,add_comm,mul_comm] using h

end
end Ericksen.OneTwist
