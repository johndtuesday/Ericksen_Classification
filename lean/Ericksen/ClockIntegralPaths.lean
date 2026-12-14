import Ericksen.ClockPicardCurves
import Ericksen.FlowIntegralPath
namespace Ericksen.Repeated
open Set Metric Filter Topology MeasureTheory Ericksen.Local Ericksen.Frame Ericksen.Plane
open scoped NNReal
noncomputable section

/-- A trajectory sampled on the closed unit interval at signed speed t. -/
def clockArc (G : V → ℝ → V) (h : ∀ y,Continuous (G y)) (t : ℝ) (y : V) : Arc V :=
  ⟨fun s=>G y (t*s.val),(h y).comp (continuous_const.mul continuous_subtype_val)⟩

/-- The signed-time Picard equation holds in the Banach space of continuous paths. -/
theorem clock_arc_integral {G : V → ℝ → V} (h : ∀ y,Continuous (G y)) (initial : ∀ y,G y 0=y)
    (F : C(V,V)) (ode : ∀ y t, |t|<1 → HasDerivAt (G y) (F (G y t)) t)
    {t : ℝ} (ht : |t|<1) (y : V) :
    clockArc G h t y = constantArc y + t • volterra (F.comp (clockArc G h t y)) := by
  apply ContinuousMap.ext
  intro s
  let q (a : ℝ) := G y (t*a)
  have der (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : HasDerivAt q (t • F (q a)) a := by
    have hb : |t*a|<1 := by rw [abs_mul,abs_of_nonneg ha.1];exact (mul_le_of_le_one_right (abs_nonneg t) ha.2).trans_lt ht
    simpa [q,Function.comp_def] using (ode y (t*a) hb).scomp a ((hasDerivAt_id a).const_mul t)
  have ce : Continuous (fun a=>t • F (q a)) := (F.continuous.comp ((h y).comp (continuous_const.mul continuous_id))).const_smul t
  have mem {a : ℝ} (ha : a∈uIcc 0 (s:ℝ)) : a∈Icc (0:ℝ) 1 := by
    rw [uIcc_of_le s.2.1] at ha
    exact ⟨ha.1,ha.2.trans s.2.2⟩
  have ft:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=(s:ℝ))
    (fun a ha=>der a (mem ha)) (ce.intervalIntegrable ..)
  have eq : (∫ a in (0:ℝ)..s.val,F.comp (clockArc G h t y) (clampTime a)) =
      ∫ a in (0:ℝ)..s.val,F (q a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    change F (G y (t*(projIcc 0 1 zero_le_one a : ℝ)))=_
    rw [projIcc_of_mem zero_le_one (mem ha)]
  change q s = y+t • (∫ a in (0:ℝ)..s.val,F.comp (clockArc G h t y) (clampTime a))
  rw [eq,←intervalIntegral.integral_smul,ft,show q 0=y by simp [q,initial]]
  abel

/-- The displacement estimate forces uniform convergence of the rescaled paths
at zero time even before joint regularity in the initial value has been established. -/
theorem clock_arc_limit {G : V → ℝ → V} (h : ∀ y,Continuous (G y)) {C : ℝ≥0}
    (bound : ∀ y t, |t|<1 → dist (G y t) y≤C*|t|) (x : V) :
    Tendsto (fun z : ℝ×V=>clockArc G h z.1 z.2) (𝓝 (0,x)) (𝓝 (constantArc x)) := by
  have small : ∀ᶠ z : ℝ×V in 𝓝 (0,x), |z.1|<1 :=
    (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by simp))
  have lim : Tendsto (fun z : ℝ×V=>(C:ℝ)*|z.1|+dist z.2 x) (𝓝 (0,x)) (𝓝 0) := by
    have ct : Continuous (fun z : ℝ×V=>(C:ℝ)*|z.1|+dist z.2 x) := (continuous_const.mul continuous_fst.abs).add (continuous_snd.dist continuous_const)
    simpa using ct.tendsto (0,x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) _ lim
  filter_upwards [small] with z hz
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  change ‖G z.2 (z.1*i.val)-x‖≤_
  rw [← dist_eq_norm]
  change dist (G z.2 (z.1*i.val)) x≤_
  have e : |z.1*i.val|≤|z.1| := by rw [abs_mul,abs_of_nonneg i.2.1]; exact mul_le_of_le_one_right (abs_nonneg _) i.2.2
  exact (dist_triangle _ z.2 x).trans (add_le_add_right ((bound _ _ (e.trans_lt hz)).trans (mul_le_mul_of_nonneg_left e C.2)) _)

end
end Ericksen.Repeated
