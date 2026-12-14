import Ericksen.GlobalCutoffFlow
import Ericksen.CompactFlow
namespace Ericksen.Repeated
open Set Metric Filter Topology Ericksen.Local Ericksen.Frame
open scoped NNReal ContDiff
noncomputable section

/-- A C³ field germ on the Cartesian chart has a compactly supported C³
representative, equal to it on a neighborhood of the specified point. -/
theorem clock_field_cutoff {b : V → V} {x : V} (s : ContDiffAt ℝ 3 b x) :
    ∃ f : V → V, ContDiff ℝ 3 f ∧ HasCompactSupport f ∧ f =ᶠ[𝓝 x] b := by
  obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp (s.eventually (by decide))
  let bump : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let f := fun y=>bump y • b y
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun y=>?_ ),bump.hasCompactSupport.smul_right,?_⟩
  · by_cases hy : y ∈ ball x r
    · exact bump.contDiff.contDiffAt.smul (h hy)
    · have sep : r/2 < dist y x := by have e:=not_lt.mp (fun k=>hy (mem_ball.mpr k));linarith
      have law : f =ᶠ[𝓝 y] fun _=>0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds sep)] with z hz
        change bump z • b z = 0
        rw [bump.zero_of_le_dist (show bump.rOut ≤ dist z x from hz.le),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq law
  · filter_upwards [bump.eventuallyEq_one_of_mem_ball (mem_ball_self bump.rIn_pos)] with y hy
    simp [f,show bump y=1 from hy]

/-- Picard curves from every starting point for one bounded Lipschitz field, with
one two-sided time interval and a displacement bound uniform in the starting point. -/
theorem clock_picard_curves {f : V → V} (s : ContDiff ℝ 3 f) (compact : HasCompactSupport f) :
    ∃ (G : V → ℝ → V) (C : ℝ≥0), ∀ y, Continuous (G y) ∧ G y 0=y ∧
      ∀ t : ℝ, |t|<1 → HasDerivAt (G y) (f (G y t)) t ∧ dist (G y t) y ≤ C*|t| := by
  obtain ⟨c,hc⟩:=compact.exists_bound_of_continuous s.continuous
  let C : ℝ≥0 := ⟨max c 1,by positivity⟩
  obtain ⟨k,lip⟩:=ContDiff.lipschitzWith_of_hasCompactSupport compact s (by decide)
  have solve (y : V) : ∃ g : ℝ → V, Continuous g ∧ g 0=y ∧
      ∀ t : ℝ, |t|<1 → HasDerivAt g (f (g t)) t ∧ dist (g t) y≤C*|t| := by
    have spec : IsPicardLindelof (fun _=>f) (-2) 0 2 y k (C*2) C :=
      ⟨by constructor <;> norm_num,by norm_num,fun _ _=>lip.lipschitzOnWith,fun _ _=>continuousOn_const,
        fun _ _ z _=>(hc z).trans (le_max_left ..),by norm_num⟩
    let D : PicardLindelof V := ⟨fun _=>f,-2,2,⟨0,spec.ht₀⟩,y,C,C*2,k,spec⟩
    obtain ⟨q,hq⟩:=D.exists_fixed
    refine ⟨q ∘ D.proj,q.continuous.comp (continuous_projIcc ..),?_,?_⟩
    · exact (congrArg q (D.proj_coe D.t₀)).trans q.map_t₀
    · intro t ht
      have hs := abs_lt.mp ht
      have mem : t∈Ioo D.tMin D.tMax := by change -2<t ∧ t<2; constructor <;> linarith [hs.1,hs.2]
      let a : Icc D.tMin D.tMax := ⟨t,Ioo_subset_Icc_self mem⟩
      have da:=q.hasDerivWithinAt_next a
      rw [hq] at da
      have at_t : D.proj t=a := Subtype.ext (D.proj_of_mem a.2)
      change HasDerivAt _ (f (q (D.proj t))) t ∧ dist (q (D.proj t)) y≤_
      rw [at_t]
      refine ⟨da.hasDerivAt (Icc_mem_nhds mem.1 mem.2),?_⟩
      calc
        dist (q a) y = dist (q a) (q D.t₀) := by rw [q.map_t₀]
        _ ≤ D.C * dist a D.t₀ := q.lipschitz.dist_le_mul _ _
        _ = _ := by change C * |t-0|=_;simp
  choose G hG using solve
  exact ⟨G,C,hG⟩

end
end Ericksen.Repeated
