import Ericksen.RankRaySubmersion

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A continuous Cartesian strain derivative that vanishes at regular
observations also vanishes at any limit point reached through a locally
open rank map. This includes both exceptional factors of the pressure system. -/
theorem rank_parallel_at_exceptional (T : V → Mat) (R : V → ℝ × ℝ) (x : V) (L K : ℝ)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x)
    (op : map R (𝓝 x)=𝓝 (R x)) (nu : (R x).1≠0) (ps : 0<(R x).2)
    (flat : ∀ᶠ y in 𝓝 x,R y∈regularRankValues L K → fderiv ℝ T y=0) :
    fderiv ℝ T x=0 := by
  have hit:=frequently_regular_rank R x L K op nu ps
  have near : ∀ᶠ y in 𝓝 x,∀ i j,DifferentiableAt ℝ (fun z=>T z i j) y := by
    apply eventually_all.mpr;intro i;apply eventually_all.mpr;intro j
    exact ((reg i j).eventually (by norm_num)).mono fun y h=>h.differentiableAt (by decide)
  apply ContinuousLinearMap.ext;intro h
  rw [rank_tensor_fderiv (fun i j=>(reg i j).differentiableAt (by decide))]
  ext i j
  change fderiv ℝ (fun z=>T z i j) x h=0
  have continuous : ContinuousAt (fun y=>fderiv ℝ (fun z=>T z i j) y h) x :=
    (((reg i j).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).continuousAt
  by_contra nz
  obtain ⟨y,hy,df,van,non⟩:=(hit.and_eventually (near.and (flat.and (continuous.eventually_ne nz)))).exists
  have z:=DFunLike.congr_fun (van hy) h
  rw [rank_tensor_fderiv df] at z
  exact non (congrArg (fun A : Mat=>A i j) z)

/-- At a rank-two ray, parallelism on regular values extends to a full
Cartesian neighborhood. Only openness of R near the ray and continuity
of its readings and strain derivatives enter this extension. -/
theorem rank_parallel_neighborhood (T : V → Mat) (R : V → ℝ × ℝ) (x : V) (L K : ℝ)
    (reg : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>T z i j) y)
    (op : ∀ᶠ y in 𝓝 x,map R (𝓝 y)=𝓝 (R y)) (cont : ContinuousAt R x)
    (nu : (R x).1≠0) (ps : 0<(R x).2)
    (flat : ∀ᶠ y in 𝓝 x,R y∈regularRankValues L K → fderiv ℝ T y=0) :
    ∀ᶠ y in 𝓝 x,fderiv ℝ T y=0 := by
  filter_upwards [reg,op,cont.fst.eventually_ne nu,cont.snd.tendsto.eventually (eventually_gt_nhds ps),
    eventually_eventually_nhds.mpr flat] with y sy oy uy vy fy
  exact rank_parallel_at_exceptional T R y L K sy oy uy vy fy

end
end Ericksen.Plane.Dilation
