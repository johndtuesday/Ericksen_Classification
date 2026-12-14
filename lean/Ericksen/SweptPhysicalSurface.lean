import Ericksen.StateScaleCoordinates
import Ericksen.ProjectiveStateImage

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Meridian Cartesian Compatibility MvPolynomial
open scoped ContDiff

private def firstPair (z : V) : P := Fin.init z
private def withScale (p : P) (t : ℝ) : V := Fin.snoc p t

private theorem pair_smooth : ContDiff ℝ ∞ firstPair :=
  contDiff_pi.mpr fun i => (ContinuousLinearMap.proj i.castSucc : V →L[ℝ] ℝ).contDiff

private theorem pack_smooth : ContDiff ℝ ∞ (fun q : P × ℝ => withScale q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [withScale,Fin.snoc_last] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × ℝ → ℝ))
  · simpa only [withScale,Fin.snoc_castSucc] using ((ContinuousLinearMap.proj j : P →L[ℝ] ℝ).contDiff).comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P × ℝ → P))

/-- Restoring positive scale to a smooth rank-two normalized physical
reading gives a smooth three-parameter patch with a smooth left inverse.
Its first two coordinates come from an actual transverse source section. -/
theorem physical_scaled_surface_chart {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) {j : Fin 17} (nz : f.state j≠0) :
    let F := projectiveSlice j ∘ chartMeridianState f
    ∃ (a : V) (σ : V → V) (t : V → ℝ) (read : Vec 17 → V),
      let sweep := fun v => dilation (Real.exp (t v)) (F (σ v))
      σ a=f.point ∧ t a=0 ∧ ContDiffAt ℝ ∞ σ a ∧ ContDiffAt ℝ ∞ sweep a ∧
      ContDiffAt ℝ ∞ read (sweep a) ∧ (read ∘ sweep =ᶠ[𝓝 a] id) ∧
      Function.Injective (fderiv ℝ sweep a) := by
  intro F
  let S := chartMeridianState f
  obtain ⟨L,sec,at0,smoothSec,right⟩ := real_state_graph_section F f.point
    (physical_projective_smooth pos inj nz) (twisting_projective_rank_neighborhood f pos inj h nz).self_of_nhds.1
  let b := L (F f.point)
  let a := withScale b 0
  let time := fun x : V => x (Fin.last 2)
  have b0 : firstPair a=b := Fin.init_snoc ..
  have t0 : time a=0 := Fin.snoc_last ..
  let σ := sec ∘ firstPair
  have ma : σ a=f.point := (congrArg sec b0).trans at0
  have ds : ContDiffAt ℝ ∞ sec (firstPair a) := by rw [b0]; exact smoothSec
  have ss : ContDiffAt ℝ ∞ σ a := ds.comp a pair_smooth.contDiffAt
  have tm : ContDiff ℝ ∞ time := (ContinuousLinearMap.proj (Fin.last 2) : V →L[ℝ] ℝ).contDiff
  let G := fun v => dilation (Real.exp (time v)) (F (σ v))
  have psm : ContDiffAt ℝ ∞ F (σ a) := ma.symm ▸ physical_projective_smooth pos inj nz
  have gs : ContDiffAt ℝ ∞ G a := contDiffAt_pi.mpr fun i =>
    (tm.contDiffAt.exp.pow (weight i)).mul ((contDiffAt_pi.mp psm i).comp a ss)
  have ga : G a=F f.point := by ext i; simp [G,t0,ma,dilation]
  have gn : G a j≠0 := by
    rw [ga]; change projectiveSlice j f.state j≠0
    rw [projective_selected_slot _ _ nz]; exact div_ne_zero nz (abs_ne_zero.mpr nz)
  let read := fun X : Vec 17 => withScale (L (projectiveSlice j X)) (stateLogScale j X)
  have ins := (projective_slice_smooth j (G a) gn)
  have lsm : ContDiffAt ℝ ∞ (fun X : Vec 17 => L (projectiveSlice j X)) (G a) := L.contDiff.contDiffAt.comp _ ins
  have rs : ContDiffAt ℝ ∞ read (G a) := pack_smooth.contDiffAt.comp _ (lsm.prodMk (state_log_scale_smooth _ _ gn))
  obtain ⟨_,mark,_,_,sys⟩ := f.system pos inj
  have raw : ContinuousAt S f.point := (sys.state_smooth mark).continuousAt
  have near : ∀ᶠ v in 𝓝 a,S (σ v) j≠0 := by
    have cg := (continuous_apply j).continuousAt.comp (raw.comp_of_eq ss.continuousAt ma)
    apply cg.eventually_ne
    change S (σ a) j≠0
    rw [ma]; exact nz
  have pars : Tendsto firstPair (𝓝 a) (𝓝 b) := b0 ▸ pair_smooth.continuous.continuousAt.tendsto
  have inv : read ∘ G =ᶠ[𝓝 a] id := by
    filter_upwards [near,pars.eventually right] with v nv rv
    have nF : F (σ v) j≠0 := by
      change projectiveSlice j (S (σ v)) j≠0
      rw [projective_selected_slot _ _ nv]; exact div_ne_zero nv (abs_ne_zero.mpr nv)
    change withScale (L (projectiveSlice j (dilation (Real.exp (time v)) (F (σ v))))) (stateLogScale j (G v))=v
    rw [projective_slice_positive_orbit j _ nF (Real.exp_pos _)]
    change withScale (L (projectiveSlice j (projectiveSlice j (S (σ v))))) _=v
    rw [projective_chart_transition j j _ nv,show stateLogScale j (G v)=time v from scale_of_projective_lift j _ nv _]
    change withScale (L (F (sec (firstPair v)))) (time v)=v
    rw [rv]; exact Fin.snoc_init_self v
  have chain := inv.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp a (rs.differentiableAt (by simp)) (gs.differentiableAt (by simp)),fderiv_id] at chain
  refine ⟨a,σ,time,read,ma,t0,ss,gs,rs,inv,?_⟩
  intro u v e
  have l (w : V) : fderiv ℝ read (G a) (fderiv ℝ G a w)=w := DFunLike.congr_fun chain w
  exact (l u).symm.trans ((congrArg (fderiv ℝ read (G a)) e).trans (l v))

end
end Ericksen.Plane
