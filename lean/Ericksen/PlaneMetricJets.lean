import Ericksen.PlaneStretchCoordinates

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Coordinate-direction derivative of a scalar or vector field in the common parameter domain. -/
def pd (i : Fin 3) (f : V → W) (z : V) : W := fderiv ℝ f z (basisVector i)

theorem pd_congr {f g : V → W} {z : V} (e : f =ᶠ[𝓝 z] g) (i : Fin 3) : pd i f z=pd i g z :=
  DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) _

theorem pd_smooth {f : V → W} {z : V} (sf : ContDiffAt ℝ ∞ f z) (j : Fin 3) :
    ContDiffAt ℝ ∞ (pd j f) z :=
  (sf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem pd_commute {f : V → W} {z : V} (sf : ContDiffAt ℝ ∞ f z) (i j : Fin 3) :
    pd i (pd j f) z=pd j (pd i f) z := by
  have reg:=(sf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have eq (k l : Fin 3) : pd k (pd l f) z=fderiv ℝ (fderiv ℝ f) z (basisVector k) (basisVector l) := by
    unfold pd
    rw [fderiv_clm_apply reg (differentiableAt_const _)]
    simp
  rw [eq,eq]
  exact (sf.of_le (by decide : (2:WithTop ℕ∞)≤∞)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

private def scalarProduct (F G : V → V) (z : V) := dot (F z) (G z)

private theorem sd {F G : V → V} {z : V} (h : DifferentiableAt ℝ F z) (l : DifferentiableAt ℝ G z) :
    DifferentiableAt ℝ (scalarProduct F G) z :=
  DifferentiableAt.sum (u:=Finset.univ) (fun i _ => (differentiableAt_pi.mp h i).mul (differentiableAt_pi.mp l i))

private theorem dp {F G : V → V} {z : V} (h : DifferentiableAt ℝ F z) (l : DifferentiableAt ℝ G z) (j : Fin 3) :
    pd j (scalarProduct F G) z=scalarProduct (pd j F) G z+scalarProduct F (pd j G) z := by
  have d (a) := (differentiableAt_pi.mp h a).mul (differentiableAt_pi.mp l a)
  unfold pd scalarProduct dot; rw [fderiv_sum (fun i _ => d i)]
  simp only [ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [fderiv_mul (differentiableAt_pi.mp h i) (differentiableAt_pi.mp l i),
    (hasFDerivAt_pi'.mp h.hasFDerivAt i).fderiv,(hasFDerivAt_pi'.mp l.hasFDerivAt i).fderiv]
  simp; ring

private theorem ddp {F G : V → V} {z : V} (h : ∀ᶠ u in 𝓝 z,ContDiffAt ℝ ∞ F u ∧ ContDiffAt ℝ ∞ G u) (i j : Fin 3) :
    pd i (pd j (scalarProduct F G)) z=dot (pd i (pd j F) z) (G z)+dot (pd j F z) (pd i G z)+
      dot (pd i F z) (pd j G z)+dot (F z) (pd i (pd j G) z) := by
  obtain ⟨f,g⟩:=h.self_of_nhds
  have e := pd_congr (h.mono fun u s => dp (s.1.differentiableAt (by simp)) (s.2.differentiableAt (by simp)) j) i
  rw [e,pd,fderiv_add (sd ((pd_smooth f j).differentiableAt (by simp)) (g.differentiableAt (by simp)))
    (sd (f.differentiableAt (by simp)) ((pd_smooth g j).differentiableAt (by simp))),ContinuousLinearMap.add_apply]
  change pd i (scalarProduct (pd j F) G) z+pd i (scalarProduct F (pd j G)) z=_
  rw [dp ((pd_smooth f j).differentiableAt (by simp)) (g.differentiableAt (by simp)),
    dp (f.differentiableAt (by simp)) ((pd_smooth g j).differentiableAt (by simp))]
  unfold scalarProduct; ring

/-- Reading two Cartesian coordinate columns of a development. -/
def metricEntry (F : V → V) (i j : Fin 3) := scalarProduct (pd i F) (pd j F)

theorem metric_entry_eq {F : V → V} {z : V} (d : DifferentiableAt ℝ F z) (i j : Fin 3) :
    metricEntry F i j z=pullMetric F z i j := by
  rw [pullMetric,chartJac_eq d]; rfl

/-- The first-kind Christoffel identity is obtained by differentiating the actual Gram matrix. -/
theorem metric_first_kind {F : V → V} {z : V} (s : ContDiffAt ℝ ∞ F z) (i j k : Fin 3) :
    2*dot (pd i (pd j F) z) (pd k F z)=pd i (metricEntry F j k) z+pd j (metricEntry F i k) z-pd k (metricEntry F i j) z := by
  have e (a b c : Fin 3) := dp ((pd_smooth s a).differentiableAt (by simp)) ((pd_smooth s b).differentiableAt (by simp)) c
  unfold metricEntry
  rw [e,e,e]; unfold scalarProduct
  simp only [pd_commute s j i,pd_commute s k i,pd_commute s k j]
  simp only [dot,mul_comm]; ring

/-- Second variation of the plane Gram coefficients in a physical Cartesian development, before imposing orthogonality. -/
theorem plane_metric_second {F : V → V} {z : V} (near : ∀ᶠ x in 𝓝 z,ContDiffAt ℝ ∞ F x) :
    pd 0 (pd 0 (metricEntry F 1 1)) z+pd 1 (pd 1 (metricEntry F 0 0)) z-
      2*pd 0 (pd 1 (metricEntry F 0 1)) z=
    2*(dot (pd 0 (pd 1 F) z) (pd 0 (pd 1 F) z)-dot (pd 0 (pd 0 F) z) (pd 1 (pd 1 F) z)) := by
  have s:=near.self_of_nhds
  have eq (a b i j : Fin 3) := ddp (near.mono fun _ f => ⟨pd_smooth f a,pd_smooth f b⟩) i j
  unfold metricEntry; rw [eq,eq,eq]
  have sym := pd_congr (near.mono fun x hx => pd_commute hx 1 0) 0
  have sym':= pd_congr (near.mono fun x hx => pd_commute hx 1 0) 1
  rw [pd_commute s 1 0,sym,sym',pd_commute (pd_smooth s 1) 1 0]
  simp only [dot,mul_comm]; ring

end
end Ericksen.Plane
