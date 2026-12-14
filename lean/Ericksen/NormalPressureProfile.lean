import Ericksen.NormalChartCalculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
namespace Ericksen.Repeated
open Set Filter Topology Metric Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Zero derivatives along the two leaf coordinates give a single profile
on a smaller neighborhood. Its ordinary derivative gives the normal-coordinate derivative. -/
theorem normal_coordinate_profile {Q : V → ℝ} {z : V}
    (readings : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ Q y ∧ pd 1 Q y=0 ∧ pd 2 Q y=0) :
    ∃ P : ℝ → ℝ, ∀ᶠ y in 𝓝 z, Q y=P (y 0) ∧ HasDerivAt P (pd 0 Q y) (y 0) := by
  let cut := fun s : ℝ=> z+(s-z 0) • basisVector 0
  have cut0 (s : ℝ) : cut s 0=s := by simp [cut,basisVector]
  have base : cut (z 0)=z := by simp [cut]
  have dc (s : ℝ) : HasDerivAt cut (basisVector 0) s := by
    simpa [cut] using (((hasDerivAt_id s).sub_const (z 0)).smul_const (basisVector 0 : V)).const_add z
  have ct : Tendsto (fun y : V=>cut (y 0)) (𝓝 z) (𝓝 z) := by
    have h : ContinuousAt (fun y : V=>cut (y 0)) z := ContinuousAt.comp (f:=fun y : V=>y 0) (g:=cut) (dc (z 0)).continuousAt (continuous_apply 0).continuousAt
    simpa only [base] using h.tendsto
  obtain ⟨r,pr,ball⟩:=Metric.mem_nhds_iff.mp readings
  have nb:=Metric.ball_mem_nhds z pr
  let P := Q ∘ cut
  have equal : Q =ᶠ[𝓝 z] fun y=>P (y 0) := by
    filter_upwards [nb,ct.eventually nb] with y hy hc
    let c:=cut (y 0)
    let path : ℝ → V := AffineMap.lineMap c y
    have inside (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : path s∈Metric.ball z r :=
      (convex_ball z r).lineMap_mem hc hy hs
    have d (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivAt (Q ∘ path) 0 s := by
      obtain ⟨dq,d1,d2⟩:=ball (inside s hs)
      have zero : fderiv ℝ Q (path s) (y-c)=0 := by
        rw [←basis_sum (y-c),map_sum,Fin.sum_univ_three]
        simp only [map_smul,Pi.sub_apply,show c 0=y 0 from cut0 _,sub_self,zero_smul,
          show fderiv ℝ Q (path s) (basisVector 1)=0 from d1,
          show fderiv ℝ Q (path s) (basisVector 2)=0 from d2,smul_zero,add_zero,map_zero]
      rw [←zero];exact dq.hasFDerivAt.comp_hasDerivAt s (AffineMap.hasDerivAt_lineMap)
    have e:=constant_of_has_deriv_right_zero (f:=Q ∘ path)
      (fun s hs=>(d s hs).continuousAt.continuousWithinAt)
      (fun s hs=>(d s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) 1 (by simp)
    simpa [path,c,P] using e
  refine ⟨P,?_⟩
  filter_upwards [equal.eventuallyEq_nhds,ct.eventually readings] with y e hc
  have hp : HasDerivAt P (fderiv ℝ Q (cut (y 0)) (basisVector 0)) (y 0) := hc.1.hasFDerivAt.comp_hasDerivAt (y 0) (dc (y 0))
  have D : HasFDerivAt (fun u : V=>P (u 0)) ((fderiv ℝ Q (cut (y 0)) (basisVector 0)) • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 0) y :=
    hp.comp_hasFDerivAt (f:=fun u : V=>u 0) y (hasFDerivAt_apply (𝕜:=ℝ) 0 y)
  have val:=DFunLike.congr_fun (e.fderiv_eq.trans D.fderiv) (basisVector 0)
  refine ⟨e.self_of_nhds,?_⟩
  have v : pd 0 Q y = fderiv ℝ Q (cut (y 0)) (basisVector 0) := by simpa [pd,basisVector] using val
  rw [v];exact hp

end
end Ericksen.Repeated
