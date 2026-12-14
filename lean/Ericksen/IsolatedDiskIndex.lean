import Ericksen.FiniteDiskExcision

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology

/-- The winding read on all sufficiently small circles about a planar
mark is unique. -/
theorem planar_local_index_unique {F : ℂ → ℂ} {p : ℂ} {i j : ℤ}
    (hi : planarLocalIndex F p i) (hj : planarLocalIndex F p j) : i=j := by
  obtain ⟨R,hR,f⟩:=hi
  obtain ⟨S,hS,g⟩:=hj
  let r:=min R S/2
  have pos:=lt_min hR hS
  have tiny : r<min R S:=by dsimp [r];linarith
  exact circle_index_unique (f r (by dsimp [r];positivity) (lt_min_iff.mp tiny).1)
    (g r (by dsimp [r];positivity) (lt_min_iff.mp tiny).2)

/-- A field continuous on a punctured disk and nonzero there has one
local winding. No value or continuity at its center is prescribed. -/
theorem punctured_disk_index (F : ℂ → ℂ) (p : ℂ) (R : ℝ) (pos : 0<R)
    (reg : ContinuousOn F (ball p R \ {p})) (nz : ∀ z∈ball p R,z≠p → F z≠0) :
    ∃! i : ℤ,planarLocalIndex F p i := by
  let B:=Ioo (0:ℝ) R
  letI : PreconnectedSpace B:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let loc (q : B × sphere (0:ℂ) 1) : ℂ:=p+(q.1.val:ℂ)*q.2.val
  have ct : Continuous loc := continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))
  have distEq (q : B × sphere (0:ℂ) 1) : dist (loc q) p=q.1.val := by
    have len : ‖q.2.val‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using q.2.property
    simp [loc,dist_eq_norm,norm_mul,len,abs_of_pos q.1.property.1]
  have lives (q : B × sphere (0:ℂ) 1) : loc q∈ball p R \ {p}:=by
    refine ⟨(mem_ball.mpr ((distEq q).trans_lt q.1.property.2)),?_⟩
    exact dist_pos.mp ((distEq q).symm ▸ q.1.property.1)
  let H (q : B × sphere (0:ℂ) 1):=F (loc q)
  have cH : Continuous H:=reg.comp_continuous ct lives
  have nH (q) : H q≠0:=nz _ (lives q).1 (lives q).2
  let a : B:=⟨R/2,by constructor <;> linarith⟩
  let loop (t : ℝ):=H (a,windingMark t)
  have per : Function.Periodic loop (2*Real.pi):=fun t=>congrArg (fun w=>H (a,w))
    (Subtype.ext (periodic_circleMap 0 1 t))
  obtain ⟨k,hk,_⟩:=circle_index_exists_unique loop
    (cH.comp (continuous_const.prodMk ((continuous_circleMap 0 1).subtype_mk _))) per (fun t=>nH _)
  have allR : planarLocalIndex F p k:=by
    refine ⟨R,pos,fun r hr hR=>?_⟩
    have h:=circle_index_family H cH nH a (⟨r,hr,hR⟩:B) k hk
    simpa [H,loc,windingMark,circleMap] using h
  exact ⟨k,allR,fun _ h=>planar_local_index_unique h allR⟩

/-- For a field continuous on the closed disk with its finite zero set
specified exactly, every interior mark has a unique local index. -/
theorem finite_disk_mark_index (F : ℂ → ℂ) (Z : Finset ℂ) (p : ℂ)
    (reg : ContinuousOn F (closedBall 0 1)) (zeros : ∀ z,z∈Z ↔ ‖z‖≤1 ∧ F z=0)
    (inside : ‖p‖<1) : ∃! i : ℤ,planarLocalIndex F p i := by
  classical
  obtain ⟨r,hr,_,fits,apart⟩:=disk_removal_radius p (Z.erase p) (by simp) inside 1 zero_lt_one
  have disk : closedBall p r ⊆ ball (0:ℂ) 1:=closedBall_subset_ball' (by simpa using fits)
  have sub : ball p r ⊆ closedBall 0 1:=ball_subset_closedBall.trans (disk.trans ball_subset_closedBall)
  apply punctured_disk_index F p r hr (reg.mono (diff_subset.trans sub))
  intro z hz neq fz
  have mem := (zeros z).mpr ⟨by simpa only [mem_closedBall,dist_zero_right] using sub hz,fz⟩
  exact (apart z (Finset.mem_erase.mpr ⟨neq,mem⟩)).not_le (mem_ball.mp hz).le

end
end Ericksen.Plane.Dilation
