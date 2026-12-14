import Ericksen.ZeroWindingFill
import Ericksen.DiskIndexFactors

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology

/-- A selected interior zero admits a positive closed disk within any
prescribed scale, separated from the outer rim and every other listed point. -/
theorem disk_removal_radius (p : ℂ) (S : Finset ℂ) (fresh : p∉S) (inside : ‖p‖<1)
    (R : ℝ) (pos : 0<R) : ∃ r : ℝ,0<r ∧ r<R ∧ r+‖p‖<1 ∧ ∀ q∈S,r<dist q p := by
  have near : (↑S : Set ℂ)ᶜ∈𝓝 p:=S.finite_toSet.isClosed.isOpen_compl.mem_nhds fresh
  obtain ⟨T,hT,ball⟩:=Metric.mem_nhds_iff.mp near
  let v:=min R (min (1-‖p‖) T)
  have hv : 0<v:=lt_min pos (lt_min (sub_pos.mpr inside) hT)
  have half : v/2<v:=by linarith
  have h:=lt_min_iff.mp half
  refine ⟨v/2,by positivity,h.1,by linarith only [(lt_min_iff.mp h.2).1],fun q hq=>?_⟩
  exact ((lt_min_iff.mp h.2).2).trans_le (le_of_not_gt (fun small=>ball small hq))

/-- Remove one zero of an arbitrary signed index. On the outer rim the new
field is the original field multiplied by the inverse monomial. Every other
zero and its specified local winding survive. Continuity is relative to the
original closed unit disk. -/
theorem disk_remove_indexed_zero (F : ℂ → ℂ) (S : Finset ℂ) (p : ℂ) (i : ℂ → ℤ)
    (fresh : p∉S) (reg : ContinuousOn F (closedBall 0 1))
    (exactZ : ∀ z,z∈insert p S ↔ ‖z‖≤1 ∧ F z=0) (inside : ‖p‖<1)
    (idx : ∀ z∈insert p S,planarLocalIndex F z (i z)) :
    ∃ G : ℂ → ℂ,ContinuousOn G (closedBall 0 1) ∧ (∀ z,z∈S ↔ ‖z‖≤1 ∧ G z=0) ∧
      (∀ z∈S,planarLocalIndex G z (i z)) ∧ ∀ z,‖z‖=1 → G z=F z*(z-p)^(-(i p)) := by
  classical
  obtain ⟨R,hR,localP⟩:=idx p (Finset.mem_insert_self ..)
  obtain ⟨r,hr,small,fits,separate⟩:=disk_removal_radius p S fresh inside R hR
  let T (z : ℂ):=F z*(z-p)^(-(i p))
  have neutral : hasCircleIndex (fun t=>T (circleMap p r t)) 0 := by
    simpa only [T,add_neg_cancel] using circle_index_product (localP r hr small)
      (circle_index_centered_power p r hr (-(i p)))
  obtain ⟨B,cB,nB,agree⟩:=zero_winding_fill neutral p r hr
  let G:=(ball p r).piecewise B T
  have outside (z : ℂ) (hz : r≤dist z p) : G z=T z:=piecewise_eq_of_not_mem _ _ _ (not_lt.mpr hz)
  have ct : ContinuousOn G (closedBall 0 1) := by
    refine ContinuousOn.piecewise ?_ cB.continuousOn ?_
    · intro z hz
      have hit : z ∈ Set.range (circleMap p r) := by
        rw [range_circleMap,abs_of_pos hr];exact frontier_ball_subset_sphere hz.2
      obtain ⟨t,ht⟩:=hit
      subst z;exact agree t
    · intro z hz
      have ext : z ∈ (ball p r)ᶜ:=by simpa only [isOpen_ball.isClosed_compl.closure_eq] using hz.2
      have ne : z≠p:=fun eq=>ext (eq ▸ mem_ball_self hr)
      exact (reg.mono inter_subset_left z hz).mul
        (((continuousAt_id.sub continuousAt_const).zpow₀ (-(i p)) (Or.inl (sub_ne_zero.mpr ne))).continuousWithinAt)
  refine ⟨G,ct,fun z=>?_,fun z hz=>?_,fun z hz=>outside z ?_⟩
  · constructor
    · intro hz
      obtain ⟨bound,zero⟩:=(exactZ z).mp (Finset.mem_insert_of_mem hz)
      exact ⟨bound,by rw [outside _ (separate z hz).le];simp [T,zero]⟩
    · rintro ⟨bound,zero⟩
      by_cases inner : z∈ball p r
      · have eq : G z=B z:=piecewise_eq_of_mem _ _ _ inner
        exact False.elim (nB z (eq.symm.trans zero))
      · have ne : z≠p:=fun eq=>inner (eq ▸ mem_ball_self hr)
        rw [outside z (le_of_not_gt inner)] at zero
        have orig : F z=0 := (mul_eq_zero.mp zero).resolve_right (zpow_ne_zero _ (sub_ne_zero.mpr ne))
        exact (Finset.mem_insert.mp ((exactZ z).mpr ⟨bound,orig⟩)).resolve_left ne
  · have gap:=separate z hz
    have stable : T =ᶠ[𝓝 z] G := by
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds gap)] with u hu
      exact (outside u hu.le).symm
    have factor : planarLocalIndex (fun u=>(u-p)^(-(i p))) z 0 :=
      ⟨dist z p,hr.trans gap,fun a ha ha'=>circle_index_offcenter_power p z a ha ha' _⟩
    apply planar_local_index_congr stable
    simpa only [T,add_zero] using planar_local_index_product (idx z (Finset.mem_insert_of_mem hz)) factor
  · have tri : ‖z‖≤‖z-p‖+‖p‖ := by simpa using norm_add_le (z-p) p
    rw [dist_eq_norm];linarith

end
end Ericksen.Plane.Dilation
