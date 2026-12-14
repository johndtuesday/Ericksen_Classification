import Ericksen.PhysicalStationarity
import Ericksen.CircleKinematics

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix

/-- Each Cartesian curve at the mark of a transverse finite section lifts,
as a C² germ, to its two actual labels and Killing flow time. -/
theorem orbit_curve_lift (s : OrbitSection) (p : P) (smooth : ContDiffAt ℝ 2 s.position p)
    (speed : s.speed p≠0) (metric : discr (s.metric p)≠0)
    (X : ℝ → V) (based : X 0=s.position p) (reg : ContDiffAt ℝ 2 X 0) :
    ∃ h : ℝ → V,h 0=sliceMap p ∧ ContDiffAt ℝ 2 h 0 ∧ s.flowChart ∘ h =ᶠ[𝓝 0] X := by
  let z:=sliceMap p
  have sr : ContDiffAt ℝ 2 s.flowChart z:=flow_chart_regular s z 2 (by simpa only [z,labels_slice] using smooth)
  have nd : s.density p≠0:=by
    intro zero
    have eq:=density_square s p speed
    rw [zero,zero_pow (by decide : 2≠0)] at eq
    exact (mul_ne_zero speed metric) eq.symm
  have det : (jac s.flowChart z).det≠0:=by
    rw [←chartJac_eq (sr.differentiableAt (by norm_num)),flow_chart_basis s p (smooth.differentiableAt (by norm_num)),axes_det]
    exact nd
  obtain ⟨e,co,mem,inv⟩:=regular_parameters sr det
  have b : X 0=e z:=by rw [co,flow_slice,based]
  have back : e.symm (X 0)=z:=b ▸ e.left_inv mem
  have loc:=reg.continuousAt.tendsto.eventually (e.open_target.mem_nhds (b.symm ▸ e.map_source mem))
  have f : ContDiffAt ℝ 2 e.symm (X 0):=by rwa [based,←flow_slice s p]
  exact ⟨e.symm ∘ X,back,f.comp 0 reg,loc.mono fun t ht => co ▸ e.right_inv ht⟩

/-- On the retained high-bracket tail every based normalized target curve
has an actual C² flow-coordinate lift. The curve parameter neighborhood
can depend on the frame and curve. -/
theorem finite_target_curve_lifts {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) :
    ∀ᶠ n in atTop,∀ X : ℝ → V,X 0=0 → ContDiffAt ℝ 2 X 0 →
      ∃ h : ℝ → V,h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
        (targetOrbitSlice q m.toMarkedCylinder n).flowChart ∘ h =ᶠ[𝓝 0] X := by
  let t':=targetSectionDevelopment m D 0 0
  have small : Tendsto (fun n => (g (q.index n)).scale) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  have pv : 0<dot q.v q.v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => q.spatial_nonzero (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨u,v,pu,pv,h⟩:=t'.margin_tail small pv nm
  filter_upwards [h] with n hn X zero reg
  obtain ⟨hu,hv⟩:=hn m.label (mem_ball_self D.positive)
  exact orbit_curve_lift _ m.label ((D.jets 2).2.regular n _ (mem_ball_self D.positive))
    (abs_pos.mp (pu.trans_le hu)) (abs_pos.mp (pv.trans_le hv)) X (zero.trans (t'.based n).symm) reg

end
end Ericksen.Plane
