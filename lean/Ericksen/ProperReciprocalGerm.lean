import Ericksen.ProperReciprocalTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- At the actual marked tangent, the restored Cartesian reciprocal agrees
as a three-dimensional germ with the measured two-label observable. Only
velocity convergence, regular sections and physical matching are used. -/
theorem proper_reciprocal_germ {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder)
    (Y D : Generator 1) (q : V) (center : D.field q=0)
    (nz : ∀ n,brackets (g n).state≠0) (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (push : ∀ n,let f:=g (Q.index n)
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∀ᶠ n in atTop,
      let f:=g (Q.index n);let T:=targetOrbitSlice Q m.toMarkedCylinder n
      (fun z=>properCartesianReciprocal (inverseCoord f.chart) D Y (undilate T.origin T.scale (properSectionFlow T D q z)))
        =ᶠ[𝓝 (sliceMap m.label)] (properDiskReciprocal Q m.toMarkedCylinder Y D n) ∘ orbitProjection := by
  let S:=sourceOrbitSlice Q m.toMarkedCylinder;let T:=targetOrbitSlice Q m.toMarkedCylinder
  have pd {v : V} (ne : v≠0) : 0<dot v v:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>ne (dotProduct_self_eq_zero.mp eq.symm))
  have mn : m.M≠0:=by intro e;have v:=m.volume;rw [e,mul_zero,zero_mul] at v;norm_num at v
  obtain ⟨ds,ps,hs⟩:=proper_density_floor (sourceSectionDevelopment m B 0 0 nz) Y cu small (pd Q.material_nonzero) one_ne_zero
  obtain ⟨dt,pt,ht⟩:=proper_density_floor (targetSectionDevelopment m B 0 0) D cv small (pd Q.spatial_nonzero) mn
  obtain ⟨p,cy,_,_⟩:=Y.unique_center one_ne_zero
  filter_upwards [hs,ht] with n fs ft
  let f:=g (Q.index n);let F:=inverseCoord f.chart
  have nd : f.scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  have rt x (hx : x∈ball m.label B.radius) := ((B.jets 1).2.regular n x hx).differentiableAt le_rfl
  have rs x (hx : x∈ball m.label B.radius) := ((B.jets 1).1.regular n x hx).differentiableAt le_rfl
  obtain ⟨_,zero,init⟩:=finite_slice_germ Q m.toMarkedCylinder n (nz _)
  have bp : physicalPoint (T n) m.label=f.point:=by simp only [physicalPoint,undilate,show (T n).position m.label=0 from zero,smul_zero,add_zero];rfl
  have ct : ContinuousAt (physicalPoint (T n)) m.label:=continuousAt_const.add (continuousAt_const.smul (rt _ mark).continuousAt)
  have df : ∀ᶠ y in 𝓝 f.point,DifferentiableAt ℝ F y:=by
    filter_upwards [f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)] with y hy
    exact (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have law:=bp ▸ (show ∀ᶠ y in 𝓝 (physicalPoint (T n) m.label),DifferentiableAt ℝ F y ∧ fderiv ℝ F y (D.field y)=Y.field (F y) from
    bp.symm ▸ df.and (inverse_proper_match f.chart Y D (push n)))
  have sec : ∀ᶠ x in 𝓝 m.label,F (physicalPoint (T n) x)=physicalPoint (S n) x:=init.mono fun _ h=>h.symm
  have read : ∀ᶠ x in 𝓝 m.label,properCartesianReciprocal F D Y (physicalPoint (T n) x)=properDiskReciprocal Q m.toMarkedCylinder Y D n x:=by
    filter_upwards [isOpen_ball.mem_nhds mark,ct.tendsto.eventually (bp.symm ▸ law),eventually_eventually_nhds.mpr sec] with x hx lx sx
    have col:=proper_section_columns (T n) (S n) D Y F x rfl nd (rt _ hx) (rs _ hx) lx.1 sx lx.2
    have eq:=proper_section_reciprocal (T n) (S n) D Y F x lx.1 sx.self_of_nhds col
      (abs_pos.mp (pt.trans_le (ft x hx))) (proper_denominators (abs_pos.mp (ps.trans_le (fs x hx)))).1
    simpa only [proper_reading_connection] using eq
  have proj : Tendsto orbitProjection (𝓝 (sliceMap m.label)) (𝓝 m.label):=by
    simpa only [labels_slice] using orbitProjection.continuous.continuousAt (x:=sliceMap m.label) |>.tendsto
  have time : Tendsto (fun z : V=>(T n).scale*z 2) (𝓝 (sliceMap m.label)) (𝓝 0):=by
    simpa only [time_slice,mul_zero] using ((continuous_const.mul (continuous_apply (2:Fin 3))).continuousAt (x:=sliceMap m.label)).tendsto
  have mov:=((bp ▸ ct.tendsto).comp proj).prodMk_nhds time
  filter_upwards [mov.eventually (proper_cartesian_transport D Y q p center cy F f.point law),proj.eventually read] with z hz rz
  rw [proper_flow_restored _ _ _ _ nd];exact hz.trans rz

end
end Ericksen.Plane.Dilation
