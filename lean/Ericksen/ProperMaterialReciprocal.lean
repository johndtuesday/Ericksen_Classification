import Ericksen.ProperReciprocalGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- At each marked frame the two actual restored proper-flow charts are
matched by the forward placement on a joint neighborhood of label and time. -/
theorem proper_paired_flow_germ {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder)
    (Y D : Generator 1) (p q : V) (cy : Y.field p=0) (cd : D.field q=0) (n : ℕ)
    (nz : brackets (g (Q.index n)).state≠0)
    (push : let f:=g (Q.index n);∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    let f:=g (Q.index n);let S:=sourceOrbitSlice Q m.toMarkedCylinder n;let T:=targetOrbitSlice Q m.toMarkedCylinder n
    (fun z=>placed f.chart (undilate S.origin S.scale (properSectionFlow S Y p z))) =ᶠ[𝓝 (sliceMap m.label)]
      fun z=>undilate T.origin T.scale (properSectionFlow T D q z) := by
  let f:=g (Q.index n);let S:=sourceOrbitSlice Q m.toMarkedCylinder n;let T:=targetOrbitSlice Q m.toMarkedCylinder n
  have nd : f.scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr nz)
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  obtain ⟨za,zb,init⟩:=finite_slice_germ Q m.toMarkedCylinder n nz
  have a : physicalPoint S m.label=f.chart.base.coords:=by
    simp only [physicalPoint,undilate,show S.position m.label=0 from za,smul_zero,add_zero]
    exact congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  have b : physicalPoint T m.label=f.point:=by
    simp only [physicalPoint,undilate,show T.position m.label=0 from zb,smul_zero,add_zero];rfl
  have cs : ContinuousAt (physicalPoint S) m.label:=continuousAt_const.add (continuousAt_const.smul ((B.jets 1).1.regular n _ mark).continuousAt)
  have ct : ContinuousAt (physicalPoint T) m.label:=continuousAt_const.add (continuousAt_const.smul ((B.jets 1).2.regular n _ mark).continuousAt)
  have onsec : ∀ᶠ x in 𝓝 m.label,placed f.chart (physicalPoint S x)=physicalPoint T x:=by
    filter_upwards [init,(b ▸ ct.tendsto).eventually (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))] with x eq hx
    change physicalPoint S x=inverseCoord f.chart (physicalPoint T x) at eq
    rw [eq];exact congrArg Current.coords (f.chart.rightInv _ hx)
  have law : ∀ᶠ x in 𝓝 f.chart.base.coords,DifferentiableAt ℝ (placed f.chart) x ∧ fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x):=by
    filter_upwards [push,f.chart.openSource.mem_nhds f.chart.hasBase] with x h hx
    exact ⟨(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)).differentiableAt (by simp),h⟩
  have proj : Tendsto orbitProjection (𝓝 (sliceMap m.label)) (𝓝 m.label):=by simpa only [labels_slice] using orbitProjection.continuous.continuousAt (x:=sliceMap m.label) |>.tendsto
  have time : Tendsto (fun z : V=>f.scale*z 2) (𝓝 (sliceMap m.label)) (𝓝 0):=by
    simpa only [time_slice,mul_zero] using ((continuous_const.mul (continuous_apply (2:Fin 3))).continuousAt (x:=sliceMap m.label)).tendsto
  have mov:=((a ▸ cs.tendsto).comp proj).prodMk_nhds time
  filter_upwards [mov.eventually (proper_flow_match Y D p q cy cd _ _ law),proj.eventually onsec] with z h eq
  change placed f.chart (undilate S.origin S.scale (properSectionFlow S Y p z))=undilate T.origin T.scale (properSectionFlow T D q z)
  rw [proper_flow_restored S Y p z nd,proper_flow_restored T D q z nd]
  exact h.trans (congrArg (fun x=>properRay D q x (f.scale*z 2)) eq)

/-- The very same Eulerian reciprocal pulled back by the forward placement
also has the section reading throughout the marked material flow germ. -/
theorem proper_material_reciprocal_germ {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder)
    (Y D : Generator 1) (p : V) (cy : Y.field p=0)
    (nz : ∀ n,brackets (g n).state≠0) (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (push : ∀ n,let f:=g (Q.index n);∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∀ᶠ n in atTop,
      let f:=g (Q.index n);let S:=sourceOrbitSlice Q m.toMarkedCylinder n
      (fun z=>properCartesianReciprocal (inverseCoord f.chart) D Y (placed f.chart (undilate S.origin S.scale (properSectionFlow S Y p z))))
        =ᶠ[𝓝 (sliceMap m.label)] (properDiskReciprocal Q m.toMarkedCylinder Y D n) ∘ orbitProjection := by
  obtain ⟨q,cd,_,_⟩:=D.unique_center one_ne_zero
  filter_upwards [proper_reciprocal_germ m B Y D q cd nz small cu cv push] with n recp
  filter_upwards [proper_paired_flow_germ m B Y D p q cy cd n (nz _) (push n),recp] with z matchF read
  exact (congrArg (properCartesianReciprocal (inverseCoord (g (Q.index n)).chart) D Y) matchF).trans read

end
end Ericksen.Plane.Dilation
