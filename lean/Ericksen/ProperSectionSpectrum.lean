import Ericksen.ProperAxialPencil

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open private Ericksen.Phase.analytic_entry Ericksen.Phase.analytic_det from Ericksen.DevelopedPatch

/-- Each original principal root persists in the material Gram pencil on
the entire connected analytic source of an agreeing chart. -/
theorem proper_material_root_on_chart {d} (f : BasedFrame d) (c : Chart) (same : ChartAgreement c f.chart)
    (conn : IsPreconnected c.source) (an : AnalyticOnNhd ℝ (placed c) c.source) (i : Fin 3) :
    ∀ x∈c.source,(pullMetric (placed c) x-d i • (1:Mat)).det=0 := by
  let J:=jac (placed c)
  let F:=fun x=>(J x).transpose*J x-d i • (1:Mat)
  have poly : AnalyticOnNhd ℝ (fun x=>(F x).det) c.source:=by
    intro x hx;apply Ericksen.Phase.analytic_det;intro j k
    have e:=Ericksen.Phase.analytic_entry (an x hx)
    exact (Finset.univ.analyticAt_sum fun l _=>(e l j).mul (e l k)).sub analyticAt_const
  have root : ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y-d i • (1:Mat)).det=0:=by
    rw [same.point];filter_upwards [same.strain,based_frame_root f i] with y h r;exact h ▸ r
  have germ : (fun x=>(F x).det) =ᶠ[𝓝 c.base.coords] fun _=>0:=by
    filter_upwards [c.openSource.mem_nhds c.hasBase,(an _ c.hasBase).continuousAt.tendsto.eventually root] with x hx rx
    change ((J x).transpose*J x-d i • (1:Mat)).det=0
    have nz : (J x).det≠0:=(c.oriented x hx).ne'
    rw [material_spatial_pencil (J x) (d i) nz]
    change (let b:=gradient c.place (c.inverse (c.place ⟨x⟩)).coords; (b*b.transpose-d i • (1:Mat)).det)=0 at rx
    rwa [c.leftInv _ hx] at rx
  intro x hx
  rw [pullMetric,chartJac_eq (an x hx).differentiableAt]
  exact poly.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const conn c.hasBase germ hx

/-- The relative axial eigenvalue equation in the actual proper section
columns follows by determinant congruence from the Cartesian material root. -/
theorem proper_relative_root (s t : OrbitSection) (Y D : Generator 1) (F : V → V) (x : P) (e : ℝ)
    (cols : chartJac F (physicalPoint s x)*(properOrbitReading Y s x).axes x=(properOrbitReading D t x).axes x)
    (eig : (pullMetric F (physicalPoint s x)-e • (1:Mat)).det=0)
    (us : (properOrbitReading Y s x).speed x≠0) (vt : (properOrbitReading D t x).speed x≠0) :
    let S:=properOrbitReading Y s x;let T:=properOrbitReading D t x
    let b:=T.connection x-S.connection x
    (relativeBlock (horizontal (T.metric x) (S.metric x) e (T.speed x) b) b (S.speed x) (T.speed x) e).det=0 := by
  dsimp only
  let A:=(properOrbitReading Y s x).axes x
  let B:=(properOrbitReading D t x).axes x
  let J:=chartJac F (physicalPoint s x)
  have col : J*A=B:=cols
  have eq : B.transpose*B-e • (A.transpose*A)=A.transpose*(J.transpose*J-e • (1:Mat))*A:=by
    rw [←col];simp [transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [relative_determinant,←axes_gram _ _ vt,←axes_gram _ _ us]
  change (B.transpose*B-e • (A.transpose*A)).det=0
  rw [eq,det_mul,det_mul,show (J.transpose*J-e • (1:Mat)).det=0 from eig,mul_zero,zero_mul]

/-- One disk realizes the axial material root at every finite index. At
each label the relative determinant vanishes whenever both speeds are nonzero. -/
theorem proper_finite_axial_roots {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ B : SliceDisk Q m.toMarkedCylinder,∀ n x,x∈ball m.label B.radius →
      let S:=properOrbitReading Y (sourceOrbitSlice Q m.toMarkedCylinder n) x
      let T:=properOrbitReading D (targetOrbitSlice Q m.toMarkedCylinder n) x
      let b:=properDiskPhase Q m.toMarkedCylinder Y D n x
      S.speed x≠0 → T.speed x≠0 →
      (relativeBlock (horizontal (T.metric x) (S.metric x) (m.E^2) (T.speed x) b) b (S.speed x) (T.speed x) (m.E^2)).det=0 := by
  obtain ⟨R,pR,sub,charts⟩:=finite_inverse_ball Q pos inj nz
  obtain ⟨B,inside⟩:=slice_disk_in Q pos inj nz a m.toMarkedCylinder (ball_mem_nhds 0 pR)
  obtain ⟨i,ax⟩:=marked_cylinder_axial_stretch a.frame m.toMarkedCylinder
  refine ⟨B,?_⟩
  intro n x hx
  obtain ⟨e,co,dom⟩:=charts n
  obtain ⟨c,agree,conn,an,sec⟩:=restore_finite_chart (Q.extension n) pos inj (nz _) pR sub e co dom
  let S:=sourceOrbitSlice Q m.toMarkedCylinder n
  let T:=targetOrbitSlice Q m.toMarkedCylinder n
  have onsec z (hz : z∈ball m.label B.radius) : physicalPoint S z∈c.source ∧ placed c (physicalPoint S z)=physicalPoint T z:=sec _ (inside z (ball_subset_closedBall hz))
  have data:=proper_realization_of_chart _ c agree conn an Y D kp km S T (ball m.label B.radius) (physical n).1 (physical n).2.1
    (physical n).2.2 onsec
  have near : ∀ᶠ z in 𝓝 x,z∈ball m.label B.radius:=isOpen_ball.mem_nhds hx
  have cols:=proper_section_columns S T Y D (placed c) x rfl (inv_ne_zero (norm_ne_zero_iff.mpr (nz _)))
    (((B.jets 1).1.regular n x hx).differentiableAt le_rfl) (((B.jets 1).2.regular n x hx).differentiableAt le_rfl)
    (an _ (onsec x hx).1).differentiableAt (near.mono fun z hz=>(onsec z hz).2) (data x hx).2.2.1.self_of_nhds.2.1
  dsimp only
  intro us vt
  have root:=proper_material_root_on_chart _ c agree conn an i _ (onsec x hx).1
  rw [ax] at root
  simpa only [proper_reading_connection,properDiskPhase] using proper_relative_root _ _ Y D _ x _ cols root us vt

end
end Ericksen.Plane.Dilation
