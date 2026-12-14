import Ericksen.ProperPressureDomain

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A continued placement and its inverse realize the actual section
positions. Their analytic germs at each label retain the two ordered
matching laws and the separately measured slope and trace. -/
def properSectionRealization (U : Set P) (s t : OrbitSection) (Y D : Generator 1)
    (kp km L M : ℝ) (c : Chart) : Prop :=
  ∀ z∈U,placed c (physicalPoint s z)=physicalPoint t z ∧ inverseCoord c (physicalPoint t z)=physicalPoint s z ∧
    (∀ᶠ y in 𝓝 (physicalPoint s z),AnalyticAt ℝ (placed c) y ∧ properPressureData (placed c) Y D kp L y) ∧
    (∀ᶠ y in 𝓝 (physicalPoint t z),AnalyticAt ℝ (inverseCoord c) y ∧ properPressureData (inverseCoord c) D Y km M y)

/-- The restored finite chart retains the measured forward and inverse
pressures at every section label on its continued patch. -/
theorem proper_realization_of_chart {d} (f : BasedFrame d) (c : Chart) (agree : ChartAgreement c f.chart)
    (conn : IsPreconnected c.source) (an : AnalyticOnNhd ℝ (placed c) c.source)
    (Y D : Generator 1) (kp km : ℝ) (s t : OrbitSection) (U : Set P)
    (mat : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (k1 : dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp)
    (k2 : dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km)
    (section_eq : ∀ z∈U,physicalPoint s z∈c.source ∧ placed c (physicalPoint s z)=physicalPoint t z) :
    properSectionRealization U s t Y D kp km (diagonal d).trace (diagonal d).adjugate.trace c := by
  let T:=placed c '' c.source
  have tope : IsOpen T:=chart_image_open _ c.openSource Subset.rfl
  have tconn : IsPreconnected T:=conn.image _ c.smooth.continuousOn
  have tan : AnalyticOnNhd ℝ (inverseCoord c) T:=chart_image_analytic c Subset.rfl an
  have mark : f.chart.base.coords∈c.source:=agree.base ▸ c.hasBase
  have tmark : f.point∈T:=⟨_,c.hasBase,agree.point⟩
  obtain ⟨g1,g2⟩:=proper_marked_pressure_data f Y D kp km mat k1 k2
  have l:=proper_data_on_agreeing_domain conn mark an agree.forward _ _ _ _ g1
  have h:=proper_data_on_agreeing_domain tconn tmark tan agree.inverse _ _ _ _ g2
  intro z hz
  obtain ⟨inside,onsec⟩:=section_eq z hz
  have intar : physicalPoint t z∈T:=⟨_,inside,onsec⟩
  refine ⟨onsec,onsec ▸ congrArg Material.coords (c.leftInv _ inside),?_,?_⟩
  · exact Filter.mem_of_superset (c.openSource.mem_nhds inside) (fun y hy=>⟨an y hy,l y hy⟩)
  · exact Filter.mem_of_superset (tope.mem_nhds intar) (fun y hy=>⟨tan y hy,h y hy⟩)

/-- One disk works for every extracted frame in both orientations. Only the
marked original germs and their slopes have to be specified. -/
theorem proper_finite_pressure_patches {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : MarkedCylinder a.frame.chart) (Y D : Generator 1) (kp km : ℝ)
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ B : SliceDisk Q m,∀ n,∃ c : Chart,ChartAgreement c (g (Q.index n)).chart ∧
      properSectionRealization (ball m.label B.radius) (sourceOrbitSlice Q m n) (targetOrbitSlice Q m n)
        Y D kp km (diagonal d).trace (diagonal d).adjugate.trace c := by
  obtain ⟨R,pR,sub,charts⟩:=finite_inverse_ball Q pos inj nz
  obtain ⟨B,inside⟩:=slice_disk_in Q pos inj nz a m (ball_mem_nhds 0 pR)
  refine ⟨B,fun n=>?_⟩
  obtain ⟨e,co,dom⟩:=charts n
  obtain ⟨c,agree,conn,an,sec⟩:=restore_finite_chart (Q.extension n) pos inj (nz _) pR sub e co dom
  exact ⟨c,agree,proper_realization_of_chart _ c agree conn an Y D kp km _ _ _ (physical n).1 (physical n).2.1
    (physical n).2.2 (fun z hz=>sec _ (inside z (ball_subset_closedBall hz)))⟩

end
end Ericksen.Plane.Dilation
