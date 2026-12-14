import Ericksen.ProperPressurePatches
import Ericksen.ProperDensityMargins

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Forward and reciprocal pressure equations hold on the same realized
section, with opposite phase differences and the correct distinct traces. -/
theorem proper_paired_rows (U : Set P) (op : IsOpen U) (s t : OrbitSection) (Y D : Generator 1)
    (kp km L M : ℝ) (c : Chart) (patch : properSectionRealization U s t Y D kp km L M c)
    (sc : t.scale=s.scale) (nz : s.scale≠0)
    (reg : ∀ z∈U,ContDiffAt ℝ 2 s.position z ∧ ContDiffAt ℝ 2 t.position z)
    (dens : ∀ z∈U,(properOrbitReading Y s z).density z≠0 ∧ (properOrbitReading D t z).density z≠0)
    {x : P} (hx : x∈U) :
    properPlanarRow s t Y D s.scale kp L x ∧ properPlanarRow t s D Y t.scale km M x := by
  have near : ∀ᶠ z in 𝓝 x,z∈U:=op.mem_nhds hx
  obtain ⟨_,_,f,b⟩:=patch x hx
  have floors:=near.mono fun z hz=>And.intro (proper_denominators (dens z hz).1) (proper_denominators (dens z hz).2)
  constructor
  · exact proper_physical_row s t Y D (placed c) x kp L sc nz
      (near.mono fun z hz=>⟨(reg z hz).1,(reg z hz).2.differentiableAt (by decide)⟩) f.self_of_nhds.1.contDiffAt
      (f.mono fun z hz=>⟨hz.1.differentiableAt,hz.2.1⟩) (near.mono fun z hz=>(patch z hz).1)
      (floors.mono fun z hz=>⟨hz.1.1,hz.2.1,hz.1.2⟩) (congrArg₂ (·+·) f.self_of_nhds.2.2.1 f.self_of_nhds.2.2.2)
  · exact proper_physical_row t s D Y (inverseCoord c) x km M sc.symm (sc ▸ nz)
      (near.mono fun z hz=>⟨(reg z hz).2,(reg z hz).1.differentiableAt (by decide)⟩) b.self_of_nhds.1.contDiffAt
      (b.mono fun z hz=>⟨hz.1.differentiableAt,hz.2.1⟩) (near.mono fun z hz=>(patch z hz).2.1)
      (floors.mono fun z hz=>⟨hz.2.1,hz.1.1,hz.2.2⟩) (congrArg₂ (·+·) b.self_of_nhds.2.2.1 b.self_of_nhds.2.2.2)

/-- The two physical planar rows are realized at every label of one fixed
disk eventually. Only the matched original germs and their marked physical
slopes are specified; both continued charts and both density floors are derived. -/
theorem proper_physical_planar_rows {d box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow Q.base) box.domain Q.u Q.v 0)
    (m : AlignedCylinder a.frame.chart Q.u Q.v) (Y D : Generator 1) (kp km : ℝ)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (cv : Tendsto (fun n=>D.field (g (Q.index n)).point) atTop (𝓝 Q.v))
    (physical : ∀ n,let f:=g (Q.index n)
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) ∧
      dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (Y.field f.chart.base.coords)=kp ∧
      dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (D.field f.point)=km) :
    ∃ r : ℝ,0<r ∧ ∀ᶠ n in atTop,∀ z∈ball m.label r,
      let S:=sourceOrbitSlice Q m.toMarkedCylinder n;let T:=targetOrbitSlice Q m.toMarkedCylinder n
      properPlanarRow S T Y D S.scale kp (diagonal d).trace z ∧
        properPlanarRow T S D Y T.scale km (diagonal d).adjugate.trace z := by
  obtain ⟨B,patches⟩:=proper_finite_pressure_patches Q pos inj nz a m.toMarkedCylinder Y D kp km physical
  let src:=sourceSectionDevelopment m B 0 0 nz
  let tgt:=targetSectionDevelopment m B 0 0
  have nn (v : V) (ne : v≠0) : 0<dot v v:=lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>ne (dotProduct_self_eq_zero.mp eq.symm))
  have mn : m.M≠0:=by intro eq;have v:=m.volume;rw [eq,mul_zero,zero_mul] at v;norm_num at v
  obtain ⟨us,ps,hs⟩:=proper_density_floor src Y cu small (nn _ Q.material_nonzero) one_ne_zero
  obtain ⟨ut,pt,ht⟩:=proper_density_floor tgt D cv small (nn _ Q.spatial_nonzero) mn
  refine ⟨B.radius,B.positive,?_⟩
  filter_upwards [hs,ht] with n sn tn z hz
  obtain ⟨c,_,p⟩:=patches n
  exact proper_paired_rows _ isOpen_ball _ _ Y D _ _ _ _ c p rfl (inv_ne_zero (norm_ne_zero_iff.mpr (nz _)))
    (fun x hx=>⟨(B.jets 2).1.regular n x hx,(B.jets 2).2.regular n x hx⟩)
    (fun x hx=>⟨abs_pos.mp (ps.trans_le (sn x hx)),abs_pos.mp (pt.trans_le (tn x hx))⟩) hz

end
end Ericksen.Plane.Dilation
