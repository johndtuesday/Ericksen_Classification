import Ericksen.FinitePhysicalPatches

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix OrbitPair

private theorem two_other_indices (d : Vec 3) (inj : Function.Injective d) (i : Fin 3) :
    ∃ j k,d j<d k ∧ d j≠d i ∧ d k≠d i := by
  have order (j k : Fin 3) (ji : j≠i) (ki : k≠i) (jk : j≠k) :
      ∃ a b,d a<d b ∧ d a≠d i ∧ d b≠d i := by
    rcases lt_or_gt_of_ne (inj.ne jk) with h|h
    · exact ⟨j,k,h,inj.ne ji,inj.ne ki⟩
    · exact ⟨k,j,h,inj.ne ki,inj.ne ji⟩
  fin_cases i
  · exact order 1 2 (by decide) (by decide) (by decide)
  · exact order 0 2 (by decide) (by decide) (by decide)
  · exact order 0 1 (by decide) (by decide) (by decide)

/-- H.1 on the measured physical disk. The three spectral entries are
selected from the original fixed spectrum. Both pressure slopes are read
only on the original physical chart germs. -/
theorem physical_phase_disk {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : AlignedCylinder a.frame.chart q.u q.v) (good : 0<m.g.Q.det)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (band : OneAngularBand g s t)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x))
    (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (g n).chart) s (g n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (g n).chart) t (g n).point=minus) :
    ∃ D : SliceDisk q m.toMarkedCylinder,∃ i j k : Fin 3,
      let C:=phaseCylinder m s t D.radius (d j) (d k)
      let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
      d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧
      ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
        C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch := by
  obtain ⟨D,hp⟩:=finite_physical_patches q a m pos inj nz push
  choose patch agree using hp
  obtain ⟨i,ax⟩:=aligned_axial_index q pos inj nz m
  obtain ⟨j,k,ord,left,right⟩:=two_other_indices d inj i
  have roots (n) : ∀ᶠ y in 𝓝 (placed (patch n).chart (patch n).chart.base.coords),
      (spatialB (patch n).chart y-d j • (1:Mat)).det=0 ∧ (spatialB (patch n).chart y-d k • (1:Mat)).det=0 := by
    rw [(agree n).point]
    filter_upwards [(agree n).strain,based_frame_root (g (q.index n)) j,based_frame_root (g (q.index n)) k] with y eq l h
    rw [eq]; exact ⟨l,h⟩
  have ps n : forceSlope (placed (patch n).chart) s (patch n).chart.base.coords=plus := by
    rw [(agree n).base,forceSlope_of_germ (agree n).forward,sp]
  have pt n : forceSlope (inverseCoord (patch n).chart) t (placed (patch n).chart (patch n).chart.base.coords)=minus := by
    rw [(agree n).point,forceSlope_of_germ (agree n).inverse]; exact tp _
  obtain ⟨large,lt,gt,phase⟩:=phase_on_tangent_disk m D good nz high band (d j) (d k) ord
    (ax ▸ left) (ax ▸ right) patch roots plus minus ps pt
  exact ⟨D,i,j,k,ax,ax.symm ▸ lt,ax.symm ▸ gt,large,phase⟩

/-- Original high-bracket incompressible frames with matched Killing germs,
two-sided positive speed bounds, an angular band in one body and the two
fixed physical slope readings admit the H.1 phase limit on a smaller disk. -/
theorem high_bracket_physical_phase (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d,
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ),0<ε →
    (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) → OneAngularBand g s t →
    ∀ plus minus : ℝ,(∀ n,forceSlope (placed (g n).chart) s (g n).chart.base.coords=plus) →
    (∀ n,forceSlope (inverseCoord (g n).chart) t (g n).point=minus) →
    ∃ q : AnalyticTranslationTangent box g s t,
      ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0,
      ∃ m : AlignedCylinder a.frame.chart q.u q.v,∃ D : SliceDisk q m.toMarkedCylinder,∃ i j k : Fin 3,
        let C:=phaseCylinder m s t D.radius (d j) (d k)
        let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
        d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧
        ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
          C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch := by
  obtain ⟨box,get⟩:=high_bracket_aligned_disk d iso pos inj
  refine ⟨box,?_⟩; intro g nz high s t ε B ep speeds push band plus minus sp tp
  obtain ⟨q,a,m,good,_,_⟩:=get g nz high s t ε B ep speeds push band
  exact ⟨q,a,m,physical_phase_disk q a m good pos inj nz high band push plus minus sp tp⟩

end
end Ericksen.Plane
