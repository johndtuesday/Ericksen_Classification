import Ericksen.MovingPhysicalPatches

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- Assemble the moving finite sections and the quantitative source variation into the matched development. -/
def moving_cylinder_development {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (good : 0<m.g.Q.det) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (acc : s.nominal.rotation q.u≠0)
    (lo hi : ℝ) (patch : ∀ n,DevelopedPatch (ball m.label D.radius) (movingSourceSlice q m.toMarkedCylinder n)
      (movingTargetSlice q m.toMarkedCylinder n) (m.E^2)) :
    MatchedDevelopment (phaseCylinder m s.nominal t.nominal D.radius lo hi) (movingSourceSlice q m.toMarkedCylinder)
      (movingTargetSlice q m.toMarkedCylinder) := by
  let S:=movingSourceSlice q m.toMarkedCylinder
  let src:=movingSourceDevelopment m D lo hi nz
  have small : Tendsto (fun n => (S n).scale) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have area := (congrArg (planeArea (cylinderPlane m.g m.R)) m.material).trans (cylinder_plane_area _ _ _)
  have signed : 0<Real.exp (2*m.label 0)*1*planeArea (cylinderPlane m.g m.R) q.u := by
    rw [area]; exact mul_pos (mul_pos (Real.exp_pos _) one_pos) (mul_pos (mul_pos m.speed_positive (sq_pos_of_pos m.radius)) good)
  have cv:=src.density_limit small (x:=m.label) (mem_ball_self D.positive)
  have en : m.E≠0 := by intro eq; have v:=m.volume; rw [eq,mul_zero] at v; norm_num at v
  refine ⟨src,movingTargetDevelopment m D lo hi,fun _ => rfl,small,
    fun n => inv_pos.mpr (norm_pos_iff.mpr (nz _)),patch,cv.eventually (lt_mem_nhds signed),
    ?_,?_,pow_ne_zero 2 en,moving_variation_floor m acc,rfl,rfl,rfl,rfl,rfl⟩
  all_goals funext i; fin_cases i <;> rfl

set_option maxHeartbeats 400000 in
/-- On the oriented tangent disk, the two other distinct physical spectral
germs and constant forward and inverse pressure-slope readings imply strict
interlacing, divergence of the normalized amplitude, and C² subsequential
convergence of the phase to a constant unit null covector on the inner disk. -/
theorem moving_phase_disk {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (good : 0<m.g.Q.det) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (acc : s.nominal.rotation q.u≠0)
    (lo hi : ℝ) (ord : lo<hi) (l : lo≠m.E^2) (h : hi≠m.E^2)
    (patch : ∀ n,DevelopedPatch (ball m.label D.radius) (movingSourceSlice q m.toMarkedCylinder n)
      (movingTargetSlice q m.toMarkedCylinder n) (m.E^2))
    (spec : ∀ n, ∀ᶠ y in 𝓝 (placed (patch n).chart (patch n).chart.base.coords),
      (spatialB (patch n).chart y-lo • (1:Mat)).det=0 ∧ (spatialB (patch n).chart y-hi • (1:Mat)).det=0)
    (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (patch n).chart) (s.motion (q.index n)) (patch n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (patch n).chart) (t.motion (q.index n)) (placed (patch n).chart (patch n).chart.base.coords)=minus) :
    let C:=phaseCylinder m s.nominal t.nominal D.radius lo hi
    let Z:=fun n => sectionZoom (movingSourceSlice q m.toMarkedCylinder n) (movingTargetSlice q m.toMarkedCylinder n)
    Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧ lo<m.E^2 ∧ m.E^2<hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
        C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch := by
  let C:=phaseCylinder m s.nominal t.nominal D.radius lo hi
  let S:=movingSourceSlice q m.toMarkedCylinder
  let T:=movingTargetSlice q m.toMarkedCylinder
  let w : MatchedDevelopment C S T:=moving_cylinder_development m D good nz high acc lo hi patch
  have vel : w.source.velocity=q.u := rfl
  have patches : w.patches=patch := rfl
  have nn (v : V) (ne : v≠0) : 0<dot v v := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun eq => ne (dotProduct_self_eq_zero.mp eq.symm))
  have mn : m.M≠0 := by intro eq; have v:=m.volume; rw [eq,mul_zero,zero_mul] at v; norm_num at v
  have conclusion:=phase_of_simple_spectrum C S T w D.positive
    (vel.symm ▸ nn _ q.material_nonzero) (show 0<C.targetSpeedSq from nn _ q.spatial_nonzero)
    (vel.symm ▸ aligned_speed_ratio m) ord l h mn m.nonaffine
  rw [patches] at conclusion
  exact conclusion spec plus minus sp tp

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

/-- Actual finite slope readings give strict spectral interlacing and a constant unit null phase in C² on the inner disk. -/
theorem moving_physical_phase {d box g} {s t : MovingMotion} (q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : AlignedCylinder a.frame.chart q.u q.v) (good : 0<m.g.Q.det)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (acc : s.nominal.rotation q.u≠0)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x ((s.motion n).field x)=
      (t.motion n).field (placed (g n).chart x))
    (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (g n).chart) (s.motion n) (g n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (g n).chart) (t.motion n) (g n).point=minus) :
    ∃ D : SliceDisk q m.toMarkedCylinder,∃ i j k : Fin 3,
      let C:=phaseCylinder m s.nominal t.nominal D.radius (d j) (d k)
      let Z:=fun n => sectionZoom (movingSourceSlice q m.toMarkedCylinder n) (movingTargetSlice q m.toMarkedCylinder n)
      d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧
      ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
        C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch := by
  obtain ⟨D,hp⟩:=moving_physical_patches q a m pos inj nz push
  choose patch agree using hp
  obtain ⟨i,ax⟩:=aligned_axial_index q pos inj nz m
  obtain ⟨j,k,ord,left,right⟩:=two_other_indices d inj i
  have roots (n) : ∀ᶠ y in 𝓝 (placed (patch n).chart (patch n).chart.base.coords),
      (spatialB (patch n).chart y-d j • (1:Mat)).det=0 ∧ (spatialB (patch n).chart y-d k • (1:Mat)).det=0 := by
    rw [(agree n).point]
    filter_upwards [(agree n).strain,based_frame_root (g (q.index n)) j,based_frame_root (g (q.index n)) k] with y eq l h
    rw [eq]; exact ⟨l,h⟩
  have ps n : forceSlope (placed (patch n).chart) (s.motion (q.index n)) (patch n).chart.base.coords=plus := by
    rw [(agree n).base,forceSlope_of_germ (agree n).forward,sp]
  have pt n : forceSlope (inverseCoord (patch n).chart) (t.motion (q.index n)) (placed (patch n).chart (patch n).chart.base.coords)=minus := by
    rw [(agree n).point,forceSlope_of_germ (agree n).inverse]; exact tp _
  obtain ⟨large,lt,gt,phase⟩:=moving_phase_disk m D good nz high acc (d j) (d k) ord
    (ax ▸ left) (ax ▸ right) patch roots plus minus ps pt
  exact ⟨D,i,j,k,ax,ax.symm ▸ lt,ax.symm ▸ gt,large,phase⟩


end
end Ericksen.Plane.ScrewExterior
