import Ericksen.SectionCalibration

namespace Ericksen.Plane
noncomputable section
open Filter Set Topology Metric Matrix Local Phase Frame OrbitPair

/-- At a fixed positive simple spectrum with isolated zero brackets, unbounded
brackets, matched generators and two-sided marked speed bounds, an original
off-axis band yields an oriented, aligned F5 tangent, a common section disk
and a positive transverse speed floor along a single subsequence. -/
theorem high_bracket_aligned_disk (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d,
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ),0<ε →
    (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) → OneAngularBand g s t →
    ∃ q : AnalyticTranslationTangent box g s t,
      ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0,
      ∃ m : AlignedCylinder a.frame.chart q.u q.v,
        0<m.g.Q.det ∧ Nonempty (SliceDisk q m.toMarkedCylinder) ∧ TangentSpeedFloor q m := by
  obtain ⟨box,get⟩:=analytic_high_bracket_tangent d iso pos inj
  refine ⟨box,?_⟩
  intro g nz high s t ε B ep speeds push band
  obtain ⟨q⟩:=get g nz high s t ε B ep speeds push
  obtain ⟨a⟩:=q.physical_chart pos inj nz (mem_ball_self box.flow.time_pos)
  obtain ⟨m⟩:=physical_aligned_cylinder a q.material_nonzero
  obtain ⟨m',good⟩:=positive_cylinder_orientation m
  exact ⟨q,a,m',good,slice_disk_exists q pos inj nz a _,tangent_speed_floor q m' band⟩

/-- Assemble both measured physical sections into the H.1 development. The
remaining input is a connected physical placement patch for each finite pair
on this disk. Orientation, speed variation and limiting symbols are derived. -/
def matched_cylinder_development {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (good : 0<m.g.Q.det) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (band : OneAngularBand g s t)
    (lo hi : ℝ) (patch : ∀ n,DevelopedPatch (ball m.label D.radius) (sourceOrbitSlice q m.toMarkedCylinder n)
      (targetOrbitSlice q m.toMarkedCylinder n) (m.E^2)) :
    MatchedDevelopment (phaseCylinder m s t D.radius lo hi) (sourceOrbitSlice q m.toMarkedCylinder)
      (targetOrbitSlice q m.toMarkedCylinder) := by
  let S:=sourceOrbitSlice q m.toMarkedCylinder
  let src:=sourceSectionDevelopment m D lo hi nz
  have small : Tendsto (fun n => (S n).scale) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have area := (congrArg (planeArea (cylinderPlane m.g m.R)) m.material).trans (cylinder_plane_area _ _ _)
  have signed : 0<Real.exp (2*m.label 0)*1*planeArea (cylinderPlane m.g m.R) q.u := by
    rw [area]; exact mul_pos (mul_pos (Real.exp_pos _) one_pos) (mul_pos (mul_pos m.speed_positive (sq_pos_of_pos m.radius)) good)
  have cv:=src.density_limit small (x:=m.label) (mem_ball_self D.positive)
  have en : m.E≠0 := by intro eq; have v:=m.volume; rw [eq,mul_zero] at v; norm_num at v
  refine ⟨src,targetSectionDevelopment m D lo hi,fun _ => rfl,small,
    fun n => inv_pos.mpr (norm_pos_iff.mpr (nz _)),patch,cv.eventually (lt_mem_nhds signed),
    ?_,?_,pow_ne_zero 2 en,tangent_speed_floor q m band,rfl,rfl,rfl,rfl,rfl⟩
  all_goals funext i; fin_cases i <;> rfl

set_option maxHeartbeats 400000 in
/-- On the oriented tangent disk, the two other distinct physical spectral
germs and constant forward and inverse pressure-slope readings imply strict
interlacing, divergence of the normalized amplitude, and C² subsequential
convergence of the phase to a constant unit null covector on the inner disk. -/
theorem phase_on_tangent_disk {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (good : 0<m.g.Q.det) (nz : ∀ n,brackets (g n).state≠0)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (band : OneAngularBand g s t)
    (lo hi : ℝ) (ord : lo<hi) (l : lo≠m.E^2) (h : hi≠m.E^2)
    (patch : ∀ n,DevelopedPatch (ball m.label D.radius) (sourceOrbitSlice q m.toMarkedCylinder n)
      (targetOrbitSlice q m.toMarkedCylinder n) (m.E^2))
    (spec : ∀ n, ∀ᶠ y in 𝓝 (placed (patch n).chart (patch n).chart.base.coords),
      (spatialB (patch n).chart y-lo • (1:Mat)).det=0 ∧ (spatialB (patch n).chart y-hi • (1:Mat)).det=0)
    (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (patch n).chart) s (patch n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (patch n).chart) t (placed (patch n).chart (patch n).chart.base.coords)=minus) :
    let C:=phaseCylinder m s t D.radius lo hi
    let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
    Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧ lo<m.E^2 ∧ m.E^2<hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
        C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch := by
  let C:=phaseCylinder m s t D.radius lo hi
  let S:=sourceOrbitSlice q m.toMarkedCylinder
  let T:=targetOrbitSlice q m.toMarkedCylinder
  let w : MatchedDevelopment C S T:=matched_cylinder_development m D good nz high band lo hi patch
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

end
end Ericksen.Plane
