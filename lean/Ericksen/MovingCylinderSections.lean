import Ericksen.MovingScrewTangent

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- Finite fields are evaluated with their own translations on the common
log-polar sections, while the position maps are those supplied by the
analytic tangent. -/
def movingSourceSlice {d box g} {s t : MovingMotion} (q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal)
    {c : Chart} (m : MarkedCylinder c) (n : ℕ) : OrbitSection :=
  {sourceOrbitSlice q m n with generator:=s.motion (q.index n)}

def movingTargetSlice {d box g} {s t : MovingMotion} (q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal)
    {c : Chart} (m : MarkedCylinder c) (n : ℕ) : OrbitSection :=
  {targetOrbitSlice q m n with generator:=t.motion (q.index n)}

/-- Moving the translations leaves the limiting material and spatial
velocity readings intact on the extracted sequence. -/
theorem moving_slice_velocities {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal} {c : Chart} (m : MarkedCylinder c) :
    Tendsto (fun n=>(movingSourceSlice q m n).generator.field (movingSourceSlice q m n).origin) atTop (𝓝 q.u) ∧
    Tendsto (fun n=>(movingTargetSlice q m n).generator.field (movingTargetSlice q m n).origin) atTop (𝓝 q.v) := by
  constructor
  · simpa only [movingSourceSlice,sourceOrbitSlice,MovingMotion.field,add_zero] using
      q.material_limit.add (s.vanishing.comp q.increasing.tendsto_atTop)
  · simpa only [movingTargetSlice,targetOrbitSlice,MovingMotion.field,add_zero] using
      q.spatial_limit.add (t.vanishing.comp q.increasing.tendsto_atTop)

/-- The actual moving material and spatial sections have the fixed cylinder metrics and limiting angular matrices. -/
def movingSourceDevelopment {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder) (lo hi : ℝ)
    (nz : ∀ n,brackets (g n).state≠0) :
    SectionDevelopment (phaseCylinder m s.nominal t.nominal D.radius lo hi) (movingSourceSlice q m.toMarkedCylinder) 1 0 where
  plane:=cylinderPlane m.g m.R
  velocity:=q.u
  rotation:=s.nominal.rotation
  factor:=m.R^2
  positive:=sq_pos_of_pos m.radius
  inner:=cylinderPlane_inner _ _
  normal w:=(congrArg (fun y => dot y (cylinderPlane m.g m.R w)) m.material).trans (cylinderPlane_normal _ _ _ _)
  based n:=(finite_slice_germ q m.toMarkedCylinder n (nz _)).1
  base_limit:=(moving_slice_velocities (q:=q) m.toMarkedCylinder).1
  spin_limit:=tendsto_const_nhds
  displacement_limit _ h:=D.material.tendsto_at (ball_subset_closedBall h)
  positions:=(D.jets 5).1

/-- The spatial section-development record uses the same disk, actual angular
multiplier and logarithmic shear as the physical F5 germ. -/
def movingTargetDevelopment {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder) (lo hi : ℝ) :
    SectionDevelopment (phaseCylinder m s.nominal t.nominal D.radius lo hi) (movingTargetSlice q m.toMarkedCylinder) m.M m.K where
  plane:=cylinderPlane m.h (m.A*m.R)
  velocity:=q.v
  rotation:=t.nominal.rotation
  factor:=(m.A*m.R)^2
  positive:=sq_pos_of_pos (mul_pos m.positive m.radius)
  inner:=cylinderPlane_inner _ _
  normal w:=(congrArg (fun y => dot y (cylinderPlane m.h (m.A*m.R) w)) m.spatial).trans (cylinderPlane_normal _ _ _ _)
  based _:=m.offsets_at_label.2
  base_limit:=(moving_slice_velocities (q:=q) m.toMarkedCylinder).2
  spin_limit:=tendsto_const_nhds
  displacement_limit _ h:=D.spatial.tendsto_at (ball_subset_closedBall h)
  positions:=(D.jets 5).2

/-- A nonzero limiting source centripetal vector gives a positive
first-variation floor in the actual cylinder plane uniformly along the
moving sequence, even when the axial pitches approach zero. -/
theorem moving_variation_floor {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal} {c : Chart} (m : AlignedCylinder c q.u q.v)
    (acc : s.nominal.rotation q.u≠0) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ n in atTop,ε≤max
      ‖gradientCoeffs ((s.motion (q.index n)).field (inverseCoord (g (q.index n)).chart (g (q.index n)).point))
        s.nominal.rotation (cylinderPlane m.g m.R)‖
      ‖gradientCoeffs ((t.motion (q.index n)).field (g (q.index n)).point)
        t.nominal.rotation (cylinderPlane m.h (m.A*m.R))‖ := by
  let C:=gradientCoeffs q.u s.nominal.rotation (cylinderPlane m.g m.R)
  have h:=transverse_speed_square s.nominal m.g q.u m.σ m.R m.speed_positive.ne' m.material
  have positive : 0<dot (s.nominal.rotation q.u) (s.nominal.rotation q.u):=lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>acc (dotProduct_self_eq_zero.mp eq.symm))
  have ne : C≠0:=by
    intro bad
    change C 0^2+C 1^2=_ at h
    rw [bad] at h
    have pp:=mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (sq_pos_of_pos m.radius)) positive
    simp at h; exact h.elim m.radius.ne' positive.ne'
  have limit:=(moving_slice_velocities (q:=q) m.toMarkedCylinder).1
  have cv : Tendsto (fun n=>gradientCoeffs ((s.motion (q.index n)).field (inverseCoord (g (q.index n)).chart (g (q.index n)).point))
      s.nominal.rotation (cylinderPlane m.g m.R)) atTop (𝓝 C):=by
    apply tendsto_pi_nhds.mpr; intro i
    exact (tendsto_finset_sum _ (fun j _=>(tendsto_pi_nhds.mp limit j).mul_const _)).const_mul 2
  have pc:=norm_pos_iff.mpr ne
  exact ⟨‖C‖/2,half_pos pc,(cv.norm.eventually (lt_mem_nhds (half_lt_self pc))).mono
    fun n hn=>le_max_of_le_left hn.le⟩

end
end Ericksen.Plane.ScrewExterior
