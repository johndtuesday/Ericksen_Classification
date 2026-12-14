import Ericksen.TangentSectionJets
import Ericksen.OrientedCylinder
import Ericksen.TransverseRoots

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Matrix Local Cartesian Phase Frame OrbitPair

/-- One based disk for the finite sections and both limiting log-polar maps. -/
structure SliceDisk {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c : Chart} (m : MarkedCylinder c) where
  radius : ℝ
  positive : 0<radius
  inside : ∀ z∈closedBall m.label radius,m.targetOffset z∈box.domain
  material : TendstoUniformlyOn (fun n => (sourceOrbitSlice q m n).position) m.sourceOffset atTop (closedBall m.label radius)
  spatial : TendstoUniformlyOn (fun n => (targetOrbitSlice q m n).position) m.targetOffset atTop (closedBall m.label radius)
  jets : ∀ k,UniformJets k (ball m.label radius) (fun n => (sourceOrbitSlice q m n).position) ∧
    UniformJets k (ball m.label radius) (fun n => (targetOrbitSlice q m n).position)

/-- Existence of a single positive label radius for closed-disk convergence
and all finite orders of uniform derivative estimates on its interior. -/
theorem slice_disk_exists {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0)
    (a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0)
    (m : MarkedCylinder a.frame.chart) : Nonempty (SliceDisk q m) := by
  obtain ⟨r,p,inside,sc,tc⟩:=finite_slice_limits q a m
  exact ⟨⟨r,p,inside,sc,tc,fun k => finite_slice_jets q pos inj nz m (fun z hz => inside z (ball_subset_closedBall hz)) k⟩⟩

/-- The limiting constants on one F5 disk, using the squared axial stretch,
unscaled generator readings and the two measured Euclidean planes. -/
def phaseCylinder {c u v} (m : AlignedCylinder c u v) (s t : Generator 0) (r lo hi : ℝ) : Cylinder :=
  let S:=planeMetric (m.R^2) 1 0; let T:=planeMetric ((m.A*m.R)^2) m.M m.K
  let density:=Real.sqrt (dot u u*discr S)
  let a:=gradientCoeffs v t.rotation (cylinderPlane m.h (m.A*m.R))
  let b:=(m.E^2) • gradientCoeffs u s.rotation (cylinderPlane m.g m.R)
  ⟨m.label,r,S,T,fluxSymbol density (dot v v) S,fluxSymbol density (dot u u) T,
    lo,hi,m.E^2,dot v v,m.M,m.K,a 0,a 1,b 0,b 1⟩

/-- The material finite sections satisfy all fields of the existing H.1
section-development record on the chosen phase disk. -/
def sourceSectionDevelopment {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder) (lo hi : ℝ)
    (nz : ∀ n,brackets (g n).state≠0) :
    SectionDevelopment (phaseCylinder m s t D.radius lo hi) (sourceOrbitSlice q m.toMarkedCylinder) 1 0 where
  plane:=cylinderPlane m.g m.R
  velocity:=q.u
  rotation:=s.rotation
  factor:=m.R^2
  positive:=sq_pos_of_pos m.radius
  inner:=cylinderPlane_inner _ _
  normal w:=(congrArg (fun y => dot y (cylinderPlane m.g m.R w)) m.material).trans (cylinderPlane_normal _ _ _ _)
  based n:=(finite_slice_germ q m.toMarkedCylinder n (nz _)).1
  base_limit:=q.material_limit
  spin_limit:=tendsto_const_nhds
  displacement_limit _ h:=D.material.tendsto_at (ball_subset_closedBall h)
  positions:=(D.jets 5).1

/-- The spatial section-development record uses the same disk, actual angular
multiplier and logarithmic shear as the physical F5 germ. -/
def targetSectionDevelopment {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c : Chart} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder) (lo hi : ℝ) :
    SectionDevelopment (phaseCylinder m s t D.radius lo hi) (targetOrbitSlice q m.toMarkedCylinder) m.M m.K where
  plane:=cylinderPlane m.h (m.A*m.R)
  velocity:=q.v
  rotation:=t.rotation
  factor:=(m.A*m.R)^2
  positive:=sq_pos_of_pos (mul_pos m.positive m.radius)
  inner:=cylinderPlane_inner _ _
  normal w:=(congrArg (fun y => dot y (cylinderPlane m.h (m.A*m.R) w)) m.spatial).trans (cylinderPlane_normal _ _ _ _)
  based _:=m.offsets_at_label.2
  base_limit:=q.spatial_limit
  spin_limit:=tendsto_const_nhds
  displacement_limit _ h:=D.spatial.tendsto_at (ball_subset_closedBall h)
  positions:=(D.jets 5).2

/-- Oriented area of the two actual embedding columns against the specified
axis velocity, with the determinant sign of the chosen motion retained. -/
theorem cylinder_plane_area (g : Motion) (r σ : ℝ) :
    planeArea (cylinderPlane g r) (σ • g.Q.mulVec (basisVector 2))=σ*r^2*g.Q.det := by
  have col (i : Fin 2) : cylinderPlane g r (basisVector i)=r • g.Q.mulVec (basisVector (i.castLE (by decide))) := by
    simp only [cylinderPlane,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,Cartesian.linear_apply]
    apply congrArg (fun v : V => r • g.Q.mulVec v); funext j; fin_cases i <;> fin_cases j <;> simp [horizontalInclusion_apply,basisVector]
  rw [planeArea,col,col]
  have tr:=triple_volume g.Q (basisVector 2) (basisVector 0) (basisVector 1)
  have unit : dot (basisVector 2) (crossProduct (basisVector 0) (basisVector 1))=1 := by
    norm_num [dot,crossProduct,basisVector,dotProduct,Fin.sum_univ_three]
    rfl
  rw [unit,mul_one] at tr
  rw [←tr]
  generalize g.Q.mulVec (basisVector 2)=x
  change dot (σ • x) (crossProduct (r • g.Q.mulVec (basisVector 0)) (r • g.Q.mulVec (basisVector 1)))=_
  generalize g.Q.mulVec (basisVector 0)=y
  generalize g.Q.mulVec (basisVector 1)=z
  simp [dot,dotProduct,crossProduct,Fin.sum_univ_three,smul_eq_mul]
  ring

/-- The squared axial stretch equals the actual limiting squared-speed ratio. -/
theorem aligned_speed_ratio {c u v} (m : AlignedCylinder c u v) : dot v v=m.E^2*dot u u := by
  have calcSq (g : Motion) (b : ℝ) : dot (b • g.Q.mulVec (basisVector 2)) (b • g.Q.mulVec (basisVector 2))=b^2 := by
    change dotProduct _ _=_; rw [smul_dotProduct,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
    simp [basisVector,dotProduct,Fin.sum_univ_three,pow_two]
  have hs := (congrArg (fun w : V => dot w w) m.material).trans (calcSq m.g m.σ)
  have ht := (congrArg (fun w : V => dot w w) m.spatial).trans (calcSq m.h (m.E*m.σ))
  rw [show dot v v = _ from ht,show dot u u = _ from hs,mul_pow]

end
end Ericksen.Plane
