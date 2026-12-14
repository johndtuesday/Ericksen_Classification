import Ericksen.SphereAnalyticGerms
import Ericksen.VaryingRotationLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes

/-- The zero set of a continuous field on the compact unit sphere is finite
if each zero is isolated relative to the sphere. No off-sphere continuity is needed. -/
theorem finite_isolated_sphere_zeros (A : V → V)
    (cont : ContinuousOn A {x | dot x x=1})
    (isol : ∀ x,dot x x=1 → A x=0 → ∀ᶠ y in 𝓝 x,dot y y=1 → A y=0 → y=x) :
    {x : V | dot x x=1 ∧ A x=0}.Finite := by
  classical
  let Z:={x : V | dot x x=1 ∧ A x=0}
  have compact : IsCompact Z := (compact_spin_level 1).of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed (compact_spin_level 1).isClosed (isClosed_singleton (x:=(0:V)))) (fun _ h=>h.1)
  let U (x : V) := {y : V | y∈Z → y=x}
  have cover (x) (hx : x∈Z) : U x ∈ 𝓝 x :=
    (isol x hx.1 hx.2).mono fun y h hy=>h hy.1 hy.2
  obtain ⟨s,_,covered⟩:=compact.elim_nhds_subcover U cover
  apply s.finite_toSet.subset
  intro y hy
  obtain ⟨x,hx⟩:=Set.mem_iUnion.mp (covered hy)
  obtain ⟨hs,hu⟩:=Set.mem_iUnion.mp hx
  exact (hu hy) ▸ hs

/-- With one nonzero helicity value and nonpositive projector slope at every
zero, the entire regular-sphere zero set is finite. Each actual zero of the
original signed representative has angular-velocity index minus one. -/
theorem regular_sphere_finite_saddles (e : V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x)
    (unit : ∀ x,dot x x=1 → (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∀ x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (move : ∀ x,dot x x=1 → Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (nonpos : ∀ x,dot x x=1 → directorSphereField Y e x=0 →
      dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0)
    (live : ∃ x,dot x x=1 ∧ directorHelicity e x≠0) :
    let A:=directorSphereField Y e
    ∃ Z : Finset V,(∀ x,x∈Z ↔ dot x x=1 ∧ A x=0) ∧
      ∀ x∈Z,∃ U : Mat,U.transpose*U=1 ∧ U.det=1 ∧ regularShellMark 0 U (Real.pi/2,0)=x ∧
        sphereVelocityIndex A U (Real.pi/2,0) (-1) := by
  classical
  intro A
  obtain ⟨w,sw,hw⟩:=live
  have localIndex (x : V) (s : dot x x=1) (z : A x=0) :=
    unit_sphere_director_index e Y x center s (an x s) (unit x s) (bal x s) (move x s) z (nonpos x s z)
      (fun flat=>hw (analytic_unit_sphere_identity _ (fun y sy=>director_helicity_analytic (an y sy)) s flat w sw))
  have cont : ContinuousOn A {x | dot x x=1} := by
    intro x sx
    have pos : 0<normRadius x := by simp [normRadius,show dot x x=1 from sx]
    exact (director_horizontal_analytic Y (an x sx) pos).continuousAt.continuousWithinAt
  have fin:=finite_isolated_sphere_zeros A cont (fun x s z=>(localIndex x s z).1.mono fun y h sy=>(h sy).mp)
  exact ⟨fin.toFinset,fun x=>fin.mem_toFinset,fun x hx=>
    (localIndex x (fin.mem_toFinset.mp hx).1 (fin.mem_toFinset.mp hx).2).2⟩

/-- The purely topological index formula still required for the regular-sphere
argument. The enumeration is exact, and the indices are measured in actual
oriented equatorial charts using the tangent velocity. -/
def spherePoincareHopf : Prop :=
  ∀ (A : V → V) (Z : Finset V) (i : V → ℤ),
    (∀ x,dot x x=1 → ContDiffAt ℝ 1 A x) →
    (∀ x,dot x x=1 → dot x (A x)=0) →
    (∀ x,x∈Z ↔ dot x x=1 ∧ A x=0) →
    (∀ x∈Z,∃ U : Mat,U.transpose*U=1 ∧ U.det=1 ∧ regularShellMark 0 U (Real.pi/2,0)=x ∧
      sphereVelocityIndex A U (Real.pi/2,0) (i x)) → ∑ x∈Z,i x=2

/-- Given the stated sphere index formula, the helicity of a nonpositive-slope
director vanishes on the whole regular sphere. All analytic, isolation and
compactness steps leading to the finite index sum are discharged. -/
theorem regular_sphere_helicity_of_index_formula (topology : spherePoincareHopf)
    (e : V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x)
    (unit : ∀ x,dot x x=1 → (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (bal : ∀ x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (move : ∀ x,dot x x=1 → Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (nonpos : ∀ x,dot x x=1 → directorSphereField Y e x=0 →
      dot (divergence (Tilt.tensor e e) x) (Y.field x)≤0) :
    ∀ x,dot x x=1 → directorHelicity e x=0 := by
  intro w sw
  by_contra hw
  obtain ⟨Z,exactZ,indices⟩ := regular_sphere_finite_saddles e Y center an unit bal move nonpos ⟨w,sw,hw⟩
  have pos (x : V) (s : dot x x=1) : 0<normRadius x := by simp [normRadius,s]
  have sum := topology (directorSphereField Y e) Z (fun _=>(-1:ℤ))
    (fun x s=>director_horizontal_regular Y (an x s).contDiffAt (pos x s))
    (fun x s=>director_horizontal_radial_pair Y center e (pos x s)) exactZ indices
  simp at sum
  omega

end
end Ericksen.Plane.Dilation
