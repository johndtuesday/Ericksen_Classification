import Ericksen.StereoZeroEnumeration
import Ericksen.IsolatedDiskIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Metric Filter Topology Matrix

/-- The local winding at a specified physical point, read in the actual
stereographic velocity using the chosen ruler and disk. -/
def stereoLocalIndex (A : V → V) (U : Mat) (s : Bool) (x : V) (k : ℤ) : Prop :=
  planarLocalIndex (stereoVelocity s (sphereFieldInRuler U A))
    (stereoCoord s (U.transpose.mulVec x)) k

/-- Each listed zero in the open hemisphere has exactly one index in the
specified stereographic chart. The tangent field need only be continuous
relative to the unit sphere. -/
theorem hemisphere_local_index_exists (A : V → V) (Z : Finset V) (U : Mat) (s : Bool)
    (o : U.transpose*U=1) (reg : ContinuousOn A {x | dot x x=1})
    (tan : ∀ x,dot x x=1 → dot x (A x)=0)
    (zeros : ∀ x,x∈Z ↔ dot x x=1 ∧ A x=0)
    (free : ∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z)
    (x : V) (hx : x∈hemisphereZeros s U Z) : ∃! k : ℤ,stereoLocalIndex A U s x k := by
  classical
  obtain ⟨_,exactZ,inside⟩:=stereographic_zero_enumeration A Z U s o reg tan zeros free
  exact finite_disk_mark_index _ _ _ (rotated_disk_velocity_regular A U o s reg tan).1.continuousOn
    exactZ (inside _ (Finset.mem_image_of_mem _ hx))

/-- The oriented boundary winding on either disk equals the sum of its
stereographic local velocity indices, indexed by the original physical zeros. -/
theorem hemisphere_stereo_index_sum (A : V → V) (Z : Finset V) (U : Mat) (s : Bool)
    (o : U.transpose*U=1) (reg : ContinuousOn A {x | dot x x=1})
    (tan : ∀ x,dot x x=1 → dot x (A x)=0)
    (zeros : ∀ x,x∈Z ↔ dot x x=1 ∧ A x=0)
    (free : ∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z)
    (i : V → ℤ) (idx : ∀ x∈hemisphereZeros s U Z,stereoLocalIndex A U s x (i x)) :
    hasCircleIndex (fun t=>stereoVelocity s (sphereFieldInRuler U A) (circleMap 0 1 t))
      (∑ x∈hemisphereZeros s U Z,i x) := by
  classical
  let S:=hemisphereZeros s U Z
  let mark (z : ℂ):=U.mulVec (stereoMark s z)
  let coord (x : V):=stereoCoord s (U.transpose.mulVec x)
  let F:=stereoVelocity s (sphereFieldInRuler U A)
  obtain ⟨inj,exactZ,inside⟩:=stereographic_zero_enumeration A Z U s o reg tan zeros free
  have left (x : V) (hx : x∈S) : mark (coord x)=x := (rotated_stereo_inverses U o s).2 x
    ((zeros x).mp (Finset.mem_filter.mp hx).1).1 (Finset.mem_filter.mp hx).2.le
  have localZ (z : ℂ) (hz : z∈S.image coord) : planarLocalIndex F z (i (mark z)) := by
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    rw [left x hx];exact idx x hx
  have h:=finite_disk_excision F (S.image coord) (fun z=>i (mark z))
    (rotated_disk_velocity_regular A U o s reg tan).1.continuousOn exactZ inside localZ
  have total : ∑ z∈S.image coord,i (mark z)=∑ x∈S,i x := by
    rw [Finset.sum_image (fun x hx y hy eq=>inj hx hy eq)]
    exact Finset.sum_congr rfl (fun x hx=>congrArg i (left x hx))
  rwa [total] at h

/-- A continuous tangent field with its exact finite zero set has actual
local indices in the two stereographic disks, summing to two. The ruler
and the indices are obtained from the input field and its zero list. -/
theorem finite_sphere_stereo_index_sum (A : V → V) (Z : Finset V)
    (reg : ContinuousOn A {x | dot x x=1}) (tan : ∀ x,dot x x=1 → dot x (A x)=0)
    (zeros : ∀ x,x∈Z ↔ dot x x=1 ∧ A x=0) :
    ∃ (U : Mat) (i : Bool → V → ℤ),U.transpose*U=1 ∧ U.det=1 ∧
      (∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z) ∧
      (∀ s,∀ x∈hemisphereZeros s U Z,stereoLocalIndex A U s x (i s x)) ∧
      (∑ x∈hemisphereZeros false U Z,i false x)+(∑ x∈hemisphereZeros true U Z,i true x)=2 := by
  classical
  obtain ⟨U,o,det,free⟩:=finite_sphere_free_equator Z (fun x hx=>((zeros x).mp hx).1)
  have existsIndex (s : Bool) (x : V) : ∃ k : ℤ,x∈hemisphereZeros s U Z → stereoLocalIndex A U s x k := by
    by_cases hx : x∈hemisphereZeros s U Z
    · obtain ⟨k,h,_⟩:=hemisphere_local_index_exists A Z U s o reg tan zeros free x hx
      exact ⟨k,fun _=>h⟩
    · exact ⟨0,fun h=>False.elim (hx h)⟩
  choose i indices using existsIndex
  have boundary (s) := hemisphere_stereo_index_sum A Z U s o reg tan zeros free (i s) (indices s)
  exact ⟨U,i,o,det,free,indices,sphere_equator_index_sum _ (fun z _=>
    (rotated_disk_velocity_regular A U o false reg tan).2 _ (stereo_mark_unit false z)) _ _ (boundary false) (boundary true)⟩

end
end Ericksen.Plane.Dilation
