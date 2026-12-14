import Ericksen.StereoHemisphereInverse

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix
open private Ericksen.Plane.Dilation.rot_pair from Ericksen.FiniteSphereEquator

/-- The portion of the physical finite zero list in an open hemisphere,
selected by signed height after changing the Cartesian ruler. -/
def hemisphereZeros (s : Bool) (U : Mat) (Z : Finset V) : Finset V :=
  Z.filter (fun x=>0<stereoHeight s (U.transpose.mulVec x))

/-- The zero-free equator condition excludes height zero for either choice
of hemisphere at every listed physical mark. -/
theorem listed_height_nonzero (U : Mat) (o : U.transpose*U=1) (Z : Finset V)
    (unit : ∀ x∈Z,dot x x=1)
    (free : ∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z)
    (s : Bool) (x : V) (hx : x∈Z) : stereoHeight s (U.transpose.mulVec x)≠0 := by
  have axial : U.transpose.mulVec x 2≠0 := by
    intro zero
    obtain ⟨z,rim,atx⟩:=stereo_equator_covers U o x (unit x hx) zero
    exact free z rim (atx.symm ▸ hx)
  cases s <;> simpa [stereoHeight,poleTurn] using axial

/-- The stereographic coordinate and inverse mark in a rotated ruler are
inverses on the physical open hemisphere, and on the entire coordinate
plane in the opposite order. -/
theorem rotated_stereo_inverses (U : Mat) (o : U.transpose*U=1) (s : Bool) :
    let mark:=fun z=>U.mulVec (stereoMark s z)
    let coord:=fun x=>stereoCoord s (U.transpose.mulVec x)
    (∀ z,coord (mark z)=z) ∧ ∀ x,dot x x=1 → 0≤stereoHeight s (U.transpose.mulVec x) → mark (coord x)=x := by
  dsimp only
  constructor
  · intro z;rw [mulVec_mulVec,o,one_mulVec,stereo_coordinate_mark]
  · intro x unit side
    have inv:=mul_eq_one_comm.mp o
    have sunit : dot (U.transpose.mulVec x) (U.transpose.mulVec x)=1:=
      (Ericksen.Plane.Dilation.rot_pair (U:=U.transpose) (by simpa using inv) x x).trans unit
    rw [stereo_mark_coordinate s _ sunit side,mulVec_mulVec,inv,one_mulVec]

/-- The actual disk velocity is continuous for a relatively continuous
Cartesian sphere field. Rotation by the ruler preserves the tangent constraint. -/
theorem rotated_disk_velocity_regular (A : V → V) (U : Mat) (o : U.transpose*U=1) (s : Bool)
    (reg : ContinuousOn A {x | dot x x=1}) (tan : ∀ x,dot x x=1 → dot x (A x)=0) :
    Continuous (stereoVelocity s (sphereFieldInRuler U A)) ∧
    ∀ x,dot x x=1 → dot x (sphereFieldInRuler U A x)=0 := by
  constructor
  · apply stereo_velocity_continuous
    exact (OrbitPair.SourcePose.linear U.transpose).continuous.comp_continuousOn
      (reg.comp (OrbitPair.SourcePose.linear U).continuous.continuousOn (fun x sx=>(Ericksen.Plane.Dilation.rot_pair o x x).trans sx))
  · intro x hx
    rw [←Ericksen.Plane.Dilation.rot_pair o x (sphereFieldInRuler U A x)]
    simp only [sphereFieldInRuler,mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec]
    exact tan _ ((Ericksen.Plane.Dilation.rot_pair o x x).trans hx)

/-- On either disk the physical hemisphere list maps bijectively onto the
exact zeros of the stereographic velocity in the closed disk, with every
listed coordinate strictly inside. -/
theorem stereographic_zero_enumeration (A : V → V) (Z : Finset V) (U : Mat) (s : Bool)
    (o : U.transpose*U=1) (reg : ContinuousOn A {x | dot x x=1})
    (tan : ∀ x,dot x x=1 → dot x (A x)=0)
    (zeros : ∀ x,x∈Z ↔ dot x x=1 ∧ A x=0)
    (free : ∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z) :
    let S:=hemisphereZeros s U Z
    let coord:=fun x=>stereoCoord s (U.transpose.mulVec x)
    let F:=stereoVelocity s (sphereFieldInRuler U A)
    Set.InjOn coord (↑S : Set V) ∧ (∀ z,z∈S.image coord ↔ ‖z‖≤1 ∧ F z=0) ∧
      ∀ z∈S.image coord,‖z‖<1 := by
  classical
  intro S coord F
  let mark (z : ℂ):=U.mulVec (stereoMark s z)
  let B:=sphereFieldInRuler U A
  have idx:=rotated_stereo_inverses U o s
  have left (x : V) (hx : x∈S) : mark (coord x)=x :=
    idx.2 x ((zeros _).mp (Finset.mem_filter.mp hx).1).1 (Finset.mem_filter.mp hx).2.le
  have unit (z : ℂ) : dot (mark z) (mark z)=1:=
    (Ericksen.Plane.Dilation.rot_pair o _ _).trans (stereo_mark_unit s z)
  have frame (z : ℂ) : U.transpose.mulVec (mark z)=stereoMark s z := by
    dsimp only [mark];rw [mulVec_mulVec,o,one_mulVec]
  have tB:=(rotated_disk_velocity_regular A U o s reg tan).2
  have zero (z : ℂ) : F z=0 ↔ A (mark z)=0 := by
    rw [show F z=stereoVelocity s B z from rfl,stereo_velocity_zero_iff _ _ _ (tB _ (stereo_mark_unit s z))]
    change U.transpose.mulVec (A (mark z))=0 ↔ A (mark z)=0
    constructor
    · intro h;have eq:=congrArg U.mulVec h
      simpa only [mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec,mulVec_zero] using eq
    · intro h;rw [h,mulVec_zero]
  have inside (x : V) (hx : x∈S) : ‖coord x‖<1 := by
    apply (stereo_height_sign s _).1.mp
    rw [←frame,left x hx];exact (Finset.mem_filter.mp hx).2
  refine ⟨fun x hx y hy eq=>by rw [←left x hx,←left y hy,eq],fun z=>?_,?_⟩
  · constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      exact ⟨(inside x hx).le,(zero _).mpr (by rw [left x hx];exact ((zeros x).mp (Finset.mem_filter.mp hx).1).2)⟩
    · rintro ⟨bound,hz⟩
      have list : mark z∈Z:=(zeros _).mpr ⟨unit z,(zero z).mp hz⟩
      have strict : ‖z‖<1:=lt_of_le_of_ne bound (fun rim=>by
        have hn:=listed_height_nonzero U o Z (fun x hx=>((zeros x).mp hx).1) free s _ list
        rw [frame] at hn;exact hn ((stereo_height_sign s z).2.mpr rim))
      exact Finset.mem_image.mpr ⟨mark z,Finset.mem_filter.mpr
        ⟨list,by rw [frame];exact (stereo_height_sign s z).1.mpr strict⟩,idx.1 z⟩
  · intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;exact inside x hx

end
end Ericksen.Plane.Dilation
