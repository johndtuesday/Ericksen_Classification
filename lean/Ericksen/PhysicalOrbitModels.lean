import Ericksen.MatchedOrbitCoordinates

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Cartesian development of the signed area and two translation parameters. -/
def planeOrbitMap (o A B q : V) : V :=
  let n:=crossProduct A B
  o+(q 0/dot n n) • n+q 1 • A+q 2 • B

/-- Cylindrical development of the same signed area and two motion parameters. -/
def roundOrbitMap (g : Motion) (r k d a b : ℝ) (q : V) : V :=
  g.act (cyl (Real.sqrt (r^2+2*q 0/(k*b-d*a))) (k*q 1+d*q 2) (a*q 1+b*q 2))

/-- The two possible regular two-dimensional Euclidean orbit developments
in marked signed-area coordinates. Each development is defined by fixed data. -/
def regularOrbitModel (F : V→V) : Prop :=
  (∃ o A B : V,crossProduct A B≠0 ∧ F=planeOrbitMap o A B) ∨
  ∃ (g : Motion) (r k d a b : ℝ),g.Q.det=1 ∧ 0<r ∧ k*b-d*a≠0 ∧ F=roundOrbitMap g r k d a b

/-- The area and two motion coordinates map a physical neighborhood onto a
neighborhood of zero. This prevents the based parameter-identity statement
from reducing to an identity only on a lower-dimensional subset. -/
theorem orbit_label_open {A B : KillingData} {z : V} {L : V→V} (jet : orbitLabelJet A B z L)
    (i : crossProduct (A.field z) (B.field z)≠0) : Filter.map L (𝓝 z)=𝓝 0 := by
  let n:=crossProduct (A.field z) (B.field z)
  have nn : dot n n≠0:=fun h=>i (dotProduct_self_eq_zero.mp h)
  have j:=jet.2.2.self_of_nhds
  have surj : Function.Surjective (fderiv ℝ L z):=by
    intro v
    refine ⟨(v 0/dot n n) • n+v 1 • A.field z+v 2 • B.field z,?_⟩
    rw [map_add,map_add,map_smul,map_smul,map_smul,j.1,j.2.1,j.2.2,smul_smul,div_mul_cancel₀ _ nn]
    simpa only [Fin.sum_univ_three] using basis_sum v
  have u : IsUnit (jac L z).det := (isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (fun v => by obtain ⟨x,h⟩:=surj v; exact ⟨x,(mat_action _ _ x).trans h⟩))
  obtain ⟨e,eq,hz,_⟩:=marked_reading_inverse jet.2.1 (isUnit_iff_ne_zero.mp u)
  have h:=e.map_nhds_eq hz
  simpa only [eq,jet.1] using h

/-- An explicit Euclidean reconstruction gives a marked model independently
of all subsequent maps between the two bodies. -/
theorem orbit_model_of_reconstruction {A B : KillingData} {z : V} {L : V→V}
    (data : orbitReconstruction A B z L) (i : crossProduct (A.field z) (B.field z)≠0) :
    ∃ F : V→V,regularOrbitModel F ∧ ∀ᶠ y in 𝓝 z,F (L y)=y := by
  rcases data with ⟨a,b,h⟩ | ⟨g,r,k,d,a,b,pr,det,live,_,eq⟩
  · have nz : crossProduct A.2 B.2≠0:=by simpa [KillingData.field,a,b] using i
    exact ⟨planeOrbitMap z A.2 B.2,Or.inl ⟨_,_,_,nz,rfl⟩,h.mono fun _ e=>e.symm⟩
  · exact ⟨roundOrbitMap g r k d a b,Or.inr ⟨_,_,_,_,_,_,det,pr,live,rfl⟩,eq.mono fun _ e=>e.2.symm⟩

/-- Combine both physical orbit charts. On an open neighborhood of independent
parameters the original forward placement takes the explicit material model
to the explicit current model, with matching physical base points. -/
theorem based_orbit_model_pair {c : Chart} {A B P R : KillingData}
    (ab : A.commutator B=0) (pr : P.commutator R=0) (iso : isochoric c)
    (i : crossProduct (A.field (placed c c.base.coords)) (B.field (placed c c.base.coords))≠0)
    (j : crossProduct (P.field c.base.coords) (R.field c.base.coords)≠0)
    (col : ∀ᶠ y in 𝓝 (placed c c.base.coords),let J:=fderiv ℝ (inverseCoord c) y;let a:=A.field y;let b:=B.field y;let n:=crossProduct a b
      J a=P.field (inverseCoord c y) ∧ J b=R.field (inverseCoord c y) ∧ dot (J n) (J a)=0 ∧ dot (J n) (J b)=0) :
    ∃ F G : V→V, regularOrbitModel F ∧ regularOrbitModel G ∧ F 0=c.base.coords ∧
      G 0=placed c c.base.coords ∧ ∀ᶠ s in 𝓝 (0:V),placed c (F s)=G s := by
  let z:=placed c c.base.coords;let f:=inverseCoord c
  have back : f z=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have hz : z∈c.target:=c.mapsTo _ c.hasBase
  have df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ f y:=Filter.mem_of_superset (c.openTarget.mem_nhds hz) fun y hy=>
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by decide)
  have j' : crossProduct (P.field (f z)) (R.field (f z))≠0:=back.symm ▸ j
  obtain ⟨L,T,sl,sm,tl,tm,same⟩:=two_ruler_orbit_reconstruction ab pr i j' df (based_isochoric_inverse_volume iso) col
  obtain ⟨F,fm,fe⟩:=orbit_model_of_reconstruction tm j'
  obtain ⟨G,gm,ge⟩:=orbit_model_of_reconstruction sm i
  refine ⟨F,G,fm,gm,(by simpa only [tl.1] using fe.self_of_nhds.trans back),by simpa only [sl.1] using ge.self_of_nhds,?_⟩
  rw [←orbit_label_open sl i,Filter.eventually_map]
  filter_upwards [df.self_of_nhds.continuousAt.tendsto.eventually fe,same,ge,c.openTarget.mem_nhds hz] with y eq labels gy hy
  change T (f y)=L y at labels
  rw [gy,←labels,eq];exact congrArg Current.coords (c.rightInv _ hy)
end
end Ericksen.Variable
