import Ericksen.PhysicalOrbitModels
import Ericksen.PhysicalPlaneCylinderActions
import Ericksen.SphericalFamilyParameters
import Ericksen.PlanarOrbitAffineReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- A common three-parameter local representation of the actual material and
current coordinates, based at the physical mark. -/
def basedOrbitModels (c : Chart) : Prop :=
  ∃ F G : V→V, regularOrbitModel F ∧ regularOrbitModel G ∧ F 0=c.base.coords ∧
    G 0=placed c c.base.coords ∧ ∀ᶠ s in 𝓝 (0:V),placed c (F s)=G s

/-- Spectral orthogonality supplies the two transverse equations required by
the common orbit model. The tangent motions need only preserve the inverse ruler. -/
theorem spectral_tangent_orbit_models {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ}
    {P : Fin 3→V→Mat} {p q : ℝ→ℝ} {G : Motion→Prop} {A B : KillingData}
    (iso : isochoric c) (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords))
    (phy : spectralInverseRuler c u d P (placed c c.base.coords))
    (action : inverseRulerAction c (placed c c.base.coords) G) (ab : A.commutator B=0)
    (ind : crossProduct (A.field (placed c c.base.coords)) (B.field (placed c c.base.coords))≠0)
    (one : ∀ t,G (flowMotion A.generator t)) (two : ∀ t,G (flowMotion B.generator t))
    (tan : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ s : ℝ,
      crossProduct (A.field y) (B.field y)=s • increasingLevelNormal u y ∧
      dot (A.field y) (increasingLevelNormal u y)=0 ∧ dot (B.field y) (increasingLevelNormal u y)=0) :
    basedOrbitModels c := by
  obtain ⟨R,S,br,ni,_,_,pair⟩:=physical_regular_orbit_pair action ab ind one two
  have back : inverseCoord c (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  apply based_orbit_model_pair ab br iso ind (back ▸ ni)
  filter_upwards [pair,tan,physical_spectral_normal_orthogonal patch phy] with y cols h ort
  obtain ⟨s,n,an,bn⟩:=h
  refine ⟨cols.1,cols.2,?_,?_⟩ <;> rw [n,map_smul] <;> change dotProduct (s • _) _=0
  · rw [smul_dotProduct,smul_eq_mul]; exact mul_eq_zero_of_right s (ort _ an)
  · rw [smul_dotProduct,smul_eq_mul]; exact mul_eq_zero_of_right s (ort _ bn)

/-- The regular simple-normal spectral balances of B.2–B.3 lead either to a
listed Family 4 or to simultaneous explicit planar/cylindrical parametrizations
of the forward placement, on a full neighborhood of the three parameters. -/
theorem simple_normal_physical_orbit_models {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ}
    {P : Fin 3→V→Mat} {p q : ℝ→ℝ} (iso : isochoric c)
    (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords))
    (phy : spectralInverseRuler c u d P (placed c c.base.coords))
    (mult : (∀ᶠ y in 𝓝 (placed c c.base.coords),Function.Injective (fun i=>d i (u y))) ∨
      (∀ᶠ y in 𝓝 (placed c c.base.coords),d 1 (u y)=d 2 (u y))) :
    (∃ (Q : Mat) (K : ℝ) (orth : Q.transpose*Q=1),listedFamily c (.sphereSphere Q K orth)) ∨ basedOrbitModels c := by
  let z:=placed c c.base.coords
  let n:=increasingLevelNormal u
  have un : dot (n z) (n z)=1:=(regular_gradient_normalization patch.1 patch.2.1).2.2.self_of_nhds.2.2
  have nz : n z≠0:=fun h=>by simpa [h,dot] using un
  rcases simple_normal_physical_symmetries patch phy mult with ⟨N,unit,plane,action⟩ | ⟨C,ρ,sph,_,act⟩ | ⟨Z,C,ρ,unit,cyl,act⟩
  · obtain ⟨a,b,_,_,na,nb,axb⟩:=planar_tangent_pair unit
    let T (v:V) : KillingData:=(0,v)
    have f (v y:V) : (T v).field y=v:=by simp [T,KillingData.field]
    refine Or.inr (spectral_tangent_orbit_models (A:=T a) (B:=T b) iso patch phy action (by simp [T,KillingData.commutator]) ?_
      (planar_translation_motion na) (planar_translation_motion nb) ?_)
    · rw [f,f,axb];exact fun h=>by simpa [h,dot] using unit
    · filter_upwards [plane] with y h
      exact ⟨1,by simp only [f,h,one_smul,axb],by rw [f,h];exact (dotProduct_comm ..).trans na,by rw [f,h];exact (dotProduct_comm ..).trans nb⟩
  · apply Or.inl
    have off : z≠C:=by
      intro eq
      have line : z=C+ρ (u z) • n z:=sph.self_of_nhds.2
      have h : ρ (u z) • n z=0:=add_left_cancel (line.symm.trans (eq.trans (add_zero C).symm))
      exact (smul_eq_zero.mp h).elim sph.self_of_nhds.1 nz
    obtain ⟨U,op,hz,sub,law⟩:=act
    exact physical_spherical_listed iso off ⟨U,op,hz,sub,fun φ h=>law φ h.2⟩
  · let A : KillingData:=(Z,-crossProduct Z C)
    let B : KillingData:=(0,Z)
    have fields (y:V) : A.field y=crossProduct Z (y-C) ∧ B.field y=Z:=by simp [A,B,KillingData.field,map_sub,sub_eq_add_neg]
    have tangent : ∀ᶠ y in 𝓝 z,crossProduct (A.field y) (B.field y)=ρ (u y) • n y ∧
        dot (A.field y) (n y)=0 ∧ dot (B.field y) (n y)=0 := by
      filter_upwards [cyl] with y h
      obtain ⟨_,zn,t,line⟩:=h
      have sub : y-C=t • Z+ρ (u y) • n y:=by calc
        y-C=(C+t • Z+ρ (u y) • n y)-C:=congrArg (fun v=>v-C) line
        _=t • Z+ρ (u y) • n y:=by abel
      have spin : A.field y=ρ (u y) • crossProduct Z (n y):=by rw [(fields y).1,sub,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]
      rw [spin,(fields y).2,LinearMap.map_smul₂]
      have triple : crossProduct (crossProduct Z (n y)) Z=n y:=by
        rw [←cross_anticomm Z (crossProduct Z (n y)),orbit_cross_triple,zn,unit,zero_smul,one_smul,zero_sub,neg_neg]
      refine ⟨by rw [triple],?_,zn⟩
      change dotProduct (ρ (u y) • _) _=0
      rw [smul_dotProduct,show dotProduct (crossProduct Z (n y)) (n y)=0 from (dotProduct_comm ..).trans (dot_cross_self ..),smul_zero]
    refine Or.inr (spectral_tangent_orbit_models (A:=A) (B:=B) iso patch phy act (by simp [A,B,KillingData.commutator,cross_self]) ?_
      (axis_rotation_preserves_columns Z C) (axis_translation_preserves_columns Z C) ?_)
    · rw [tangent.self_of_nhds.1];exact smul_ne_zero cyl.self_of_nhds.1 nz
    · exact tangent.mono fun y h=>⟨ρ (u y),h⟩
end
end Ericksen.Variable
