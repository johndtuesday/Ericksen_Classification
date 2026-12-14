import Ericksen.OrbitAreaCoordinate

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Independent velocities remain independent after an injective real linear map. -/
theorem independent_velocity_image (J : V→L[ℝ]V) (inj : Function.Injective J) {v w : V}
    (ind : crossProduct v w≠0) : crossProduct (J v) (J w)≠0 := by
  have nv : v≠0:=fun h => ind (by rw [h,LinearMap.map_zero₂])
  have iv : J v≠0:=fun h=>nv (inj (h.trans (map_zero J).symm))
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  apply (LinearIndependent.pair_iff' iv).2
  intro a eq
  have dep : a • v=w:=inj ((J.map_smul a v).trans eq)
  apply ind
  rw [←dep,map_smul,cross_self,smul_zero]

/-- Two independent commuting source generators preserving the actual inverse
metric have independent commuting reference generators and the indicated local
Euclidean orbit normal forms on each side. -/
theorem physical_regular_orbit_pair {c : Chart} {z : V} {G : Motion→Prop} {A B : KillingData}
    (symm : inverseRulerAction c z G) (ab : A.commutator B=0)
    (ind : crossProduct (A.field z) (B.field z)≠0)
    (one : ∀ t,G (flowMotion A.generator t)) (two : ∀ t,G (flowMotion B.generator t)) :
    ∃ (P R : KillingData), P.commutator R=0 ∧ crossProduct (P.field (inverseCoord c z)) (R.field (inverseCoord c z))≠0 ∧
      rigidOrbitPairForms A B ∧ rigidOrbitPairForms P R ∧ ∀ᶠ y in 𝓝 z,
      fderiv ℝ (inverseCoord c) y (A.field y)=P.field (inverseCoord c y) ∧
      fderiv ℝ (inverseCoord c) y (B.field y)=R.field (inverseCoord c y) := by
  obtain ⟨U,op,hz,sub,law⟩:=symm
  obtain ⟨P,p⟩:=develop_inverse_metric_flow op sub hz law A.generator one
  obtain ⟨R,r⟩:=develop_inverse_metric_flow op sub hz law B.generator two
  simp only [KillingData.generator_field] at p r
  have br : P.commutator R=0:=inverse_killing_bracket (sub hz) p r (H:=0) (by
    rw [ab];exact Filter.Eventually.of_forall fun y=>by simp [KillingData.field])
  have ni:=independent_velocity_image _ (inverse_coord_derivative_injective c (sub hz)) ind
  rw [p.self_of_nhds,r.self_of_nhds] at ni
  exact ⟨P,R,br,ni,commuting_rigid_orbit_forms ab ind,commuting_rigid_orbit_forms br ni,p.and r⟩

/-- Both signed transverse coordinates for the physical two-dimensional orbit
case and their equality up to a constant. The exact branch formulas are
included in the definition of each coordinate. -/
theorem physical_regular_orbit_area {c : Chart} {z : V} {G : Motion→Prop} {A B : KillingData}
    (symm : inverseRulerAction c z G) (ab : A.commutator B=0) (ind : crossProduct (A.field z) (B.field z)≠0)
    (one : ∀ t,G (flowMotion A.generator t)) (two : ∀ t,G (flowMotion B.generator t))
    (vol : ∀ᶠ y in 𝓝 z,(jac (inverseCoord c) y).det=1) :
    ∃ (P R : KillingData) (s t : V→ℝ) (K : ℝ),
      P.commutator R=0 ∧ crossProduct (P.field (inverseCoord c z)) (R.field (inverseCoord c z))≠0 ∧
      orbitAreaCoordinate A B s ∧ orbitAreaCoordinate P R t ∧ ∀ᶠ y in 𝓝 z,
      t (inverseCoord c y)=s y+K ∧ fderiv ℝ (inverseCoord c) y (A.field y)=P.field (inverseCoord c y) ∧
      fderiv ℝ (inverseCoord c) y (B.field y)=R.field (inverseCoord c y) := by
  obtain ⟨P,R,br,ind',af,pf,pair⟩:=physical_regular_orbit_pair symm ab ind one two
  obtain ⟨s,src⟩:=orbit_area_coordinate_exists af
  obtain ⟨t,ref⟩:=orbit_area_coordinate_exists pf
  obtain ⟨U,op,hz,sub,_⟩:=symm
  have df : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ (inverseCoord c) y:=Filter.mem_of_superset (op.mem_nhds hz)
    fun y hy=>(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hy))).differentiableAt (by decide)
  obtain ⟨K,e⟩:=developed_orbit_area_return src ref df vol pair
  exact ⟨P,R,s,t,K,br,ind',src,ref,e.and pair⟩

/-- All tangential translations lie in the exact planar symmetry class of B.3. -/
theorem planar_translation_motion {N v : V} (tan : dot N v=0) (s : ℝ) :
    let φ:=flowMotion (KillingData.generator (0,v)) s
    φ.Q=1 ∧ dot N φ.offset=0 := by
  let g:=KillingData.generator ((0:V),v); let φ:=flowMotion g s
  have eq (x : V) : φ.Q.mulVec x=x := (matrix_action g s x).trans (killing_flow_fixes_axis g (by simp [g,KillingData.generator]) s)
  have Q : φ.Q=1:=by ext i j;simpa [basisVector,mulVec,dotProduct,one_apply,eq_comm] using congrFun (eq (basisVector j)) i
  refine ⟨Q,?_⟩
  have e:=(flowMotion_act g s 0).trans (axis_translation_flow v 0 s)
  change φ.Q.mulVec 0+φ.offset=0+s • v at e
  simp only [mulVec_zero,zero_add] at e
  change dotProduct N φ.offset=0
  rw [e,dotProduct_smul,show dotProduct N v=0 from tan,smul_zero]
end
end Ericksen.Variable
