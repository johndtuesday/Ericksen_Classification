import Ericksen.CalibratedScrewCurrents

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- The angular diagonal in the drift-free basis is the quadratic shear correction of the raw angular speed. -/
theorem screw_angular_shear_formula (d : V) (G : ℝ) (x : E₂₂) :
    let T := cylindricalMatrix d G (screwCoreMap x)
    let z := x (.inr 0)/Real.sqrt G
    screwTensorReading d G 1 x 1 1=T 1 1-z*(T 1 2+T 2 1)+z^2*T 2 2 := by
  intro T z
  let D := directionMatrix G (screwCoreMap x)
  have ent (i j : Fin 3) : T i j=∑ k,D i k*d k*D j k := by
    change cylindricalMatrix d G (screwCoreMap x) i j=_
    rw [show cylindricalMatrix d G (screwCoreMap x)=_ from strain_factor ..];unfold BlockStress.conjugate;rw [mul_apply];simp only [mul_diagonal,transpose_apply];rfl
  change (∑ k,d k*(D 1 k-z*(1*D 2 k))*(D 1 k-z*(1*D 2 k)))=_
  simp only [ent,Fin.sum_univ_three];ring

/-- At a pure cylinder the corrected angular variation equals the raw speed variation even for independent pitch variations. -/
theorem cylinder_angular_shear_flat (d : V) (G : ℝ) {a b h c : ℝ} {v} (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (u : E₂₂) : matrixVariation (screwTensorReading d G 1) (pureCoreInclusion v) u 1 1=
    fderiv ℝ (stateStrain d G 1 1 ∘ screwCoreMap) (pureCoreInclusion v) u := by
  let o := pureCoreInclusion v
  let T := fun (i j : Fin 3)=>stateStrain d G i j ∘ screwCoreMap
  let z := ((Real.sqrt G)⁻¹ • (ContinuousLinearMap.proj (.inr 0) : E₂₂ →L[ℝ] ℝ))
  have ent (i j : Fin 3) : T i j o=mixedStrainBlock a b h c i j := congrArg (fun N : Mat=>N i j) block
  have aT (i j : Fin 3) := ((scalar_poly_analytic (strainPoly d G i j) (screwCoreMap o)).comp (screwCoreMap.analyticAt o)).differentiableAt.hasFDerivAt
  have dz := z.hasFDerivAt (x:=o)
  have eq : (fun x=>screwTensorReading d G 1 x 1 1)=fun x=>T 1 1 x-z x*(T 1 2 x+T 2 1 x)+(z x*z x)*T 2 2 x := by
    funext x;simpa [z,div_eq_mul_inv,pow_two,mul_comm] using screw_angular_shear_formula d G x
  change fderiv ℝ _ o u=_
  rw [eq]
  have h0 : z o=0 := by change (Real.sqrt G)⁻¹*(0:ℝ)=0;ring
  have aT' (i j : Fin 3) : HasFDerivAt (T i j) (fderiv ℝ (T i j) o) o := aT i j
  rw [(((aT' 1 1).sub (dz.mul ((aT' 1 2).add (aT' 2 1)))).add ((dz.mul dz).mul (aT' 2 2))).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h0,ent,mixedStrainBlock];simp; rfl

/-- At a block cylinder the two angular equilibrium equations relate the radial shear response to the axial derivatives of both axial shears. -/
theorem calibrated_pressure_shears {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l) (i : Fin 3)
    (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := pitchedOperator pos inj G H k l o 1 zf
    let X := fun (w : idealTangent (screwLocus d G H k l) o)=>matrixVariation (screwTensorReading d G 1) o w.val
    X (A u) 0 1+2*X u 0 1+X (B u) 1 2=0 ∧ h*X (B u) 0 2=(a-c)*X (B u) 1 2 := by
  intro o A B X
  let M := mixedStrainBlock a b h c
  have member : o∈screwLocus d G H k l := by change pureCoreInclusion v∈_;rw [pure_core_inclusion_apply];exact pure_state_in_screw_locus mem
  have spec (w : idealTangent (screwLocus d G H k l) o) : (X w).transpose=X w ∧ X w 2 2=0 := by
    obtain ⟨W,sk,eq⟩ := screw_strain_commutator pos inj member w.property
    change X w=_ at eq
    rw [show screwTensorReading d G 1 o=_ from (pure_screw_tensor d G v).trans block] at eq
    obtain ⟨sym,zz,_⟩ := block_commutator_entries a b h c W sk
    exact eq ▸ ⟨sym,zz⟩
  have sym (w) : X w 1 0=X w 0 1 := congrArg (fun N : Mat=>N 0 1) (spec w).1
  let D := fun (t : Bool) (i j : Fin 3)=>fderiv ℝ (fun N=>jetStress t N i j) M
  have law (t) : D t 1 0 (X (A u))+D t 0 1 (X u)+D t 1 0 (X u)+D t 1 2 (X (B u))=0 := by
    have eq := calibrated_screw_angular_current pos inj mem i cal rf zf u t
    dsimp only at eq;rw [block] at eq;exact eq
  have fw (i j : Fin 3) (U : RulerColumns) : D false i j U=U i j := DFunLike.congr_fun (componentMap i j).fderiv U
  have r (w) : D true 1 0 (X w)= -c*X w 0 1 := by
    simp only [D,jetStress,ite_true,adjugate_fin_three]
    change fderiv ℝ (fun N : RulerColumns=> -(N 1 0*N 2 2)+N 1 2*N 2 0) M (X w)=_ 
    rw [signed_minor_differential];simp [M,mixedStrainBlock,entryProductRate,(spec w).2,sym];ring
  have t (w) : D true 0 1 (X w)= -c*X w 0 1 := by
    simp only [D,jetStress,ite_true,adjugate_fin_three]
    change fderiv ℝ (fun N : RulerColumns=> -(N 0 1*N 2 2)+N 0 2*N 2 1) M (X w)=_
    rw [signed_minor_differential];simp [M,mixedStrainBlock,entryProductRate,(spec w).2];ring
  have z (w) : D true 1 2 (X w)=h*X w 0 2-a*X w 1 2 := by
    simp only [D,jetStress,ite_true,adjugate_fin_three]
    change fderiv ℝ (fun N : RulerColumns=> -(N 0 0*N 1 2)+N 0 2*N 1 0) M (X w)=_
    rw [signed_minor_differential];simp [M,mixedStrainBlock,entryProductRate];ring
  have f := law false; simp only [fw,sym] at f
  have g := law true;rw [r,t,r,z] at g
  constructor
  · linarith
  · linear_combination g+c*f

end
end Ericksen.Plane.CylinderModes
