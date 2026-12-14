import Ericksen.ScrewTensorTangent
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)


/-- Core observables have the same meridian Lie derivative in the raw and pitch-extended systems. -/
theorem screw_core_lie (d : V) (G : ℝ) (b : Fin 2) {F : (AugmentedIndex → ℝ) → ℝ} (x : E₂₂)
    (sm : DifferentiableAt ℝ F (screwCoreMap x)) :
    lieReading (F ∘ screwCoreMap) (screwStateField d G b) x=lieReading F (stateField d G b) (screwCoreMap x) := by
  unfold lieReading
  rw [fderiv_comp _ sm screwCoreMap.differentiableAt,screwCoreMap.fderiv];rfl

/-- The target pitch correction has zero differential at zero normalized pitch, for every variation. -/
theorem target_pitch_square_flat (G : ℝ) (v : AugmentedIndex → ℝ) :
    fderiv ℝ (fun x : E₂₂=>(x (.inr 1))^2/G) (pureCoreInclusion v)=0 := by
  let q := (ContinuousLinearMap.proj (.inr 1) : E₂₂ →L[ℝ] ℝ)
  have der := (((hasDerivAt_pow 2 (0:ℝ)).div_const G).comp_hasFDerivAt (pureCoreInclusion v)
    (q.hasFDerivAt (x:=pureCoreInclusion v))).fderiv
  simpa [Function.comp_def,q] using der

/-- The normalized angular speed reading has radial weight minus two on the full pitch-varying ideal tangent at either kind of stationary physical cylinder. -/
theorem pitched_speed_weight {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (rf : screwStateField d G 0 (pureCoreInclusion v)=0) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (nb : b≠0) (nc : c≠0) (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    let o := pureCoreInclusion v
    let A := pitchedOperator pos inj G H k l o 0 rf
    let B := stateStrain d G 1 1 ∘ screwCoreMap
    fderiv ℝ B o (A u).val=(-2:ℝ)*fderiv ℝ B o u.val := by
  intro o A B
  let T := fun (i j : Fin 3)=>stateStrain d G i j ∘ screwCoreMap
  let N := T 1 1*T 2 2-T 1 2*T 2 1
  let P := (T 0 1*T 1 2-T 0 2*T 1 1)+(T 1 0*T 2 1-T 1 1*T 2 0)
  let Q := T 0 0*T 1 1-T 0 1*T 1 0
  let X := fun x=>2*B x+lieReading B (screwStateField d G 0) x
  let Y := lieReading B (screwStateField d G 1)
  let L := 4*H*(∏ i,d i)
  let Vt := fun x : E₂₂=>(x (.inr 1))^2/G
  have ta (i j : Fin 3) : AnalyticAt ℝ (T i j) o := (scalar_poly_analytic _ _).comp (screwCoreMap.analyticAt o)
  have bv : AnalyticAt ℝ Vt o := by
    simpa only [Vt,div_eq_mul_inv] using (((ContinuousLinearMap.proj (.inr 1) : E₂₂ →L[ℝ] ℝ).analyticAt o).pow 2).mul (analyticAt_const (v:=G⁻¹))
  have na := ((ta 1 1).mul (ta 2 2)).sub ((ta 1 2).mul (ta 2 1))
  have pa := (((ta 0 1).mul (ta 1 2)).sub ((ta 0 2).mul (ta 1 1))).add
    (((ta 1 0).mul (ta 2 1)).sub ((ta 1 1).mul (ta 2 0)))
  have qa := ((ta 0 0).mul (ta 1 1)).sub ((ta 0 1).mul (ta 1 0))
  have rb := lieReading_analytic (ta 1 1) (screw_state_field_analytic d G 0 o)
  have za := lieReading_analytic (ta 1 1) (screw_state_field_analytic d G 1 o)
  have ent (i j : Fin 3) : T i j o=mixedStrainBlock a b h c i j := congrArg (fun M : Mat=>M i j) block
  have enN : N o=b*c := by simp [N,ent,mixedStrainBlock]
  have enP : P o=0 := by simp [P,ent,mixedStrainBlock]
  have rf0 : screwStateField d G 0 o=0 := rf
  have zf0 : screwStateField d G 1 o=0 := zf
  have tb : T 1 1 = B := rfl
  have enX : X o=2*b := by change 2*T 1 1 o+lieReading B (screwStateField d G 0) o=_;simp [lieReading,rf0,ent,mixedStrainBlock]
  have enY : Y o=0 := by simp [Y,lieReading,zf0]
  have eq : (fun z => G*(N z*X z*X z+P z*X z*Y z+Q z*Y z*Y z)) =ᶠ[𝓝[screwLocus d G H k l] o] fun z => L*(B z-Vt z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    let C := cylindricalMatrix d G (screwCoreMap z)
    let U := speedCovector d G (screwCoreMap z)
    have law := screw_speed_eikonal pos inj hz
    change G*dotProduct U (C.adjugate.mulVec U)=L*(B z-Vt z) at law
    have shape : U=![U 0,0,U 2] := by funext i;fin_cases i <;> rfl
    conv at law => lhs; rw [shape,meridian_adjugate_form]
    have der (b : Fin 2) := screw_core_lie d G b (F:=stateStrain d G 1 1) z (scalar_poly_analytic _ _).differentiableAt
    change G*(_*(2*B z+lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 0) z)*(2*B z+lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 0) z)+_*(2*B z+lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 0) z)*lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 1) z+_*lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 1) z*lieReading (stateStrain d G 1 1 ∘ screwCoreMap) (screwStateField d G 1) z)=_
    simp only [der,pow_two,mul_assoc] at law ⊢;exact law
  have member : o∈screwLocus d G H k l := by
    change pureCoreInclusion v∈_; rw [pure_core_inclusion_apply]; exact pure_state_in_screw_locus mem
  have eq0 := eq.self_of_nhdsWithin member
  have vart : Vt o=0 := by change (0:ℝ)^2/G=0; simp
  change G*(N o*X o*X o+P o*X o*Y o+Q o*Y o*Y o)=L*(T 1 1 o-Vt o) at eq0
  rw [enN,enX,enP,enY,ent,vart,sub_zero] at eq0
  have bal : G*(b*c)*(2*b)^2=L*b := by simpa [mixedStrainBlock,pow_two,mul_assoc] using eq0
  have zz := screw_raw_axial_variation_zero pos inj mem block u
  have dn : fderiv ℝ N o u.val=c*fderiv ℝ B o u.val := by
    change fderiv ℝ (fun x => T 1 1 x*T 2 2 x-T 1 2 x*T 2 1 x) o u.val=_
    rw [(((ta 1 1).differentiableAt.hasFDerivAt.mul (ta 2 2).differentiableAt.hasFDerivAt).sub
      ((ta 1 2).differentiableAt.hasFDerivAt.mul (ta 2 1).differentiableAt.hasFDerivAt)).fderiv]
    change fderiv ℝ (T 2 2) o u.val=0 at zz
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ent,mixedStrainBlock,zz,tb]; simp
  have ng : G≠0 := by
    obtain ⟨_,s,_,_,_,ns,_,sg,_⟩ := mem
    exact sg ▸ fun e => ns (dotProduct_self_eq_zero.mp e)
  have db : fderiv ℝ (fun z=>B z-Vt z) o u.val=fderiv ℝ B o u.val := by
    rw [((ta 1 1).differentiableAt.hasFDerivAt.sub bv.differentiableAt.hasFDerivAt).fderiv]
    change _-fderiv ℝ Vt o u.val=_
    rw [show fderiv ℝ Vt o=0 from target_pitch_square_flat G v]; simp [tb]
  have hz := radial_eikonal_derivative u.property (fun z=>B z-Vt z) N P Q X Y G L b c ((ta 1 1).sub bv) na pa qa
    ((analyticAt_const.mul (ta 1 1)).add rb) za eq (mul_ne_zero (mul_ne_zero ng (pow_ne_zero _ nb)) nc)
    bal enN enP enX enY (by rw [db];exact dn)
  change fderiv ℝ (fun z=>2*B z+lieReading B (screwStateField d G 0) z) o u.val=0 at hz
  rw [(((ta 1 1).differentiableAt.hasFDerivAt.const_mul 2).add rb.differentiableAt.hasFDerivAt).fderiv] at hz
  change 2*fderiv ℝ B o u.val + fderiv ℝ (lieReading B (screwStateField d G 0)) o u.val=0 at hz
  rw [fixed_lie_derivative (ta 1 1) (screw_state_field_analytic d G 0 o).differentiableAt rf] at hz
  change 2*fderiv ℝ B o u.val + fderiv ℝ B o (A u).val=0 at hz
  linarith
end
end Ericksen.Plane.CylinderModes
