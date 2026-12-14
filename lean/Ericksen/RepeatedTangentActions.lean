import Ericksen.SphericalLevelReadings
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A physical Euclidean symmetry of a scalar germ transports its increasing
unit normal at the two endpoints. The gradient norm is preserved as well. -/
theorem invariant_motion_normal {u : V → ℝ} {x : V} (φ : Motion)
    (dy : DifferentiableAt ℝ u (φ.act x)) (eq : u ∘ φ.act =ᶠ[𝓝 x] u) :
    increasingLevelNormal u (φ.act x) = φ.Q.mulVec (increasingLevelNormal u x) := by
  let g := invariantGradient u
  have jet (v : V) := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
  have pairing (v : V) : dot (g (φ.act x)) (φ.Q.mulVec v) = dot (g x) v := by
    have h := jet v
    rw [fderiv_comp x dy (φ.act_deriv x).differentiableAt,ContinuousLinearMap.comp_apply,
      (φ.act_deriv x).fderiv,invariant_differential,invariant_differential] at h
    exact h
  have grad : g (φ.act x) = φ.Q.mulVec (g x) := by
    ext i
    let v := φ.Q.transpose.mulVec (basisVector i)
    have back : φ.Q.mulVec v = basisVector i := by rw [show v = _ from rfl,mulVec_mulVec,mul_eq_one_comm.mp φ.orthogonal,one_mulVec]
    have val := (pairing v).trans (motion_column_pair φ (g x) v).symm
    rw [back] at val
    simpa [basisVector,dot,dotProduct] using val
  change (Real.sqrt (dot (g (φ.act x)) (g (φ.act x)) ))⁻¹ • g (φ.act x) =
    φ.Q.mulVec ((Real.sqrt (dot (g x) (g x)))⁻¹ • g x)
  rw [grad,motion_column_pair,mulVec_smul]

/-- At equal tangential stretches, preservation of the physical scalar invariant
on a neighborhood suffices for preservation of the entire inverse ruler. -/
theorem repeated_tangent_inverse_metric {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat}
    {p q : ℝ → ℝ} {z : V} {G : Motion → Prop} (patch : simpleNormalSpectralBalance u d P p q z)
    (physical : spectralInverseRuler c u d P z) (same : ∀ᶠ x in 𝓝 z, d 1 (u x) = d 2 (u x))
    (action : ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, G φ → ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, G φ → ∀ x ∈ U, φ.act x ∈ U →
      φ.Q.transpose * pullMetric (inverseCoord c) (φ.act x) * φ.Q = pullMetric (inverseCoord c) x := by
  let n := increasingLevelNormal u
  have ruler : ∀ᶠ x in 𝓝 z, pullMetric (inverseCoord c) x =
      (d 1 (u x))⁻¹ • (1:Mat) + ((d 0 (u x))⁻¹-(d 1 (u x))⁻¹) • axialTensor 0 1 (n x) := by
    filter_upwards [patch.2.2.2,physical.2.2,same] with x hx ph eq
    rw [ph.2,Fin.sum_univ_three,←eq,←hx.2.2.2.2.1,←hx.2.2.2.1,Fin.sum_univ_three]
    module
  obtain ⟨U,op,hz,act⟩ := action
  have diff := (patch.1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  obtain ⟨S,sub,os,hs⟩ := mem_nhds_iff.mp (Filter.Eventually.and (p := fun x => x ∈ U ∩ c.target)
    ((op.inter c.openTarget).mem_nhds ⟨hz,physical.1⟩) (ruler.and diff))
  refine ⟨S,os,hs,fun _ h => (sub h).1.2,?_⟩
  intro φ hf x hx hy
  have eq := act φ hf x (sub hx).1.1 (sub hy).1.1
  have near : u ∘ φ.act =ᶠ[𝓝 x] u := by
    filter_upwards [op.mem_nhds (sub hx).1.1,(φ.act_deriv x).continuousAt.eventually (op.mem_nhds (sub hy).1.1)]
      with y a b
    exact act φ hf y a b
  have mv := invariant_motion_normal φ ((sub hy).2.2.differentiableAt (by decide)) near
  change n (φ.act x) = φ.Q.mulVec (n x) at mv
  rw [(sub hy).2.1,(sub hx).2.1,eq,mv]
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,φ.orthogonal,motion_projector_pullback]

/-- The invariant on coaxial simple-normal levels is preserved by every
column-preserving motion, including the equal-tangential-stretch case. -/
theorem cylindrical_invariant_action {u : V → ℝ} {ρ : ℝ → ℝ} {z Z C : V}
    (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z ≠ 0) (zz : dot Z Z = 1)
    (cyl : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (increasingLevelNormal u x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + ρ (u x) • increasingLevelNormal u x) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, preservesCylinderColumns φ Z C →
      ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x := by
  let W := cylinderTurn Z C
  have sw : ContDiff ℝ ∞ W := (crossProduct Z).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨_,_,norm⟩ := regular_gradient_normalization su reg
  have radial : ∀ᶠ x in 𝓝 z, dot (W x) (W x) = (ρ (u x))^2 := by
    filter_upwards [cyl,norm] with x cy hx
    obtain ⟨_,zn,t,pos⟩ := cy
    exact cylinderTurn_length zz hx.2.2 zn pos
  have sr := smooth_profile_of_regular_pullback (H := fun t => (ρ t)^2) (F := fun x => dot (W x) (W x))
    su reg ((lower.contDiff.comp sw).clm_apply sw).contDiffAt radial
  obtain ⟨U,op,hz,fib⟩ := injective_radius_profile su sr radial (radial.self_of_nhds ▸ pow_ne_zero 2 cyl.self_of_nhds.1)
  exact ⟨U,op,hz,fun φ hf x hx hy => fib _ hy _ hx ((congrArg₂ dot (hf.2 x) (hf.2 x)).trans (motion_column_pair φ _ _))⟩
end
end Ericksen.Variable
