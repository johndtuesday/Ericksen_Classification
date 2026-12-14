import Ericksen.SimpleLevelMetricActions
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A noncollapsed spherical foliation has a smooth signed-radius profile
and scalar normal derivative in every tangential direction. -/
theorem spherical_level_shape {u : V → ℝ} {ρ : ℝ → ℝ} {z C : V} (su : ContDiffAt ℝ ∞ u z)
    (reg : invariantGradient u z ≠ 0)
    (sphere : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • increasingLevelNormal u x) :
    ContDiffAt ℝ ∞ ρ (u z) ∧ ∀ᶠ x in 𝓝 z, ∀ v : V, dot v (increasingLevelNormal u x) = 0 →
      fderiv ℝ (increasingLevelNormal u) x v = (ρ (u x))⁻¹ • v := by
  let n := increasingLevelNormal u
  obtain ⟨_,sn,norm⟩ := regular_gradient_normalization su reg
  let radial := fun x => dot (x-C) (n x)
  have sr : ContDiffAt ℝ ∞ radial z := (lower.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)).clm_apply sn
  have identity : ∀ᶠ x in 𝓝 z, radial x = ρ (u x) := by
    filter_upwards [sphere,norm] with x h nx
    have off : x-C = ρ (u x) • n x := by
      calc x-C = (C+ρ (u x) • n x)-C := congrArg (·-C) h.2
           _ = _ := by abel
    change dotProduct (x-C) (n x) = _
    rw [off,smul_dotProduct]
    change ρ (u x) * dot (n x) (n x) = _
    rw [nx.2.2,mul_one]
  have sp := smooth_profile_of_regular_pullback su reg sr identity
  have eq : (fun x : V => x-C) =ᶠ[𝓝 z] fun x => ρ (u x) • n x := sphere.mono fun x h => by
    calc x-C = (C+ρ (u x) • n x)-C := congrArg (·-C) h.2
         _ = _ := by abel
  refine ⟨sp,?_⟩
  filter_upwards [eq.eventuallyEq_nhds,sphere,norm,
    (sn.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
    (su.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
    su.continuousAt.tendsto.eventually ((sp.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide))]
    with x same hx nx dx ux px
  intro v tan
  have flat : fderiv ℝ u x v = 0 := by
    rw [invariant_differential,nx.2.1]; change dotProduct (_ • _) v = 0; rw [smul_dotProduct]
    change _ * dot (n x) v = 0; rw [show dot (n x) v = 0 from (dotProduct_comm ..).trans tan,mul_zero]
  have a : fderiv ℝ (fun y : V => y-C) x = ContinuousLinearMap.id ℝ V := ((hasFDerivAt_id x).sub_const C).fderiv
  have b := (((px.differentiableAt (by decide)).hasFDerivAt.comp x (ux.differentiableAt (by decide)).hasFDerivAt).smul
    (dx.differentiableAt (by decide)).hasFDerivAt).fderiv
  have der := DFunLike.congr_fun (same.fderiv_eq (𝕜 := ℝ)) v
  change fderiv ℝ (fun y : V => y-C) x v = fderiv ℝ (fun y => (ρ ∘ u) y • increasingLevelNormal u y) x v at der
  rw [a,b] at der
  change v = ρ (u x) • fderiv ℝ n x v + fderiv ℝ ρ (u x) (fderiv ℝ u x v) • n x at der
  rw [flat,map_zero,zero_smul,add_zero] at der
  have scale := congrArg ((ρ (u x))⁻¹ • ·) der
  change (ρ (u x))⁻¹ • v = (ρ (u x))⁻¹ • (ρ (u x) • fderiv ℝ n x v) at scale
  rw [smul_smul,inv_mul_cancel₀ hx.1,one_smul] at scale
  exact scale.symm

/-- At simple spectrum an actual spherical level germ is incompatible with the
two spectral balances and pointwise physical projector measurements. -/
theorem simple_spherical_levels_impossible {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q ρ : ℝ → ℝ} {z C : V} (patch : simpleNormalSpectralBalance u d P p q z)
    (physical : spectralInverseRuler c u d P z) (simple : ∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x)))
    (sphere : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • increasingLevelNormal u x) : False := by
  obtain ⟨m,sm,line⟩ := measured_tangent_section patch (i := 1) (by decide) (physical.2.1 1) (physical.2.2.mono fun x h => by
    obtain ⟨e,ort,meas⟩ := h.1
    exact ⟨e 1,by simpa using ort 1 1,meas 1⟩)
  obtain ⟨sr,sh⟩ := spherical_level_shape patch.1 patch.2.1 sphere
  have nz := sphere.self_of_nhds.1
  have dk : DifferentiableAt ℝ (fun x => (ρ (u x))⁻¹) z :=
    ((sr.comp z patch.1).differentiableAt (by decide)).inv nz
  exact inv_ne_zero nz (simple_spectral_umbilic_exclusion patch simple 1 sm line dk sh)

/-- On any spherical spectral foliation a motion fixing the center preserves
the invariant on one open neighborhood, whenever both endpoints lie there. -/
theorem spherical_invariant_action {u : V → ℝ} {ρ : ℝ → ℝ} {z C : V} (su : ContDiffAt ℝ ∞ u z)
    (reg : invariantGradient u z ≠ 0)
    (sphere : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • increasingLevelNormal u x) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, φ.act C = C →
      ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x := by
  let r := fun x : V => dot (x-C) (x-C)
  obtain ⟨_,_,norm⟩ := regular_gradient_normalization su reg
  obtain ⟨sr,_⟩ := spherical_level_shape su reg sphere
  have rad : ∀ᶠ x in 𝓝 z, r x = (ρ (u x))^2 := by
    filter_upwards [sphere,norm] with x h nx
    have pos : x-C = ρ (u x) • increasingLevelNormal u x := by
      calc x-C = (C+ρ (u x) • increasingLevelNormal u x)-C := congrArg (·-C) h.2
           _ = _ := by abel
    change dotProduct (x-C) (x-C) = _
    rw [pos,smul_dotProduct,dotProduct_smul]
    change ρ (u x)*(ρ (u x)*dot (increasingLevelNormal u x) (increasingLevelNormal u x)) = _
    rw [nx.2.2]; ring
  let h := fun t => (ρ t)^2
  have sh : ContDiffAt ℝ ∞ h (u z) := sr.pow 2
  have dr := Ericksen.Tilt.dot_derivative (fun _ => z-C) (fun x : V => x-C) (fun x : V => x-C)
    ((hasFDerivAt_id z).sub_const C).differentiableAt ((hasFDerivAt_id z).sub_const C).differentiableAt
  change fderiv ℝ r z (z-C) = dot (fderiv ℝ (fun x : V => x-C) z (z-C)) (z-C) + dot (z-C) (fderiv ℝ (fun x : V => x-C) z (z-C)) at dr
  rw [show fderiv ℝ (fun x : V => x-C) z = ContinuousLinearMap.id ℝ V from ((hasFDerivAt_id z).sub_const C).fderiv] at dr
  change fderiv ℝ r z (z-C) = r z + r z at dr
  have pos : 0 < r z := rad.self_of_nhds ▸ sq_pos_of_ne_zero sphere.self_of_nhds.1
  obtain ⟨U,op,mark,fib⟩ := regular_profile_fibres (su.differentiableAt (by decide)) sh (F := r) (v := z-C)
    rad (by linarith only [pos,dr])
  refine ⟨U,op,mark,?_⟩
  intro φ center x hx hy
  have diff : φ.act x - C = φ.Q.mulVec (x-C) := by
    calc φ.act x - C = φ.act x - φ.act C := by rw [center]
         _ = _ := by simp only [Motion.act,mulVec_sub]; abel
  have same : r (φ.act x) = r x := by
    change dot (φ.act x-C) (φ.act x-C) = _
    rw [diff,motion_column_pair]
  exact fib _ hy _ hx same
end
end Ericksen.Variable
