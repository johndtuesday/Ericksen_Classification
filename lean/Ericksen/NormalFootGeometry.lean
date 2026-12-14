import Ericksen.SimpleNormalSpectralDistance
import Ericksen.UmbilicLayerSurfaces
namespace Ericksen.Variable
open Set Filter Topology Metric Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- The signed-distance foot maps a whole physical neighborhood to the zero level.
Every column of its derivative is tangent to the level at the image point. -/
theorem distance_foot_tangent {s : V → ℝ} {n : V → V} {z : V}
    (ds : ContDiffAt ℝ ∞ s z) (dn : ContDiffAt ℝ ∞ n z) (mark : s z = 0)
    (normal : ∀ᶠ x in 𝓝 z, invariantGradient s x = n x)
    (rays : ∀ᶠ q : ℝ × V in 𝓝 (0,z), n (q.2 + q.1 • n q.2) = n q.2 ∧
      s (q.2 + q.1 • n q.2) = s q.2 + q.1) :
    let f := fun x => x - s x • n x
    f z = z ∧ ContDiffAt ℝ ∞ f z ∧ ∀ᶠ x in 𝓝 z, s (f x) = 0 ∧ n (f x) = n x ∧
      ∀ v : V, dot (n (f x)) (fderiv ℝ f x v) = 0 := by
  intro f
  have df : ContDiffAt ℝ ∞ f z := contDiffAt_id.sub (ds.smul dn)
  have base : f z = z := by simp [f,mark]
  have lim : Tendsto f (𝓝 z) (𝓝 z) := by simpa only [base] using df.continuousAt.tendsto
  have joint : Tendsto (fun x => (-s x,x)) (𝓝 z) (𝓝 ((0:ℝ),z)) := by
    simpa only [mark,neg_zero] using (ds.continuousAt.neg.prodMk continuousAt_id).tendsto
  have foot : ∀ᶠ x in 𝓝 z, s (f x) = 0 ∧ n (f x) = n x := by
    filter_upwards [joint.eventually rays] with x h
    have eq : x + (-s x) • n x = f x := by simp [f,sub_eq_add_neg]
    exact ⟨eq ▸ h.2.trans (add_neg_cancel _), eq ▸ h.1⟩
  have zero : s ∘ f =ᶠ[𝓝 z] fun _ => (0:ℝ) := foot.mono fun _ h => h.1
  refine ⟨base, df, ?_⟩
  filter_upwards [foot, zero.eventuallyEq_nhds, lim.eventually normal,
    (df.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
    lim.eventually ((ds.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide))]
    with x hx eq gx fx sx
  refine ⟨hx.1, hx.2, fun v => ?_⟩
  have h := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_comp x (sx.differentiableAt (by decide)) (fx.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply, invariant_differential, gx, fderiv_const] at h
  exact h

/-- If the derivative of the normal on the marked level equals one constant
times the identity on tangents, all nearby distance levels have a common
normal or a common center. No shape assumption is made off the zero level. -/
theorem umbilic_marked_level_return {s : V → ℝ} {n : V → V} {z : V} {k : ℝ}
    (ds : ContDiffAt ℝ ∞ s z) (dn : ContDiffAt ℝ ∞ n z) (mark : s z = 0)
    (normal : ∀ᶠ x in 𝓝 z, invariantGradient s x = n x)
    (rays : ∀ᶠ q : ℝ × V in 𝓝 (0,z), n (q.2 + q.1 • n q.2) = n q.2 ∧
      s (q.2 + q.1 • n q.2) = s q.2 + q.1)
    (shape : ∀ᶠ y in 𝓝 z, s y = 0 → ∀ v : V, dot (n y) v = 0 → fderiv ℝ n y v = k • v) :
    (k = 0 → ∀ᶠ x in 𝓝 z, n x = n z) ∧
    (k ≠ 0 → ∃ C : V, ∀ᶠ x in 𝓝 z, s x + k⁻¹ ≠ 0 ∧ x = C + (s x + k⁻¹) • n x) := by
  let f := fun x => x - s x • n x
  obtain ⟨base, df, law⟩ := distance_foot_tangent ds dn mark normal rays
  change f z = z at base
  have lim : Tendsto f (𝓝 z) (𝓝 z) := by simpa only [base] using (show ContinuousAt f z from df.continuousAt).tendsto
  let F := fun x => n (f x) - k • f x
  have frozen : ∀ᶠ x in 𝓝 z, HasFDerivAt F (0 : V →L[ℝ] V) x := by
    filter_upwards [law, lim.eventually shape,
      (df.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
      lim.eventually ((dn.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide))]
      with x hx curv fx nx
    have fj : DifferentiableAt ℝ f x := fx.differentiableAt (by decide)
    have nj : DifferentiableAt ℝ n (f x) := nx.differentiableAt (by decide)
    apply ((nj.hasFDerivAt.comp x fj.hasFDerivAt).sub (fj.hasFDerivAt.const_smul k)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ n (f x) (fderiv ℝ f x v) - k • fderiv ℝ f x v = 0
    rw [curv hx.1 _ (hx.2.2 v), sub_self]
  have fixed := ruling_zero_derivative_constant frozen
  constructor
  · intro zero
    filter_upwards [fixed,law] with x eq hx
    have same : n (f x) = n x := hx.2.1
    simpa only [F, zero, zero_smul, sub_zero, base, same] using eq
  · intro nz
    refine ⟨z - k⁻¹ • n z, ?_⟩
    have nonzero : ∀ᶠ x in 𝓝 z, s x + k⁻¹ ≠ 0 :=
      (ds.continuousAt.add continuousAt_const).eventually_ne (by simpa [mark] using inv_ne_zero nz)
    filter_upwards [fixed, law, nonzero] with x eq hx nr
    refine ⟨nr, ?_⟩
    change n (f x) - k • f x = n (f z) - k • f z at eq
    rw [base, hx.2.1] at eq
    have scaled := congrArg (k⁻¹ • ·) eq
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ nz, one_smul] at scaled
    change k⁻¹ • n x - (x - s x • n x) = k⁻¹ • n z - z at scaled
    rw [add_smul]
    abel_nf at scaled ⊢
    linear_combination (norm := abel) -scaled
end
end Ericksen.Variable
