import Ericksen.PrincipalShapeFrame
import Ericksen.PrincipalCylinderFoot
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Exchanging the two tangent labels preserves the orthonormal frame readings. -/
theorem swap_surface_tangents {A B N : V} (h : gram ![A,B,N] (fun _ => 1)) :
    gram ![B,A,N] (fun _ => 1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact h 1 0
  · exact h 1 2
  · exact h 0 1
  · exact h 0 0
  · exact h 0 2
  · exact h 2 1
  · exact h 2 0
  · exact h 2 2


/-- Distinct one-variable curvature traces force a single circular-cylinder
axis on the whole regular distance germ. The eigenframe, null curvature,
and fixed axis are consequences of the signed-distance measurements. -/
theorem distinct_normal_cylinders {s : V → ℝ} {n : V → V} {H S : ℝ → ℝ} {z : V}
    (ds : ContDiffAt ℝ ∞ s z) (dn : ContDiffAt ℝ ∞ n z) (mark : s z = 0)
    (sh : ContDiffAt ℝ ∞ H (s z)) (ss : ContDiffAt ℝ ∞ S (s z))
    (distinct : 2*S (s z) ≠ (H (s z))^2)
    (law : ∀ᶠ x in 𝓝 z, invariantGradient s x = n x ∧ dot (n x) (n x) = 1 ∧
      fderiv ℝ n x (n x) = 0 ∧ (jac n x).trace = H (s x) ∧ ((jac n x)*(jac n x)).trace = S (s x))
    (rays : ∀ᶠ q : ℝ × V in 𝓝 (0,z), n (q.2 + q.1 • n q.2) = n q.2 ∧
      s (q.2 + q.1 • n q.2) = s q.2 + q.1) :
    ∃ (Z C : V) (k : ℝ), dot Z Z = 1 ∧ k ≠ 0 ∧ ∀ᶠ x in 𝓝 z,
      s x + k⁻¹ ≠ 0 ∧ dot Z (n x) = 0 ∧ ∃ t : ℝ, x = C + t • Z + (s x + k⁻¹) • n x := by
  obtain ⟨A,B,k,l,sa,sb,sk,sl,fields⟩ := nonumbilic_principal_fields ds dn sh ss distinct law
  let K := k ∘ s
  let L := l ∘ s
  have sk2 : ContDiffAt ℝ 2 K z := (sk.comp z ds).of_le (by decide)
  have sl2 : ContDiffAt ℝ 2 L z := (sl.comp z ds).of_le (by decide)
  have crossRows : ∀ᶠ y in 𝓝 z, fderiv ℝ K y (B y) = 0 ∧ fderiv ℝ L y (A y) = 0 := by
    filter_upwards [law,fields,(ds.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
      ds.continuousAt.tendsto.eventually ((sk.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)),
      ds.continuousAt.tendsto.eventually ((sl.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide))]
      with y hy e sy ky ly
    have tang (v : V) (per : dot (n y) v = 0) : fderiv ℝ s y v = 0 := by
      rw [invariant_differential,hy.1,per]
    constructor
    · rw [show K = k ∘ s from rfl,fderiv_comp y (ky.differentiableAt (by decide)) (sy.differentiableAt (by decide)),
        ContinuousLinearMap.comp_apply,tang (B y) (e.1 2 1),map_zero]
    · rw [show L = l ∘ s from rfl,fderiv_comp y (ly.differentiableAt (by decide)) (sy.differentiableAt (by decide)),
        ContinuousLinearMap.comp_apply,tang (A y) (e.1 2 0),map_zero]
  have full := fields.and crossRows
  have localJets : ∀ᶠ y in 𝓝 z, gram ![B y,A y,n y] (fun _ => 1) ∧
      fderiv ℝ n y (B y) = 0 ∧ fderiv ℝ n y (A y) = K y • A y ∧
      fderiv ℝ B y (B y) = 0 ∧ fderiv ℝ B y (A y) = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr full,sk2.eventually (by decide),sl2.eventually (by decide),
      (sa.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
      (sb.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
      (dn.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)]
      with y near ky ly ay by' ny
    obtain ⟨⟨ort,nk,gap,an,bn⟩,kt,lt⟩ := near.self_of_nhds
    have prod := principal_curvature_product_zero ay by' ny ky ly (near.mono fun _ e =>
      ⟨e.1.1,e.1.2.2.2.1,e.1.2.2.2.2,e.1.2.2.1,e.2⟩)
    have off : L y = 0 := (mul_eq_zero.mp prod).resolve_left nk
    change fderiv ℝ n y (B y) = L y • B y at bn
    rw [off,zero_smul] at bn
    obtain ⟨ba,ab⟩ := principal_mixed_derivatives
      (ay.differentiableAt (by decide)) (by'.differentiableAt (by decide)) ny
      (ky.differentiableAt (by decide)) (ly.differentiableAt (by decide)) gap kt lt
      (near.mono fun _ e => ⟨e.1.1,e.1.2.2.2.1,e.1.2.2.2.2⟩)
    have diag := principal_diagonal_derivative (k := 0) (by'.differentiableAt (by decide))
      (ay.differentiableAt (by decide)) (ny.differentiableAt (by decide))
      (near.mono fun _ e => swap_surface_tangents e.1.1) ab (by simpa only [zero_smul] using bn)
    exact ⟨swap_surface_tangents ort,bn,an,by simpa only [neg_zero,zero_smul] using diag,ba⟩
  have nk : k 0 ≠ 0 := mark ▸ fields.self_of_nhds.2.1
  obtain ⟨Z,C,zz,axis⟩ := rank_one_marked_level_return ds dn (sb.of_le (by decide)) mark nk
    (law.mono fun _ h => h.1) rays (localJets.mono fun y e hy => by simpa only [K,Function.comp_apply,hy] using e)
  exact ⟨Z,C,k 0,zz,nk,axis⟩

/-- The level conclusion of Lemma B.2 on one neighborhood of the original
spectral-balance mark. The parallel planes, concentric spheres, or coaxial
circular cylinders have a common normal, center, or axis respectively. -/
theorem simple_normal_level_geometry {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z) :
    let n := increasingLevelNormal u
    (∃ N : V, dot N N = 1 ∧ ∀ᶠ x in 𝓝 z, n x = N) ∨
    (∃ (C : V) (ρ : ℝ → ℝ), ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • n x) ∨
    (∃ (Z C : V) (ρ : ℝ → ℝ), dot Z Z = 1 ∧ ∀ᶠ x in 𝓝 z,
        ρ (u x) ≠ 0 ∧ dot Z (n x) = 0 ∧ ∃ t : ℝ, x = C + t • Z + ρ (u x) • n x) := by
  intro n
  let J := jac n z
  by_cases disc : 2*(J*J).trace = J.trace^2
  · rcases simple_normal_umbilic_return patch disc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨_,sn,_⟩ := regular_gradient_normalization patch.1 patch.2.1
  obtain ⟨g,R,H,_,sR,base,sH,dist,rays⟩ := simple_normal_spectral_distance patch
  let s := R ∘ u
  have ds : ContDiffAt ℝ ∞ s z := sR.comp z patch.1
  let S := fun t => -deriv H t
  have sh : ContDiffAt ℝ ∞ H (s z) := by simpa only [s,Function.comp_apply,base] using sH
  have ss : ContDiffAt ℝ ∞ S (s z) := ((sh.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))).neg
  have distinct : 2*S (s z) ≠ (H (s z))^2 := by
    have h := dist.self_of_nhds
    simpa only [J,n,h.2.2.2.2.1,h.2.2.2.2.2] using disc
  obtain ⟨Z,C,k,zz,_,axis⟩ := distinct_normal_cylinders ds sn base sh ss distinct
    (dist.mono fun _ e => e.2) rays
  exact Or.inr (Or.inr ⟨Z,C,fun t => R t + k⁻¹,zz,axis⟩)
end
end Ericksen.Variable
