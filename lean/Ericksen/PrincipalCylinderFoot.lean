import Ericksen.NormalFootGeometry
import Ericksen.PrincipalFrameGauss
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- If every derivative of a vector reading lies in one fixed line, its
values lie in the affine line through its marked value. -/
theorem line_image_from_derivatives {Y : V → V} {Z z : V} (zz : dot Z Z = 1)
    (law : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ Y x ∧ ∀ v : V, ∃ a : ℝ, fderiv ℝ Y x v = a • Z) :
    ∀ᶠ x in 𝓝 z, ∃ a : ℝ, Y x = Y z + a • Z := by
  let erase : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (lower Z).smulRight Z
  have kill : erase Z = 0 := by change Z - dot Z Z • Z = 0; rw [zz,one_smul,sub_self]
  have flat : ∀ᶠ x in 𝓝 z, HasFDerivAt (erase ∘ Y) (0 : V →L[ℝ] V) x := by
    filter_upwards [law] with x hx
    apply (erase.hasFDerivAt.comp x hx.1.hasFDerivAt).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨a,eq⟩ := hx.2 v
    change erase (fderiv ℝ Y x v) = 0
    rw [eq,map_smul,kill,smul_zero]
  filter_upwards [ruling_zero_derivative_constant flat] with x hx
  change Y x - dot Z (Y x) • Z = Y z - dot Z (Y z) • Z at hx
  refine ⟨dot Z (Y x) - dot Z (Y z), ?_⟩
  rw [sub_smul]
  linear_combination (norm := abel) hx

/-- A constant nonzero curvature and a parallel null principal direction on
the marked leaf determine a common axis for all nearby signed offsets. -/
theorem rank_one_marked_level_return {s : V → ℝ} {A B n : V → V} {z : V} {k : ℝ}
    (ds : ContDiffAt ℝ ∞ s z) (dn : ContDiffAt ℝ ∞ n z) (da : ContDiffAt ℝ 1 A z)
    (mark : s z = 0) (nk : k ≠ 0) (normal : ∀ᶠ x in 𝓝 z, invariantGradient s x = n x)
    (rays : ∀ᶠ q : ℝ × V in 𝓝 (0,z), n (q.2 + q.1 • n q.2) = n q.2 ∧
      s (q.2 + q.1 • n q.2) = s q.2 + q.1)
    (frame : ∀ᶠ y in 𝓝 z, s y = 0 → gram ![A y,B y,n y] (fun _ => 1) ∧
      fderiv ℝ n y (A y) = 0 ∧ fderiv ℝ n y (B y) = k • B y ∧
      fderiv ℝ A y (A y) = 0 ∧ fderiv ℝ A y (B y) = 0) :
    ∃ Z C : V, dot Z Z = 1 ∧ ∀ᶠ x in 𝓝 z, s x + k⁻¹ ≠ 0 ∧ dot Z (n x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + (s x + k⁻¹) • n x := by
  let f := fun x => x - s x • n x
  obtain ⟨base, df, law⟩ := distance_foot_tangent ds dn mark normal rays
  change f z = z at base
  have lim : Tendsto f (𝓝 z) (𝓝 z) := by
    simpa only [base] using (show ContinuousAt f z from df.continuousAt).tendsto
  let Z := A z
  have zz : dot Z Z = 1 := (frame.self_of_nhds mark).1 0 0
  let Y := fun x => f x - k⁻¹ • n (f x)
  have jets : ∀ᶠ x in 𝓝 z, HasFDerivAt (A ∘ f) (0 : V →L[ℝ] V) x ∧
      DifferentiableAt ℝ Y x ∧ ∀ v : V, ∃ a : ℝ, fderiv ℝ Y x v = a • A (f x) := by
    filter_upwards [law, lim.eventually frame,
      (df.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
      lim.eventually ((dn.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)),
      lim.eventually (da.eventually (by decide))] with x hx meas fx nx ax
    have fj : DifferentiableAt ℝ f x := fx.differentiableAt (by decide)
    have nj : DifferentiableAt ℝ n (f x) := nx.differentiableAt (by decide)
    have aj : DifferentiableAt ℝ A (f x) := ax.differentiableAt (by decide)
    obtain ⟨ort, na, nb, aa, ab⟩ := meas hx.1
    have split (v : V) :
        let w := fderiv ℝ f x v
        w = dot w (A (f x)) • A (f x) + dot w (B (f x)) • B (f x) := by
      intro w
      have tang : dot w (n (f x)) = 0 := (dotProduct_comm ..).trans (hx.2.2 v)
      simpa only [tang,zero_smul,add_zero] using surface_frame_resolve ort w
    have yjet := fj.hasFDerivAt.sub ((nj.hasFDerivAt.comp x fj.hasFDerivAt).const_smul k⁻¹)
    refine ⟨(aj.hasFDerivAt.comp x fj.hasFDerivAt).congr_fderiv ?_, yjet.differentiableAt, ?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      change fderiv ℝ A (f x) (fderiv ℝ f x v) = 0
      nth_rw 1 [split v]
      simp only [map_add,map_smul,aa,ab,smul_zero,add_zero]
    · intro v
      let w := fderiv ℝ f x v
      refine ⟨dot w (A (f x)), ?_⟩
      have rate : fderiv ℝ n (f x) w = dot w (B (f x)) • (k • B (f x)) := by
        conv_lhs => arg 2; rw [show w = _ from split v]
        simp only [map_add,map_smul,na,nb,smul_zero,zero_add]; rfl
      have val := DFunLike.congr_fun yjet.fderiv v
      change fderiv ℝ Y x v = w - k⁻¹ • fderiv ℝ n (f x) w at val
      rw [val,rate,smul_smul,smul_smul,show k⁻¹ * dot w (B (f x)) * k = dot w (B (f x)) by field_simp]
      exact sub_eq_of_eq_add (split v)
  have axis : ∀ᶠ x in 𝓝 z, A (f x) = Z := by
    simpa only [Function.comp_apply,base,Z] using ruling_zero_derivative_constant (jets.mono fun _ h => h.1)
  have line := line_image_from_derivatives zz ((jets.and axis).mono fun x h => ⟨h.1.2.1,h.2 ▸ h.1.2.2⟩)
  have nonzero : ∀ᶠ x in 𝓝 z, s x + k⁻¹ ≠ 0 :=
    (ds.continuousAt.add continuousAt_const).eventually_ne (by simpa [mark] using inv_ne_zero nk)
  refine ⟨Z,Y z,zz,?_⟩
  filter_upwards [line,axis,law,lim.eventually frame,nonzero] with x ly az hx meas nr
  obtain ⟨t,eq⟩ := ly
  have ort : dot (A (f x)) (n (f x)) = 0 := (meas hx.1).1 0 2
  have same : n (f x) = n x := hx.2.1
  rw [az,same] at ort
  refine ⟨nr,ort,t,?_⟩
  change f x - k⁻¹ • n (f x) = Y z + t • Z at eq
  rw [same] at eq
  change x - s x • n x - k⁻¹ • n x = _ at eq
  rw [add_smul]
  linear_combination (norm := abel) eq
end
end Ericksen.Variable
