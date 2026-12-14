import Ericksen.MarkedSlicePrimitives
import Ericksen.MarkedReadingInverse

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.OneTwist
open Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Complete a regular invariant to a positive chart using the two physical
tangent vectors frozen at the marked point. Its first reading is the original invariant. -/
theorem preliminary_director_reading {u : V → ℝ} {z m : V}
    (su : ContDiffAt ℝ ∞ u z) (reg : invariantGradient u z ≠ 0)
    (unit : dot m m=1) (perp : dot m (invariantGradient u z)=0) :
    ∃ c : PartialHomeomorph V V, z∈c.source ∧ ContDiffAt ℝ ∞ c z ∧ ContDiffAt ℝ ∞ c.symm (c z) ∧ ∀ y, c y 0=u y := by
  let g := invariantGradient u z
  let w := crossProduct g m
  let f := fun y : V => (![u y,lower m y,lower w y] : V)
  have sf : ContDiffAt ℝ ∞ f z := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    exact su
    exact (lower m).contDiff.contDiffAt
    exact (lower w).contDiff.contDiffAt
  let L := ContinuousLinearMap.pi (![fderiv ℝ u z, lower m, lower w] : Fin 3 → V →L[ℝ] ℝ)
  have der : HasFDerivAt f L z := by
    apply hasFDerivAt_pi.mpr; intro i; fin_cases i
    exact (su.differentiableAt (by decide)).hasFDerivAt
    exact (lower m).hasFDerivAt
    exact (lower w).hasFDerivAt
  have J : jac f z = ![g,m,w] := by
    ext i j; unfold jac; rw [der.fderiv]; fin_cases i
    · rfl
    · change lower m (basisVector j) = m j; simp [lower_apply,axisForm_apply,dot,basisVector]
    · change lower w (basisVector j) = w j; simp [lower_apply,axisForm_apply,dot,basisVector]
  have area : crossProduct m w = g := (director_frame_metric unit perp).2.2.2
  have det : (jac f z).det=dot g g := by
    rw [J]
    -- Keep the first row independent when expanding the determinant.
    have triple (a b c : V) : Matrix.det (![a,b,c] : Mat)=dot a (crossProduct b c) := by
      simp [Matrix.det_fin_three,dot,Fin.sum_univ_three,cross_apply]; ring
    rw [triple,area]
  have pos : 0 < dot g g := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => reg (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨c,cf,hc,si⟩:=marked_reading_inverse sf (det ▸ pos.ne')
  exact ⟨c,hc,cf.symm ▸ sf,cf.symm ▸ si,fun y => by change (c : V → V) y 0=_; rw [cf]; rfl⟩

/-- Integrate a one-form closed only along the level planes. The resulting
physical scalar is smooth at the mark. Its tangent derivative is prescribed
throughout a neighborhood, with its transverse derivative unrestricted. -/
theorem physical_level_potential {u : V → ℝ} {a : LeafForm} {z : V} (c : PartialHomeomorph V V)
    (hz : z∈c.source) (sc : ContDiffAt ℝ ∞ c z) (si : ContDiffAt ℝ ∞ c.symm (c z))
    (label : ∀ y,c y 0=u y) (sm : ContDiffAt ℝ ∞ a z)
    (closed : ∀ᶠ y in 𝓝 z,∀ v w, fderiv ℝ u y v=0 → fderiv ℝ u y w=0 →
      leafExterior a y v w=0) :
    ∃ T : V → ℝ, ContDiffAt ℝ ∞ T z ∧ ∀ᶠ y in 𝓝 z,
      ∀ v, fderiv ℝ u y v=0 → fderiv ℝ T y v=a y v := by
  let F : V → V := c.symm
  let b:=c z
  have inv : F b=z := c.left_inv hz
  have back : Tendsto F (𝓝 b) (𝓝 z) := inv ▸ si.continuousAt.tendsto
  have front := sc.continuousAt.tendsto
  have cf := (sc.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have ci := (si.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have ca := (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  have ul (y : V) (d : DifferentiableAt ℝ c y) (v : V) : fderiv ℝ u y v=fderiv ℝ (c : V → V) y v 0 := by
    have eq : u = (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ) ∘ c := funext fun x => (label x).symm
    rw [eq,fderiv_comp y (ContinuousLinearMap.proj (R:=ℝ) 0).differentiableAt d]; simp
  obtain ⟨P,sp,dp⟩:=marked_horizontal_primitive (a:=leafPull F a) (z:=b)
    (leaf_pull_smooth si (inv.symm ▸ sm)) (by
      filter_upwards [ci,back.eventually cf,back.eventually ca,back.eventually closed,c.open_target.mem_nhds (c.map_source hz)] with t di df da cl ht
      intro v w hv hw
      have proj (v : V) : fderiv ℝ u (F t) (fderiv ℝ F t v)=v 0 := by
        rw [ul (F t) (df.differentiableAt (by decide))]
        have right := marked_derivative_cancel c.symm ht (di.differentiableAt (by decide)) (df.differentiableAt (by decide)) v
        exact congrFun right 0
      rw [leaf_exterior_pull di (da.differentiableAt (by decide))]
      exact cl _ _ ((proj _).trans hv) ((proj _).trans hw))
  refine ⟨P ∘ c,sp.comp z sc,?_⟩
  have cp := (sp.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)
  filter_upwards [front.eventually dp,front.eventually cp,front.eventually ci,cf,c.open_source.mem_nhds hz] with y dP regP di df hy
  intro v hv
  rw [fderiv_comp y (regP.differentiableAt (by decide)) (df.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,
    dP _ ((ul y (df.differentiableAt (by decide)) v).symm.trans hv)]
  change a (c.symm (c y)) (fderiv ℝ (c.symm : V → V) (c y) (fderiv ℝ (c : V → V) y v))=a y v
  rw [marked_derivative_cancel c hy (df.differentiableAt (by decide)) (di.differentiableAt (by decide)),c.left_inv hy]

end
end Ericksen.Variable
