import Ericksen.OneTwistTransport
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.Basic

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Smooth representatives at z considered equal where they agree near z inside
U. This permits differentiating identities on the open nonzero-shear locus even
when z is on its boundary. Smoothness is required only at the original mark. -/
def chartGermRing (z : V) (U : Set V) : Subring (Germ (𝓝[U] z) ℝ) where
  carrier := {g | ∃ f : V → ℝ, ContDiffAt ℝ ∞ f z ∧ (f : Germ (𝓝[U] z) ℝ)=g}
  zero_mem' := ⟨fun _ => 0,contDiffAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,contDiffAt_const,rfl⟩
  add_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_,h.add k,rfl⟩
  neg_mem' := by rintro _ ⟨f,h,rfl⟩; exact ⟨_,h.neg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_,h.mul k,rfl⟩

/-- A measured smooth scalar as an element of the restricted chart ring. -/
def chartReading {z : V} (U : Set V) (f : V → ℝ) (h : ContDiffAt ℝ ∞ f z) : chartGermRing z U :=
  ⟨_,f,h,rfl⟩

private theorem readings_induction {z : V} {U : Set V} {p : chartGermRing z U → Prop}
    (h : ∀ f s,p (chartReading U f s)) (a : chartGermRing z U) : p a := by
  obtain ⟨f,s,e⟩ := a.property
  have eq : chartReading U f s=a := Subtype.ext e
  exact eq ▸ h f s

/-- Equality of two measured scalars means eventual equality on the actual
portion of the neighborhood inside U. -/
theorem chart_reading_eq {z : V} {U : Set V} {f g : V → ℝ}
    {s : ContDiffAt ℝ ∞ f z} {t : ContDiffAt ℝ ∞ g z} :
    chartReading U f s=chartReading U g t ↔ f =ᶠ[𝓝[U] z] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

private theorem diff_respects {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3)
    {f g : V → ℝ} (h : f =ᶠ[𝓝[U] z] g) : pd i f =ᶠ[𝓝[U] z] pd i g := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)] with y near hy
  apply pd_congr _ i
  filter_upwards [near,op.mem_nhds hy] with x h hx using h hx

private def chartPartial {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3)
    (a : chartGermRing z U) : chartGermRing z U :=
  ⟨Germ.map' (pd i) (fun _ _ => diff_respects op i) a.val, by
    obtain ⟨f,h,e⟩ := a.property
    exact ⟨_,pd_smooth h i,by rw [←e];rfl⟩⟩

private theorem near_diff {z : V} {f : V → ℝ} (h : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by norm_num)).mono
    fun _ s => s.differentiableAt le_rfl

/-- Actual Cartesian coordinate differentiation is a derivation on the
restricted ring for every open U. -/
def chartDerivative {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3) :
    Derivation ℤ (chartGermRing z U) (chartGermRing z U) := by
  let add : chartGermRing z U →+ chartGermRing z U := {
    toFun := chartPartial op i
    map_zero' := Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp [pd]))
    map_add' := by
      apply readings_induction; intro f h
      apply readings_induction; intro g k
      apply Subtype.ext; apply Germ.coe_eq.mpr
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [near_diff h,near_diff k] with y a b
      change fderiv ℝ (fun x => f x+g x) y _=_
      rw [fderiv_add a b];rfl }
  apply Derivation.mk' add.toIntLinearMap
  apply readings_induction; intro f h
  apply readings_induction; intro g k
  apply Subtype.ext; apply Germ.coe_eq.mpr
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [near_diff h,near_diff k] with y a b
  change fderiv ℝ (fun x => f x*g x) y _=_
  rw [fderiv_mul a b];rfl

/-- Differentiating a represented scalar in the ring computes the physical partial. -/
theorem chart_derivative_reading {z : V} {U : Set V} (op : IsOpen U) (i : Fin 3)
    (f : V → ℝ) (h : ContDiffAt ℝ ∞ f z) :
    chartDerivative op i (chartReading U f h) = chartReading U (pd i f) (pd_smooth h i) := rfl

/-- Mixed derivatives commute on these restricted germs through the actual
C² mixed derivative theorem on a neighborhood of the mark. -/
theorem chart_partials_commute {z : V} {U : Set V} (op : IsOpen U)
    (i j : Fin 3) (a : chartGermRing z U) :
    chartDerivative op i (chartDerivative op j a)=chartDerivative op j (chartDerivative op i a) := by
  apply readings_induction (a:=a);intro f h
  apply Subtype.ext;apply Germ.coe_eq.mpr;apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [(h.of_le (by decide : (2 : WithTop ℕ∞)≤∞)).eventually (by norm_num)] with y reg
  have jet (m n : Fin 3) : pd m (pd n f) y=fderiv ℝ (fderiv ℝ f) y (basisVector m) (basisVector n) := by
    unfold pd
    rw [fderiv_clm_apply ((reg.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl) (differentiableAt_const _)]
    simp
  change pd i (pd j f) y=pd j (pd i f) y
  rw [jet,jet];exact reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- A scalar which is pointwise nonzero near the mark inside U cancels from
germ identities. This also applies to each nonzero real constant. -/
theorem chart_reading_regular {z : V} {U : Set V} {f : V → ℝ} {h : ContDiffAt ℝ ∞ f z}
    (nz : ∀ᶠ y in 𝓝[U] z,f y ≠ 0) : IsLeftRegular (chartReading U f h) := by
  intro a b eq
  obtain ⟨g,sg,hg⟩ := a.property
  obtain ⟨k,sk,hk⟩ := b.property
  have e := congrArg Subtype.val eq
  change (f : Germ (𝓝[U] z) ℝ)*a.val = (f : Germ (𝓝[U] z) ℝ)*b.val at e
  rw [←hg,←hk] at e
  apply Subtype.ext;rw [←hg,←hk];apply Germ.coe_eq.mpr
  filter_upwards [nz,Germ.coe_eq.mp e] with y hy val
  exact mul_left_cancel₀ hy val

/-- Real smooth germs on U have no nonzero square-zero elements. -/
theorem chart_square_zero {z : V} {U : Set V} (a : chartGermRing z U) (h : a^2=0) : a=0 := by
  revert h;apply readings_induction (a:=a);intro f s h
  apply Subtype.ext;apply Germ.coe_eq.mpr
  have e := Germ.coe_eq.mp (congrArg Subtype.val h)
  filter_upwards [e] with y val
  exact sq_eq_zero_iff.mp val

end
end Ericksen.OneTwist
