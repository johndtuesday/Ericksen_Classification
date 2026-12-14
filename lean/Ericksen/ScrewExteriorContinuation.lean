import Ericksen.ScrewExteriorBounds
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology unitInterval Local Phase

/-- Source radial and co-moving axial coordinates of the exterior half-plane. -/
abbrev Domain (r : ℝ) := {p : P // r<p 0}

def straight {r : ℝ} (base : Domain r) (s : I) (x : Domain r) : Domain r :=
  ⟨(1-(s:ℝ)) • base.val + (s:ℝ) • x.val, by
    change r<(1-(s:ℝ))*base.val 0+(s:ℝ)*x.val 0
    rcases eq_or_lt_of_le s.2.1 with e|e
    · simpa [←e] using base.property
    · nlinarith only [mul_pos e (sub_pos.mpr x.property),
          mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr base.property.le)]⟩

theorem straight_continuous {r : ℝ} (base : Domain r) :
    Continuous (fun p : I × Domain r => straight base p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const |>.add
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))

theorem straight_start {r : ℝ} (base x : Domain r) : straight base 0 x=base := by
  ext1
  simp [straight]

theorem straight_finish {r : ℝ} (base x : Domain r) : straight base 1 x=x := by
  ext1
  simp [straight]

theorem straight_stationary {r : ℝ} (base : Domain r) (t : I) : straight base t base=base := by
  apply Subtype.ext
  change (1-(t:ℝ)) • base.val+(t:ℝ) • base.val=base.val
  rw [←add_smul,sub_add_cancel,one_smul]

/-- Based continuation along straight segments suffices for a coherent
continuous section of a separated étalé space of quotient germs. -/
theorem section_of_straight_lifts {r : ℝ} {E : Type*} [TopologicalSpace E]
    (p : E → Domain r) (localMap : IsLocalHomeomorph p) (separated : IsSeparatedMap p)
    (base : Domain r) (e : E) (mark : p e=base)
    (along : ∀ x : Domain r, ∃ g : C(I,E), g 0=e ∧ ∀ t : I,p (g t)=straight base t x) :
    ∃ S : C(Domain r,E), S base=e ∧ (∀ x,p (S x)=x) ∧
      ∀ (γ : C(I,Domain r)) (g : C(I,E)), γ 0=base → g 0=e →
        (∀ t,p (g t)=γ t) → ∀ t,g t=S (γ t) := by
  choose g start tracks using along
  let H : C(I × Domain r, Domain r) := ⟨_,straight_continuous base⟩
  let G (y : I × Domain r) := g y.2 y.1
  have continuousG : Continuous G := by
    apply localMap.continuous_lift separated H (funext fun y => tracks _ _)
    · have eq : (fun x => G (0,x))=fun _=>e := funext start
      rw [eq]; exact continuous_const
    · intro x; exact (g x).continuous
  let S : C(Domain r,E) := ⟨fun x=>G (1,x),continuousG.comp (continuous_const.prodMk continuous_id)⟩
  have sec (x) : p (S x)=x := (tracks x 1).trans (straight_finish base x)
  have fixed : (g base : I → E)=fun _=>e := by
    apply separated.eq_of_comp_eq localMap.isLocallyInjective (g base).continuous continuous_const _ 0 (start base)
    exact funext fun t => (tracks base t).trans ((straight_stationary base t).trans mark.symm)
  have sb : S base=e := congrFun fixed 1
  refine ⟨S,sb,sec,?_⟩
  intro γ h h0 hbase lift
  have eq : (h : I → E)=fun t=>S (γ t) := by
    exact separated.eq_of_comp_eq localMap.isLocallyInjective h.continuous (S.continuous.comp γ.continuous)
      (funext fun t=>(lift t).trans (sec _).symm) 0
      (by change h 0=S (γ 0); rw [hbase,h0,sb])
  exact congrFun eq

/-- The section through the initial germ is unique. Straight-segment continuation
is the sole path-existence assumption. -/
theorem unique_section {r : ℝ} {E : Type*} [TopologicalSpace E]
    (p : E → Domain r) (localMap : IsLocalHomeomorph p) (separated : IsSeparatedMap p)
    (base : Domain r) (e : E) (mark : p e=base)
    (along : ∀ x : Domain r, ∃ g : C(I,E), g 0=e ∧ ∀ t : I,p (g t)=straight base t x) :
    ∃! S : C(Domain r,E), S base=e ∧ ∀ x,p (S x)=x := by
  obtain ⟨S,point,sec,compat⟩:=section_of_straight_lifts p localMap separated base e mark along
  refine ⟨S,⟨point,sec⟩,?_⟩
  intro T ht
  ext x
  let γ : C(I,Domain r) := ⟨fun t=>straight base t x,(straight_continuous base).comp
    (continuous_id.prodMk continuous_const)⟩
  have z : γ 0=base:=straight_start base x
  have o : γ 1=x:=straight_finish base x
  have eq:=compat γ (T.comp γ) z (show T (γ 0)=e by rw [z,ht.1]) (fun t=>ht.2 _) 1
  simpa only [ContinuousMap.comp_apply,o] using eq

/-- Every compact path or homotopy of source labels lies in a single closed
radial band strictly inside the exterior domain. -/
theorem compact_radial_band {r : ℝ} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] (f : C(A,Domain r)) :
    ∃ a b : ℝ, r<a ∧ ∀ x, a≤(f x).val 0 ∧ (f x).val 0≤b := by
  let g (x : A):ℝ := (f x).val 0
  have ct : Continuous g := (continuous_apply 0).comp (continuous_subtype_val.comp f.continuous)
  obtain ⟨a,_,low⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty ct.continuousOn
  obtain ⟨b,_,high⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty ct.continuousOn
  exact ⟨g a,g b,(f a).property,fun x=>⟨low (Set.mem_univ x),high (Set.mem_univ x)⟩⟩

end
end Ericksen.Plane.ScrewExterior
