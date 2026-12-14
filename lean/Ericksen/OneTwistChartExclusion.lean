import Ericksen.AdaptedLeafSections

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Appendix E on the common physical chart. Two actual Cartesian placements
of the adapted metrics, the transported weight, and the mixed and diagonal
curvature equations force G=0. The proof constructs the common Killing field,
excludes translations, chooses a point off both axes, and measures both screw
sections on the same physical slice. No lapse invariance or orbit data enter. -/
theorem one_twist_chart_exclusion {u v Q : V → ℝ} {d₁ d₂ d₃ G : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords)
    (hu : ContDiffAt ℝ ∞ u F.base.coords) (hv : ContDiffAt ℝ ∞ v F.base.coords)
    (hQ : ContDiffAt ℝ ∞ Q F.base.coords)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1)
    (data : ∀ᶠ y in 𝓝 F.base.coords, lapseCurvatureData u v Q G (d₂-d₃)
      (d₂*(1-d₃/d₁)/2) ((d₁-d₂)*d₂/(4*d₁)) y)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _ => 1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) : G=0 := by
  by_contra nz
  let d : V := ![d₃,d₁,d₂]
  have coeff : d₂*(1-d₃/d₁)/2≠0 := by
    apply div_ne_zero (mul_ne_zero p₂.ne' (sub_ne_zero.mpr ?_)) (by norm_num)
    intro eq;apply d₃₁;simpa using (eq_div_iff p₁.ne').mp eq |>.symm
  obtain ⟨S,T,_,_,push⟩:=paired_leaf_generators F J base hu hv hQ nz (sub_ne_zero.mpr d₂₃) coeff d data meters
  have m₁ := meters.mono fun _ h A B => (h A B).1
  have m₂ := meters.mono fun _ h A B => (h A B).2
  have src : ∀ᶠ y in 𝓝 F.base.coords,y∈F.source ∧ y∈J.source :=
    (show ∀ᶠ y in 𝓝 F.base.coords,y∈F.source from F.openSource.mem_nhds F.hasBase).and
      (base ▸ J.openSource.mem_nhds J.hasBase)
  have regular {f : V → ℝ} (h : ContDiffAt ℝ ∞ f F.base.coords) :
      ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ 2 f y :=
    (h.of_le (by decide : (2 : WithTop ℕ∞)≤∞)).eventually (by norm_num)
  have dx : pd 1 Q F.base.coords≠0 := by
    intro bad;apply nz;simpa [bad] using data.self_of_nhds.2.2.1.symm
  have ss := shear_forces_leaf_spin F S (d:=(fun _ => 1)) zero_lt_one (hQ.differentiableAt (by decide)) dx m₁
    (push.mono fun _ e => e.1)
  have st := shear_forces_leaf_spin J T (d:=d) (show 0<d 2 from p₂) (base ▸ hQ.differentiableAt (by decide))
    (base ▸ dx) (base ▸ m₂) (base ▸ push.mono fun _ e => e.2)
  have marks := paired_regular_leaf_marks F J S T ss st F.hasBase (base ▸ J.hasBase)
  have nearby : ∀ᶠ y in 𝓝 F.base.coords, (y∈F.source ∧ y∈J.source) ∧
      (ContDiffAt ℝ 2 u y ∧ ContDiffAt ℝ 2 v y ∧ ContDiffAt ℝ 2 Q y) ∧
      (∀ᶠ x in 𝓝 y,∀ A B,Tilt.derivativeMetric (placed F) x A B=adaptedLeafMetric u v Q (fun _ => 1) x A B) ∧
      (∀ᶠ x in 𝓝 y,∀ A B,Tilt.derivativeMetric (placed J) x A B=adaptedLeafMetric u v Q d x A B) ∧
      (∀ᶠ x in 𝓝 y,pd 2 (placed F) x=S.field (placed F x) ∧ pd 2 (placed J) x=T.field (placed J x)) ∧
      (∀ᶠ x in 𝓝 y, Real.exp (v x)^4*pd 1 Q x=G ∧ DifferentiableAt ℝ Q x) :=
    src.and (((regular hu).and ((regular hv).and (regular hQ))).and ((eventually_eventually_nhds.mpr m₁).and
      ((eventually_eventually_nhds.mpr m₂).and ((eventually_eventually_nhds.mpr push).and
        (eventually_eventually_nhds.mpr ((data.mono fun _ e => e.2.2.1).and ((regular hQ).mono fun _ h => h.differentiableAt (by decide))))))))
  obtain ⟨z,⟨fs,js⟩,⟨fm,jm⟩,⟨ur,vr,qr⟩,gm,gh,duo,conserved⟩:=(marks.and_eventually nearby).exists
  let p : P := ![z 0,z 1]
  let slice:=leafSlice z
  have pt : slice p=z := leaf_slice_mark z
  have sl:= (leaf_slice_columns z p).1.of_le (by decide : (2 : WithTop ℕ∞)≤∞)
  have near : Tendsto slice (𝓝 p) (𝓝 z) := pt ▸ sl.continuousAt.tendsto
  have weight : ∀ᶠ w in 𝓝 p,Real.exp ((v ∘ slice) w)^4*partial₂ 1 (Q ∘ slice) w=G := by
    filter_upwards [near.eventually conserved] with w h
    rw [partial_leaf_slice z w h.2];exact h.1
  apply nz
  apply paired_screw_sections_exclude ((pt ▸ ur).comp p sl) ((pt ▸ vr).comp p sl)
    ((pt ▸ qr).comp p sl) p₁ p₂ p₃ d₂₁ d₂₃ d₃₁ unit weight
  · simpa only [one_mul,Real.sqrt_one] using developed_leaf_section F S fm zero_lt_one gm (duo.mono fun _ h => h.1) fs
  · exact developed_leaf_section J T jm p₂ gh (duo.mono fun _ h => h.2) js

/-- The one-twist contradiction starting before shear constancy. From the
Codazzi and normal transport laws for the measured function exp(4v) Q_x,
the four curvature identities, and the two full developed metrics, the
surviving shear Q_x vanishes at the original mark. -/
theorem codazzi_developed_one_twist {u v Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords)
    (hu : ContDiffAt ℝ ∞ u F.base.coords) (hv : ContDiffAt ℝ ∞ v F.base.coords)
    (hQ : ContDiffAt ℝ ∞ Q F.base.coords)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1) (shift : pd 2 Q =ᶠ[𝓝 F.base.coords] fun _ => 0)
    (normal : ∀ᶠ y in 𝓝 F.base.coords,adaptedNormalEquations u v Q (d₂-d₃)
      (d₂*(1-d₃/d₁)/2) ((d₁-d₂)*d₂/(4*d₁)) y)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _ => 1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q ![d₃,d₁,d₂] y A B) :
    let weight := fun y => Real.exp (v y)^4*pd 1 Q y
    pd 1 weight =ᶠ[𝓝 F.base.coords] (fun _ => 0) →
    pd 0 weight =ᶠ[𝓝 F.base.coords] (fun y => Q y*pd 2 weight y) → pd 1 Q F.base.coords=0 := by
  intro weight codazzi transport
  by_contra nz
  have smooth : ContDiffAt ℝ ∞ weight F.base.coords := (hv.exp.pow 4).mul (pd_smooth hQ 1)
  obtain ⟨notzero,van⟩:=one_twist_initial_reduction (hv.exp.of_le (by decide)) (smooth.of_le (by decide))
    (hQ.of_le (by decide)) (Real.exp_pos _) nz shift (Filter.EventuallyEq.rfl) codazzi transport
  apply notzero
  apply one_twist_chart_exclusion F J base hu hv hQ p₁ p₂ p₃ d₂₁ d₂₃ d₃₁ unit _ meters
  have reg := (hv.of_le (by decide : (1 : WithTop ℕ∞)≤∞)).eventually (by norm_num)
  filter_upwards [shift,van,normal,reg] with y qy h eq vy
  refine ⟨qy,?_,h.1,eq⟩
  have dv:=(vy.differentiableAt (by decide)).hasFDerivAt.exp
  have rate := DFunLike.congr_fun dv.fderiv (basisVector (2:Fin 3))
  have zero : Real.exp (v y)*pd 2 v y=0 := by
    rw [←h.2];exact rate.symm
  exact (mul_eq_zero.mp zero).resolve_left (Real.exp_ne_zero _)

end
end Ericksen.OneTwist
