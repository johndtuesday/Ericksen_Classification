import Ericksen.UnstableRadialCoordinates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {S X Y E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One neighborhood works for every positive radial interval whose trajectory
stays there and tends to the mark. The coordinate q reads off the scaled amplitude. -/
def InwardCaptureTube (H : S → E) (q : E → S) (R : E → E) : Prop :=
  ∃ W∈𝓝 (0:E),∀ δ : ℝ,0<δ → ∀ f : ℝ → E,Tendsto f (𝓝[>] 0) (𝓝 0) →
    (∀ r∈Ioo 0 δ,f r∈W) → (∀ r∈Ioo 0 δ,HasDerivAt f (r⁻¹ • R (f r)) r) →
    ∃ a : S,∀ r∈Ioo 0 δ,q (f r)=r • a ∧ f r=H (r • a)

/-- Euler velocity with weight one gives a single amplitude on the entire interval. -/
theorem inward_linear_amplitude {x : ℝ → S} {δ : ℝ} (pos : 0<δ)
    (ode : ∀ r∈Ioo 0 δ,HasDerivAt x (r⁻¹ • x r) r) :
    ∃ a : S,∀ r∈Ioo 0 δ,x r=r • a := by
  let u := fun t : ℝ => t⁻¹ • x t
  have deriv (r) (hr : r∈Ioo 0 δ) : HasDerivAt u 0 r := by
    convert ((hasDerivAt_id r).inv hr.1.ne').smul (ode r hr) using 1
    simp only [id_eq,smul_smul,← add_smul]
    rw [show r⁻¹*r⁻¹+ -(1:ℝ)/r^2=0 by field_simp; ring,zero_smul]
  have base : δ/2∈Ioo 0 δ := ⟨by linarith,by linarith⟩
  refine ⟨u (δ/2),fun r hr => ?_⟩
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (deriv t ht).deriv) hr base
  rw [← eq]
  simp [u,smul_smul,hr.1.ne']

/-- The slice is a capture neighborhood when the transverse derivative has the
two negative radial weights and the exact pulled velocity on the slice is Euler. -/
theorem inward_capture_tube {H : S → E} {Φ : S×(X×Y) → E} {ψ : E → S×(X×Y)}
    {L : (S×(X×Y)) ≃L[ℝ] E} {R : E → E} (inv : RadialInverseGerm Φ L ψ)
    (chart : ∀ x,Φ (x,0)=H x)
    (slice : ∀ᶠ x in 𝓝 (0:S),pulledRadialField Φ ψ R (x,0)=(x,0))
    (err : ∀ᶠ u in 𝓝 (0:S×(X×Y)),‖(pulledRadialField Φ ψ R u).2-(-u.2.1,(-2:ℝ) • u.2.2)‖≤(1/4:ℝ)*‖u.2‖) :
    InwardCaptureTube H (fun w => (ψ w).1) R := by
  let P := pulledRadialField Φ ψ R
  have tp : Tendsto ψ (𝓝 0) (𝓝 0) := inv.origin ▸ inv.smooth.continuousAt.tendsto
  have ts := (continuous_snd.tendsto (0:S×(X×Y))).comp tp
  have bd : ∀ᶠ w in 𝓝 (0:E),‖(ψ w).2‖≤1 := by
    apply (ts.norm.eventually (gt_mem_nhds (show ‖(0:X×Y)‖<(1:ℝ) by simp))).mono
    exact fun _ h => h.le
  have near := inv.right.and ((inv.smooth.eventually (by decide)).and
    (bd.and ((tp.eventually err).and (((continuous_fst.tendsto (0:S×(X×Y))).comp tp).eventually slice))))
  refine ⟨_,near,?_⟩
  intro δ hd f lim mem ode
  let z := ψ ∘ f
  have tend : Tendsto z (𝓝[>] 0) (𝓝 0) := tp.comp lim
  have dz r (hr : r∈Ioo 0 δ) : HasDerivAt z (r⁻¹ • P (z r)) r := by
    obtain ⟨right,diff,_⟩ := mem r hr
    have h := (diff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (ode r hr)
    simpa only [P,z,Function.comp_apply,pulledRadialField,right,map_smul] using h
  have zero : ∀ r∈Ioo 0 δ,(z r).2=0 :=
    inward_transverse_vanish ((continuous_snd.tendsto (0:S×(X×Y))).comp tend)
      (fun r hr => (mem r hr).2.2.1)
      (fun r hr => (ContinuousLinearMap.snd ℝ S (X×Y)).hasFDerivAt.comp_hasDerivAt r (dz r hr))
      (fun r hr => (mem r hr).2.2.2.1)
  have eq r (hr : r∈Ioo 0 δ) : z r=((z r).1,0) := Prod.ext rfl (zero r hr)
  obtain ⟨a,amp⟩ := inward_linear_amplitude (x:=fun r => (z r).1) hd (fun r hr => by
    have vel : P (z r)=((z r).1,0) := (congrArg P (eq r hr)).trans (mem r hr).2.2.2.2
    have h := (ContinuousLinearMap.fst ℝ S (X×Y)).hasFDerivAt.comp_hasDerivAt r (dz r hr)
    rw [vel] at h
    exact h)
  exact ⟨a,fun r hr => ⟨amp r hr, (mem r hr).1.symm.trans ((congrArg Φ (eq r hr)).trans
    ((chart _).trans (congrArg H (amp r hr))))⟩⟩

end
end Ericksen.Plane.CylinderModes
