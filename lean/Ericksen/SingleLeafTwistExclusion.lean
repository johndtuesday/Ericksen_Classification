import Ericksen.LeafRulerExchange

namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A D.1 leaf chart with both developed rulers and P_x=Q_y=0 cannot have
exactly one nonzero shear at every point of a neighborhood. Either label may
be active. Continuity at the original mark selects its local branch. -/
theorem no_isolated_leaf_shear {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords) (smooth : ∀ᶠ y in 𝓝 F.base.coords,
      ContDiffAt ℝ ∞ u y ∧ ContDiffAt ℝ ∞ v y ∧ ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃) (n₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1)
    (shifts : ∀ᶠ y in 𝓝 F.base.coords,pd 1 P y=0 ∧ pd 2 Q y=0 )
    (single : ∀ᶠ y in 𝓝 F.base.coords,
      (pd 2 P y≠0 ∧ pd 1 Q y=0) ∨ (pd 2 P y=0 ∧ pd 1 Q y≠0))
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=fullLeafMetric u v P Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=fullLeafMetric u v P Q ![d₃,d₁,d₂] y A B) : False := by
  obtain ⟨su,sv,sp,sq⟩:=smooth.self_of_nhds
  rcases single.self_of_nhds with ⟨p,_⟩ | ⟨_,q⟩
  · have nz := (pd_smooth sp 2).continuousAt.eventually_ne p
    have localQ := (single.and nz).mono fun y ⟨h,k⟩=>h.elim And.right (fun e=>(k e.1).elim)
    exact p (other_single_shear_full_chart F J base smooth p₁ p₂ p₃ n₂₁ n₂₃ n₃₁ unit
      ((shifts.and localQ).mono fun _ ⟨a,b⟩=>⟨a.1,a.2,b⟩) meters)
  · have nz := (pd_smooth sq 1).continuousAt.eventually_ne q
    have localP := (single.and nz).mono fun y ⟨h,k⟩=>h.elim (fun e=>(k e.2).elim) And.left
    exact q (single_shear_full_chart F J base su sv sq (smooth.mono fun _ h=>h.2.2.1)
      p₁ p₂ p₃ n₂₁ n₂₃ n₃₁ unit ((shifts.and localP).mono fun _ ⟨a,b⟩=>⟨a.1,a.2,b⟩) meters)
end
end Ericksen.OneTwist
