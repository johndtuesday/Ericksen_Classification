import Ericksen.SignedPhysicalPrincipalNet
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
noncomputable section

/-- The physical unit-direction derivative of a logarithmic length
acquires its direction sign, so all six bend nonvanishings are preserved. -/
theorem net_sign_frame_reading (s : Fin 3 → Bool) (L : Fin 3 → V → ℝ) (i : Fin 3) (u : V → ℝ) (y : V) :
    netD (fun k=>L k ∘ netSignEquiv s) i (u ∘ netSignEquiv s) y=netSign s i*netD L i u (netSignEquiv s y) := by
  rw [netD_eq,netD_eq,net_sign_partial];dsimp only [Function.comp_apply];ring

/-- In particular the signed square of the middle lapse is invariant.
The covector may be spacelike, timelike, or null. -/
theorem net_sign_lapse_norm (s : Fin 3 → Bool) (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (y : V) :
    netLapseNorm (fun k=>L k ∘ netSignEquiv s) t n i j y=netLapseNorm L t n i j (netSignEquiv s y) := by
  have leg k : netLapseForm (fun a=>L a ∘ netSignEquiv s) n k y=netSign s k*netLapseForm L n k (netSignEquiv s y) :=
    net_sign_frame_reading s L k (netLapse L n) y
  unfold netLapseNorm;rw [leg,leg]
  linear_combination t i*(netLapseForm L n i (netSignEquiv s y))^2*net_sign_unit s i+
    t j*(netLapseForm L n j (netSignEquiv s y))^2*net_sign_unit s j

/-- A signed relabeling transports the common metric Lie equations at
the same rate, on both actual metrics. -/
theorem net_sign_common_rate (s : Fin 3 → Bool) {L : Fin 3 → V → ℝ} {X : V → V} {w y : V} {γ : ℝ}
    (law : netCommonRate L w X γ (netSignEquiv s y)) :
    netCommonRate (fun k=>L k ∘ netSignEquiv s) w (netSignEquiv s ∘ X ∘ netSignEquiv s) γ y := by
  let R:=netSignEquiv s
  refine ⟨R.differentiableAt.comp y (law.1.comp y R.differentiableAt),?_⟩
  intro t ht u v
  have pulled (a b : V) (z : V) : netMetric (fun k=>L k ∘ R) t z a b=netMetric L t (R z) (R a) (R b) :=
    (net_sign_metric s L t (R z) a b).symm
  have eq : (fun z=>netMetric (fun k=>L k ∘ R) t z u v)=(fun z=>netMetric L t z (R u) (R v)) ∘ R := funext (pulled u v)
  change fderiv ℝ (fun z=>netMetric (fun k=>L k ∘ R) t z u v) y (R (X (R y)))+
    netMetric (fun k=>L k ∘ R) t y (fderiv ℝ (R ∘ X ∘ R) y u) v+
    netMetric (fun k=>L k ∘ R) t y u (fderiv ℝ (R ∘ X ∘ R) y v)=_
  rw [eq,R.comp_right_fderiv]
  change fderiv ℝ _ (R y) (R (R (X (R y))))+_+_=_
  rw [net_sign_invol,pulled,pulled,pulled,net_sign_derivative,net_sign_derivative,net_sign_invol,net_sign_invol]
  exact law.2 t ht (R u) (R v)

/-- An actual field with no zero component at the mark admits one
constant choice of signs making all three physical speeds positive there. -/
theorem net_sign_positive_speeds (L : Fin 3 → V → ℝ) (X : V → V) (o : V) (trans : ∀ i,X o i≠0) :
    ∃ s : Fin 3 → Bool,∀ i,0<netSpeed (fun k=>L k ∘ netSignEquiv s)
      (netSignEquiv s ∘ X ∘ netSignEquiv s) i (netSignEquiv s o) := by
  let s:=fun i=>decide (X o i<0)
  refine ⟨s,fun i=>mul_pos (Real.exp_pos _) ?_⟩
  change 0<netSign s i*X (netSignEquiv s (netSignEquiv s o)) i
  rw [net_sign_invol]
  rcases lt_or_gt_of_ne (trans i) with hn|hp
  · simp [s,netSign,hn]
  · simp [s,netSign,not_lt.mpr hp.le,hp]
end
end Ericksen.OneTwist
