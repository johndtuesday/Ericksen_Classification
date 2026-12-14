import Ericksen.RadialTransverseEstimate
import Ericksen.GrowingHalfOrbit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {S G E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a prescribed stable neighborhood, one ambient neighborhood and coordinate reading
work along every forward trajectory that stays there, even without an assumed limit. -/
def trappedRadialLift (F : S → E) (R : E → E) (V : S → S) : Prop :=
  ∀ U∈𝓝 (0:S), ∃ W∈𝓝 (0:E), ∃ q : E → S, ContDiffAt ℝ 2 q 0 ∧ q 0=0 ∧
    (∀ᶠ x in 𝓝 0, q (F x)=x) ∧ ∀ z : ℝ → E, (∀ t∈Ici (0:ℝ), z t∈W) →
    (∀ t∈Ici (0:ℝ), HasDerivWithinAt z (R (z t)) (Ici 0) t) →
    ∀ t∈Ici (0:ℝ), q (z t)∈U ∧ F (q (z t))=z t ∧
      HasDerivWithinAt (q ∘ z) (V (q (z t))) (Ici 0) t

theorem trapped_lift_of_transverse_control {F : S → E} {R : E → E} {V : S → S}
    {Φ : S×G → E} {L : (S×G) ≃L[ℝ] E} {ψ : E → S×G}
    (inv : RadialInverseGerm Φ L ψ) (atSlice : ∀ x, Φ (x,0)=F x)
    (slice : ∀ᶠ x in 𝓝 0, pulledRadialField Φ ψ R (x,0)=(V x,0))
    (small : ∀ᶠ u in 𝓝 (0:S×G), ‖(pulledRadialField Φ ψ R u).2-u.2‖≤(1/4:ℝ)*‖u.2‖) :
    trappedRadialLift F R V := by
  let P := pulledRadialField Φ ψ R
  have tend : Tendsto ψ (𝓝 0) (𝓝 0) := inv.origin ▸ inv.derivative.continuousAt.tendsto
  let q := fun w => (ψ w).1
  have qt : Tendsto q (𝓝 0) (𝓝 0) := (continuous_fst.tendsto (0:S×G)).comp tend
  have qt0 : q 0=0 := by simp [q,inv.origin]
  have left : ∀ᶠ x in 𝓝 0, q (F x)=x := by
    have it : Tendsto (fun x : S => (x,(0:G))) (𝓝 0) (𝓝 0) := continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [it.eventually inv.left] with x hx
    rw [atSlice] at hx
    exact congrArg Prod.fst hx
  intro U hu
  let W := {w : E | q w∈U ∧ Φ (ψ w)=w ∧ DifferentiableAt ℝ ψ w ∧
    ‖(ψ w).2‖<1 ∧ ‖(P (ψ w)).2-(ψ w).2‖≤(1/4:ℝ)*‖(ψ w).2‖ ∧ P (q w,0)=(V (q w),0)}
  have coords : ∀ᶠ w in 𝓝 (0:E), ‖(ψ w).2‖<1 := by
    have lim := ((continuous_snd.tendsto (0:S×G)).comp tend).norm
    exact lim.eventually_lt_const (by simp)
  have mem : W∈𝓝 0 := by
    filter_upwards [qt hu,inv.right,inv.smooth.eventually (by decide),coords,tend.eventually small,
      qt.eventually slice] with w hu₁ hr hd hb he hs
    exact ⟨hu₁,hr,hd.differentiableAt (by norm_num),hb,he,hs⟩
  refine ⟨W,mem,q,contDiffAt_fst.comp 0 inv.smooth,qt0,left,?_⟩
  intro z stay ode
  have rate t (ht : 0≤t) : HasDerivWithinAt (ψ ∘ z) (P (ψ (z t))) (Ici 0) t := by
    have hw := stay t ht
    change HasDerivWithinAt _ (fderiv ℝ ψ (Φ (ψ (z t))) (R (Φ (ψ (z t))))) _ _
    rw [hw.2.1]
    exact hw.2.2.1.hasFDerivAt.comp_hasDerivWithinAt t (ode t ht)
  have van : ∀ t∈Ici (0:ℝ), (ψ (z t)).2=0 := by
    apply bounded_growing_half_orbit (v:=fun t => (P (ψ (z t))).2) (B:=1)
    · intro t ht; exact (stay t ht).2.2.2.1.le
    · intro t ht
      exact (ContinuousLinearMap.snd ℝ S G).hasFDerivAt.comp_hasDerivWithinAt t (rate t ht)
    · intro t ht; simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using (stay t ht).2.2.2.2.1
  intro t ht
  have hw := stay t ht
  have on : ψ (z t)=(q (z t),0) := Prod.ext rfl (van t ht)
  have pr := (ContinuousLinearMap.fst ℝ S G).hasFDerivAt.comp_hasDerivWithinAt t (rate t ht)
  refine ⟨hw.1,?_,?_⟩
  · rw [← atSlice,← on,hw.2.1]
  · change HasDerivWithinAt (q ∘ z) (P (ψ (z t))).1 (Ici 0) t at pr
    rw [on,hw.2.2.2.2.2] at pr
    exact pr
end
end Ericksen.Plane.CylinderModes
