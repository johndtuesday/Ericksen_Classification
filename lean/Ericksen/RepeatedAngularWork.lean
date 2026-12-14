import Ericksen.RepeatedRulingObstruction

namespace Ericksen.Repeated
open Filter Topology
noncomputable section

/-- A pressure potential with the two measured angular derivatives gives
the closed-work equation by the frame commutator. -/
theorem angular_pressure_closure {v m : SurfacePoint → SurfacePoint}
    {K B p : SurfacePoint → ℝ} {a : SurfacePoint}
    (reg : ContDiffAt ℝ 2 p a) (dv : DifferentiableAt ℝ v a) (dm : DifferentiableAt ℝ m a)
    (br : surfaceBracket v m a = K a • v a - B a • m a)
    (db : DifferentiableAt ℝ B a)
    (readings : ∀ᶠ z in 𝓝 a, surfaceRate v p z = -B z ∧ surfaceRate m p z = K z) :
    surfaceRate v K a + surfaceRate m B a + 2*K a*B a = 0 := by
  have eq := surface_frame_commutator reg dv dm br
  have one := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (show surfaceRate v p =ᶠ[𝓝 a] (fun z => -B z) from readings.mono fun _ h => h.1)
  have two := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (show surfaceRate m p =ᶠ[𝓝 a] K from readings.mono fun _ h => h.2)
  have neg := db.hasFDerivAt.neg.fderiv
  obtain ⟨vp,mp⟩ := readings.self_of_nhds
  rw [vp,mp] at eq
  unfold surfaceRate at eq ⊢
  change fderiv ℝ (surfaceRate m p) a (v a) - fderiv ℝ (surfaceRate v p) a (m a)=_ at eq
  rw [two,one,neg] at eq
  change _ - -(fderiv ℝ B a (m a)) = _ at eq
  linarith

/-- Curvature one in the two angular frames and the two readings of an actual
scalar pressure force the rank-one curvature to vanish at the marked ray. -/
theorem radial_pressure_exclusion {v m : SurfacePoint → SurfacePoint}
    {K B p : SurfacePoint → ℝ} {a : SurfacePoint} {t : ℝ} (pos : 0 < t) (distinct : t ≠ 1)
    (smooth : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 3 K z ∧ ContDiffAt ℝ 2 B z ∧
      ContDiffAt ℝ 2 v z ∧ DifferentiableAt ℝ m z)
    (bracket : ∀ᶠ z in 𝓝 a, surfaceBracket v m z = K z • v z - B z • m z)
    (curvature : ∀ᶠ z in 𝓝 a,
      1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) ∧
      1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) / t ^ 2)
    (pressure : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ 2 p z)
    (readings : ∀ᶠ z in 𝓝 a, surfaceRate v p z = -B z ∧ surfaceRate m p z = K z) :
    K a = 0 := by
  by_contra nonzero
  apply radial_rank_one_excluded pos distinct smooth bracket curvature ?_ nonzero
  filter_upwards [smooth,bracket,pressure,readings.eventually_nhds] with z h br reg law
  exact angular_pressure_closure reg (h.2.2.1.differentiableAt (by decide)) h.2.2.2 br
    (h.2.1.differentiableAt (by decide)) law

end
end Ericksen.Repeated
