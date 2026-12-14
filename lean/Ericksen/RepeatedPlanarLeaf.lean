import Ericksen.RepeatedPlaneNormal

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Frame
noncomputable section

/-- A linear functional constant on a relatively open part of a Cartesian
plane has normal coefficient vector. The offset and the marked point are arbitrary. -/
theorem plane_affine_normal {n w x : V} {c : ℝ} (unit : dot n n = 1)
    (patch : ∀ᶠ y in 𝓝 x, dot n y = dot n x → dot w y = c) :
    w = dot n w • n := by
  let u := w - dot n w • n
  have nu : axisForm n u = 0 := by simp [u, map_sub, map_smul, axisForm_apply, unit]
  let line := fun t : ℝ => x + t • u
  have dl : HasDerivAt line u 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have germ : (fun t => axisForm w (line t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
    have tend : Tendsto line (𝓝 0) (𝓝 x) := by simpa [line] using dl.continuousAt.tendsto
    filter_upwards [tend.eventually patch] with t ht
    apply ht
    change axisForm n (x + t • u) = axisForm n x
    simp [nu]
  have wu : axisForm w u = 0 :=
    (((axisForm w).hasFDerivAt.comp_hasDerivAt _ dl).congr_of_eventuallyEq germ.symm).unique
      (hasDerivAt_const 0 c)
  have uu : dot u u = 0 := by
    change dotProduct (w - dot n w • n) u = 0
    rw [sub_dotProduct, smul_dotProduct]
    change axisForm w u - dot n w * axisForm n u = 0
    rw [wu, nu]; ring
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp uu)

/-- The affine leaf identity yields a continuous ODE coefficient and hence one
fixed unit direction for the entire interval of rank-zero planes. -/
theorem planar_leaf_axis_of_affine_law {n v acc x : ℝ → V} {P c : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (interval : OrdConnected I) (mark : a ∈ I) (rp : ContinuousOn P I)
    (ra : ContinuousOn acc I) (unit : ∀ t ∈ I, dot (n t) (n t) = 1)
    (jets : ∀ t ∈ I, HasDerivAt n (v t) t ∧ HasDerivAt v (acc t) t)
    (law : ∀ t ∈ I, ∀ᶠ y in 𝓝 (x t), dot (n t) y = dot (n t) (x t) →
      dot (acc t - P t • v t) y = c t) :
    ∃ e : V, dot e e = 1 ∧ ∀ t ∈ I, dot e (n t) = 0 := by
  let w := fun t => acc t - P t • v t
  have rn : ContinuousOn n I := fun t ht => (jets t ht).1.continuousAt.continuousWithinAt
  have rv : ContinuousOn v I := fun t ht => (jets t ht).2.continuousAt.continuousWithinAt
  have rw' : ContinuousOn w I := ra.sub (rp.smul rv)
  apply planar_leaf_fixed_direction interval mark rp (q := fun t => dot (n t) (w t))
  · exact continuousOn_finset_sum _ (fun i _ =>
      ((continuous_apply i).continuousOn.comp rn (mapsTo_univ _ _)).mul
      ((continuous_apply i).continuousOn.comp rw' (mapsTo_univ _ _)))
  · intro t ht
    have normal := plane_affine_normal (unit t ht) (law t ht)
    have eq : acc t = P t • v t + dot (n t) (w t) • n t := by
      rw [← normal]; abel
    exact ⟨(jets t ht).1, eq ▸ (jets t ht).2⟩

end
end Ericksen.Repeated
