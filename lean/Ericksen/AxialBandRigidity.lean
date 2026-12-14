import Ericksen.AxialAmplitudeCalculus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Set Topology
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The normalized axial equation on a tail common to all labels. -/
def axialBandEquation (K : Set ℝ) (z : ℝ → ℝ → E) (Z : E → E) : Prop :=
  ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (fun y => z y r) (r⁻¹ • Z (z j r)) j

theorem axial_scaled_first_derivative {K : Set ℝ} {z : ℝ → ℝ → E} {Z : E → E} {o : E}
    (lim : uniformRadialLimit K z o) (ode : axialBandEquation K z Z)
    {f : E → Y} (reg : ContDiffAt ℝ 1 f o) {a : ℝ → Y}
    (read : ∀ᶠ r in atTop,∀ j∈K,a j=r • f (z j r)) :
    ∀ᶠ r in atTop,∀ j∈K,HasDerivWithinAt a (axialRead f Z (z j r)) K j := by
  have smooth := lim _ (reg.eventually (by decide))
  filter_upwards [ode,read,smooth,eventually_gt_atTop (0:ℝ)] with r dz eq df hr
  intro j hj
  exact (axialRead_rescaled (x:=fun y => z y r) (Z:=Z) hr.ne' ((df j hj).differentiableAt le_rfl) (dz j hj)).hasDerivWithinAt.congr_of_mem eq hj

theorem axial_scaled_constant {K : Set ℝ} (cv : Convex ℝ K) {k : ℝ} (hk : k∈K)
    {z : ℝ → ℝ → E} {Z : E → E} {o : E} (lim : uniformRadialLimit K z o) (ode : axialBandEquation K z Z)
    (rz : ContDiffAt ℝ 1 Z o) (zero : Z o=0) {f : E → Y} (reg : ContDiffAt ℝ 1 f o) {a : ℝ → Y}
    (read : ∀ᶠ r in atTop,∀ j∈K,a j=r • f (z j r)) : ∀ j∈K,a j=a k := by
  rcases K.eq_singleton_or_nontrivial hk with same | nontriv
  · subst K; simp
  have unique := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp nontriv)
  have df := axial_scaled_first_derivative lim ode reg read
  have van j (hj : j∈K) : HasDerivWithinAt a 0 K j := by
    have ray : Tendsto (z j) atTop (𝓝 o) := fun W hw => (lim W hw).mono fun r hr => hr j hj
    exact axial_derivative_limit (unique j hj) ((axialRead_limit reg rz zero).comp ray) (df.mono fun r h => h j hj)
  exact fun j hj => axial_zero_const cv van hj hk

theorem axial_squared_first_derivative {K : Set ℝ} {z : ℝ → ℝ → E} {Z : E → E} {o : E}
    (lim : uniformRadialLimit K z o) (ode : axialBandEquation K z Z)
    {f : E → Y} (reg : ContDiffAt ℝ 1 f o) {b : ℝ → Y} {c : ℝ → Y}
    (read : ∀ᶠ r in atTop,∀ j∈K,b j=r^2 • f (z j r)-c r) :
    ∀ᶠ r in atTop,∀ j∈K,HasDerivWithinAt b (r • axialRead f Z (z j r)) K j := by
  have smooth := lim _ (reg.eventually (by decide))
  filter_upwards [ode,read,smooth,eventually_gt_atTop (0:ℝ)] with r dz eq df hr
  intro j hj
  exact (axialRead_squared_scale (x:=fun y => z y r) (Z:=Z) hr.ne' ((df j hj).differentiableAt le_rfl) (dz j hj) (c r)).hasDerivWithinAt.congr_of_mem eq hj

/-- Any label-independent radius offset disappears from the first derivative. The
rescaled derivative is itself a first-order axial reading, so it is constant. -/
theorem axial_squared_affine {K : Set ℝ} (cv : Convex ℝ K) {k : ℝ} (hk : k∈K)
    {z : ℝ → ℝ → E} {Z : E → E} {o : E} (lim : uniformRadialLimit K z o) (ode : axialBandEquation K z Z)
    (rz : ContDiffAt ℝ 1 Z o) (zero : Z o=0) {f : E → Y} (reg : ContDiffAt ℝ 2 f o)
    {b : ℝ → Y} {c : ℝ → Y} (read : ∀ᶠ r in atTop,∀ j∈K,b j=r^2 • f (z j r)-c r) :
    ∃ b₀ b₁ : Y,∀ j∈K,b j=b₀+j • b₁ := by
  rcases K.eq_singleton_or_nontrivial hk with same | nontriv
  · refine ⟨b k,0,?_⟩; subst K; simp
  have unique := uniqueDiffOn_convex cv (cv.nontrivial_iff_nonempty_interior.mp nontriv)
  have df := axial_squared_first_derivative lim ode (reg.of_le (by norm_num)) read
  let slope := derivWithin b K
  have rep : ∀ᶠ r in atTop,∀ j∈K,slope j=r • axialRead f Z (z j r) :=
    df.mono fun r hr j hj => (hr j hj).derivWithin (unique j hj)
  have same := axial_scaled_constant cv hk lim ode rz zero (axialRead_contDiff reg rz) rep
  obtain ⟨r,hr⟩ := df.exists
  refine ⟨b k-k • slope k,slope k,axial_constant_slope cv (fun j hj => ?_) hk⟩
  exact (hr j hj).congr_deriv (((hr j hj).derivWithin (unique j hj)).symm.trans (same j hj))
end
end Ericksen.Plane.CylinderModes
