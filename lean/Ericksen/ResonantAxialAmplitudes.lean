import Ericksen.AxialBandRigidity
import Ericksen.DecodedExteriorBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a convex label interval the slow amplitude is constant. This makes the
logarithmic resonant offset label-independent before the fast reading is differentiated. -/
theorem decoded_amplitude_rigidity {K : Set ℝ} (cv : Convex ℝ K) {k : ℝ} (hk : k∈K)
    {z : ℝ → ℝ → E} {Z : E → E} (lim : uniformRadialLimit K z 0) (ode : axialBandEquation K z Z)
    (rz : ContDiffAt ℝ 1 Z 0) (zero : Z 0=0) {q : E → X×Y} (reg : ContDiffAt ℝ 2 q 0)
    (Q : X →L[ℝ] X →L[ℝ] Y) {p : ℝ → X×Y}
    (read : ∀ᶠ r in atTop,∀ j∈K,q (z j r)=stableExteriorRay Q (p j).1 (p j).2 r) :
    ∃ (a : X) (b v : Y),∀ j∈K,p j=(a,b+j • v) := by
  have slow : ∀ᶠ r in atTop,∀ j∈K,(p j).1=r • (q (z j r)).1 := by
    filter_upwards [read,eventually_gt_atTop (0:ℝ)] with r hr pos
    intro j hj; rw [hr j hj]; exact exterior_slow_reading Q _ pos.ne'
  have a := axial_scaled_constant cv hk lim ode rz zero
    ((contDiffAt_fst.comp (0:E) reg).of_le (by norm_num)) slow
  have fast : ∀ᶠ r in atTop,∀ j∈K,(p j).2=r^2 • (q (z j r)).2-Real.log r • Q (p k).1 (p k).1 := by
    filter_upwards [read,eventually_gt_atTop (0:ℝ)] with r hr pos
    intro j hj
    rw [hr j hj,← a j hj]; exact exterior_fast_reading Q _ pos.ne'
  obtain ⟨b,v,bv⟩ := axial_squared_affine cv hk lim ode rz zero (contDiffAt_snd.comp (0:E) reg) fast
  exact ⟨(p k).1,b,v,fun j hj => Prod.ext (a j hj) (bv j hj)⟩

/-- One affine amplitude law and one cutoff work on the entire projected band. -/
theorem trapped_axial_band_normal_form {K : Set ℝ} (cv : Convex ℝ K) {k : ℝ} (hk : k∈K)
    {z : ℝ → ℝ → E} {F : X×Y → E} {Z R : E → E} (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    (lim : uniformRadialLimit K z 0) (rad : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • R (z j r)) r)
    (ode : axialBandEquation K z Z) (rz : ContDiffAt ℝ 1 Z 0) (zero : Z 0=0) :
    ∃ (a : X) (b v : Y),∀ᶠ r in atTop,∀ j∈K,z j r=F (stableExteriorRay Q a (b+j • v) r) := by
  obtain ⟨q,p,reg,dec⟩ := decoded_exterior_band Q lift lim rad
  obtain ⟨a,b,v,law⟩ := decoded_amplitude_rigidity cv hk lim ode rz zero reg Q
    (dec.mono fun r h j hj => (h j hj).1)
  refine ⟨a,b,v,dec.mono fun r h j hj => ?_⟩
  have repr := (h j hj).2.symm.trans (congrArg F (h j hj).1)
  simpa only [law j hj] using repr

end
end Ericksen.Plane.CylinderModes
