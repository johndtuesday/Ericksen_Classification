import Ericksen.OpenMeridianScales
import Ericksen.PhysicalCenteredCover

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Matrix

/-- With one shared interior map and rate, unnormalized physical charts
at every positive radius determine the complete interior scale formula. -/
theorem open_physical_meridian_scales {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G : P → P) (k : ℝ) (patches : ∀ p : P,0<p 0 → Nonempty (PhysicalSimilarityPatch d G k p)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0<p 0 → G p=![Real.sqrt α*p 0,p 1/(k*α)] := by
  have fromPatch (p : P) (hp : 0<p 0) := physical_similarity_patch_realizes pos inj (patches p hp).some
  exact open_realized_meridian_scales G k (fromPatch ![1,0] (by change (0:ℝ)<1; norm_num)).1 (fun p hp => (fromPatch p hp).2)

end
end Ericksen.Plane
