import Ericksen.RadialInverseGerm

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {S G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Tangency along an entire slice converts strict differentiability into an error
relative to the growing displacement, including arbitrarily small displacements at fixed stable input. -/
theorem growing_slice_estimate {P : S×G → S×G} {B : (S×G) →L[ℝ] S×G}
    (der : HasStrictFDerivAt P B 0) (axis : ∀ g : G, (B (0,g)).2=g)
    (slice : ∀ᶠ x in 𝓝 (0:S), (P (x,0)).2=0) {ε : ℝ} (positive : 0<ε) :
    ∀ᶠ u in 𝓝 (0:S×G), ‖(P u).2-u.2‖≤ε*‖u.2‖ := by
  have pair : Tendsto (fun u : S×G => (u,(u.1,(0:G)))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.tendsto.prodMk_nhds (continuous_fst.continuousAt.prodMk continuousAt_const).tendsto
  have bd := pair.eventually (der.snd.isLittleO.bound positive)
  filter_upwards [bd,continuous_fst.continuousAt.tendsto.eventually slice] with u hu hzero
  have dif : u-(u.1,0)=(0,u.2) := by ext <;> simp
  change ‖(P u).2-(P (u.1,0)).2-(B (u-(u.1,0))).2‖≤ε*‖u-(u.1,0)‖ at hu
  simpa only [dif,axis,hzero,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hu

/-- In the spectral coordinates of the cylinder the growing part of the conjugated
linearization on a pure growing input is the identity. -/
theorem packed_growing_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (split : radialSplit A) (g : growingSpace A) :
    let L := radialCoordinatesEquiv A split
    (L.symm (A (L (0,g)))).2=g := by
  intro L
  have eq : L (0,g)=g.val := by change slowInput A 0+fastInput A 0+g.val=g.val; simp
  have fixed : A g.val=g.val := sub_eq_zero.mp g.property
  rw [eq,fixed,← eq,L.symm_apply_apply]
end
end Ericksen.Plane.CylinderModes
