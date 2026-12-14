import Ericksen.PolarCartesianProjectorGradient

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The componentwise physical projector-force bound on a polar unit-shell cap. -/
def PoleAlignedForceBound {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (e : ℝ) (i : Fin 3) (t K : ℝ) : Prop :=
  ∀ z : poleSide e,poleSideRadius z≤t → let y:=poleUnitLabel z.val
    ∀ a : Fin 3,|divergence (materialProjectorStress d (placed (g.frame y).chart) i) (tubeLogPosition y) a|≤K

/-- Summing the three Cartesian partials bounds the actual physical force of the aligned projector. -/
theorem pole_aligned_force_bound {d c q U spinRate S e i t K} {g : DevelopedPolarFamily d c q U spinRate S}
    (h : PoleCartesianProjectorBound g e i t K) : PoleAlignedForceBound g e i t (3*K) := by
  intro z small y a
  let T:=materialProjectorStress d (placed (g.frame y).chart) i
  calc
    |divergence T (tubeLogPosition y) a| ≤ ∑ j,|partialD j (fun x=>T x a j) (tubeLogPosition y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3,K := Finset.sum_le_sum fun j _=>(h z small a j).2 j
    _ = 3*K:=by simp

/-- Each balanced physical pressure has the same bounded Cartesian first derivatives
at a mark of the cap, independently of the chosen local pressure constant. -/
theorem pole_local_pressure_gradient {d c q U spinRate S e i t K} {g : DevelopedPolarFamily d c q U spinRate S}
    (h : PoleAlignedForceBound g e i t K) (z : poleSide e) (small : poleSideRadius z≤t) :
    let y:=poleUnitLabel z.val
    let T:=materialProjectorStress d (placed (g.frame y).chart) i
    (∃ p,pressureBalances T p (tubeLogPosition y)) ∧ ∀ p,pressureBalances T p (tubeLogPosition y) →
      DifferentiableAt ℝ p (tubeLogPosition y) ∧ ∀ j,|partialD j p (tubeLogPosition y)|≤K := by
  intro y T
  refine ⟨by rw [←g.mark];exact material_projector_pressure _ (g.frame y).inc _ _,?_⟩
  intro p bal
  obtain ⟨diff,grad⟩:=bal.self_of_nhds
  exact ⟨diff,fun j=>by rw [partialD,←grad];exact h z small j⟩

/-- The actual selected principal stress has bounded unscaled gradient and force
on one common positive cap; all lifted angles are included. -/
theorem pole_developed_aligned_force {d c q U spinRate S e s δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e)
    (L : PoleIsolatedLabel g e i s δ B) :
    ∃ t : ℝ,0<t ∧ t≤s ∧ ∃ K : ℝ,0≤K ∧ PoleCartesianProjectorBound g e i t K ∧ PoleAlignedForceBound g e i t (3*K) := by
  obtain ⟨t,pt,ts,K,pK,gp⟩:=pole_cartesian_projector_bound pos inj g H E L
  exact ⟨t,pt,ts,K,pK,gp,pole_aligned_force_bound gp⟩

end
end Ericksen.Plane.Dilation
