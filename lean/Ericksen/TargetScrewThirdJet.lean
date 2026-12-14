import Ericksen.SignedScrewJetLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

private def collectSlots {E : Type*} (F : Option (Fin 3) → E) : MaterialJet E :=
  (F none,fun i=>F (some i))

/-- The complete third jet at the unit cylinder, built from the reference
tensor and its Cartesian words. Every repeated lower-order slot is retained. -/
def unitScrewThirdJet (P₀ : Mat) : StrainThree :=
  collectSlots fun a=>collectSlots fun b=>collectSlots fun c=>fun i j=>
    unitCylinderGramJet P₀ (slotWord a (slotWord b (slotWord c []))) i j

/-- Each nested entry of the reference third jet has the prescribed word value. -/
theorem unit_screw_jet_probe (P₀ : Mat) (a b c : Option (Fin 3)) (i j : Fin 3) :
    wordProbe a b c i j (unitScrewThirdJet P₀)=unitCylinderGramJet P₀ (slotWord a (slotWord b (slotWord c []))) i j := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem slot_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (pe : 0<ε) (x y : MaterialJet E) :
    dist x y<ε ↔ ∀ a,dist (jetSlot a x) (jetSlot a y)<ε := by
  rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff pe]
  exact ⟨fun h a=>by cases a with | none => exact h.1 | some i => exact h.2 i,
    fun h=>⟨h none,fun i=>h (some i)⟩⟩

/-- Controlling every scalar word through order three with a common error
is exactly the norm-distance bound for the complete finite third jet. -/
theorem screw_jet_dist_iff_probes {ε : ℝ} (pe : 0<ε) (X Y : StrainThree) :
    dist X Y<ε ↔ ∀ a b c i j,dist (wordProbe a b c i j X) (wordProbe a b c i j Y)<ε := by
  simp only [slot_dist pe,dist_pi_lt_iff pe]
  rfl

/-- Physical jet convergence on the calibrated target exterior gives uniform
norm convergence of the entire corrected third jet of every actual witness
to the explicit unit-cylinder jet. -/
theorem target_exterior_third_jet_limit {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) {P₀ : Mat} (jets : UniformPhysicalScrewJets A P₀)
    {ε : ℝ} (pe : 0<ε) :
    ∃ B : ℝ,∀ u h,ExteriorWitness f s t m A.sectionMap u h →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      0<δ → B<max (u.val 0) δ →
        dist (screwCartesianJet d (dot s.spin s.spin) 1 (screwStateMark h s t δ)) (unitScrewThirdJet P₀)<ε := by
  obtain ⟨B,all⟩ := target_exterior_screw_jet_probes pos inj ss A jets pe
  refine ⟨B,?_⟩
  intro u h hw δ pd far
  apply (screw_jet_dist_iff_probes pe _ _).mpr
  simpa only [unit_screw_jet_probe] using all u h hw pd far

end
end Ericksen.Plane.CylinderModes
