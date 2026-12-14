import Ericksen.PitchedCartesianDecoder
import Ericksen.FixedTriadWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- Scalar projections of the Cartesian third jet equal the normalized
directional words for arbitrary material frame data. -/
theorem material_word_probe (d : V) (a b c : Option (Fin 3)) (i j : Fin 3) (X : MaterialFrameData) :
    wordProbe a b c i j (cartesianStrainJet d X)=
      cartWord (materialRate d) (fun Y=>fixedStrain d Y i j) (slotWord a (slotWord b (slotWord c []))) X := by
  let D := materialRate d
  let T := fixedStrain d
  let f := fun Y => T Y i j
  let π := componentMap i j
  have one := extend_word_projection D T π f [] (fun _ => rfl) (fun y => (fixed_strain_analytic d y).differentiableAt) c
  have two := extend_word_projection D (strainFirst d) (π.comp (jetSlot c)) f (slotWord c []) one
    (fun y => (lower_strain_analytic d y).1.differentiableAt) b
  exact extend_word_projection D (strainSecond d) ((π.comp (jetSlot c)).comp (jetSlot b)) f _ two
    (fun y => (lower_strain_analytic d y).2.differentiableAt) a X

/-- The physical word on the manuscript's screw representative equals the
corresponding entry of the finite third jet read by the corrected decoder. -/
theorem physical_screw_jet_probe {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {q : V}
    (axis : s.rotation (s.field q)=0) {r : ℝ} (pr : 0<r) (rad : orbitRadiusSq s q f.chart.base.coords=r^2)
    (a b c : Option (Fin 3)) (i j : Fin 3) :
    wordProbe a b c i j (screwCartesianJet d (dot s.spin s.spin) 1 (screwStateMark f s t r))=
      physicalScrewWord f s r (slotWord a (slotWord b (slotWord c []))) i j := by
  have init := screw_material_initial_at_mark f pos inj s t ss push pr
  rw [physical_material_orientation f pos inj pr] at init
  rw [screwCartesianJet,material_word_probe,←init]
  exact fixed_triad_word_original f pr pos inj _ ((gram_unit_matrix _).mpr (physical_screw_basis_proper s ss axis pr rad).1) _ i j

/-- The archived uniform physical estimates on a target exterior control
every probe of its actual representatives' corrected third jets, with a
single cutoff for all probes and all representatives. -/
theorem target_exterior_screw_jet_probes {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) {P₀ : Mat} (jets : UniformPhysicalScrewJets A P₀)
    {ε : ℝ} (pe : 0<ε) :
    ∃ B : ℝ,∀ u h,ExteriorWitness f s t m A.sectionMap u h →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      0<δ → B<max (u.val 0) δ → ∀ a b c i j,
      dist (wordProbe a b c i j (screwCartesianJet d (dot s.spin s.spin) 1 (screwStateMark h s t δ)))
        (unitCylinderGramJet P₀ (slotWord a (slotWord b (slotWord c []))) i j)<ε := by
  obtain ⟨B,test⟩ := jets 3 ε pe
  refine ⟨B,?_⟩
  intro u h hw δ pd far a b c i j
  have nonneg : 0≤orbitRadiusSq s A.sourceCenter h.chart.base.coords :=
    (Real.sqrt_pos.mp pd).le
  rw [physical_screw_jet_probe h pos inj s t ss hw.2.1 A.center pd (Real.sq_sqrt nonneg).symm]
  apply test u h hw far
  cases a <;> cases b <;> cases c <;> norm_num [slotWord]

end
end Ericksen.Plane.CylinderModes
