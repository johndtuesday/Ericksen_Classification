import Ericksen.PitchedExteriorTensor

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior

/-- At an actual marked placement the two normalized pitch labels recover
their signed physical values using the same material length unit. -/
theorem screw_pitch_reading_scale {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ} (pr : 0<r) :
    ∀ i : Fin 2,r*screwStateMark f s t r (.inr i)=screwPitchPair s t i := by
  intro i; change r*(_/r)=_; field_simp [pr.ne']

/-- The empty normalized word reads the actual material Gram, and its
calibrated unit-cylinder comparison reads the limiting block itself. -/
theorem screw_empty_word_reading {d : V} (f : BasedFrame d) (s : Generator 0) (r : ℝ) (P₀ : Mat) (i j : Fin 3) :
    physicalScrewWord f s r [] i j=physicalScrewGram f s r i j ∧ unitCylinderGramJet P₀ [] i j=P₀ i j := by
  have one : unitCylinderOrientation 0=1 := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [unitCylinderOrientation,one_apply]
  simp [physicalScrewWord,physicalScrewGram,rulerWord,cartWord,unitCylinderGramJet,unitCylinderGram,one,BlockStress.conjugate]

/-- From the calibrated jet bound, one target-radius cutoff controls every
physical representative, its two signed normalized pitches, and all nine
entries of its corrected tensor. No convergence of the complete state is
used to establish these eleven observable limits. -/
theorem uniform_screw_state_observations {d : V} {f : BasedFrame d} {s t : Generator 0} {r : ℝ}
    {c : V} {m : PhysicalMeridian t c f.point} {base : r<m.radius} (A : PhysicalScrewTail f s t m base)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (ts : t.spin≠0)
    (axis : t.rotation (t.field c)=0) (P₀ : Mat) (cal : UniformPhysicalScrewJets A P₀)
    {ε : ℝ} (pe : 0<ε) :
    ∃ B : ℝ,∀ u h,ExteriorWitness f s t m A.sectionMap u h → B<u.val 0 →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      let x := screwStateMark h s t δ
      let σ := signedRulerVolume (radiusRulers h δ 0).2.2.1
      (∀ a : Fin 2,|x (.inr a)|<ε) ∧
      ∀ i j,dist (screwTensorReading d (dot s.spin s.spin) σ x i j) (P₀ i j)<ε := by
  let p := screwPitchPair s t
  let cap := (|p 0|+|p 1|+1)/ε
  obtain ⟨B,stays⟩ := target_radius_from_source_cap (r:=r) f pos s t ss ts axis A.center m cap
  obtain ⟨D,jet⟩ := cal 0 ε pe
  refine ⟨max B D,fun u h mem far=>?_⟩
  intro δ x σ
  have big : cap<δ := lt_of_not_ge fun le=>(not_le_of_gt ((le_max_left ..).trans_lt far)) (stays u h mem.1 mem.2.1 le)
  have pcap : 0<cap := by dsimp [cap]; positivity
  have pd := pcap.trans big
  have mult := (div_lt_iff₀ pe).mp big
  constructor
  · intro a; change |p a/δ|<ε; rw [abs_div,abs_of_pos pd,div_lt_iff₀ pd]
    have bound : |p a| ≤ |p 0|+|p 1| := by
      fin_cases a
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    rw [mul_comm ε δ]
    exact bound.trans_lt ((lt_add_one _).trans mult)
  · intro i j
    have test := jet u h mem ((le_max_right ..).trans_lt far |>.trans_le (le_max_left _ δ)) [] (by decide) i j
    change dist (physicalScrewWord h s δ [] i j) (unitCylinderGramJet P₀ [] i j)<ε at test
    rw [(screw_empty_word_reading h s δ P₀ i j).1,(screw_empty_word_reading h s δ P₀ i j).2] at test
    exact (screw_tensor_reading_at_mark h s t pd pos inj ss mem.2.1).symm ▸ test

end
end Ericksen.Plane.CylinderModes
