import Ericksen.ExteriorMaterialEigenframe
import Ericksen.LocalScrewAngularCalibration
import Ericksen.ExteriorScrewJetReadings
import Ericksen.CylinderFixedGramJets
import Mathlib.Data.Set.Finite.List

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- On the actual exterior a single cutoff controls every tensor entry and
every Cartesian derivative through the prescribed order, in the measured
radial, tangential and axial triad. Either physical radius can cross it. -/
def UniformPhysicalScrewJets {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius}
    (A : PhysicalScrewTail g s t m base) (P : Mat) : Prop :=
  ∀ (N : ℕ) (ε : ℝ),0<ε → ∃ B : ℝ,∀ u h,ExteriorWitness g s t m A.sectionMap u h →
    let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
    B<max (u.val 0) δ → ∀ w : List (Fin 3),w.length≤N → ∀ i j,
      dist (physicalScrewWord h s δ w i j) (unitCylinderGramJet P w i j)<ε

/-- A uniform limit of the measured material tensor on a physical screw
section determines the uniform limits of all of its normalized Cartesian jets. -/
theorem screw_tensor_controls_all_jets {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    (pos : ∀ i,0<d i) (ss : s.spin≠0) (ts : t.spin≠0) (axis : t.rotation (t.field q)=0)
    (hr : 0≤r) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) {P : Mat}
    (uniform : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → dist (A.gramMap u) P<ε) :
    UniformPhysicalScrewJets A P := by
  intro N ε ep
  let good (b : ℝ) (w : List (Fin 3)) (i j : Fin 3) :=
    ∀ u h,ExteriorWitness g s t m A.sectionMap u h →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      b<max (u.val 0) δ → dist (physicalScrewWord h s δ w i j) (unitCylinderGramJet P w i j)<ε
  have each (w : List (Fin 3)) (i j : Fin 3) : ∀ᶠ b : ℝ in atTop,good b w i j := by
    obtain ⟨T,S,law⟩ := uniform_screw_word_of_cylinder_readback A pos ss ts axis hr eligible uniform w i j
      (fun C=>unitCylinderGramJet C w i j) (fun m c unit=>by
        simpa only [physicalScrewWord,one_pow,one_mul,screwTangentialVelocity,screwAxialDrift,m.sourcePure,
          zero_div,zero_smul,sub_zero,inv_one,one_smul] using cylinder_fixed_cartesian_words m c unit w i j) ε ep
    filter_upwards [eventually_ge_atTop (max T S)] with b hb
    intro u h mem δ beyond
    apply law u h mem
    rcases lt_max_iff.mp beyond with high|high
    · exact Or.inl ((le_max_left T S).trans hb |>.trans_lt high)
    · exact Or.inr ((le_max_right T S).trans hb |>.trans_lt high)
  have all : ∀ᶠ b : ℝ in atTop,∀ w : List (Fin 3),w.length≤N → ∀ i j,good b w i j :=
    (eventually_all_finite (List.finite_length_le (Fin 3) N)).2 fun w _=>
      eventually_all.2 fun i=>eventually_all.2 fun j=>each w i j
  obtain ⟨B,hB⟩ := all.exists
  exact ⟨B,fun u h mem beyond w len i j=>hB w len i j u h mem beyond⟩

/-- For the exterior issuing from an actual matched angular germ there is a
single calibrated cylinder block for all finite Cartesian jet orders, all
axial labels, and all physical representatives, at zero or nonzero pressure.
On that same section the positive projections select a proper principal frame. -/
theorem physical_exterior_uniform_jets {d : V} {r : ℝ} (g : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) :
    let k := forceSlope (placed g.chart) s g.chart.base.coords
    let l := forceSlope (inverseCoord g.chart) t g.point
    ∃ (A : PhysicalScrewTail g s t m base) (j : Fin 3),l= -(d j*k) ∧
      UniformPhysicalScrewJets A (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j) ∧
      Nonempty (ExteriorMaterialEigenframe d A.gramMap (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j)) := by
  intro k l
  obtain ⟨A,j,rate,cv⟩ := physical_exterior_uniform_tensor g pos inj s t ss ts m axis push hr base eligible
  exact ⟨A,j,rate,screw_tensor_controls_all_jets A pos ss ts axis hr eligible cv,
    signed_frame_from_uniform_tensor A.gramMap _ inj (screw_tail_spectral_orbit A pos inj ss ts axis) cv⟩

/-- Starting at any original angular mark, one may start the based exterior
within any prescribed material neighborhood on this same chart. Its uniform
jet limit uses the two pressure readings at the original mark. -/
theorem local_angular_uniform_jets {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0)
    (eligible : DimensionBound d ∨ forceSlope (placed f.chart) s f.chart.base.coords=0 ∨
      forceSlope (inverseCoord f.chart) t f.point=0)
    (ss : s.spin≠0) (push : forwardMatch f s t) (U : Set V) (near : U∈𝓝 f.chart.base.coords) :
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    ∃ (x : V) (hx : x∈f.chart.source) (g : BasedFrame d),x∈U ∧ g.chart=f.chart.rebase x hx ∧ g.axes=f.axes ∧
      ∃ (q : V) (m : PhysicalMeridian t q g.point) (A : PhysicalScrewTail g s t m m.positive) (j : Fin 3),
        t.rotation (t.field q)=0 ∧ l= -(d j*k) ∧
        UniformPhysicalScrewJets A (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j) ∧
        Nonempty (ExteriorMaterialEigenframe d A.gramMap (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j)) := by
  intro k l
  have admissible : DimensionBound d ∨ k=0 :=
    eligible.imp_right fun z=>z.elim id (local_screw_zero_slopes_iff f pos inj s t ss push).mpr
  have ts := (matched_spin_zero_iff f pos inj s t push).not.mp ss
  obtain ⟨q,axis,_,_⟩ := angular_speed_profile t ts
  obtain ⟨x,hx,g,inU,chart,axes,motion,off,plus,minus⟩ := matched_angular_rebase_within f s t push ts q U near
  obtain ⟨m⟩ := physical_meridian_exists t q g.point ts off
  obtain ⟨A,j,rate,jets⟩ := physical_exterior_uniform_jets g pos inj s t ss ts m axis motion (le_refl 0) m.positive (plus ▸ admissible)
  rw [plus,minus] at rate
  rw [plus] at jets
  exact ⟨x,hx,g,inU,chart,axes,q,m,A,j,axis,rate,jets⟩

end
end Ericksen.Plane.CylinderModes
