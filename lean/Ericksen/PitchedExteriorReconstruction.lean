import Ericksen.PitchedPhysicalReadback
import Ericksen.PitchedTangentWeights
import Ericksen.PitchSpectralAndWorkRates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian ScrewExterior AmbientGerm

/-- Data required of a pitch-extended stable chart on an actual screw tail.
Finite state coordinates, radial trapping, whole-line uniform capture and
both physical differential equations are required. Cartesian strain must be
read from the state on a full posed germ at arbitrarily large source radii. -/
def pitchedStableReadback {d : V} {f : BasedFrame d} {s t : Generator 0} {q : V}
    {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive) : Prop :=
  ∃ (n k l : ℕ) (z : ℝ → ℝ → Fin n → ℝ)
    (R Z : (Fin n → ℝ) → (Fin n → ℝ))
    (F : (Fin k → ℝ) × (Fin l → ℝ) → (Fin n → ℝ))
    (Q : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)),
    trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)) ∧
    uniformRadialLimit univ z 0 ∧
    (∀ᶠ r in atTop,∀ j : ℝ,HasDerivAt (z j) (r⁻¹ • R (z j r)) r) ∧
    axialBandEquation univ z Z ∧ ContDiffAt ℝ 1 Z 0 ∧ Z 0=0 ∧
    ∀ B : ℝ, ∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧
      ∃ (g : Motion) (p : V) (w : ℝ) (label : V → ℝ) (G : ℝ → ℝ → (Fin n → ℝ) → Mat),
        0<p 0 ∧ B<p 0 ∧ g.act (F3.source p)=h.chart.base.coords ∧
        s.spin=w • g.Q.mulVec (basisVector 2) ∧
        ∀ᶠ v in 𝓝 p,pullMetric (placed h.chart) (g.act (F3.source v))=
          G (v 0) (v 1) (z (label v) (v 0))

/-- On one actual tail, the stable chart and full Cartesian observation
force exact physical stationarity on one of its representatives. -/
theorem pitched_stable_readback_patch {d : V} {f : BasedFrame d} {s t : Generator 0} {q : V}
    {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive)
    (data : pitchedStableReadback A) :
    ∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧
      ∀ᶠ x in 𝓝 h.chart.base.coords,∀ i j : Fin 3,i≤j →
        fderiv ℝ (fun y=>pullMetric (placed h.chart) y i j) x s.spin=0 := by
  obtain ⟨n,k,l,z,R,Z,F,Q,lift,lim,rad,ax,reg,zero,read⟩ := data
  obtain ⟨a,b,tail⟩ := whole_line_stationary_exterior Q lift lim rad ax reg zero
  obtain ⟨B,cut⟩ := eventually_atTop.mp tail
  obtain ⟨u,h,wit,g,p,w,label,G,pos,far,mark,spin,law⟩ := read B
  exact ⟨u,h,wit,spin ▸ pitched_readback_six_entries cut h.chart g p pos far mark w label G law⟩

/-- Remaining physical construction on the calibrated exterior, retaining
both genuine pitches, the common spectral label, uniform jets and eigenframe. -/
def physicalPitchedReconstruction : Prop :=
  ∀ {d : V} (f : BasedFrame d), (∀ i,0<d i) → Function.Injective d → DimensionBound d →
    ∀ (s t : Generator 0),s.spin≠0 → t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t → forwardMatch f s t →
    ∀ {q : V} (m : PhysicalMeridian t q f.point),t.rotation (t.field q)=0 →
    ∀ (A : PhysicalScrewTail f s t m m.positive) (j : Fin 3),
      let k := forceSlope (placed f.chart) s f.chart.base.coords
      let P := screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j
      forceSlope (inverseCoord f.chart) t f.point= -(d j*k) →
      UniformPhysicalScrewJets A P → Nonempty (ExteriorMaterialEigenframe d A.gramMap P) →
      pitchedStableReadback A

/-- Constructing the archived chart data from the actual physical tail
would discharge the previous checkpoint's exact Cartesian patch obligation. -/
theorem pitched_reconstruction_yields_patch (build : physicalPitchedReconstruction) : pitchedTailPatch := by
  intro d f pos inj bound s t ss ts ps pt push q m axis A j k P pressure jets frame
  exact pitched_stable_readback_patch A (build f pos inj bound s t ss ts ps pt push m axis A j pressure jets frame)

/-- A stable readback on one actual tail yields the logarithmic cylinder
at its original physical mark, with the signed material axis fixed. -/
theorem cylinder_of_pitched_stable_readback {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t)
    {q : V} {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive)
    (data : pitchedStableReadback A) : Nonempty (MarkedCylinder f.chart) := by
  obtain ⟨u,h,wit,stat⟩ := pitched_stable_readback_patch A data
  exact (cylinder_iff_exterior_six_entries f pos inj s t ss push A u h wit).mpr stat

end
end Ericksen.Plane.CylinderModes
