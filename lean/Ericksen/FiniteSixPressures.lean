import Ericksen.FiniteAnalyticChart

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Local unit volume and six independent pressure germs, expressed
directly on a physical placement and its specified inverse. -/
def finiteSixPressures (e : PartialHomeomorph V V) (x : V) : Prop :=
  (∀ᶠ y in 𝓝 x,(chartJac e y).det=1) ∧ ∀ i : Fin 6,∃ p : V→ℝ,
    pressureBalances (strainElastic (finiteSpatialStrain e) (sixTrialEnergy i)) p (e x)

/-- Universal equilibrium on a finite-regularity germ. Each C³ law is
required only on its own open domain containing the marked invariants. -/
def finiteUniversal (e : PartialHomeomorph V V) (x : V) : Prop :=
  (∀ᶠ y in 𝓝 x,(chartJac e y).det=1) ∧ ∀ (Ω : Set Pair) (W : Pair→ℝ),
    IsOpen Ω → tracePair (finiteSpatialStrain e (e x))∈Ω → ContDiffOn ℝ 3 W Ω →
    ∃ p : V→ℝ,pressureBalances (strainElastic (finiteSpatialStrain e) W) p (e x)

/-- Universal equilibrium supplies the six actual trial pressures,
independently of any regularity theorem. -/
theorem finite_universal_gives_six {e : PartialHomeomorph V V} {x : V}
    (h : finiteUniversal e x) : finiteSixPressures e x :=
  ⟨h.1,fun i=>h.2 univ _ isOpen_univ (mem_univ _) ((six_trial_smooth i).of_le (by decide)).contDiffOn⟩

/-- The first constitutive test gives a balancing pressure for B itself.
The factor of two is removed from the stress and from its own pressure. -/
theorem finite_first_pressure {e : PartialHomeomorph V V} {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (tests : finiteSixPressures e x) :
    ∃ p : V→ℝ,pressureBalances (finiteSpatialStrain e) p (e x) := by
  let B:=finiteSpatialStrain e
  obtain ⟨p,bal⟩:=tests.2 0
  have tens : strainElastic B (sixTrialEnergy 0)=fun y=>(2:ℝ) • B y := by
    funext y; simp [strainElastic,six_trial_directional,sixTrialWeights,basisVector]
  change pressureBalances (strainElastic B (sixTrialEnergy 0)) p (e x) at bal
  rw [tens] at bal
  have sm (i j : Fin 3):=finite_strain_two e hx sf (tests.1.self_of_nhds ▸ one_ne_zero) i j
  have reg : ∀ᶠ y in 𝓝 (e x),∀ i j,DifferentiableAt ℝ (fun z=>B z i j) y :=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>((sm i j).eventually (by decide)).mono
      fun _ h=>h.differentiableAt (by decide)
  refine ⟨fun y=>(1/2:ℝ)*p y,?_⟩
  filter_upwards [reg,bal] with y s h
  refine ⟨h.1.const_mul _,fun j=>?_⟩
  have row:=h.2 j
  rw [constant_stress_force 2 s] at row
  rw [fderiv_const_mul h.1]; change divergence B y j=(1/2:ℝ)*fderiv ℝ p y (basisVector j)
  change 2*divergence B y j=_ at row;linarith

/-- Theorem 9.4 on the original C³ placement, conditional on the
specialized mixed interior theorem. The inverse is only specified as
a topological inverse. Energy domains and individual pressure germs are retained. -/
theorem finite_six_criterion_of_interior (interior : mixedInteriorRegularity) (e : PartialHomeomorph V V)
    {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) :
    finiteUniversal e x ↔ finiteSixPressures e x := by
  refine ⟨finite_universal_gives_six,fun tests=>?_⟩
  obtain ⟨p,bal⟩:=finite_first_pressure hx sf tests
  obtain ⟨c,b,f,g,iso⟩:=finite_chart_from_pressure interior e hx sf tests.1 bal
  obtain ⟨bt,et⟩:=chart_strain_transfer f g
  have m : placed c c.base.coords=e x := by rw [f,b]
  have all := (incompressible_iff_six_trial_pressures c).mpr ⟨iso,fun i=>by rw [et,m];exact tests.2 i⟩
  refine ⟨tests.1,?_⟩
  intro Ω W op value sw
  have atbase : (c.place c.base).coords=e x := m
  obtain ⟨q,N,on,mem,_,h⟩:=all.2 Ω W op (by rwa [bt,atbase]) sw
  refine ⟨q,?_⟩
  rw [← et,←atbase]
  exact Filter.mem_of_superset (on.mem_nhds mem) fun y hy=>(h y hy).2

end
end Ericksen.Variable
