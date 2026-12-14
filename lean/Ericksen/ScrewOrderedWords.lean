import Ericksen.CylinderModalReadings
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Ordered Cartesian derivatives in the drift-free cylindrical ruler, with the screw pitches retained in the initial data. -/
def screwWord (d : V) (G : ℝ) (w : List (Fin 3)) (i j : Fin 3) :=
  cartWord (materialRate d) (fun Y=>fixedStrain d Y i j) w ∘ screwMaterialInitial G 1

/-- Every ordered reading is analytic in the ambient state variables. -/
theorem screw_word_analytic (d : V) (G : ℝ) (w : List (Fin 3)) (i j : Fin 3) (x : E₂₂) :
    AnalyticAt ℝ (screwWord d G w i j) x := by
  apply (cart_word_analytic (fun a=>material_rate_analytic d a _)
    (((componentMap i j).analyticAt _).comp (fixed_strain_analytic d _)) w).comp
  exact (AnalyticAt.pi fun a=>(ContinuousLinearMap.proj (.inl (.inl a)) : E₂₂ →L[ℝ] ℝ).analyticAt x).prod
    (AnalyticAt.pi fun i=>AnalyticAt.pi fun j=>screw_director_entry_analytic G 1 j i x)

/-- Reading any ordered word on a physical germ gives its actual strain derivative times the appropriate power of material radius. -/
theorem screw_word_original {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t) {c : V} (axis : s.rotation (s.field c)=0)
    {r : ℝ} (pr : 0<r) (rad : orbitRadiusSq s c f.chart.base.coords=r^2) (w : List (Fin 3)) (i j : Fin 3) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    screwWord d (dot s.spin s.spin) w i j (screwStateMark f s t r)=
      r^w.length*rulerWord D (fun y=>sourceGram f D y i j) w f.chart.base.coords := by
  intro D
  have init := screw_material_initial_at_mark f pos inj s t ss push pr
  rw [physical_material_orientation f pos inj pr] at init
  unfold screwWord; rw [Function.comp_apply,←init]
  exact fixed_triad_word_original f pr pos inj D (physical_screw_orthonormal s ss axis pr rad).1 w i j

/-- All normalized jet probes of order at most three coincide with their ordered word, throughout the ambient state space. -/
theorem screw_jet_word (d : V) (G : ℝ) (a b c : Option (Fin 3)) (i j : Fin 3) (x : E₂₂) :
    wordProbe a b c i j (screwCartesianJet d G 1 x)=screwWord d G (slotWord a (slotWord b (slotWord c []))) i j x :=
  material_word_probe .. 

/-- The screw rotation rotates each slot in the drift-free ruler exactly as a pure rotation does. -/
theorem screw_rotation_word_slot {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s : Generator 0) (ss : s.spin≠0) {r : ℝ} (pr : 0<r) (i : Fin 3) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    s.rotation (D i)=(-Real.sqrt (dot s.spin s.spin)*slotSign i) • D (rotatedIndex i) := by
  intro D
  let a : Generator 0 := {s with translation:=s.translation-screwAxialDrift s}
  have Gne : dot s.spin s.spin≠0 := fun eq=>ss (dotProduct_self_eq_zero.mp eq)
  have pure : dot a.spin a.translation=0 := by
    change dotProduct s.spin (s.translation-(_/_) • s.spin)=0
    rw [dotProduct_sub,dotProduct_smul]; change _-(_/_)*dot s.spin s.spin=0
    rw [div_mul_cancel₀ _ Gne]; exact sub_self _
  have field (x) : a.field x=s.field x-screwAxialDrift s := by
    simp [a,Generator.field]; abel
  have spin : a.spin=s.spin := rfl
  have rot : a.rotation=s.rotation := rfl
  have dirs : physicalDirections f a r=D := by
    ext i j; fin_cases i <;> simp [physicalDirections,sourceMeridianDirection,D,screwBasis,
      screwTangentialVelocity,field,physical_material_orientation f pos inj pr,spin,rot]
  simpa only [←dirs] using rotation_in_word_slots f a pr.ne' ss pure i

end
end Ericksen.Plane.CylinderModes
