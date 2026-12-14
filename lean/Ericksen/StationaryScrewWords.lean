import Ericksen.ScrewWordMeridian
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)


/-- The tangent value of an ordered cylindrical strain reading. -/
def screwWordVariation (d : V) (G : ℝ) (o x : E₂₂) (w : List (Fin 3)) (i j : Fin 3) : ℝ :=
  fderiv ℝ (screwWord d G w i j) o x

/-- At an axially stationary actual state every Cartesian word with an outer axial derivative vanishes. -/
theorem stationary_screw_word_axial {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (mem : o∈screwLocus d G H k l) (zf : screwStateField d G 1 o=0)
    (w : List (Fin 3)) (i j : Fin 3) : screwWord d G (2::w) i j o=0 := by
  have law := actual_screw_word_meridian pos inj mem w i j 1
  simpa [lieReading,zf,meridianAxis] using law.symm

/-- The axial term from varying the pitch vanishes at an axially stationary pure center, for every tangent direction and at every derivative order. -/
theorem stationary_screw_angular_variation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (mem : v∈actualLocus d G H k l) (zf : screwStateField d G 1 (pureCoreInclusion v)=0)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) (w : List (Fin 3)) (i j : Fin 3) :
    let W := screwWordVariation d G (pureCoreInclusion v) u.val
    W (1::w) i j=turnWord w i j W := by
  have member : pureCoreInclusion v∈screwLocus d G H k l := (pure_core_inclusion_apply v) ▸ pure_state_in_screw_locus mem
  have z := stationary_screw_word_axial pos inj member zf w i j
  simpa only [z,mul_zero,add_zero] using tangent_screw_word_angular pos inj u w i j
/-- At a stationary meridian field, the linearized word with a prepended
meridian letter is the word variation after the operator minus its radial weight. -/
theorem tangent_screw_word_meridian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (screwLocus d G H k l) o) (b : Fin 2)
    (fixed : screwStateField d G b o=0) (w : List (Fin 3)) (i j : Fin 3) :
    let L := pitchedOperator pos inj G H k l o b fixed
    screwWordVariation d G o u.val (meridianAxis b::w) i j=
      screwWordVariation d G o (L u).val w i j-(if b=0 then (w.length:ℝ) else 0)*screwWordVariation d G o u.val w i j := by
  intro L
  let f := screwWord d G w i j
  let g := screwWord d G (meridianAxis b::w) i j
  let c : ℝ := if b=0 then w.length else 0
  have af := screw_word_analytic d G w i j o
  have ag := screw_word_analytic d G (meridianAxis b::w) i j o
  have av := screw_state_field_analytic d G b o
  have eq : lieReading f (screwStateField d G b) =ᶠ[𝓝[screwLocus d G H k l] o] fun x => c*f x+g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_screw_word_meridian pos inj hx w i j b
  have z := scalar_tangent_identity u.property (lieReading_analytic af av) ((analyticAt_const.mul af).add ag) eq
  change fderiv ℝ (lieReading f (screwStateField d G b)) o u.val=fderiv ℝ (fun x => c*f x+g x) o u.val at z
  rw [fixed_lie_derivative af av.differentiableAt fixed,((af.differentiableAt.hasFDerivAt.const_mul c).add ag.differentiableAt.hasFDerivAt).fderiv] at z
  change screwWordVariation d G o (L u).val w i j=c*screwWordVariation d G o u.val w i j+screwWordVariation d G o u.val (meridianAxis b::w) i j at z
  change _=_-c*_; linarith


/-- A probe of the Cartesian third-jet differential is the corresponding word variation, including the repeated lower-order slots. -/
theorem screw_probe_variation (d : V) (G : ℝ) (o x : E₂₂) (a b c : Option (Fin 3)) (i j : Fin 3) :
    wordProbe a b c i j (fderiv ℝ (screwCartesianJet d G 1) o x)=
      screwWordVariation d G o x (slotWord a (slotWord b (slotWord c []))) i j := by
  let π := wordProbe a b c i j
  let J := screwCartesianJet d G 1
  have ar : AnalyticAt ℝ J o := analyticAt_fst.comp (pitched_jet_reading_analytic d G o)
  have eq : π ∘ J=screwWord d G (slotWord a (slotWord b (slotWord c []))) i j := funext (fun x=>screw_jet_word d G a b c i j x)
  have der := congrArg (fun F=>fderiv ℝ F o) eq
  dsimp only at der
  rw [fderiv_comp _ π.differentiableAt ar.differentiableAt,π.fderiv] at der
  exact DFunLike.congr_fun der x

end
end Ericksen.Plane.CylinderModes
