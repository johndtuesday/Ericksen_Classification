import Ericksen.PhysicalCartesianWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Select the value or one of the three directional entries of a jet level. -/
def jetSlot (a : Option (Fin 3)) : MaterialJet F →L[ℝ] F :=
  match a with
  | none => ContinuousLinearMap.fst ℝ _ _
  | some n => (ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The corresponding word extends only when the slot selects a derivative. -/
def slotWord (a : Option (Fin 3)) (w : List (Fin 3)) := a.elim w (fun i => i::w)

/-- A continuous linear jet projection is compatible with adding another derivative,
including the lower-order entries duplicated in the measured jet. -/
theorem extend_word_projection (D : Fin 3 → E → E) (T : E → F) (π : F →L[ℝ] ℝ)
    (f : E → ℝ) (w : List (Fin 3)) (eq : ∀ x,π (T x)=cartWord D f w x)
    (reg : ∀ x,DifferentiableAt ℝ T x) (a : Option (Fin 3)) (x : E) :
    (π.comp (jetSlot a)) (extendJet D T x)=cartWord D f (slotWord a w) x := by
  cases a with
  | none => exact eq x
  | some n =>
    have same : π ∘ T=cartWord D f w := funext eq
    change π (fderiv ℝ T x (D n x))=fderiv ℝ (cartWord D f w) x (D n x)
    rw [←same,fderiv_comp _ π.differentiableAt (reg x),π.fderiv]; rfl

/-- A jet vanishes if its value and each directional component vanish. -/
theorem jet_zero_of_slots (j : MaterialJet F) (h : ∀ a,jetSlot a j=0) : j=0 :=
  Prod.ext (h none) (funext fun a => h (some a))

/-- One scalar probe of a nested third jet, allowing any of the three levels
to contribute a value or a directional derivative. -/
def wordProbe (a b c : Option (Fin 3)) (i j : Fin 3) : StrainThree →L[ℝ] ℝ :=
  (((componentMap i j).comp (jetSlot c)).comp (jetSlot b)).comp (jetSlot a)

/-- On the full ambient state space a scalar Cartesian word of order through
three is the matching linear projection of the archived jet. -/
theorem word_probe_value (d : V) (G : ℝ) (a b c : Option (Fin 3)) (i j : Fin 3) (x) :
    wordProbe a b c i j (readCartesianState d G x)=markedWord d G (slotWord a (slotWord b (slotWord c []))) i j x := by
  let D := materialRate d
  let T := fixedStrain d
  let f := fun Y => T Y i j
  let π := componentMap i j
  have one := extend_word_projection D T π f [] (fun _ => rfl) (fun y => (fixed_strain_analytic d y).differentiableAt) c
  have two := extend_word_projection D (strainFirst d) (π.comp (jetSlot c)) f (slotWord c []) one
    (fun y => (lower_strain_analytic d y).1.differentiableAt) b
  exact extend_word_projection D (strainSecond d) ((π.comp (jetSlot c)).comp (jetSlot b)) f _ two
    (fun y => (lower_strain_analytic d y).2.differentiableAt) a (materialInitial G x)

/-- First variation of an individual ordered Cartesian strain reading. -/
def wordVariation (d : V) (G : ℝ) (o v : AugmentedIndex → ℝ) (w : List (Fin 3)) (i j : Fin 3) :=
  fderiv ℝ (markedWord d G w i j) o v

/-- On the ideal tangent each word through third order reads exactly the
corresponding linear projection of the full tangent jet. -/
theorem word_probe_variation (d : V) (G H k l : ℝ) (o) (u : idealTangent (actualLocus d G H k l) o)
    (a b c : Option (Fin 3)) (i j : Fin 3) :
    wordProbe a b c i j (tangentStrainJet d G H k l o u)=wordVariation d G o u.val (slotWord a (slotWord b (slotWord c []))) i j := by
  let π := wordProbe a b c i j
  have eq : π ∘ readCartesianState d G=markedWord d G (slotWord a (slotWord b (slotWord c []))) i j := funext (word_probe_value d G a b c i j)
  unfold wordVariation; rw [←eq,fderiv_comp _ π.differentiableAt (read_cartesian_analytic ..).differentiableAt,π.fderiv]; rfl

/-- All the scalar word probes together determine every entry of a third jet. -/
theorem third_jet_zero_of_probes (J : StrainThree) (h : ∀ a b c i j,wordProbe a b c i j J=0) : J=0 := by
  apply jet_zero_of_slots; intro a
  apply jet_zero_of_slots; intro b
  apply jet_zero_of_slots; intro c
  funext i j; exact h a b c i j

/-- The measured Cartesian zero-order and first-order words vanish when the
full first jet is zero. This is a statement about the physical tangent image. -/
theorem word_variations_of_first_zero (d : V) (G H k l : ℝ) (o) (u : idealTangent (actualLocus d G H k l) o)
    (first : (tangentStrainJet d G H k l o u).1.1=0) (i j a : Fin 3) :
    wordVariation d G o u.val [] i j=0 ∧ wordVariation d G o u.val [a] i j=0 := by
  let h := word_probe_variation d G H k l o u
  exact ⟨(h none none none i j).symm.trans (congrArg (fun J : StrainOne => J.1 i j) first),
    (h none none (some a) i j).symm.trans (congrArg (fun J : StrainOne => J.2 a i j) first)⟩

end
end Ericksen.Plane.CylinderModes
