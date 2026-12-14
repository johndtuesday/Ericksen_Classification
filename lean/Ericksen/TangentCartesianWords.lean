import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence
import Ericksen.CartesianWordProjections

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- At a stationary meridian field, the linearized word with a prepended
meridian letter is the word variation after the operator minus its radial weight. -/
theorem tangent_word_meridian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o) (b : Fin 2)
    (fixed : stateField d G b o=0) (w : List (Fin 3)) (i j : Fin 3) :
    let L := physicalOperator pos inj G H k l o b fixed
    wordVariation d G o u.val (meridianAxis b::w) i j=
      wordVariation d G o (L u).val w i j-(if b=0 then (w.length:ℝ) else 0)*wordVariation d G o u.val w i j := by
  intro L
  let f := markedWord d G w i j
  let g := markedWord d G (meridianAxis b::w) i j
  let c : ℝ := if b=0 then w.length else 0
  have af := marked_word_analytic d G w i j o
  have ag := marked_word_analytic d G (meridianAxis b::w) i j o
  have av := state_field_analytic d G b o
  have eq : lieReading f (stateField d G b) =ᶠ[𝓝[actualLocus d G H k l] o] fun x => c*f x+g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_word_meridian pos inj hx w i j b
  have z := scalar_tangent_identity u.property (lieReading_analytic af av) ((analyticAt_const.mul af).add ag) eq
  change fderiv ℝ (lieReading f (stateField d G b)) o u.val=fderiv ℝ (fun x => c*f x+g x) o u.val at z
  rw [fixed_lie_derivative af av.differentiableAt fixed,((af.differentiableAt.hasFDerivAt.const_mul c).add ag.differentiableAt.hasFDerivAt).fderiv] at z
  change wordVariation d G o (L u).val w i j=c*wordVariation d G o u.val w i j+wordVariation d G o u.val (meridianAxis b::w) i j at z
  change _=_-c*_; linarith

/-- Angular differentiation of any word in the tangent jet rotates its slots.
The identity holds on the whole ideal tangent without stationarity assumptions. -/
theorem tangent_word_angular {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (actualLocus d G H k l) o) (w : List (Fin 3)) (i j : Fin 3) :
    wordVariation d G o u.val (1::w) i j=turnWord w i j (wordVariation d G o u.val) := by
  have af := marked_word_analytic d G
  have eq : markedWord d G (1::w) i j =ᶠ[𝓝[actualLocus d G H k l] o]
      fun x => turnWord w i j (fun v a b => markedWord d G v a b x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_word_angular pos inj hx w i j
  exact (scalar_tangent_identity u.property (af ..) (turn_word_analytic w i j (fun v a b => af v a b o)) eq).trans
    (turn_word_derivative w i j (fun v a b => (af v a b o).differentiableAt) u.val)

/-- If every same-order entry vanishes, all of its infinitesimal rotation terms vanish. -/
theorem turn_zero_of_grade (w : List (Fin 3)) (i j : Fin 3) (F : List (Fin 3) → Fin 3 → Fin 3 → ℝ)
    (zero : ∀ v,v.length=w.length → ∀ k l,F v k l=0) : turnWord w i j F=0 := by
  have eq := turn_word_congr w i j (F:=F) (H:=fun v a b => 0*F v a b) (fun v h a b => by simp [zero v h a b])
  rw [eq,turn_word_scale,zero_mul]

/-- Under invariance of the observation kernel, vanishing propagates from
order zero to all finite Cartesian derivatives, including angular derivatives. -/
theorem invisible_cartesian_words_of_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (stable : ∀ (u : idealTangent (actualLocus d G H k l) o),observedDifferential d G H k l o u=0 →
      ∀ n (fixed : stateField d G n o=0),observedDifferential d G H k l o (physicalOperator pos inj G H k l o n fixed u)=0)
    (w : List (Fin 3)) (u : idealTangent (actualLocus d G H k l) o) (zero : observedDifferential d G H k l o u=0)
    (i j : Fin 3) : wordVariation d G o u.val w i j=0 := by
  let V := observedDifferential d G H k l o
  have all (n : ℕ) : ∀ w : List (Fin 3),w.length=n → ∀ u,V u=0 → ∀ i j,wordVariation d G o u.val w i j=0 := by
    induction n with
    | zero =>
      intro w grade v hz i j
      have flat := (tangent_jet_samples pos inj G H k l o v).symm.trans hz
      have first := invisible_first_cartesian_jet pos inj mem block mix rf zf ⟨v,rfl⟩ flat
      rw [List.length_eq_zero_iff.mp grade]
      exact (word_variations_of_first_zero d G H k l o v first i j 0).1
    | succ n ih =>
      intro w grade v hz i j
      cases w with
      | nil => simp at grade
      | cons k w =>
        have len : w.length=n := Nat.succ.inj grade
        have step (m : Fin 2) (fixed : stateField d G m o=0) : wordVariation d G o v.val (meridianAxis m::w) i j=0 := by
          rw [tangent_word_meridian pos inj v m fixed,ih w len _ (stable v hz m fixed),ih w len v hz,mul_zero,sub_zero]
        fin_cases k
        · exact step 0 rf
        · change wordVariation d G o v.val (1::w) i j=0
          rw [tangent_word_angular pos inj v w i j]
          exact turn_zero_of_grade w i j _ fun q h k l => ih q (h.trans len) v hz k l
        · exact step 1 zf
  exact all w.length w rfl u zero i j

/-- Once the joint observation kernel is invariant under both meridian
linearizations, the five samples detect the full physical ideal tangent. -/
theorem five_readings_faithful_of_invariant {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (stable : ∀ (u : idealTangent (actualLocus d G H k l) o),observedDifferential d G H k l o u=0 →
      ∀ n (fixed : stateField d G n o=0),observedDifferential d G H k l o (physicalOperator pos inj G H k l o n fixed u)=0) :
    Function.Injective (observedDifferential d G H k l o) := by
  apply (injective_iff_map_eq_zero _).2
  intro u flat
  apply tangent_strain_faithful pos inj mem
  rw [map_zero]
  apply third_jet_zero_of_probes
  intro a b c i j
  rw [word_probe_variation]
  exact invisible_cartesian_words_of_invariant pos inj mem block mix rf zf stable _ u flat i j

end
end Ericksen.Plane.CylinderModes
