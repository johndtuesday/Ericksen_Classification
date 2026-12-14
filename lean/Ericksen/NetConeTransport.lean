import Ericksen.PhysicalNetTransport
import Mathlib.RingTheory.Nullstellensatz
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Evaluating an arbitrary complex polynomial on a real-parameter family of
complex states intertwines the real directional derivative with the complex
polynomial derivation. No holomorphic extension of the family is required. -/
theorem net_complex_polynomial_chain {n : ℕ} (s : V → Fin n → ℂ) (v : V) (y : V)
    (F : Fin n → MvPolynomial (Fin n) ℂ) (ds : ∀ j, DifferentiableAt ℝ (fun t => s t j) y)
    (eq : ∀ j, fderiv ℝ (fun t => s t j) y v = eval (s y) (F j)) (p : MvPolynomial (Fin n) ℂ) :
    DifferentiableAt ℝ (fun t => eval (s t) p) y ∧
    fderiv ℝ (fun t => eval (s t) p) y v = eval (s y) (mkDerivation ℂ F p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [differentiableAt_const]
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1,by rw [fderiv_add hp.1 hq.1,ContinuousLinearMap.add_apply,hp.2,hq.2]⟩
  | mul_X p j hp =>
    simp only [map_mul,eval_X]
    refine ⟨hp.1.mul (ds j),?_⟩
    rw [fderiv_mul hp.1 (ds j)]
    simp [Derivation.leibniz,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hp.2,eq,
      smul_eq_mul,mul_comm,add_comm]

/-- The generators with complex coefficients obtained from the physical fields. -/
def netComplexField (i : Fin 3) (j : Fin 9) : MvPolynomial (Fin 9) ℂ :=
  MvPolynomial.map Complex.ofRealHom (netEvolutionFields i j)

/-- Complex points supplied by a single real patch and all of its positive weighted dilates. -/
def netScaledImage (U : Set V) (S : V → Vec 9) : Set (Fin 9 → ℂ) :=
  {x | ∃ y ∈ U, ∃ t : ℝ, 0 < t ∧ x = fun j => ((t ^ netStateWeight j * S y j : ℝ) : ℂ)}

/-- The patch-dependent affine algebraic cone, defined by every complex
polynomial that vanishes on the positively rescaled patch. -/
def netPatchCone (U : Set V) (S : V → Vec 9) : Set (Fin 9 → ℂ) :=
  zeroLocus (vanishingIdeal (netScaledImage U S))

/-- Taking the complex Zariski closure preserves precisely the vanishing ideal. -/
theorem net_patch_ideal (U : Set V) (S : V → Vec 9) :
    vanishingIdeal (netPatchCone U S) = vanishingIdeal (netScaledImage U S) :=
  le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)) (le_vanishingIdeal_zeroLocus _)

/-- At fixed scale the rescaled real direction transports the scaled complex
state by exactly the complex polynomial field. -/
theorem net_scaled_coordinate_rate {U : Set V} {S : V → Vec 9} {e : Fin 3 → V → V}
    (h : follows U S e netEvolutionFields) {y : V} (hy : y ∈ U)
    (reg : ∀ j, DifferentiableAt ℝ (fun z => S z j) y) (scale : ℝ) (i : Fin 3) (j : Fin 9) :
    let s := fun z k => ((scale ^ netStateWeight k * S z k : ℝ) : ℂ)
    DifferentiableAt ℝ (fun z => s z j) y ∧
    fderiv ℝ (fun z => s z j) y (scale • e i y) = eval (s y) (netComplexField i j) := by
  intro s
  let a := scale ^ netStateWeight j
  have der := Complex.ofRealCLM.hasFDerivAt.comp y ((reg j).hasFDerivAt.const_mul a)
  refine ⟨der.differentiableAt,?_⟩
  have ev : eval (s y) (netComplexField i j) =
      Complex.ofRealHom (eval (fun k => scale ^ netStateWeight k * S y k) (netEvolutionFields i j)) := by
    rw [netComplexField,MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp ..).symm
  rw [ev,net_evolution_scale]
  change fderiv ℝ (Complex.ofRealCLM ∘ fun z => a * S z j) y _ = _
  rw [der.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul,Complex.ofRealCLM_apply,
    smul_eq_mul]
  change scale • ((a*along (e i) (fun t => S t j) y : ℝ) : ℂ) = _
  rw [h y hy i j]
  simp [readout,a,pow_succ,Complex.real_smul,mul_assoc,mul_left_comm]

/-- The full complex ideal of the patch cone is stable under each determined
field. The open patch supplies the neighborhood needed to differentiate zero. -/
theorem net_patch_ideal_invariant {U : Set V} (op : IsOpen U) {S : V → Vec 9} {e : Fin 3 → V → V}
    (reg : ∀ y ∈ U, ∀ j, DifferentiableAt ℝ (fun z => S z j) y) (h : follows U S e netEvolutionFields)
    (i : Fin 3) {p : MvPolynomial (Fin 9) ℂ} (hp : p ∈ vanishingIdeal (netPatchCone U S)) :
    mkDerivation ℂ (netComplexField i) p ∈ vanishingIdeal (netPatchCone U S) := by
  rw [net_patch_ideal] at hp ⊢
  rintro _ ⟨y,hy,t,ht,rfl⟩
  let s := fun z j => ((t ^ netStateWeight j * S z j : ℝ) : ℂ)
  have rates := net_scaled_coordinate_rate h hy (reg y hy) t i
  have chain := (net_complex_polynomial_chain s (t • e i y) y (netComplexField i)
    (fun j => (rates j).1) (fun j => (rates j).2) p).2
  have vanish : (fun z => eval (s z) p) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (op.mem_nhds hy) fun z hz => hp _ ⟨z,hz,t,ht,rfl⟩
  rw [←chain,vanish.fderiv_eq]
  simp

/-- A finite ordered word of the complex polynomial derivations. -/
def netFieldWord : List (Fin 3) → MvPolynomial (Fin 9) ℂ → MvPolynomial (Fin 9) ℂ
  | [], p => p
  | i :: w, p => mkDerivation ℂ (netComplexField i) (netFieldWord w p)

/-- Every finite ordered derivative of a defining equation vanishes at every
complex point of the cone, including points outside the scaled real image. -/
theorem net_patch_words_vanish {U : Set V} (op : IsOpen U) {S : V → Vec 9} {e : Fin 3 → V → V}
    (reg : ∀ y ∈ U, ∀ j, DifferentiableAt ℝ (fun z => S z j) y) (h : follows U S e netEvolutionFields)
    {p : MvPolynomial (Fin 9) ℂ} (hp : p ∈ vanishingIdeal (netPatchCone U S))
    (w : List (Fin 3)) : netFieldWord w p ∈ vanishingIdeal (netPatchCone U S) := by
  induction w with
  | nil => exact hp
  | cons i w ih => exact net_patch_ideal_invariant op reg h i ih
end
end Ericksen.OneTwist
