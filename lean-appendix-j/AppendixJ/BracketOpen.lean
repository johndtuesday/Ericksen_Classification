import AppendixJ.SliceCotangent
import AppendixJ.ScalarCharts

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 270000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}

variable (G : GenericSlice K Z)

/-- Weight one, also after extending the ground field. -/
def BracketSection (f : P) : Prop :=
  ∀ {L : Type} [Field L] [Algebra ℂ L] (φ : P →ₐ[ℂ] L) (a : L), orbitEval φ a f = a * φ f

theorem bracket_linear (c : Fin 17 → ℂ) (wt : ∀ i, c i ≠ 0 → cylinderWeight i = 1) :
    BracketSection (∑ i, C (c i) * X i : P) := by
  intro L _ _ φ a
  rw [map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c i = 0
  · simp [h]
  rw [map_mul,map_mul,orbit_variable,wt i h,pow_one,
    show orbitEval φ a (C (c i)) = φ (C (c i)) from
      ((orbitEval φ a).commutes _).trans (φ.commutes _).symm]
  ring

theorem BracketSection.rescale {f : P} (h : BracketSection f) (x : Fin 17 → ℂ) (u : ℂˣ) :
    eval (scale cylinderWeight u x) f = (u : ℂ) * eval x f := by
  have e : orbitEval (aeval x) (u : ℂ) = aeval (scale cylinderWeight u x) := by
    ext i
    simp [orbit_variable,scale]
  simpa [e] using h (aeval x) (u : ℂ)

noncomputable def GenericSlice.sectionMap (s : K) : P →+* K :=
  (orbitEval G.φ s⁻¹).toRingHom

noncomputable def GenericSlice.sectionRing (s : K) : Subring K :=
  (G.sectionMap s).range

theorem GenericSlice.section_variable (s : K) (y : ProjectiveReading Z) (n : Fin 17) :
    G.sectionMap s (X n) =
      ((G.φ (X y.q))⁻¹ * s)⁻¹ ^ cylinderWeight n * G.localMap y.q (X n) := by
  change orbitEval G.φ s⁻¹ (X n) =
    _ * orbitEval G.φ (G.φ (X y.q))⁻¹ (X n)
  rw [orbit_variable,orbit_variable,← mul_assoc,← mul_pow,_root_.mul_inv_rev,inv_inv,
    mul_assoc,mul_inv_cancel₀ (G.survives y.slice),mul_one]

theorem GenericSlice.section_regular (s : K) (y : ProjectiveReading Z)
    (unit : ((G.φ (X y.q))⁻¹ * s)⁻¹ ∈ G.ring y.q y.x) :
    G.sectionRing s ≤ G.ring y.q y.x := by
  rintro _ ⟨f,rfl⟩
  let O := G.ring y.q y.x
  induction f using MvPolynomial.induction_on with
  | C c =>
    have e : G.sectionMap s (C c) = G.localMap y.q (C c) :=
      ((orbitEval G.φ s⁻¹).commutes c).trans
        ((orbitEval G.φ (G.φ (X y.q))⁻¹).commutes c).symm
    rw [e]
    exact ((G.regular y.slice).ψ _).property
  | add f g hf hg => rw [map_add]; exact O.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,G.section_variable s y]
    exact O.mul_mem hf (O.mul_mem (O.pow_mem unit _) (((G.regular y.slice).ψ (X i)).property))

/-- Homogenization at q transfers a denominator on the q-slice
to one on the section chart. -/
theorem GenericSlice.section_multiple (s : K) (y : ProjectiveReading Z) (g : P) :
    ∃ n : ℕ, (((G.φ (X y.q))⁻¹ * s)⁻¹)^n * G.localMap y.q g ∈ G.sectionRing s := by
  obtain ⟨n,b,_,hb⟩ := G.clear_denominator y.slice g
  refine ⟨n,b,?_⟩
  rw [_root_.mul_inv_rev,inv_inv]
  exact hb s⁻¹

theorem GenericSlice.section_unit (s : K) (y : ProjectiveReading Z) :
    ((G.φ (X y.q))⁻¹ * s)⁻¹ ∈ G.sectionRing s := by
  refine ⟨X y.q,?_⟩
  change orbitEval G.φ s⁻¹ (X y.q) = _
  rw [orbit_variable,y.slice.weight,pow_one,_root_.mul_inv_rev,inv_inv]

theorem GenericSlice.section_fraction (s : K) (ns : s ≠ 0) (y : ProjectiveReading Z)
    (reg : (G.φ (X y.q))⁻¹ * s ∈ G.ring y.q y.x)
    (a : K) (ha : a ∈ G.ring y.q y.x) :
    ∃ d : G.sectionRing s, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ G.ring y.q y.x ∧
      (d : K) * a ∈ G.sectionRing s := by
  let O := G.ring y.q y.x
  let T := G.sectionRing s
  let v := ((G.φ (X y.q))⁻¹ * s)⁻¹
  have nz : v ≠ 0 := inv_ne_zero (mul_ne_zero (inv_ne_zero (G.survives y.slice)) ns)
  have iv : v⁻¹ ∈ O := by simpa [v] using reg
  obtain ⟨f,g,u,h⟩ := G.local_presentation y.slice ⟨a,ha⟩
  have eq : a * G.localMap y.q g = G.localMap y.q f := congrArg Subtype.val h
  obtain ⟨w,hw⟩ := u.exists_right_inv
  have e : G.localMap y.q g * (w : K) = 1 := congrArg Subtype.val hw
  have ig : (G.localMap y.q g)⁻¹ ∈ O := (inv_eq_of_mul_eq_one_right e).symm ▸ w.property
  obtain ⟨n,hn⟩ := G.section_multiple s y f
  obtain ⟨k,hk⟩ := G.section_multiple s y g
  refine ⟨⟨v^n * (v^k * G.localMap y.q g),T.mul_mem (T.pow_mem (G.section_unit s y) n) hk⟩,
    mul_ne_zero (pow_ne_zero _ nz) (mul_ne_zero (pow_ne_zero _ nz) (left_ne_zero_of_mul_eq_one e)),?_,?_⟩
  · change (v^n * (v^k * G.localMap y.q g))⁻¹ ∈ O
    rw [mul_inv,mul_inv,← inv_pow,← inv_pow]
    exact O.mul_mem (O.pow_mem iv _) (O.mul_mem (O.pow_mem iv _) ig)
  · change v^n * (v^k * G.localMap y.q g) * a ∈ T
    rw [show v^n * (v^k * G.localMap y.q g) * a = v^k * (v^n * G.localMap y.q f) by
      rw [← eq]; ring]
    exact T.mul_mem (T.pow_mem (G.section_unit s y) k) hn

end Ericksen.AppendixJ
