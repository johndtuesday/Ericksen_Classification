import AppendixJ.QuadSix

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℝ} {a : ℂ}

/-- Use only the actual six homogeneous quadratic parts. The Taylor
error is discarded before taking the ideal. -/
def secondIdeal (s u : ℝ) (a : ℂ) : Ideal (Poly 7) :=
  Ideal.span {g | ∃ i : Fin 214, (i = 156 ∨ i ∈ Set.range five) ∧
    agrees (tangent s u a) (corrected s u a 0 i) 2 g}

theorem belongs {i : Fin 214} {g : Poly 7}
    (hi : i = 156 ∨ i ∈ Set.range five)
    (h : agrees (tangent s u a) (corrected s u a 0 i) 2 g) :
    g ∈ secondIdeal s u a :=
  Ideal.subset_span ⟨i,hi,h⟩

theorem into_jet (G : Reduction (shortSystem s u a) collisionSlots.free)
    (gt : G.tangent = tangent s u a) : secondIdeal s u a ≤ G.jet 1 := by
  apply Ideal.span_le.mpr
  rintro g ⟨i,_,h⟩
  apply G.discard 1 (G.generator 1 (corrected_mem _ _ _ _ _) h.1)
  rw [graph_one,gt]
  exact h.2.2

/-- No quadratic row data are assumed here. The first square lies in
the homogeneous ideal. The other relations hold after adjoining z₁₃. -/
theorem relations (c : Chart s u a) :
    X 5^2 ∈ secondIdeal s u a ∧
    ∀ I : Ideal (Poly 7), secondIdeal s u a ≤ I → X 5 ∈ I →
      X 1^2 ∈ I ∧ W^2 ∈ I ∧ W*X 4 ∈ I ∧ W*X 6 ∈ I := by
  refine ⟨cancel _ (factors_ne c).1 (belongs (Or.inl rfl) (row156 c)),?_⟩
  intro I inc hx
  apply middle_columns c
  intro i
  obtain ⟨g,b,d⟩ := entries c i
  exact remove ((Ideal.span_singleton_le_iff_mem _).mpr hx) (inc (belongs (Or.inr (Set.mem_range_self i)) b)) d
    (multiples_ne c.nz i)

/-- Every prime containing the six initial forms contains the three
readings z₁₃, z₆, and z₇ + z₁₁. -/
theorem restrictions (c : Chart s u a) {I : Ideal (Poly 7)} [hi : I.IsPrime]
    (inc : secondIdeal s u a ≤ I) : X 5 ∈ I ∧ X 1 ∈ I ∧ W ∈ I := by
  have r := relations c
  have hx := hi.mem_of_pow_mem 2 (inc r.1)
  obtain ⟨hy,hw,_⟩ := r.2 I inc hx
  exact ⟨hx,hi.mem_of_pow_mem 2 hy,hi.mem_of_pow_mem 2 hw⟩


theorem square_lift {I : Ideal (Poly 7)} {x y : Poly 7} (hx : x^2 ∈ I)
    (hy : y ∈ I ⊔ Ideal.span {x}) : y^2 ∈ I := by
  obtain ⟨b,hb,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hu
  rw [show (b+x*d)^2 = (b+2*x*d)*b + d^2*x^2 by ring]
  exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ hx)

theorem fourth (c : Chart s u a) : X 1^4 ∈ secondIdeal s u a ∧ W^4 ∈ secondIdeal s u a := by
  have r := relations c
  obtain ⟨y,w,_⟩ := r.2 (secondIdeal s u a ⊔ Ideal.span {X 5}) le_sup_left
    (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  rw [show 4 = 2*2 by decide,pow_mul,pow_mul]
  exact ⟨square_lift r.1 y,square_lift r.1 w⟩

end
end Ericksen.AppendixJ.Quadratic
