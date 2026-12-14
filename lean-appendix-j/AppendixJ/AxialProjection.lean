import AppendixJ.AxialApply
import AppendixJ.PlusBinary

/-! The comparison is made with the translated coframe, after spatial
differentiation. Only the seven pivots and the three cuts may be used
to remove the first variation. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Jet
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

abbrev Graph (s u : ℝ) (a : ℂ) := Reduction (fullSystem s u a) collisionSlots.free

def ambientRow (s u : ℝ) (a : ℂ) (i : Fin 700) :=
  translated a (ambient (ascending s u) i)

def pivots (s u : ℝ) (a : ℂ) : Ideal (Poly 17) :=
  Pivot.cuts ⊔ Ideal.span (Set.range (Pivot.raw s u a ∘ Plus.seven))

variable {s u : ℝ} {a : ℂ}

theorem ambient_mem (i : Fin 700) : ambientRow s u a i ∈ fullSystem s u a :=
  (show Ideal.span (Set.range (ambientRow s u a)) ≤ fullSystem s u a from le_sup_left)
    (Ideal.subset_span (Set.mem_range_self i))

theorem pivots_le : pivots s u a ≤ fullSystem s u a := by
  refine sup_le le_sup_right (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact Plus.full_le s u a (Pivot.raw_mem s u a (Plus.seven i))

variable (G : Graph s u a)

def pull (r : Source) (p : Poly 17) : Q :=
  C (r.scale.read a 0) * bind₁ (G.graph 3) p

/-- Individual comparison, without a quartic membership or isolation
assumption. The residual polynomial is chosen before substitution. -/
def Entry (i : Fin 21) : Prop :=
  ∃ p ∈ vars 17^2, ambientRow s u a (source i).index - p ∈ pivots s u a ∧
    RowValues a (pull G (source i) p) (source i)

def Comparison (s u : ℝ) (a : ℂ) : Prop :=
  ∃ H : Graph s u a, H.tangent = Pivot.tangent s u a ∧ ∀ i, Entry H i

theorem pull_mem (r : Source) {p : Poly 17} (hi : p ∈ vars 17^2)
    (eq : ambientRow s u a r.index - p ∈ pivots s u a) :
    pull G r p ∈ G.jet 3 ∧ pull G r p ∈ vars 7^2 := by
  have hp : p ∈ fullSystem s u a := by
    simpa using (fullSystem s u a).sub_mem (ambient_mem r.index) (pivots_le eq)
  refine ⟨(G.jet 3).mul_mem_left _ (G.generator 3 hp hi),Ideal.mul_mem_left _ _ ?_⟩
  have hv : ∀ i : Fin 7, (X i : Q) ∈ vars 7 :=
    fun i => Ideal.subset_span (Set.mem_range_self i)
  have center := G.graph_centered hv 3
  simp only [aeval_X_left,AlgHom.id_apply] at center
  rw [← aeval_eq_bind₁]
  exact order_eval center hi

theorem realize {i : Fin 21} (h : Entry G i) : Realized (G.jet 3) a (source i) := by
  obtain ⟨p,hi,eq,v⟩ := h
  have mem := pull_mem G (source i) hi eq
  exact ⟨_,mem.1,mem.2,v⟩

end
end Ericksen.AppendixJ.Axial
