import AppendixJ.PivotReduction

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000

variable {s u : ℝ} {a : ℂ}
local notation "F" => collisionSlots.free

/-- A proposed quadratic correction is checked on just the selected
rows. Other rows can and do have quadratic residuals. -/
structure Approx (s u : ℝ) (a : ℂ) (Z : Fin 17 → Poly 7) : Prop where
  free : Z ∘ F = X
  close : ∀ i, Z i - tangent s u a i ∈ Section.vars 7^2
  at0 : Z 0 = 0
  at1 : Z 1 = 0
  at4 : Z 4 = 0
  residual : ∀ i, bind₁ Z (raw s u a (selected i)) ∈ Section.vars 7^3

variable {Z : Fin 17 → Poly 7} (app : Approx s u a Z)
include app

theorem Approx.center (i : Fin 17) : Z i ∈ Section.vars 7 := by
  have l : Section.vars 7^2 ≤ Section.vars 7 := by rw [pow_two]; exact Ideal.mul_le_left
  simpa using (Section.vars 7).add_mem (l (app.close i)) (centered s u a i)

theorem Approx.vanish : pivotIdeal s u a ≤ Ideal.comap (bind₁ Z) (Section.vars 7^3) := by
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact app.residual i
  · apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl) <;> simp [Ideal.mem_comap,app.at0,app.at1,app.at4]

omit app in
def enlarge (G : Reduction (pivotIdeal s u a) F) : Reduction (shortSystem s u a) F :=
  { G with pivot := fun i => pivot_le _ _ _ (G.pivot i) }

omit app in
theorem graph_one {K : Ideal (Poly 17)} (G : Reduction K F) :
    G.graph 1 = G.tangent := by
  funext i
  have hx : ∀ _i : Fin 17, (0 : Poly 7) ∈ (⊥ : Ideal (Poly 7)) := fun _ => Ideal.zero_mem _
  have k : Section.vars 17^2 ≤ Section.vars 17 := by rw [pow_two]; exact Ideal.mul_le_left
  have z := centered_eval hx (k (G.higher i))
  rw [aeval_eq_bind₁] at z
  rw [Ideal.mem_bot] at z
  simp only [Reduction.graph,z,add_zero]

variable (G : Reduction (pivotIdeal s u a) F) (gt : G.tangent = tangent s u a)
include gt
theorem Approx.precision (i : Fin 17) :
    Z i - (enlarge G).graph 2 i ∈ Section.vars 7^3 := by
  have mem : bind₁ Z (X i - bind₁ (X ∘ F) (G.tangent i) - G.nonlinear i) ∈ Section.vars 7^3 :=
    app.vanish (G.pivot i)
  have fr : (fun j => bind₁ Z ((X ∘ F) j)) = X := by
    simpa only [Function.comp_apply,bind₁_X_right] using (show Z ∘ F = X from app.free)
  rw [map_sub,map_sub,bind₁_X_right,bind₁_bind₁,fr,bind₁_X_left,AlgHom.id_apply] at mem
  have gain := quadratic_gain app.center (centered s u a) app.close (G.higher i)
  rw [aeval_eq_bind₁,aeval_eq_bind₁] at gain
  change Z i - G.graph 2 i ∈ _
  rw [Reduction.graph,graph_one,gt]
  rw [gt] at mem
  have v := (Section.vars 7^3).add_mem mem gain
  rw [sub_add_sub_cancel] at v
  rw [← sub_sub]
  exact v

theorem Approx.transfer {p : Poly 17} (mem : p ∈ shortSystem s u a)
    (high : p ∈ Section.vars 17^2) {g : Poly 7} (val : bind₁ Z p - g ∈ Section.vars 7^4) :
    g ∈ (enlarge G).jet 2 := by
  have near := app.precision G gt
  have ctr (i) : (enlarge G).graph 2 i ∈ Section.vars 7 := by
    have l : Section.vars 7^3 ≤ Section.vars 7 :=
      (Ideal.pow_le_pow_right (show 1 ≤ 3 by decide)).trans (le_of_eq (pow_one _))
    simpa only [sub_sub_cancel] using (Section.vars 7).sub_mem (app.center i) (l (near i))
  have est := quadratic_gain app.center ctr near high
  rw [aeval_eq_bind₁,aeval_eq_bind₁] at est
  apply (enlarge G).discard 2 ((enlarge G).generator 2 mem high)
  have v := (Section.vars 7^4).sub_mem val est
  rw [sub_sub_sub_cancel_left] at v
  exact v

end
end Ericksen.AppendixJ.Pivot
