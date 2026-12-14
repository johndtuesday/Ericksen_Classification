import AppendixJ.TiltProjection
import AppendixJ.PivotLift

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

theorem on_plane (a x t : ℂ) : stageThree a ≤ RingHom.ker (eval (collisionPlane a x t)) := by
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl|rfl|rfl) <;> simp [RingHom.mem_ker,L,T,collisionPlane]

theorem normalized {s u a : ℂ} {q : Fin 214 → Poly 7} (c : Chart s u a)
    (data : Table s u a q) (d : (Angle.D s u).eval (a^2) ≠ 0) (x t : ℂ) :
    eval (collisionPlane a x t) (C ((lead s u a*headCoeff s u a)⁻¹)*q 55) =
      x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2 := by
  have eq := RingHom.mem_ker.mp (on_plane a x t data.at55)
  rw [map_sub,sub_eq_zero] at eq
  rw [map_mul,eval_C,eq,conic c d,← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (lead_ne c) (head_ne c d)),one_mul]

/-- The cubic comparison is made before restricting to the plane.
The linear multiple of row 55 allows for reduction modulo the conic. -/
def CubicCheck (s u : ℝ) (a : ℂ) (w : Fin 214 → Fin 7 → ℂ) : Prop :=
  ∃ (Z : Fin 17 → Poly 7) (c : Fin 6 → ℂ) (l n : ℂ) (g : Poly 7),
    Approx s u a Z ∧ agrees Z (combine (corrected s u a w) c l n) 3 g ∧
    ∀ x t, eval (collisionPlane a x t) g = t^2*(x+Angle.slope s u (a^2)*t)

def Coefficients (s u : ℝ) (a : ℂ) : Prop :=
  Remaining s u a ∧ ∃ w q, Quadratics s u a w q ∧ CubicCheck s u a w

theorem fixed {s u : ℝ} {a : ℂ} (spec : Angle.Simple s u) (reg : Angle.regular s u (a^2))
    (data : Coefficients s u a) : CubicData (shortSystem s u a) (Angle.input spec) a := by
  have c := chart_of_regular spec reg
  have d := (Angle.regular_iff.mp reg).2.2.2.2.1
  obtain ⟨six,w,q,Q,Z,b,l,n,g,app,⟨high,gh,val⟩,plane⟩ := data
  obtain ⟨G,gt⟩ := reduction c (complete_trace spec six) (K := pivotIdeal s u a) le_rfl
  let fac := (lead (s:ℂ) u a*headCoeff s u a)⁻¹
  refine ⟨enlarge G,listQ q,C fac*q 55,g,
    ⟨⟨Equiv.swap 1 4,powers c Q.table⟩,normalized c Q.table d,plane⟩,?_,gh,
    app.transfer G gt (combine_mem b l n) high val⟩
  rintro p (hp | rfl)
  · exact Q.all G gt hp
  · have h := Q.entry G gt (i := 55) (Or.inl (by simp))
    exact ⟨(isHomogeneous_C (Fin 7) fac).mul h.1,((enlarge G).jet 1).mul_mem_left _ h.2⟩

end
end Ericksen.AppendixJ.Pivot
