import AppendixJ.PolarSystem
import AppendixJ.PolarRows
import AppendixJ.NormalHigher
import AppendixJ.QuadMatch
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u : ℝ} {a : ℂ}
local notation "Q" => Poly 7

/-- Solve for the second graph coefficient from the seven square
readings of the pivot rows at the first-order displacement. -/
def second (c : Chart s u a) (y : F) (i : Fin 17) :=
  -(∑ j, insertSolved ℂ (inverse c j) i *
    (weights (ratio s u) j*sample 2 (direction s u a y) (raw s u a (selected j))))

theorem bend_graph (c : Chart s u a) (y : F) :
    bend (graph c) y = second c y := by
  funext i
  simp only [bend,graph,improve,repair,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Normal.column,Function.comp_apply,sample_sub,first_only (tangent_hom s u a i),
    sample_sum,zero_sub]
  unfold second
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,values,sample_scale,sample_scale,tangent_sample (tangent_hom s u a),eval_tangent]

def readings (c : Chart s u a) : Readings where
  square y i := sample 2 (direction s u a y) (six s u a i)
  cube x t i :=
    let y := collisionPlane a x t
    let z := direction s u a y
    let p := six s u a i
    sample 3 z p + cross p z (second c y)

def sectionRow (c : Chart s u a) (b : Fin 6 → ℂ) :=
  bind₁ (graph c) (relation (six s u a) b)

theorem section_order (c : Chart s u a) (b : Fin 6 → ℂ) :
    sectionRow c b ∈ Section.vars 7 ^ 2 := by
  simpa only [aeval_eq_bind₁] using
    order_eval (approximation c).center (relation_order (six_order c) b)

theorem square_reading (c : Chart s u a) (b : Fin 6 → ℂ) (y : F) :
    sample 2 y (sectionRow c b) = pairing b ((readings c).square y) := by
  rw [sectionRow,tangent_agreement (tangent_hom s u a) (approximation c).center
    (centered s u a) (approximation c).close (relation_order (six_order c) b),
    eval_tangent,sample_relation]
  rfl

theorem cubic_reading (c : Chart s u a) (b : Fin 6 → ℂ) (x t : ℂ) :
    sample 3 (collisionPlane a x t) (sectionRow c b) = pairing b ((readings c).cube x t) := by
  rw [sectionRow,graph_third (tangent_hom s u a) (approximation c).center
    (approximation c).close (relation_order (six_order c) b),eval_tangent,bend_graph,
    sample_relation,polarized_relation]
  simp only [pairing_eq,readings,mul_add,Finset.sum_add_distrib]

/-- There is no existential choice of a cubic, a linear correction,
a scale, a graph, or a vector of six coefficients in this test. -/
def Test (s u : ℝ) (a : ℂ) : Prop :=
  ∀ c : Chart s u a, (readings c).succeeds (Angle.conicB s u (a^2))
    (Angle.conicC s u (a^2)) (Angle.slope s u (a^2))

theorem readings_iff (c : Chart s u a) (B D k : ℂ) :
    (readings c).succeeds B D k ↔ ∃ b, passes a B D k (sectionRow c b) := by
  rw [succeeds_iff]
  apply exists_congr
  intro b
  simp only [passes,square_reading,readPlane,cubic_reading,Readings.total]

/-- A normalized separating vector may be used even if other vectors
in the kernel fail the slope condition. -/
theorem witness (R : Readings) (B D k : ℂ) (b : Fin 6 → ℂ)
    (q : ∀ i j, i ≤ j → pairing b (R.square (probe i j)) = 0)
    (e : pairing b (R.error B D k) = 0) (h : pairing b (R.signal B D) = 1) :
    R.succeeds B D k := by
  rw [(pairs R B D k b).1] at h
  rw [(pairs R B D k b).2,sub_eq_zero] at e
  exact (succeeds_iff R B D k).mpr ⟨b,q,h ▸ one_ne_zero,e⟩

end
end Ericksen.AppendixJ.Polar
