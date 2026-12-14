import AppendixJ.PencilRestriction
import AppendixJ.PencilFlow

namespace Ericksen.AppendixJ.Pencil
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u a : ℂ}
theorem on_slice (y : F) (f : y 5 = 0) (g : y 1 = 0) :
    direction s u a y =
      slice (gap s u) a (y 0) (y 3) (y 2 + y 4) (y 4) (y 6) := by
  simp [direction,Pivot.linear,slice,f,g]

theorem on_plane (y : F) (f : y 5 = 0) (g : y 1 = 0)
    (l : y 4 = -(1/(2*a)*y 6)) (t : y 2 = 1/(2*a)*y 6) :
    direction s u a y = plane (gap s u) a (y 0) (y 3) (y 6) := by
  rw [on_slice y f g,l,t,add_neg_cancel,plane]

/-- Only the two selected rows 40 and 44 have nonzero weights here.
All the other weights, including those of the six cubic rows, are free. -/
def weights (m p a : ℂ) (w : Fin 214 → Fin 7 → ℂ) (i : Fin 214) : Fin 7 → ℂ :=
  if i = 51 then ![0,0,0,0,1/p,0,0] else
  if i = 55 then ![0,0,0,b55 m p a,c55 m p a,0,0] else
  if i = 178 then ![0,0,0,b178 p a,c178 p a,0,0] else w i

def subtract (s u : ℂ) (i : Fin 214) (b c : ℂ) : P :=
  firstList (metric s u) i - (b • condition s u 33 + c • condition s u 37)

variable {s u : ℝ} {a : ℂ} {i : Fin 214} {b c : ℂ} {w : Fin 214 → Fin 7 → ℂ}

theorem corrected_eq (hw : w i = ![0,0,0,b,c,0,0]) :
    corrected s u a w i = bind₁ cutVar (translated a (subtract s u i b c)) := by
  have h40 : firstList (ascending s u) (selected 3) = condition s u 33 := rfl
  have h44 : firstList (ascending s u) (selected 4) = condition s u 37 := rfl
  simp [corrected,hw,Fin.sum_univ_succ,raw,subtract,translated,
    selected,Algebra.smul_def,algebraMap_eq,ascending,metric]
  rfl

/-- The linear correction is made in the full seventeen variables.
The second variation is restricted only after its constant and
linear terms have been proved zero. -/
theorem profile_of (hw : w i = ![0,0,0,b,c,0,0])
    (zero : atC a (subtract s u i b c) = 0)
    (flat : ∀ z, varC a z (subtract s u i b c) = 0) :
    ∃ q, agrees (tangent s u a) (corrected s u a w i) 2 q ∧
      ∀ y, eval y q = quad a (direction s u a y) (subtract s u i b c) := by
  have h : Starts a (subtract s u i b c) (fun z => quad a z (subtract s u i b c)) :=
    ⟨zero,flat,fun _ => rfl⟩
  obtain ⟨l,g,E⟩ := expand a (centered s u a) (tangent_hom s u a) (subtract s u i b c)
  have lin : l = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [E.linear,h.flat,map_zero]
  rw [corrected_eq hw]
  refine ⟨g,⟨h.order,E.second,?_⟩,?_⟩
  · rw [cut_pull]
    simpa only [pull,h.zero,map_zero,lin,sub_zero] using E.error
  · intro y
    rw [E.square,eval_tangent]

variable {s u : ℂ}

theorem as51 (s u : ℂ) : firstList (metric s u) 51 = condition s u 44 := rfl
theorem as55 (s u : ℂ) : firstList (metric s u) 55 = defect (metric s u) 0 2 (tx 1) := rfl
theorem as178 (s u : ℂ) : firstList (metric s u) 178 =
    spatial (metric s u) 0 (condition s u 33) := rfl

theorem grade40 (s u : ℂ) : dilation (condition s u 33) = (4:ℂ) • condition s u 33 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,smul_add,smul_comm (4:ℂ)]

theorem centered_row (spec : Angle.Simple s u) (a b c : ℂ)
    (hi : i = 51 ∨ i = 55 ∨ i = 178) : atC a (subtract s u i b c) = 0 := by
  have f := Normal.forcing spec a
  simp only [subtract,map_sub,map_add,map_smul,condition_base f 33 (by decide),
    condition_base f 37 (by decide),smul_zero,add_zero,sub_zero]
  rcases hi with rfl|rfl|rfl
  · simp [as51,condition,Jet.residual,top_base f,trans_base f,rate,forceBase]
  · rw [as55,defect,map_sub,map_sub,dir_t,dir_t,(split_radial a 0 (along f 0) (grade_last _ 2 1)).1,
      (split_radial a 0 (along f 2) (grade_last _ 0 1)).1]
    simp [last_base f,dir_t]
  · rw [as178,(split_radial a 0 (along f 0) (grade40 _ _)).1,condition_base f 33 (by decide),mul_zero]

end
end Ericksen.AppendixJ.Pencil
