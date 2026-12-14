import AppendixJ.QuadTaylor
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℝ} {a : ℂ}

def direction (s u a : ℂ) (y : Fin 7 → ℂ) :=
  Pivot.linear a (gap s u) (Pivot.scale s u) (ratio s u) ((a^2)⁻¹)
    ((2*(ratio s u*a^2-1))⁻¹) y

theorem eval_tangent (s u a : ℂ) (y : Fin 7 → ℂ) :
    eval y ∘ tangent s u a = direction s u a y := by
  funext i
  fin_cases i <;> simp [tangent,direction,Pivot.linear]

theorem tangent_hom (s u a : ℂ) (i) : (tangent s u a i).IsHomogeneous 1 := by
  have hc (b : ℂ) {x : Poly 7} (h : x.IsHomogeneous 1) :
      (C b*x).IsHomogeneous 1 := (isHomogeneous_C _ _).mul h
  have hn {x : Poly 7} (h : x.IsHomogeneous 1) : (-x).IsHomogeneous 1 := by
    simpa using (isHomogeneous_zero (Fin 7) ℂ 1).sub h
  have hx (k : Fin 7) := isHomogeneous_X ℂ k
  have r : (tangent s u a 8).IsHomogeneous 1 := hn (((isHomogeneous_C (Fin 7) _).mul (isHomogeneous_C _ _)).mul (hx 5))
  have q : (tangent s u a 10).IsHomogeneous 1 := by
    change ((3:Poly 7)*C a*X 4+X 6).IsHomogeneous 1
    rw [show (3:Poly 7) = C 3 by rw [map_ofNat], ← map_mul]
    exact (hc _ (hx _)).add (hx _)
  fin_cases i
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _
  · exact hx 0
  · exact hn (hc _ (((hc _ (hx 1)).add (hc _ q)).add (hc _ ((hx 2).add (hx 4)))))
  · exact isHomogeneous_zero _ _ _
  · exact ((isHomogeneous_C (Fin 7) _).mul (isHomogeneous_C _ _)).mul r
  · exact hx 1
  · exact hx 2
  · exact r
  · exact hx 3
  · exact q
  · exact hx 4
  · exact isHomogeneous_zero _ _ _
  · exact hx 5
  · exact isHomogeneous_zero _ _ _
  · exact hx 6
  · exact isHomogeneous_zero _ _ _

theorem Starts.order {p : P} {q : (V) → ℂ} (h : Starts a p q) :
    bind₁ cutVar (translated a p) ∈ Section.vars 17^2 := by
  have e : translated a p ∈ small := by
    have t := Normal.compare a (p:=p) (q:=0) (b:=1) h.zero (by simp [h.flat])
    simpa using t
  obtain ⟨b,hb,r,hr,v⟩ := Submodule.mem_sup.mp e
  have cut : cuts ≤ RingHom.ker (bind₁ cutVar) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl|rfl) <;> simp [RingHom.mem_ker,cutVar]
  rw [← v,map_add,RingHom.mem_ker.mp (cut hb),zero_add]
  have cent (i) : cutVar i ∈ Section.vars 17 := by
    unfold cutVar
    split_ifs
    · simp
    · exact Ideal.subset_span (Set.mem_range_self _)
  simpa only [aeval_eq_bind₁] using order_eval cent hr

theorem cut_pull (s u a : ℂ) (p : P) :
    bind₁ (tangent s u a) (bind₁ cutVar p) = bind₁ (tangent s u a) p := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (tangent s u a) (cutVar i)) = tangent s u a := by
    funext i
    fin_cases i <;> simp [cutVar,tangent,Pivot.linear]
  rw [e]

/-- The comparison is in all seven variables. It uses no linear subtraction
for an ambient row whose differential is already zero. -/
theorem obtain_profile {i : Fin 214} {q : (V) → ℂ}
    (h : Starts a (firstList (metric s u) i) q) :
    ∃ g, agrees (tangent s u a) (corrected s u a 0 i) 2 g ∧
      ∀ y, eval y g = q (direction s u a y) := by
  obtain ⟨l,g,E⟩ := expand a (centered s u a) (tangent_hom s u a) (firstList (metric s u) i)
  have lin : l = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [E.linear,h.flat,map_zero]
  have eq : corrected s u a 0 i = bind₁ cutVar (translated a (firstList (metric s u) i)) := by
    simp [corrected,raw,ascending,metric]
  refine ⟨g,⟨eq.symm ▸ h.order,E.second,?_⟩,?_⟩
  · rw [eq,cut_pull]
    simpa only [pull,h.zero,map_zero,lin,sub_zero] using E.error
  · intro y
    rw [E.square,eval_tangent,h.value]

end
end Ericksen.AppendixJ.Quadratic
