import AppendixJ.NormalRemainder
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

/-- Coefficients of the original, unscaled pivot rows in the order
0, 7, 18, 40, 44, 52, 79. These remove the differential on the cut. -/
def corrections (m p a : ℂ) (i : Fin 214) : Fin 7 → ℂ :=
  let r := p*a^2
  let t := (p+1)/(r-1)
  if i = 80 then ![12*a,-5*a,2,0,0,0,0] else
  if i = 113 then ![-4*(2*a^2+3*m),17*m,-7*a,0,0,4*m,-3*m] else
  if i = 192 then ![8*t*(2*r+1),-t*(31*r+17)/2,0,0,0,-t*(3*r+1),t*(5*r+3)/2] else 0

def w (s u a : ℂ) := corrections (gap s u) (ratio s u) a

def response (m h p u a : ℂ) (z : V) (j : Fin 7) :=
  (weights p j)⁻¹ * profile a m h p u z j

def differential (m h p u a : ℂ) (i : Fin 214) (z : V) :=
  ∑ j, corrections m p a i j * response m h p u a z j

variable {s u : ℝ} {a : ℂ}

def linearPart (s u a : ℂ) (j : Fin 7) : P :=
  C ((weights (ratio s u) j)⁻¹) *
    profile (C a) (C (gap s u)) (C (Pivot.scale s u)) (C (ratio s u)) (C u) X j

theorem unscale (c : Chart s u a) (j : Fin 7) :
    raw s u a (selected j) - linearPart s u a j ∈ small := by
  have h := Ideal.mul_mem_left small (C ((weights (ratio s u) j)⁻¹))
    (Normal.full_trace (a:=a) c.spec j)
  rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ (Normal.weights_ne c j),map_one,one_mul] at h
  exact h

theorem cut_order {p : P} (e : p ∈ small) :
    bind₁ cutVar p ∈ Section.vars 17 ^ 2 := by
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

theorem subtract_rows (c : Chart s u a) (i : Fin 214)
    (base : atC a (firstList (metric s u) i) = 0)
    (lin : ∀ z, z 4 = 0 → varC a z (firstList (metric s u) i) =
      differential (gap s u) (Pivot.scale s u) (ratio s u) u a i z) :
    corrected s u a (w s u a) i ∈ Section.vars 17 ^ 2 := by
  have first : raw s u a i - ∑ j, C (w s u a i j)*linearPart s u a j ∈ small := by
    have h := Normal.compare a (b:=1)
      (q:=∑ j, C (w s u a i j)*linearPart s u a j) base (by
        intro z
        rw [one_mul,lin (mask z) (by rfl)]
        have e : (eval z) ∘ (X : Fin 17 → P) = z := by ext; simp
        simp only [differential,response,w,linearPart,map_sum,map_mul,eval_C,
          profile_map,e,unmask])
    rw [map_one,one_mul] at h
    exact h
  have h : (∑ j, C (w s u a i j)*(raw s u a (selected j)-linearPart s u a j)) ∈ small :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (unscale c j)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  exact cut_order (by simpa only [sub_sub_sub_cancel_right] using small.sub_mem first h)

end
end Ericksen.AppendixJ.Polar
