import AppendixJ.PolarGraph
import AppendixJ.PolarDivision

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2000000
local notation "P" => Poly 17
local notation "Q" => Poly 7
local notation "F" => Fin 7 → ℂ
variable {a B D k L : ℂ} {g f : Q}

def relation (rows : Fin 6 → P) (c : Fin 6 → ℂ) :=
  ∑ i, C (c i)*rows i

theorem relation_order {rows : Fin 6 → P} (h : ∀ i, rows i ∈ vars 17 ^ 2) (c : Fin 6 → ℂ) :
    relation rows c ∈ vars 17 ^ 2 :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h i)

theorem relation_scale (rows : Fin 6 → P) (c : Fin 6 → ℂ) (b : ℂ) :
    relation rows (fun i => b*c i) = C b * relation rows c := by
  simp only [relation,Finset.mul_sum,map_mul,mul_assoc]

theorem higher_multiple {n : ℕ} {p : Poly n} (h : p ∈ vars n ^ 2) (l r : ℂ) (i j : Fin n) :
    (C l*X i+C r*X j)*p ∈ vars n ^ 3 := by
  rw [show (3 : ℕ) = 1 + 2 by decide,pow_add,pow_one]
  have u (k : Fin n) : (X k : Poly n) ∈ vars n := Ideal.subset_span (Set.mem_range_self k)
  exact Ideal.mul_mem_mul ((vars n).add_mem (Ideal.mul_mem_left _ _ (u i))
    (Ideal.mul_mem_left _ _ (u j))) h

/-- On the section one needs the quadratic readings in all directions,
but only four readings of degree three, taken on the plane. -/
def passes (a B D k : ℂ) (f : Q) : Prop :=
  (∀ i j, i ≤ j → sample 2 (probe i j) f = 0) ∧ (readPlane a f).usable B D k

def normalized (a k : ℂ) (f : Q) : Prop :=
  ∃ q : Q, q.IsHomogeneous 3 ∧ f-q ∈ vars 7 ^ 4 ∧
    ∀ x t, eval (collisionPlane a x t) q = t^2*(x+k*t)

theorem normalize (hf : f ∈ vars 7 ^ 2) (hg : g ∈ vars 7 ^ 2) (nz : L ≠ 0)
    (conic : ∀ x t, sample 2 (collisionPlane a x t) g = L*(x^2+B*x*t+D*t^2))
    (h : passes a B D k f) :
    ∃ b l n : ℂ, normalized a k (C b*f-(C l*X 0+C n*X 6)*g) := by
  have h3 := (test_quadratic hf).mpr h.1
  obtain ⟨b,l,n,e⟩ := (criterion _ nz).mp h.2
  obtain ⟨q,hq,err,val⟩ := leading ((vars 7 ^ 3).sub_mem
    (Ideal.mul_mem_left _ (C b) h3) (higher_multiple hg l n 0 6))
  refine ⟨b,l,n,q,hq,err,fun x t => ?_⟩
  rw [val,remove_multiple,readPlane_spec a h3,conic,← mul_assoc (l*_+n*_) L]
  exact e x t

/-- Necessity for an already normalized combination, using the
quadratic vanishing on the entire section before restriction. -/
theorem necessary (hf : f ∈ vars 7 ^ 2) (hg : g ∈ vars 7 ^ 2)
    (conic : ∀ x t, sample 2 (collisionPlane a x t) g = L*(x^2+B*x*t+D*t^2))
    {l n : ℂ} (h : normalized a k (f-(C l*X 0+C n*X 6)*g)) : passes a B D k f := by
  obtain ⟨q,hq,err,val⟩ := h
  have h3 : f ∈ Section.vars 7 ^ 3 := by
    apply (advance (d:=2) hf).mpr
    intro y
    have e := invisible (d:=2) (show _ ∈ Section.vars 7 ^ 3 from
      Ideal.pow_le_pow_right (show 3 ≤ 4 by decide) err) y
    have eq : sample 2 y q = 0 := by
      simp [sample,ray_homogeneous hq,Polynomial.coeff_C_mul]
    rwa [sample_sub,sample_sub,invisible (d:=2) (higher_multiple hg l n 0 6),eq,sub_zero,sub_zero] at e
  refine ⟨(test_quadratic hf).mp h3,usable_of_reduction _ _ _ _ L 1 l n ?_⟩
  intro x t
  have r := read_congr (d:=3) err (collisionPlane a x t)
  rw [read_homogeneous hq,val,← one_mul f,← map_one (C (R:=ℂ) (σ:=Fin 7)),
    remove_multiple,readPlane_spec a h3,conic,← mul_assoc (l*_+n*_) L] at r
  exact r

end
end Ericksen.AppendixJ.Polar
