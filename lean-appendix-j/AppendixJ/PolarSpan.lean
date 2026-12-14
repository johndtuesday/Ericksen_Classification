import AppendixJ.PolarCombination

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1400000

theorem sample_sum {n r : ℕ} (d : ℕ) (y : Fin n → ℂ) (p : Fin r → Poly n) :
    sample d y (∑ i, p i) = ∑ i, sample d y (p i) := by
  simp [sample,Polynomial.coeff_sum]

theorem sample_relation (b : Fin 6 → ℂ) (rows : Fin 6 → Poly 17)
    (d : ℕ) (z : Fin 17 → ℂ) :
    sample d z (relation rows b) = ∑ i, b i * sample d z (rows i) := by
  simp only [relation,sample_sum,sample_scale]

theorem polarized_relation (b : Fin 6 → ℂ) (rows : Fin 6 → Poly 17)
    (z v : Fin 17 → ℂ) :
    cross (relation rows b) z v = ∑ i, b i * cross (rows i) z v := by
  simp only [cross,sample_relation,mul_sub,Finset.sum_sub_distrib]

local notation "P" => Poly 17
local notation "F" => Fin 7 → ℂ

def mixture (p : Fin 7 → P) (v : F) := ∑ j, C (v j)*p j

/-- Seven independent differentials separate all linear combinations of
the pivot equations. Independence is only used in the seven solved directions. -/
theorem detect (p : Fin 7 → P) (surj : ∀ y : F, ∃ z, ∀ i, sample 1 z (p i) = y i)
    (v : F) (hv : mixture p v ∈ Section.vars 17 ^ 2) : v = 0 := by
  funext i
  obtain ⟨z,e⟩ := surj (Pi.single i 1)
  have h := invisible (d:=1) hv z
  simp only [mixture,sample_sum,sample_scale,e] at h
  simpa [Pi.single_apply] using h

def adjust (p : Fin 7 → P) (R : Fin 6 → P) (w : Fin 6 → F) (i : Fin 6) :=
  R i - mixture p (w i)

theorem collect (p : Fin 7 → P) (R : Fin 6 → P) (w : Fin 6 → F) (b : Fin 6 → ℂ) :
    relation (adjust p R w) b = relation R b - mixture p (fun j => ∑ i, b i*w i j) := by
  simp only [relation,adjust,mixture,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,
    map_sum,map_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f:=fun i j => C (b i)*(C (w i j)*p j))]

/-- The weights of individual rows need not be unique. The *combined
polynomial* with a given coefficient vector is unique if it starts in degree two. -/
theorem canonical (p : Fin 7 → P) (R : Fin 6 → P) (w v : Fin 6 → F) (b : Fin 6 → ℂ)
    (surj : ∀ y : F, ∃ z, ∀ i, sample 1 z (p i) = y i)
    (hw : relation (adjust p R w) b ∈ Section.vars 17 ^ 2)
    (hv : relation (adjust p R v) b ∈ Section.vars 17 ^ 2) :
    relation (adjust p R w) b = relation (adjust p R v) b := by
  rw [collect] at hw hv ⊢
  rw [collect p R v]
  have h := (Section.vars 17 ^ 2).sub_mem hv hw
  rw [sub_sub_sub_cancel_left] at h
  have e := detect p surj (fun j => (∑ i, b i*w i j)-(∑ i, b i*v i j)) (by
    simpa only [mixture,map_sub,sub_mul,Finset.sum_sub_distrib] using h)
  have eq : (fun j => ∑ i, b i*w i j) = (fun j => ∑ i, b i*v i j) :=
    funext fun j => sub_eq_zero.mp (congrFun e j)
  rw [eq]

end
end Ericksen.AppendixJ.Polar
