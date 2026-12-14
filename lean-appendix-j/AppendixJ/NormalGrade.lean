import AppendixJ.NormalLinear

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {D : Derivation ℂ P P} {v : ℂ} {b y : Fin 9 → P}
    (hb : ∀ j, D (b j) = v • b j)

include hb
omit hb in
theorem dsmul (D : Derivation ℂ P P) (c : ℂ) (x : P) : D (c • x) = c • D x :=
  D.toLinearMap.map_smul _ _

theorem part_weight (d : D3) (k : Fin 27) :
    D (labelPart d b k) = (2*v) • labelPart d b k := by
  have h (i j) : D (b i * b j) = (2*v) • (b i * b j) := by
    rw [Derivation.leibniz,hb,hb]
    simp only [smul_eq_mul,Algebra.smul_def,map_mul,map_ofNat]
    ring
  fin_cases k <;> simp only [labelPart,map_add,dsmul,map_zero,smul_zero,
    h,smul_add,smul_comm (2*v)]

theorem pair_weight (hy : ∀ j, D (y j) = (2*v) • y j) (d : D3) (k : Fin 27) :
    D (diff b y (labelPart d X k)) = (3*v) • diff b y (labelPart d X k) := by
  have h (i j) : D (diff b y (X i * X j)) = (3*v) • diff b y (X i * X j) := by
    simp only [diff_pair,Derivation.leibniz,map_add,hb,hy,smul_eq_mul,Algebra.smul_def,
      map_mul,map_ofNat]
    ring
  have zz : D (diff b y 0) = (3*v) • diff b y 0 := by simp [diff]
  fin_cases k <;> simp only [labelPart,diff_smul,diff_add,dsmul,map_add,h,zz,smul_add,
    smul_comm (3*v)]

theorem transport_weight {n : ℕ} (U : Fin 3 → Fin n → P) {c : ℂ}
    (hu : ∀ i j, D (U i j) = c • U i j) (p : Fin 3) (j : Fin n) :
    D (transport b U p j) = (v+c) • transport b U p j := by
  have h (i) : D (labelCoeff b (left p) (right p) i) =
      v • labelCoeff b (left p) (right p) i := by
    fin_cases p <;> fin_cases i <;> exact hb _
  rw [transport,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Derivation.leibniz,hu,h,add_smul,smul_eq_mul,smul_eq_mul,mul_smul_comm,
    mul_smul_comm,add_comm,mul_comm (U k j)]

variable {q : Fin 6 → P} (hq : ∀ j, D (q j) = (2*v) • q j)
include hq

theorem jet_weight (d : D3) (i k) : D (labelJet d b q i k) = (2*v) • labelJet d b q i k := by
  have hh (j : Fin 27) : D (labelSymbol (labelRatio d) j q) =
      (2*v) • labelSymbol (labelRatio d) j q := by
    fin_cases j <;> simp only [labelSymbol,dsmul,map_add,map_zero,smul_zero,hq,smul_add]
    all_goals simp only [smul_smul,mul_comm (2*v)]
  rw [labelJet,map_add,part_weight hb,hh,smul_add]

theorem force_weight (d : D3) (k) : D (forceAt d b q k) = (3*v) • forceAt d b q k := by
  have hy := jet_weight hb hq d
  simp only [forceAt,map_sub,pair_weight hb (hy _),transport_weight hb _ hy,
    show v + 2*v = 3*v by ring,smul_sub]

end
end Ericksen.AppendixJ.Normal
