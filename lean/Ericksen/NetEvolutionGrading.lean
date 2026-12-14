import Ericksen.NetPolynomialFields
import Ericksen.WeightedPolynomialEvaluation
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame
  Ericksen.Phase Ericksen.Plane Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Every entry of the bend table is homogeneous of weight 2 when
the supplied bend and auxiliary polynomials have weights one and two. -/
theorem net_bend_rule_grade {B : Fin 6 → Poly 9} {Z : Fin 3 → Poly 9}
    (hb : ∀ k, IsWeightedHomogeneous netStateWeight (B k) 1)
    (hz : ∀ k, IsWeightedHomogeneous netStateWeight (Z k) 2) (k : Fin 6) (i : Fin 3) :
    IsWeightedHomogeneous netStateWeight (netBendRule B Z k i) 2 := by
  have hc (m : ℕ) : IsWeightedHomogeneous netStateWeight (m : Poly 9) 0 := by
    simpa using isWeightedHomogeneous_C netStateWeight (m : ℝ)
  have neg {n : ℕ} {p : Poly 9} (h : IsWeightedHomogeneous netStateWeight p n) :
      IsWeightedHomogeneous netStateWeight (-p) n := (weightedHomogeneousSubmodule ℝ netStateWeight n).neg_mem h
  have sub {n : ℕ} {p q : Poly 9} (h : IsWeightedHomogeneous netStateWeight p n)
      (h' : IsWeightedHomogeneous netStateWeight q n) :
      IsWeightedHomogeneous netStateWeight (p-q) n := (weightedHomogeneousSubmodule ℝ netStateWeight n).sub_mem h h'
  fin_cases k <;> fin_cases i
  · exact (hb 5).mul ((hb 0).add (hb 2))
  · exact sub ((hz 1).add (((hc 3).mul (hb 0)).mul (hb 1))) (((hb 0).add (hb 2)).mul ((hb 1).add (hb 4)))
  · exact sub (neg ((hb 0).pow 2)) ((hb 3).mul (hb 5))
  · exact (neg (hb 3)).mul ((hb 1).add (hb 4))
  · exact sub ((hb 1).pow 2) ((hb 3).mul (hb 5))
  · exact hz 1
  · exact ((hz 2).add ((sub (hb 0) ((hc 2).mul (hb 2))).mul ((hb 3).add (hb 5)))).add (((hc 3).mul (hb 2)).mul
      (hb 5))
  · exact (neg (hb 4)).mul ((hb 0).add (hb 2))
  · exact sub ((hb 2).pow 2) ((hb 1).mul (hb 4))
  · exact (neg ((hb 3).pow 2)).add ((hb 1).mul (hb 4))
  · exact (hb 1).mul ((hb 3).add (hb 5))
  · exact hz 2
  · exact sub ((sub (hz 0) (((hc 3).mul (hb 1)).mul (hb 5))).add (((hc 3).mul (hb 5)).mul ((hb 1).add (hb 4))))
      (((hb 3).add (hb 5)).mul ((hb 1).add (hb 4)))
  · exact (neg ((hb 4).pow 2)).add ((hb 0).mul (hb 2))
  · exact (hb 2).mul ((hb 1).add (hb 4))
  · exact ((hb 5).pow 2).add ((hb 0).mul (hb 2))
  · exact hz 0
  · exact (neg (hb 0)).mul ((hb 3).add (hb 5))

/-- Every entry of the auxiliary table is homogeneous of weight 3 when
the supplied bend and auxiliary polynomials have weights one and two. -/
theorem net_aux_rule_grade {B : Fin 6 → Poly 9} {Z : Fin 3 → Poly 9}
    (hb : ∀ k, IsWeightedHomogeneous netStateWeight (B k) 1)
    (hz : ∀ k, IsWeightedHomogeneous netStateWeight (Z k) 2) (k : Fin 3) (i : Fin 3) :
    IsWeightedHomogeneous netStateWeight (netAuxRule B Z k i) 3 := by
  have hc (m : ℕ) : IsWeightedHomogeneous netStateWeight (m : Poly 9) 0 := by
    simpa using isWeightedHomogeneous_C netStateWeight (m : ℝ)
  have neg {n : ℕ} {p : Poly 9} (h : IsWeightedHomogeneous netStateWeight p n) :
      IsWeightedHomogeneous netStateWeight (-p) n := (weightedHomogeneousSubmodule ℝ netStateWeight n).neg_mem h
  have sub {n : ℕ} {p q : Poly 9} (h : IsWeightedHomogeneous netStateWeight p n)
      (h' : IsWeightedHomogeneous netStateWeight q n) :
      IsWeightedHomogeneous netStateWeight (p-q) n := (weightedHomogeneousSubmodule ℝ netStateWeight n).sub_mem h h'
  fin_cases k <;> fin_cases i
  · exact (sub (sub (sub ((sub ((((hc 3).mul (hz 0)).mul (hb 5)).add ((hz 1).mul (hb 2))) (((hb 0).pow 2).mul (hb
      4))).add ((((hc 2).mul (hb 0)).mul (hb 2)).mul (hb 1))) (((hb 0).mul (hb 2)).mul (hb 4))) (((hb 2).pow
      2).mul (hb 1))) (((hb 2).pow 2).mul (hb 4))).add ((hb 4).mul ((hb 5).pow 2))
  · exact sub (sub (sub (((((((sub (sub ((((sub ((hz 0).mul (hb 1)) (((hc 5).mul (hz 0)).mul (hb 4))).add ((hz
      2).mul (hb 0))).add (((hb 0).pow 2).mul (hb 3))).add (((hb 0).pow 2).mul (hb 5))) (((hb 0).mul (hb
      2)).mul (hb 3))) (((hb 0).mul (hb 2)).mul (hb 5))).add (((hb 2).pow 2).mul (hb 5))).add (((hc 2).mul
      ((hb 1).pow 2)).mul (hb 3))).add (((hc 2).mul ((hb 1).pow 2)).mul (hb 5))).add ((((hc 4).mul (hb
      1)).mul (hb 4)).mul (hb 3))).add ((((hc 4).mul (hb 1)).mul (hb 4)).mul (hb 5))).add (((hc 2).mul ((hb
      4).pow 2)).mul (hb 3))) (((hc 3).mul ((hb 4).pow 2)).mul (hb 5))) (((hb 3).pow 2).mul (hb 5))) ((hb
      3).mul ((hb 5).pow 2))
  · exact ((((((sub (sub (sub (sub (((neg (hc 2)).mul (hz 0)).mul (hb 0)) ((hz 1).mul (hb 3))) ((hz 1).mul (hb
      5))) ((((hc 2).mul (hb 0)).mul (hb 1)).mul (hb 3))) ((((hc 2).mul (hb 0)).mul (hb 1)).mul (hb 5))).add
      (((hb 0).mul (hb 4)).mul (hb 3))).add (((hb 0).mul (hb 4)).mul (hb 5))).add (((hb 2).mul (hb 1)).mul
      (hb 3))).add (((hb 2).mul (hb 1)).mul (hb 5))).add (((hb 2).mul (hb 4)).mul (hb 3))).add (((hb 2).mul
      (hb 4)).mul (hb 5))
  · exact sub (sub (((neg (hc 2)).mul (hz 1)).mul (hb 3)) ((hz 2).mul (hb 1))) ((hz 2).mul (hb 4))
  · exact ((sub (((hc 3).mul (hz 1)).mul (hb 1)) ((hz 2).mul (hb 5))).add ((hb 0).mul ((hb 1).pow 2))).add ((hb
      0).mul ((hb 3).pow 2))
  · exact sub (sub ((sub (sub ((((((sub ((sub ((neg (hz 0)).mul (hb 3)) (((hc 5).mul (hz 1)).mul (hb 0))).add
      ((hz 1).mul (hb 2))) (((hc 3).mul ((hb 0).pow 2)).mul (hb 1))).add (((hc 2).mul ((hb 0).pow 2)).mul (hb
      4))).add ((((hc 4).mul (hb 0)).mul (hb 2)).mul (hb 1))).add ((((hc 4).mul (hb 0)).mul (hb 2)).mul (hb
      4))).add (((hc 2).mul ((hb 2).pow 2)).mul (hb 1))).add (((hc 2).mul ((hb 2).pow 2)).mul (hb 4))) (((hb
      1).pow 2).mul (hb 4))) ((hb 1).mul ((hb 4).pow 2))).add ((((hc 2).mul (hb 1)).mul (hb 3)).mul (hb 5)))
      ((hb 1).mul ((hb 5).pow 2))) (((hb 4).mul (hb 3)).mul (hb 5))
  · exact ((sub ((hz 1).mul (hb 4)) (((hc 3).mul (hz 2)).mul (hb 3))).add ((hb 2).mul ((hb 1).pow 2))).add ((hb
      2).mul ((hb 3).pow 2))
  · exact (((hz 1).mul (hb 3)).add ((hz 1).mul (hb 5))).add (((hc 2).mul (hz 2)).mul (hb 1))
  · exact (((sub (sub ((((sub ((((((sub ((neg (hz 0)).mul (hb 1)) ((hz 2).mul (hb 0))).add (((hc 5).mul (hz
      2)).mul (hb 2))).add (((hc 2).mul ((hb 0).pow 2)).mul (hb 3))).add (((hc 2).mul ((hb 0).pow 2)).mul (hb
      5))).add ((((hc 4).mul (hb 0)).mul (hb 2)).mul (hb 3))).add ((((hc 4).mul (hb 0)).mul (hb 2)).mul (hb
      5))) (((hc 3).mul ((hb 2).pow 2)).mul (hb 3))).add (((hc 2).mul ((hb 2).pow 2)).mul (hb 5))).add (((hb
      1).pow 2).mul (hb 3))).add (((hb 1).pow 2).mul (hb 5))) (((hb 1).mul (hb 4)).mul (hb 3))) (((hb 1).mul
      (hb 4)).mul (hb 5))).add (((hb 4).pow 2).mul (hb 3))).add (((hb 3).pow 2).mul (hb 5))).add ((hb 3).mul
      ((hb 5).pow 2))

/-- Each of the three state fields raises natural weighted degree by one on the coordinates. -/
theorem net_evolution_grade (i : Fin 3) (k : Fin 9) :
    IsWeightedHomogeneous netStateWeight (netEvolutionFields i k) (netStateWeight k + 1) := by
  have hb (j : Fin 6) : IsWeightedHomogeneous netStateWeight (X (Fin.castAdd 3 j) : Poly 9) 1 := by
    simpa [netStateWeight,j.isLt] using isWeightedHomogeneous_X (R:=ℝ) netStateWeight (Fin.castAdd 3 j)
  have hz (j : Fin 3) : IsWeightedHomogeneous netStateWeight (X (Fin.natAdd 6 j) : Poly 9) 2 := by
    simpa [netStateWeight] using isWeightedHomogeneous_X (R:=ℝ) netStateWeight (Fin.natAdd 6 j)
  induction k using @Fin.addCases 6 3 with
  | left j => simpa [netEvolutionFields,netStateWeight,j.isLt] using net_bend_rule_grade hb hz j i
  | right j => simpa [netEvolutionFields,netStateWeight] using net_aux_rule_grade hb hz j i

/-- The exact covariance of the determined fields under weighted dilation, for every real scale. -/
theorem net_evolution_scale (x : Vec 9) (scale : ℝ) (i : Fin 3) (k : Fin 9) :
    eval (fun j => scale^(netStateWeight j)*x j) (netEvolutionFields i k) =
      scale^(netStateWeight k+1)*eval x (netEvolutionFields i k) :=
  natural_weight_evaluation (RingHom.id ℝ) netStateWeight (net_evolution_grade i k) x scale
end
end Ericksen.OneTwist
