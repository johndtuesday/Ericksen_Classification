import Ericksen.MovingGramSpin

namespace Ericksen.Plane
noncomputable section
open Matrix Local Phase Frame Cartesian

/-- Parseval's identity in the measured unit ruler, with either orientation. -/
theorem unit_ruler_square_sum (A : Fin 3 → V) (g : gram A (fun _=>1)) (v : V) :
    ∑ j,(dotProduct v (A j))^2=dotProduct v v := by
  have exp : ∑ j,dotProduct v (A j) • A j=v := by
    simpa [rulerCoords,dotProduct] using ruler_expansion (fun _=>1) A g (by simp) v
  calc
    _ = dotProduct (∑ j,dotProduct v (A j) • A j) v := by
      simp only [Fin.sum_univ_three,add_dotProduct,smul_dotProduct,smul_eq_mul,pow_two]
      rw [dotProduct_comm (A 0) v,dotProduct_comm (A 1) v,dotProduct_comm (A 2) v]
    _ = _ := by rw [exp]

/-- Half the sum of squared rotation entries in an arbitrary unit ruler
is the squared Euclidean spin. No orientation sign or nonzero spin is required. -/
theorem spin_norm_in_ruler (A : Fin 3 → V) (g : gram A (fun _=>1)) (v : V) :
    (∑ j,∑ k,(dotProduct (crossProduct v (A j)) (A k))^2)/2=dotProduct v v := by
  simp_rw [unit_ruler_square_sum A g,cross_dot_cross]
  have self (j) : dotProduct (A j) (A j)=1 := by simpa [dotProduct] using g j j
  simp_rw [self,mul_one,show ∀ j,dotProduct v (A j)*dotProduct (A j) v=(dotProduct v (A j))^2 from
    fun j=>by rw [dotProduct_comm (A j) v,pow_two]]
  rw [Finset.sum_sub_distrib,unit_ruler_square_sum A g]
  simp; ring

end
end Ericksen.Plane
