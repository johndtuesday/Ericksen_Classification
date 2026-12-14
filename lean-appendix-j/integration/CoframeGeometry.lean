import CoframeCircuit
import AppendixJ.MetricRescaling

set_option maxHeartbeats 1000000
namespace Ericksen.AppendixJ.Integration
open Frame MvPolynomial Compatibility
noncomputable section

def metricEntries (w : Vec 3) : Fin 3 → ℂ := fun i => w i

theorem coeff_nine (x : Fin 17 → ℂ) (i j k : Fin 3) :
    Frame.coeff (firstNine x) i j k = constantCoeff x i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem gamma_nine (w : Vec 3) (x : Fin 17 → ℂ) (i j k : Fin 3) :
    gamma w (firstNine x) i j k = constantGamma x (metricEntries w) i j k := by
  simp [gamma,constantGamma,metricEntries,coeff_nine,Complex.real_smul,mul_add]

theorem force_nine (x : Fin 17 → ℂ) (a : Fin 2) (i : Fin 3) :
    force (firstNine x) a i = constantForce x a i := by rfl

theorem evaluate_coeff (x : Fin 17 → ℂ) (i j k : Fin 3) :
    aeval (firstNine x) (Frame.coeff (X : Fin 9 → Poly 9) i j k) = constantCoeff x i j k := by
  have e := transport_coeff (aeval (R := ℝ) (firstNine x)).toLinearMap X i j k
  simpa [Function.comp_def,coeff_nine] using e

theorem evaluate_gamma (w : Vec 3) (x : Fin 17 → ℂ) (i j k : Fin 3) :
    aeval (firstNine x) (gamma w (X : Fin 9 → Poly 9) i j k) =
      constantGamma x (metricEntries w) i j k := by
  have e := transport_gamma (aeval (R := ℝ) (firstNine x)).toLinearMap w X i j k
  simpa [Function.comp_def,gamma_nine] using e

theorem evaluate_force (x : Fin 17 → ℂ) (a : Fin 2) (i : Fin 3) :
    aeval (firstNine x) (force (X : Fin 9 → Poly 9) a i) = constantForce x a i := by
  have e := transport_force (aeval (R := ℝ) (firstNine x)).toLinearMap X a i
  simpa [Function.comp_def,force_nine] using e

/-- Keep the geometric signs in the release. Jacobi and curvature move
to the right with a minus sign. The curl term has a plus sign. -/
theorem geometric_evaluation (d : Vec 3) (x : Fin 17 → ℂ) :
    aeval (firstNine x) ∘ geometricRhs d =
      orderRows d (fun k => -constantJacobi x k)
        (fun w i j k l => -constantCurvature x (metricEntries w) i j k l)
        (constantCurl x) := by
  unfold geometricRhs
  rw [transport_order]
  simp only [Function.comp_def,map_neg,map_sum,map_sub,map_add,map_mul,
    evaluate_coeff,evaluate_gamma,evaluate_force,constantJacobi,constantCurvature,constantCurl]
  rfl

theorem principal_evaluation (d : Vec 3) (F : Matrix (Fin 17) (Fin 3) ℂ) :
    jetRows d (jetColumn F) =
      orderRows d (fun l => constantCoeff (F.col 0) 1 2 l + constantCoeff (F.col 1) 2 0 l +
        constantCoeff (F.col 2) 0 1 l)
      (fun w i j k l => constantGamma (F.col i) (metricEntries w) j k l -
        constantGamma (F.col j) (metricEntries w) i k l)
      (fun a i j => constantForce (F.col i) a j - constantForce (F.col j) a i) := by
  have e (i : Fin 3) : (fun j : Fin 9 => jetColumn F (idx i j)) = firstNine (F.col i) := by
    funext j
    simp only [jetColumn,unpack_idx]
  simp only [jetRows,e,coeff_nine,gamma_nine,force_nine]

theorem flat_of_block (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ) (w : Vec 3)
    (block : ∀ s : Fin 6, let (i,j,k,l) := curvatureSlots s
      constantGamma (F.col i) (metricEntries w) j k l -
        constantGamma (F.col j) (metricEntries w) i k l =
      -constantCurvature x (metricEntries w) i j k l) :
    SpatialFlat x F (metricEntries w) :=
  ⟨eq_neg_iff_add_eq_zero.mp (block 0),eq_neg_iff_add_eq_zero.mp (block 1),
   eq_neg_iff_add_eq_zero.mp (block 2),eq_neg_iff_add_eq_zero.mp (block 3),
   eq_neg_iff_add_eq_zero.mp (block 4),eq_neg_iff_add_eq_zero.mp (block 5)⟩

/-- Recover the spatial coframe directly from the 21 rows and the eight
derivative readings, in the two normalized metrics of Appendix J. -/
theorem spatial_of_rows (d : Vec 3) (mid : d 1 ≠ 0) (x : Fin 17 → ℂ)
    (F : Matrix (Fin 17) (Fin 3) ℂ) (slots : SelectedDerivatives x F)
    (eq : jetRows d (jetColumn F) = aeval (firstNine x) ∘ geometricRhs d) :
    SpatialCoframe (↑(d 0 / d 1) : ℂ) (↑(d 2 / d 1) : ℂ) x F := by
  rw [principal_evaluation,geometric_evaluation] at eq
  refine ⟨slots,?_,?_,?_,?_⟩
  · intro j
    apply eq_neg_iff_add_eq_zero.mp
    simpa only [orderRows,Fin.append_left] using congrFun eq (Fin.castAdd 18 j)
  · intro a i j lt
    have e (p : Fin 3) :
        constantForce (F.col (lo p)) a (hi p) - constantForce (F.col (hi p)) a (lo p) =
          constantCurl x a (lo p) (hi p) := by
      simpa only [orderRows,Fin.append_right,unpack_idx] using congrFun eq
        (Fin.natAdd 3 (Fin.natAdd 6 (Fin.natAdd 6 (idx a p))))
    fin_cases i <;> fin_cases j <;>
      first | exact e 0 | exact e 1 | exact e 2 | exact absurd lt (by decide)
  · have flat := flat_of_block x F (fun _ => 1) (fun s => by
      simpa only [orderRows,Fin.append_left,Fin.append_right] using
        congrFun eq (Fin.natAdd 3 (Fin.castAdd 12 s)))
    have one : metricEntries (fun _ => 1) = ![1,1,1] := by
      funext i
      fin_cases i <;> simp [metricEntries]
    rwa [one] at flat
  · have flat := flat_of_block x F d (fun s => by
      simpa only [orderRows,Fin.append_left,Fin.append_right] using
        congrFun eq (Fin.natAdd 3 (Fin.natAdd 6 (Fin.castAdd 6 s))))
    have u : metricEntries d 1 ≠ 0 := by simpa [metricEntries] using mid
    simpa only [metricEntries,Complex.ofReal_div] using
      (spatialFlat_normalize x F _ u).mpr flat

theorem circuit_spatial_coframe (d : Vec 3) (spec : Spectrum d) (x : Fin 17 → ℂ) :
    SpatialCoframe (↑(d 0 / d 1) : ℂ) (↑(d 2 / d 1) : ℂ)
      x ((circuitColumns d).map (eval x)) :=
  spatial_of_rows d spec.unit1 x _ (circuit_selected d spec x) (circuit_equations d spec x)

end
end Ericksen.AppendixJ.Integration
