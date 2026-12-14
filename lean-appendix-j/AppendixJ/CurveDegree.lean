import AppendixJ.CurveOrders

namespace Ericksen.AppendixJ
variable {K X : Type*} [Field K] [Algebra ℂ K]

theorem complex_scalar_ne {a : ℂ} (h : a ≠ 0) : algebraMap ℂ K a ≠ 0 :=
  fun z => h ((algebraMap ℂ K).injective (z.trans (map_zero _).symm))

/-- Determinants of the two sequences and the degrees of the chosen
meromorphic frames. The bundle geometry supplies these inputs. -/
structure CurveLines (D : CurveOrders K X) where
  scaleFrame : X → K
  kernelFrame : X → K
  places : Finset X
  l : ℤ
  j : ℤ
  k : ℤ
  p : ℤ
  positive : 0 < l
  generated : 0 ≤ j
  trivial : p+j = 0
  extension : k+l = p
  scale : FrameDegree D scaleFrame places l
  killing : FrameDegree D kernelFrame places k

/-- The rate and residue identity obtained in the meromorphic frame. -/
structure CurveDegreeData (D : CurveOrders K X) extends CurveLines D where
  rate : ℂ
  residues : ∑ x ∈ places, ((D.ord x (kernelFrame x) : ℂ) -
    rate * D.ord x (scaleFrame x)) = 0

variable {D : CurveOrders K X} (C : CurveDegreeData D)

theorem kernel_degree : C.k = -C.l-C.j ∧ C.k < 0 := by
  have a := C.positive
  have b := C.generated
  have c := C.trivial
  have e := C.extension
  omega

theorem curve_rate_value :
    C.rate = -(1 : ℂ) - (C.j : ℂ) / C.l ∧ -(1 : ℝ) - (C.j : ℝ) / C.l ≤ -1 :=
  rate_from_residues C.places (fun x => D.ord x (C.kernelFrame x))
    (fun x => D.ord x (C.scaleFrame x)) C.l C.j C.rate C.positive C.generated
      (C.killing.degree.trans (kernel_degree C).1) C.scale.degree C.residues

theorem curve_center_rate : CenterRate (algebraMap ℂ K C.rate) := by
  obtain ⟨eq,bound⟩ := curve_rate_value C
  let t := -(1 : ℝ) - (C.j : ℝ) / C.l
  have val : (t : ℂ) = C.rate := by
    dsimp [t]
    push_cast
    exact eq.symm
  have nz : t-1 ≠ 0 := by dsimp [t]; linarith
  change t ≤ -1 at bound
  obtain ⟨u,v⟩ := center_determinants_nonzero bound
  have n1 : C.rate-1 ≠ 0 := by rw [← val]; exact_mod_cast nz
  have n2 : C.rate*(C.rate-2) ≠ 0 := by rw [← val]; exact_mod_cast u
  have n3 : -C.rate*(2*C.rate-1) ≠ 0 := by rw [← val]; exact_mod_cast v
  constructor
  · simpa using (complex_scalar_ne (K := K) n1)
  · simpa [map_ofNat] using (complex_scalar_ne (K := K) n2)
  · simpa [map_ofNat] using (complex_scalar_ne (K := K) n3)

end Ericksen.AppendixJ
