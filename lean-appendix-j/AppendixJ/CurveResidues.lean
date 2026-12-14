import AppendixJ.CurveLocal

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {L : CurveLines D} {F : CurveFrame K} {p v f : Fin 3 → K}

/-- Horizontal rows are the pullbacks of rational differentials on
the base. Residues are linear extensions from this subspace. Only
values on horizontal rows are specified or used. -/
structure CurveResidues (L : CurveLines D) (F : CurveFrame K) (p v : Fin 3 → K) where
  constants : ∀ z : K, (∀ i, F.D i z = 0) → ∃ c : ℂ, z = algebraMap ℂ K c
  res : X → (Fin 3 → K) →ₗ[ℂ] ℂ
  logarithm : ∀ x u, u ≠ 0 → res x (logRow F u) = (D.ord x u : ℂ)
  regular : ∀ x w, p ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 →
    (∀ i, L.scaleFrame x * w i ∈ D.regular x) → res x w = 0
  total : ∀ w, p ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 → ∀ S : Finset X,
    (∀ x ∉ S, res x w = 0) → ∑ x ∈ S, res x w = 0

def basicPart (F : CurveFrame K) (f : Fin 3 → K) (r : ℂ) : Fin 3 → K := f - r • F.h

theorem basic_part_value {z : Fin 3 → K} {a : K} (h : VerticalTriple F z a) (f : Fin 3 → K)
    (r : ℂ) : z ⬝ᵥ basicPart F f r = z ⬝ᵥ f - algebraMap ℂ K r * a := by
  have e : z ⬝ᵥ F.h = a := h.scale
  rw [basicPart,dotProduct_sub,dotProduct_smul,e,Algebra.smul_def]

theorem basic_part_residue (R : CurveResidues L F p v)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    {r : ℂ} (value : p ⬝ᵥ f = algebraMap ℂ K r) (ann : v ⬝ᵥ f = 0)
    (u : X → K) (nz : ∀ x, u x ≠ 0) (x : X)
    (localRow : ∀ i, L.scaleFrame x * (f i - logRow F (u x) i) ∈ D.regular x)
    (scale : ∀ i, L.scaleFrame x * (F.h i - logRow F (L.scaleFrame x) i) ∈ D.regular x) :
    R.res x (basicPart F f r) = (D.ord x (u x) : ℂ) - r * D.ord x (L.scaleFrame x) := by
  let w := basicPart F f r - logRow F (u x) + r • logRow F (L.scaleFrame x)
  have reg : ∀ i, L.scaleFrame x * w i ∈ D.regular x := by
    intro i
    have e : L.scaleFrame x * w i = L.scaleFrame x * (f i - logRow F (u x) i) -
        algebraMap ℂ K r * (L.scaleFrame x * (F.h i - logRow F (L.scaleFrame x) i)) := by
      simp only [w,basicPart,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [e]
    exact (D.regular x).sub_mem (localRow i) ((D.regular x).mul_mem (D.constant x r) (scale i))
  have ep : p ⬝ᵥ w = 0 := by
    simp [w,dotProduct_add,dotProduct_sub,dotProduct_smul,basic_part_value lift,
      log_row_vertical lift,value]
  have ev : v ⬝ᵥ w = 0 := by
    simp [w,dotProduct_add,dotProduct_sub,dotProduct_smul,basic_part_value kill,
      log_row_vertical kill,ann]
  have h := R.regular x w ep ev reg
  simp only [w,map_add,map_sub,map_smul,smul_eq_mul,R.logarithm x _ (nz x),
    R.logarithm x _ (L.scale.nz x)] at h
  linear_combination h

/-- All poles, including those from meromorphic frames, are accounted
for by the two logarithmic differentials. Sum only after this step. -/
theorem basic_residue_sum (R : CurveResidues L F p v) (charts : MovingCharts L F v)
    (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0)
    {r : ℂ} (value : p ⬝ᵥ f = algebraMap ℂ K r) (ann : v ⬝ᵥ f = 0)
    {u : X → K} {d : ℤ} (fr : FrameDegree D u L.places d)
    (reg : ∀ x i, L.scaleFrame x * (f i - logRow F (u x) i) ∈ D.regular x) :
    ∑ x ∈ L.places, ((D.ord x (u x) : ℂ) - r * D.ord x (L.scaleFrame x)) = 0 := by
  have eq (x) := basic_part_residue R lift kill value ann u fr.nz x (reg x)
    (local_scale_regular charts x)
  refine (Finset.sum_congr rfl (fun x _ => (eq x).symm)).trans (R.total _ ?_ ?_ _ ?_)
  · rw [basic_part_value lift,value,mul_one,sub_self]
  · rw [basic_part_value kill,ann,mul_zero,sub_self]
  · intro x n
    simp [eq,fr.outside x n,L.scale.outside x n]

end Ericksen.AppendixJ
