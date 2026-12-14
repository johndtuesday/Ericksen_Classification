import AppendixJ.ChartDimension
import AppendixJ.SliceGeometry

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (G : GenericSlice K Z)
  {x : Fin 17 → ℂ} {q : Fin 17} (y : OnSlice Z (eval x) q)

noncomputable def centeredReading (x : Fin 17 → ℂ) (n : Fin 17) : P := X n - C (x n)

/-- Exact polynomial differences, with coefficients that specialize
to the Jacobian. No completion or analytic coordinates are needed. -/
theorem secant_row (x : Fin 17 → ℂ) (f : P) :
    ∃ a : Fin 17 → P, a ⬝ᵥ centeredReading x = f - C (eval x f) ∧
      ∀ j, eval x (a j) = eval x (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,fun j => by simp⟩
  | add f g hf hg =>
    obtain ⟨a,ha,h⟩ := hf
    obtain ⟨b,hb,k⟩ := hg
    refine ⟨a+b,?_,fun j => by simp [h,k]⟩
    rw [add_dotProduct,ha,hb,map_add,map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨a,ha,h⟩ := hf
    refine ⟨(X i : P) • a + Pi.single i (C (eval x f)),?_,fun j => ?_⟩
    · rw [add_dotProduct,smul_dotProduct,ha,smul_eq_mul,single_dotProduct,map_mul,eval_X,
        map_mul,centeredReading]
      ring
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,h,pderiv_mul,
        pderiv_X,Pi.single_apply]
      split_ifs <;> simp_all [eq_comm] <;> ring

include y in
/-- If one coordinate separates the closed tangent, the ratios of
all centered readings to it are regular. The secant system specializes
to the augmented Jacobian used to construct the tangent axes. -/
theorem regular_secant_ratios (A : ConeDifferential Z B)
    (V : TangentFrame A (eval x) q) (one : A.dim = 1) (i : Fin A.dim)
    (nz : G.localMap q (centeredReading x (V.s i)) ≠ 0) (j : Fin 17) :
    G.localMap q (centeredReading x j) / G.localMap q (centeredReading x (V.s i)) ∈ G.ring q x := by
  let U := G.regular y
  choose a ha h using fun k => secant_row x (A.f k)
  let M : Matrix (Fin A.count) (Fin 17) P := a
  let T := sliceSystem (M.map U.ψ) q V.s
  have eq : (M.map U.ψ).map U.ρ = A.jac (eval x) := by
    ext k n
    exact (DFunLike.congr_fun U.residue (a k n)).trans (h k n)
  have inj : Function.Injective (T.map U.ρ).mulVec := by
    unfold T
    rw [sliceSystem_map,eq,sliceSystem_injective]
    exact V.sep
  let t := G.localMap q (centeredReading x (V.s i))
  let v := fun n => G.localMap q (centeredReading x n) / t
  apply (regular_full_columns T U.units inj).2 v _ j
  intro k
  unfold T
  rw [sliceSystem_map]
  rcases k with k | (_|k)
  · have van : (M.map (G.localMap q) *ᵥ v) k = 0 := by
      have mem := A.generates.le (Ideal.subset_span (Set.mem_range_self k))
      have g : G.localMap q (A.f k) = 0 := U.point.hit mem
      have z : eval x (A.f k) = 0 := y.hit mem
      have l := congrArg (G.localMap q) (ha k)
      rw [z,map_zero,sub_zero,g] at l
      simp only [dotProduct,map_sum,map_mul] at l
      simp only [mulVec,dotProduct,map_apply,v,mul_div_assoc',← Finset.sum_div,M,l,zero_div]
    exact van.symm ▸ (G.ring q x).zero_mem
  · have z : G.localMap q (centeredReading x q) = 0 := by
      have e : x q = 1 := by simpa using y.one
      rw [centeredReading,e,map_one,map_sub,map_one,show G.localMap q (X q) = 1 from U.point.one,
        sub_self]
    change (Pi.single q 1 : Fin 17 → K) ⬝ᵥ v ∈ _
    rw [single_dotProduct,one_mul,show v q = 0 by simp [v,z]]
    exact (G.ring q x).zero_mem
  · have e : k = i := Fin.ext (by have := i.isLt; have := k.isLt; omega)
    subst k
    change (Pi.single (V.s i) 1 : Fin 17 → K) ⬝ᵥ v ∈ _
    rw [single_dotProduct,one_mul,show v (V.s i) = 1 from div_self nz]
    exact (G.ring q x).one_mem

end Ericksen.AppendixJ
