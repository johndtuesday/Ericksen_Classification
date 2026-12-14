import Ericksen.SecondAmbientJet
import Ericksen.ThirdResidualPolar

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1100000
namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

private theorem row_four {n : ℕ} (b : Row n) (f g : Fin n → A) :
    row b (fun i => secondFibreJet 0 (f i) (g i))=secondFibreJet 0 (row b f) (row b g) := by
  induction b with
  | nil => rfl
  | cons h b ih =>
    obtain ⟨j,c⟩:=h
    rw [row,ih,row,row]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_smul,TrivSqZeroExt.snd_smul] <;> change _ = _ <;> first | exact (by change c • (0 : A)+0=0; simp) | rfl

private theorem polar_four (d : V) (x a y b : Fin 9 → A) (s : Fin 27) :
    (firstPolar d (fun j => secondFibreJet 0 (x j) (a j))
      (fun j => secondFibreJet 0 (y j) (b j)) s).snd.snd=2*firstPolar d x y s := by
  simp only [(first_polar_jet ..).2,TrivSqZeroExt.snd_add]
  change firstPolar d a (0 : Fin 9 → A) s+firstPolar d x y s+
    (firstPolar d x y s+firstPolar d (0 : Fin 9 → A) b s)=_
  simp; ring

private theorem prod_four (x y a b : A) :
    (secondFibreJet 0 x a * secondFibreJet 0 y b).snd.snd=2*(x*y) := by
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_add,op_smul_eq_smul,smul_eq_mul]
  dsimp only [secondFibreJet,fibreJet,TrivSqZeroExt.fst,TrivSqZeroExt.snd]
  ring

/-- The second coefficient of each of the 99 central equations is twice its
value on the first velocity. The arbitrarily specified q accelerations drop out. -/
theorem central_k_acceleration (d : V) (v a : Fin 6 → A) (s : Fin 99) :
    (centralK d (fun j => secondFibreJet 0 (v j) (a j)) s).snd.snd=2*centralK d v s := by
  have vel (i : Fin 3) : centralVelocity (ratio d) (fun j => secondFibreJet 0 (v j) (a j)) i=
      fun j => secondFibreJet 0 (centralVelocity (ratio d) v i j) (centralVelocity (ratio d) a i j) :=
    funext (fun j => row_four _ _ _)
  induction s using @Fin.addCases 81 18 with
  | left s =>
    simp only [centralK,Fin.append_left,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sum,vel,polar_four,prod_four,
      Finset.mul_sum,mul_sub]
  | right s => simp [centralK]

section linear
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- A fixed linear reading may be taken before or after the third residual
projection, including for a mixed coefficient of a nested jet. -/
def thirdProject (r : ℝ) (K : Fin 99 → M) (j : Fin 45) :=
  K (thirdComplement j)-thirdRows r (thirdSolve r K) (thirdComplement j)

private theorem row_map_linear {n : ℕ} (L : M →ₗ[ℝ] N) (b : Row n) (v : Fin n → M) :
    L (row b v)=row b (fun j => L (v j)) := by
  induction b with
  | nil => simp [row]
  | cons h t ih => obtain ⟨j,w⟩:=h; simp [row,ih]

private theorem lower_map (L : M →ₗ[ℝ] N) (r : ℝ) (v : Fin 18 → M) (s : Fin 27) :
    L (secondRows r v s)=secondRows r (fun j => L (v j)) s := by
  simp [secondRows,row_map_linear]

private theorem upper_map (L : M →ₗ[ℝ] N) (r : ℝ) (v : Fin 54 → M) (s : Fin 99) :
    L (thirdRows r v s)=thirdRows r (fun j => L (v j)) s := by
  induction s using @Fin.addCases 81 18 <;> simp [thirdRows,lower_map]

theorem third_project_map (L : M →ₗ[ℝ] N) (r : ℝ) (K : Fin 99 → M) (j : Fin 45) :
    L (thirdProject r K j)=thirdProject r (fun s => L (K s)) j := by
  simp [thirdProject,upper_map,thirdSolve,row_map_linear]; rfl
end linear

/-- The mixed reading as a real-linear functional on a nested algebra. -/
def mixedJetReading : FibreJet (FibreJet A) →ₗ[ℝ] A where
  toFun v:=v.snd.snd
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

/-- The full complementary residual has the same exact quadratic acceleration law. -/
theorem central_row_acceleration (d : V) (v a : Fin 6 → A) (j : Fin 45) :
    (centralResidual d (fun k => secondFibreJet 0 (v k) (a k)) j).snd.snd=2*centralResidual d v j := by
  let two : A →ₗ[ℝ] A := (2:ℝ) • LinearMap.id
  have law (u : A) : two u=2*u := by change (2:ℝ) • u=_; rw [show (2:ℝ)=1+1 by norm_num,add_smul,one_smul,two_mul]
  change mixedJetReading (thirdProject _ _ j)=_
  rw [third_project_map]
  change thirdProject (ratio d) (fun s => (centralK d (fun k => secondFibreJet 0 (v k) (a k)) s).snd.snd) j=_
  simp only [central_k_acceleration,←law]
  exact (third_project_map two _ _ _).symm

end
end Ericksen.Plane
