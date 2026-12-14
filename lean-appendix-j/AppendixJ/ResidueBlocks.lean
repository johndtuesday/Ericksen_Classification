import AppendixJ.TraceDifferential
import AppendixJ.TraceCancellation

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open LinearMap Module

variable {I K : Type} [Field K] [Algebra ℂ K] {O : I → Subring K}
  (U : ∀ i, ResidueCoordinate (O i))
local notation "V" => (I → K)

def regularInclusion : ((k : I) → (U k).space) →ₗ[ℂ] V where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regularInclusion_inj : Function.Injective (regularInclusion U) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

noncomputable def scalarAction (I : Type) (a : K) : Module.End ℂ (I → K) where
  toFun v i := a * v i
  map_add' v w := by funext i; simp [mul_add]
  map_smul' c v := by funext i; simp [mul_smul_comm]

noncomputable def blockAction (a : K) : Module.End ℂ ((k : I) → (U k).space) where
  toFun x i := (U i).action a (x i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

noncomputable def blockPolar (a : K) : ((k : I) → (U k).space) →ₗ[ℂ] V :=
  (scalarAction I a).comp (regularInclusion U) - (regularInclusion U).comp (blockAction U a)

theorem blockPolar_apply (a : K) (x : ((k : I) → (U k).space)) (i : I) :
    blockPolar U a x i = a * (x i : K) - ((U i).action a (x i) : K) := rfl

theorem blockPolar_zero (a : K) (x : ((k : I) → (U k).space)) :
    blockPolar U a x = 0 ↔ ∀ i, a * (x i : K) ∈ O i := by
  constructor
  · intro h i
    have e := sub_eq_zero.mp (congrFun h i :
      a * (x i : K) - ((U i).action a (x i) : K) = 0)
    change a * (x i : K) = ((U i).action a (x i) : K) at e
    rw [e]
    exact ((U i).action a (x i)).property
  · intro h
    funext i
    exact sub_eq_zero.mpr ((U i).project_reg _ (h i)).symm

variable [Fintype I]

theorem blockPolar_finite (a : K) : FiniteImage (blockPolar U a) := by
  classical
  let f := fun i => (U i).polar a
  let p := fun i => (LinearMap.single ℂ (fun _ : I => K) i).comp
    ((f i).comp (LinearMap.proj i : ((k : I) → (U k).space) →ₗ[ℂ] (U i).space))
  have e : blockPolar U a = ∑ i, p i := by
    apply LinearMap.ext
    intro x
    funext i
    rw [LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp [p,f,blockPolar_apply,ResidueCoordinate.polar]
    · intro j _ ne
      simp [p,Pi.single_apply,ne,Ne.symm ne]
    · simp
  rw [e]
  exact finiteImage_sum _ _ (fun i => (((U i).polar_finite a).pre _).post _)

theorem block_trace (a f : K) :
    traceBracket (blockAction U a) (blockAction U f) =
      ∑ i, (U i).compression.symbol a f := by
  classical
  let j := fun i => LinearMap.single ℂ (fun k => (U k).space) i
  let p := fun i => (LinearMap.proj i : ((k : I) → (U k).space) →ₗ[ℂ] (U i).space)
  let d := fun i => (U i).action a * (U i).action f - (U i).action f * (U i).action a
  have e : blockAction U a * blockAction U f - blockAction U f * blockAction U a =
      ∑ i, (j i).comp ((d i).comp (p i)) := by
    apply LinearMap.ext
    intro x
    funext i
    rw [LinearMap.sum_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp [j,d,p,blockAction]
    · intro k _ ne
      simp [j,Pi.single_apply,ne,Ne.symm ne]
    · simp
  rw [traceBracket,e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : FiniteImage (d i) := (U i).compression.finite_commutator a f
  rw [finiteTrace_cycle _ _ (hd.pre _),LinearMap.comp_assoc]
  have w : (p i).comp (j i) = LinearMap.id := by ext; simp [p,j]
  rw [w,LinearMap.comp_id]
  rfl

/-- A sufficient condition for the global residue identity on a finite
set of places. The rational subspace L may be shifted by a common factor. -/
theorem residue_sum_of_cover (a f : K) (L : Submodule ℂ V)
    (fg : (L.comap (regularInclusion U)).FG)
    (cover : ∀ y, ∃ x, y - regularInclusion U x ∈ L)
    (ha : ∀ y ∈ L, scalarAction I a y ∈ L) (hf : ∀ y ∈ L, scalarAction I f y ∈ L) :
    ∑ i, (U i).coefficient (a * (U i).D f) = 0 := by
  simp_rw [← ResidueCoordinate.trace_differential]
  rw [← block_trace]
  exact traceBracket_cancel _ L fg cover _ _ _ _ ha hf
    (fun y => funext fun i => mul_left_comm a f (y i))
    (blockPolar_finite U a) (blockPolar_finite U f)

end Ericksen.AppendixJ
