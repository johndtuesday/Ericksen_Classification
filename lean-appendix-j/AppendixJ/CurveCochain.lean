import AppendixJ.ScaleSectionDegree

set_option maxHeartbeats 1500000
namespace Ericksen.AppendixJ
open Matrix
variable {Y K : Type} [Field K] [Algebra ℂ K] {m : ℕ}

theorem finite_sum_agrees (T : Finset Y) (f : Y → ℂ) (h : ∀ y ∉ T, f y = 0) :
    (finite_sum_extension Y).choose f = ∑ y ∈ T, f y := by
  classical
  let g := Finsupp.onFinset T f (fun y n => Classical.byContradiction fun e => n (h y e))
  exact ((finite_sum_extension Y).choose_spec g).trans (g.sum_of_support_subset
    Finsupp.support_onFinset_subset (fun _ z => z) (fun _ _ => rfl))

/-- Pair a one-cochain with the local residues, keeping the first
reading fixed. The finite sum extension is only evaluated on finite
support in the two identities used by ScaleTrace. -/
noncomputable def curvePair (r : Y → K →ₗ[ℂ] ℂ) (i : Fin m) (p : Y) :
    ((Fin (m+1) → Y) → K) →+ K := by
  let t := fun y => (fun j : Fin (m+1) => if j = i.succ then y else p)
  let R : ((Fin (m+1) → Y) → K) →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun f y => r y (f (t y))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact (algebraMap ℂ K).toAddMonoidHom.comp (((finite_sum_extension Y).choose.comp R).toAddMonoidHom)

theorem curvePair_eval (r : Y → K →ₗ[ℂ] ℂ)
    (sum : ∀ a : K, (finite_sum_extension Y).choose (fun y => r y a) = 0)
    (one : m = 1) (i : Fin m) (p : Y) (b : Fin m → Y → Fin m → K) :
    curvePair r i p (fun t => (mixedCup b t).det) =
      algebraMap ℂ K ((finite_sum_extension Y).choose (fun y => r y (b i y i))) := by
  letI : Subsingleton (Fin m) := ⟨fun x y => Fin.ext (by omega)⟩
  let t := fun y => (fun j : Fin (m+1) => if j = i.succ then y else p)
  have e : i.castSucc ≠ i.succ := fun h => by have := congrArg Fin.val h; simp at this
  have eq : (fun y => r y (mixedCup b (t y)).det) =
      (fun y => r y (b i y i)) - (fun y => r y (b i p i)) := by
    funext y
    rw [det_eq_elem_of_subsingleton _ i]
    simp [mixedCup,t,e]
  change algebraMap ℂ K ((finite_sum_extension Y).choose (fun y => r y (mixedCup b (t y)).det)) = _
  rw [eq,map_sub,sum,sub_zero]

/-- Evaluation of a degree-zero cochain at a reading. -/
noncomputable def pointTrace (S : ScaleAtlas K Y m) (zero : m = 0) (p : Y) :
    ScaleTrace S where
  trace := { toFun := fun f => f (fun _ => p)
             map_add' := fun _ _ => rfl
             map_zero' := rfl }
  nonzero := by
    letI : IsEmpty (Fin m) := ⟨fun i => by have h := i.isLt; omega⟩
    change (mixedCup (fun _ => S.g) (fun _ => p)).det ≠ 0
    rw [det_isEmpty]
    exact one_ne_zero
  boundary _ _ i := by have h := i.isLt; omega

end Ericksen.AppendixJ
