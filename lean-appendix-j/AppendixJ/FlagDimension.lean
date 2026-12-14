import AppendixJ.FlagDegree
import AppendixJ.FlagChern

namespace Ericksen.AppendixJ
open Matrix
variable {K X R : Type*} [Field K] {m : ℕ} {S : ScaleAtlas K X m}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}

/-- Only in dimension at least two, use the second-degree Whitney
formulas for the two sequences of this flag and the signs after
intersection with the remaining powers of the scale class. -/
structure FlagIntersection (R : Type*) [CommRing R] (C : ScaleFlag S A h) where
  classes : FirstClasses S R
  q : R
  second : q + classes.c (planeTransition C) * classes.c (motionTransition C) = 0
  prod : q = classes.c (killingTransition C) * classes.c (scaleTransition S)
  deg : R →+ ℤ
  ample : 0 < deg (classes.c (scaleTransition S)^2)
  mixed : 0 ≤ deg (classes.c (scaleTransition S) * classes.c (motionTransition C))
  generated : 0 ≤ deg (classes.c (motionTransition C)^2)

def IntersectionInput (R : Type*) [CommRing R] (S : ScaleAtlas K X m)
    (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) : Prop :=
  2 ≤ m → ∀ C : ScaleFlag S A h, Nonempty (FlagIntersection R C)

theorem flag_dimension [CommRing R] (top : ScaleTop S) (C : ScaleFlag S A h)
    (inter : IntersectionInput R S A h) : m = 1 := by
  obtain ⟨x,_⟩ := top 0 (fun y _ => (S.O y).zero_mem)
  have pos := (Nat.zero_le (C.l (x 0)).val).trans_lt (C.l (x 0)).isLt
  by_contra ne
  obtain ⟨N⟩ := inter (by omega) C
  obtain ⟨first,add⟩ := flag_first_classes C N.classes
  exact ne (moving_dimension_one first N.second add N.prod pos
    (fun _ => ⟨N.deg,N.ample,N.mixed,N.generated⟩))

theorem rank_two_flag [CommRing R] (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (two : (spatialRows A h).rank = 2) (cover : FlagCover S A h)
    (inter : IntersectionInput R S A h) :
    m = 1 ∧ Nonempty (ScaleFlag S A h) ∧
    ∃ p v : Fin 3 → K, A *ᵥ p = 0 ∧ h ⬝ᵥ p = 1 ∧ A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧ v ≠ 0 := by
  have top := scale_top_of_trace T
  obtain ⟨_,p,v,hp,ep,hv,ev,nv,_⟩ := scale_two_generators top rk (by omega)
  have drop := projection_rank_drop hp ep
  obtain ⟨C⟩ := build_scale_flag (by omega) cover
  exact ⟨flag_dimension top C inter,⟨C⟩,p,v,hp,ep,hv,ev,nv⟩

end Ericksen.AppendixJ
