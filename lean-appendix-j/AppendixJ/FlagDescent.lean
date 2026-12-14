import AppendixJ.FlagPivot

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] {m : ℕ}
variable {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}

def FlagCover (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) :=
  ∀ x, TwoRowMinor (S.O x) (localProjected S A x) (localVertical S A h x)

/-- Local exact sequences with an intrinsic description of the plane and
the line. The choice of one projected row is allowed to vary by chart. -/
structure ScaleFlag (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) where
  l : X → Fin m
  i : X → Fin 3
  j : X → Fin 3
  k : X → Fin 3
  pivot : ∀ x, CurvePivot (S.O x) (localProjected S A x (l x)) (localVertical S A h x)
    (i x) (j x) (k x)
  frame : ∀ x, LocalFlag (S.O x) (localProjected S A x (l x)) (localVertical S A h x) (k x)
  plane : ∀ x z, z ⬝ᵥ localProjected S A x (l x) = 0 ↔ A *ᵥ z = 0

theorem build_scale_flag (low : A.rank ≤ 1) (cover : FlagCover S A h) :
    Nonempty (ScaleFlag S A h) := by
  have one (x) := (local_projected_rank S A x).le.trans low
  choose l i j k P using fun x => flag_pivot_of_minor (one x) (cover x)
  exact ⟨⟨l,i,j,k,P,fun x => Classical.choice (pivot_local_flag (P x)),
    fun x z => (pivot_projected_zero (one x) (P x) z).trans
      (projection_kernel_invariant S A x z)⟩⟩

variable (C : ScaleFlag S A h)

def flagRow (x : X) := localProjected S A x (C.l x)

theorem flag_weight (x : X) (z : Fin 3 → K) (hz : A *ᵥ z = 0) :
    z ⬝ᵥ localVertical S A h x = S.σ x * (h ⬝ᵥ z) := by
  rw [dotProduct_comm,vertical_action,hz,dotProduct_zero,sub_zero]

theorem flag_scale_change (x y : X) (z : Fin 3 → K) (hz : z ⬝ᵥ flagRow C x = 0) :
    z ⬝ᵥ localVertical S A h y = (S.σ y / S.σ x) * (z ⬝ᵥ localVertical S A h x) := by
  have e := (C.plane x z).mp hz
  rw [flag_weight y z e,flag_weight x z e,← mul_assoc,div_mul_cancel₀ _ (S.nz x)]

theorem flag_line (x : X) (z : Fin 3 → K) :
    z ⬝ᵥ flagRow C x = 0 ∧ z ⬝ᵥ localVertical S A h x = 0 ↔ spatialRows A h *ᵥ z = 0 := by
  rw [spatial_rows_apply,flagRow,C.plane]
  constructor
  · rintro ⟨a,b⟩
    rw [flag_weight x z a] at b
    exact ⟨a,(mul_eq_zero.mp b).resolve_left (S.nz x)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,by rw [flag_weight x z a,b,mul_zero]⟩

def motionTransition (x y : X) := (C.frame x).q ⬝ᵥ flagRow C y

theorem motion_change (x y : X) (z : Fin 3 → K) :
    z ⬝ᵥ flagRow C y = (z ⬝ᵥ flagRow C x) * motionTransition C x y := by
  let u := z - (z ⬝ᵥ flagRow C x) • (C.frame x).q
  have n : u ⬝ᵥ flagRow C x = 0 := by
    simp [u,sub_dotProduct,smul_dotProduct,flagRow,(C.frame x).horizontal.2.1]
  have t := (C.plane y u).mpr ((C.plane x u).mp n)
  exact sub_eq_zero.mp (by simpa only [u,sub_dotProduct,smul_dotProduct,smul_eq_mul] using t)

theorem motion_identity (x : X) : motionTransition C x x = 1 := (C.frame x).horizontal.2.1

theorem motion_cocycle (x y z : X) :
    motionTransition C x y * motionTransition C y z = motionTransition C x z :=
  (motion_change C y z (C.frame x).q).symm

theorem motion_nonzero (x y : X) : motionTransition C x y ≠ 0 := by
  intro h
  have e := motion_cocycle C x y x
  rw [h,zero_mul,motion_identity] at e
  exact zero_ne_one e

def killingTransition (x y : X) := (C.frame x).v (C.k y)

theorem killing_change (x y : X) :
    (C.frame x).v = killingTransition C x y • (C.frame y).v := by
  have e := (flag_line C x _).mp ⟨(C.frame x).killing.2.1,(C.frame x).killing.2.2.1⟩
  obtain ⟨p,q⟩ := (flag_line C y _).mpr e
  unfold flagRow at p
  unfold killingTransition
  simpa only [p,q,zero_smul,zero_add] using
    flag_decomposition (C.pivot y) (C.frame y) (C.frame x).v

theorem killing_cocycle (x y z : X) :
    killingTransition C x y * killingTransition C y z = killingTransition C x z :=
  (congrFun (killing_change C x y) (C.k z)).symm

theorem killing_nonzero (x y : X) : killingTransition C x y ≠ 0 := by
  intro h
  have e := killing_cocycle C x y x
  rw [h,zero_mul,show killingTransition C x x = 1 from (C.frame x).killing.2.2.2] at e
  exact zero_ne_one e

end Ericksen.AppendixJ
