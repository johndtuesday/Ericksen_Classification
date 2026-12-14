import AppendixJ.FlagDimension

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {F : CurveFrame K} {p v : Fin 3 → K}

/-- The identification of the tangent chart with derivations after the
dimension reduction. The differential of fₓ is a local cotangent basis.
δ reads a differential in the chosen rational tangent direction. -/
structure CurveDifferential (S : ScaleAtlas K X m) (A : Matrix (Fin m) (Fin 3) K)
    (F : CurveFrame K) where
  t : Fin m
  δ : Derivation ℂ K K
  f : X → K
  spatial : ∀ i u, F.D i u = A t i * δ u
  coordinate : ∀ x l i, (S.M x * A) l i = F.D i (f x)
  change : ∀ x i, (S.g x ᵥ* A) i = F.D i (S.σ x) / S.σ x

variable (B : CurveDifferential S A F)

include B in
theorem differential_vertical {a : K} {z : Fin 3 → K} (hz : A *ᵥ z = 0)
    (rate : F.h ⬝ᵥ z = a) : VerticalTriple F z a := by
  have e : z ⬝ᵥ A B.t = 0 := (dotProduct_comm _ _).trans (congrFun hz B.t)
  refine ⟨fun u => ?_,(dotProduct_comm _ _).trans rate⟩
  simp only [B.spatial,← mul_assoc,← Finset.sum_mul]
  exact (congrArg (fun w => w * B.δ u) e).trans (zero_mul _)

theorem differential_projection (x : X) (l : Fin m) :
    localProjected S A x l = baseRow F (S.σ x) (B.f x) := by
  funext i
  change S.σ x * (S.M x * A) l i = _
  rw [B.coordinate]
  rfl

include B in
theorem differential_dilation (x : X) :
    localVertical S A F.h x = localScaleRow F (S.σ x) := by
  funext i
  change S.σ x * (F.h i - (S.g x ᵥ* A) i) = S.σ x * F.h i - F.D i (S.σ x)
  rw [B.change,mul_sub,mul_div_cancel₀ _ (S.nz x)]

variable (C : ScaleFlag S A F.h)

include B C in
theorem differential_charts (loc : ScalePlaces D S) (L : CurveLines D)
    (ls : L.scaleFrame = S.σ) (lk : L.kernelFrame = (fun x => v (C.k x))) :
    MovingCharts L F v := by
  intro x
  refine ⟨B.f x,C.i x,C.j x,C.k x,?_,congrFun lk x⟩
  have r := C.pivot x
  rw [loc.rings,differential_projection B,differential_dilation B] at r
  rw [ls]
  exact r

/-- A row annihilating the two lifts kills the entire vertical plane. -/
theorem vertical_annihilator (C : ScaleFlag S A F.h) (x : X)
    (hp : A *ᵥ p = 0) (ep : F.h ⬝ᵥ p = 1)
    (hv : A *ᵥ v = 0) (ev : F.h ⬝ᵥ v = 0) (nv : v ≠ 0)
    {w : Fin 3 → K} (wp : p ⬝ᵥ w = 0) (wv : v ⬝ᵥ w = 0)
    {z : Fin 3 → K} (hz : A *ᵥ z = 0) : z ⬝ᵥ w = 0 := by
  let u := z - (F.h ⬝ᵥ z) • p
  have zero : spatialRows A F.h *ᵥ u = 0 := by
    rw [spatial_rows_apply]
    simp [u,mulVec_sub,mulVec_smul,hz,hp,dotProduct_sub,dotProduct_smul,ep]
  obtain ⟨a,b⟩ := (flag_line C x u).mpr zero
  obtain ⟨d,e⟩ := (flag_line C x v).mpr ((spatial_rows_apply A F.h v).mpr ⟨hv,ev⟩)
  let r := u (C.k x) / v (C.k x)
  have eq : u = r • v := by
    unfold flagRow at a d
    apply pivot_coordinates_unique (C.pivot x)
    · rw [smul_dotProduct,d,smul_zero,a]
    · rw [smul_dotProduct,e,smul_zero,b]
    · exact (div_mul_cancel₀ _ (kernel_slot_nonzero C hv ev nv x)).symm
  have q := congrArg (fun y => y ⬝ᵥ w) eq
  simpa [u,sub_dotProduct,smul_dotProduct,wp,wv] using q

end Ericksen.AppendixJ
