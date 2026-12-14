import AppendixJ.CurveScaleTrace

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 260000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  (Δ : Fin A.dim → Derivation ℂ K K)

theorem GenericSlice.reading_nonempty (G : GenericSlice K Z) (cover : CoversPuncture Z) :
    Nonempty (ProjectiveReading Z) := by
  obtain ⟨x,h,n⟩ := closed_specialization G.φ.toRingHom (X G.p) (G.point.one ▸ one_ne_zero)
  have nz : x ≠ 0 := fun e => n (by simp [e])
  obtain ⟨y,_⟩ := cover x (fun _ hf => h (G.point.hit hf)) nz
  exact ⟨y⟩

theorem slice_direction_normalized (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
    (i : Fin A.dim) : Δ i (G.φ (X (F.T.s i))) = 1 :=
  (act i _).trans ((F.T.dual i i).trans (Pi.single_eq_same i 1))

/-- In dimensions zero and one no global law remains to be supplied.
The choice of the ring of intersection classes is immaterial here. -/
theorem low_dimension_invariants (small : A.dim ≤ 1) (cover : CoversPuncture Z)
    (gen : PolynomialFractions G.φ) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
    (dim : ∀ y : ProjectiveReading Z, ringKrullDim (P ⧸ RingHom.ker (G.localMap y.q)) = A.dim)
    (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) →
      ∃ c : ℂ, algebraMap ℂ K c = a) : Nonempty (ProjectiveInvariants ℤ F Δ) := by
  have charts : G.CurveCharts := fun y => by
    rw [dim]
    exact_mod_cast small
  have norm := slice_direction_normalized F Δ act
  have tr : Nonempty (ScaleTrace F.atlas) := by
    by_cases zero : A.dim = 0
    · obtain ⟨p⟩ := G.reading_nonempty cover
      exact ⟨pointTrace F.atlas zero p⟩
    · let i : Fin A.dim := ⟨0,by omega⟩
      exact curve_scale_trace F gen (by omega) i (Δ i) (norm i) constant charts
  obtain ⟨T⟩ := tr
  exact ⟨⟨T,fun _ large => (by omega),fun _ one j =>
    ⟨projectiveResidues F gen one j (Δ j) (norm j) charts constant⟩⟩⟩

end Ericksen.AppendixJ
