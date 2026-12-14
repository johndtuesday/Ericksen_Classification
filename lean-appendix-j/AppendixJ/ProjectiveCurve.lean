import AppendixJ.ProjectiveResidues

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} {F : SliceFrames A (G.cover unit)}
  {i : Fin A.dim} {δ : Derivation ℂ K K}
  (R : ProjectiveResidues F i δ) (gen : PolynomialFractions G.φ) (one : A.dim = 1)

/-- Subtracting the value in the residue field strictly raises order,
unless the function was already equal to its value. -/
theorem ProjectiveResidues.residue_value (y : ProjectiveReading Z) (a : K)
    (z : (R.orders gen one).ord y a = 0) :
    ∃ c : ℂ, a = algebraMap ℂ K c ∨ 0 < (R.orders gen one).ord y (a - algebraMap ℂ K c) := by
  let H := R.tests gen one y
  let U := G.regular y.slice
  let b : G.ring y.q y.x := ⟨a,H.regular_of_zero _ z⟩
  let c := U.ρ b
  let w := b - U.ψ (C c)
  have e : (w : K) = a - algebraMap ℂ K c :=
    congrArg (fun u => a-u) ((G.switchPivot y.slice).φ.commutes c)
  have van : U.ρ w = 0 := by
    have h : U.ρ (U.ψ (C c)) = c := (DFunLike.congr_fun U.residue _).trans (eval_C _)
    rw [show w = b - U.ψ (C c) from rfl,map_sub,h]
    exact sub_self _
  refine ⟨c,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have nz : (w : K) ≠ 0 := e.symm ▸ sub_ne_zero.mpr ne
  rw [← e]
  exact lt_of_le_of_ne (H.nonnegative _ nz w.property) (fun eq =>
    ((H.unit_of_zero _ nz w.property eq.symm).map U.ρ).ne_zero van)

noncomputable def ProjectiveResidues.scalar (R : ProjectiveResidues F i δ)
    (gen : PolynomialFractions G.φ) (one : A.dim = 1) :
    ScalarResidues (R.orders gen one) δ (F.parameter i) where
  res := R.res
  logarithm y a _ := (R.tests gen one y).cast_index a
  regular := R.regular
  total := R.total
  residueField := R.residue_value gen one

/-- The sole remaining input specific to a curve is a family of residue
functionals with two local tests and the global residue theorem. -/
structure ProjectiveInvariants (S : Type) [CommRing S] (F : SliceFrames A (G.cover unit))
    (Δ : Fin A.dim → Derivation ℂ K K) where
  trace : ScaleTrace F.atlas
  intersection : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
    IntersectionInput S F.atlas F.T.A (verticalRow B G.φ.toRingHom G.p)
  residues : (spatialRows F.T.A (verticalRow B G.φ.toRingHom G.p)).rank = 2 →
    A.dim = 1 → ∀ j : Fin A.dim, Nonempty (ProjectiveResidues F j (Δ j))

noncomputable def ProjectiveInvariants.toSlice {S : Type} [CommRing S]
    {Δ : Fin A.dim → Derivation ℂ K K} (H : ProjectiveInvariants S F Δ)
    (gen : PolynomialFractions G.φ) (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j) :
    SliceInvariants S F where
  trace := H.trace
  intersection := H.intersection
  curve rk dim := by
    let j : Fin A.dim := ⟨0,by rw [dim]; decide⟩
    obtain ⟨L⟩ := H.residues rk dim j
    exact ⟨⟨j,Δ j,(act j _).trans ((F.T.dual j j).trans (Pi.single_eq_same j 1)),
      L.orders gen dim,L.places gen dim,L.scalar gen dim⟩⟩

end Ericksen.AppendixJ
