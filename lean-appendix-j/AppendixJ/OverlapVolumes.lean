import AppendixJ.VolumeIdeal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} {unit : G.globalUnits}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  (F : SliceFrames A (G.cover unit)) (Δ : Fin A.dim → Derivation ℂ K K)
  (act : ∀ j n, Δ j (G.φ (X n)) = F.T.H n j)
  (π : FiniteBracketMap G A.dim)
local notation "L" => Fin (A.dim+1)

/-- Clear exactly the sections allowed to vanish off the overlap. The
omitted section q never appears in the denominator. -/
theorem SliceFrames.overlap_volume (cover : CoversPuncture Z) {p q : L} (hp : p ≠ q)
    {u : K} (hu : (F.projectionCharts π.f π.nz Δ act).extendsAt q u) :
    ∃ N : ℕ, (G.normalizedMap π.f p (∏ j ∈ Finset.univ.erase q, π.f j)) ^ N * u ∈
      wedgeModule (G.normalizedMap π.f p).range.toSubring
        (coordinateRows (G.normalizedMap π.f p) Δ) := by
  let ψ := G.normalizedMap π.f p
  let D := ∏ j ∈ Finset.univ.erase q, π.f j
  let H := volumeDenominators ψ Δ u
  have mem : D ∈ vanishingIdeal (zeroLocus H) := by
    intro x hx
    by_contra hn
    have ker (g : P) (hg : ψ g = 0) : eval x g = 0 := hx g (volume_kernel ψ Δ u g hg)
    have hit : x ∈ zeroLocus Z := fun g hg => ker g (G.normalized_hit p (π.nz p) g hg)
    have norm : ψ (π.f p) = 1 := (G.section_ratio π.system p p).trans (div_self (π.nz p))
    have val := ker (π.f p - 1) (by rw [map_sub,norm,map_one,sub_self])
    rw [map_sub,map_one,sub_eq_zero] at val
    obtain ⟨y,t,e⟩ := cover x hit (fun eq => BracketSection.origin (π.weight p) (eq ▸ val))
    have hy : ∀ j, j ≠ q → y ∈ (F.projectionCharts π.f π.nz Δ act).U j := by
      intro j hj
      apply G.open_of_value (π.weight j) y
      rw [e,BracketSection.rescale (π.weight j)]
      apply mul_ne_zero t.ne_zero
      unfold D at hn
      rw [map_prod] at hn
      exact Finset.prod_ne_zero_iff.mp hn j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    obtain ⟨d,nd,inv,hdu⟩ := clear_local_volume ψ Δ (G.ring y.q y.x)
      (G.section_fraction _ (π.nz p) y (hy p hp).1)
      (F.atlas.M y) (F.atlas.basis y) ((F.differentials Δ act).coordinate y) u (hu y hy)
    obtain ⟨g,hg⟩ := d.property
    change ψ g = (d : K) at hg
    have gd : g ∈ H := by
      change ψ g * u ∈ wedgeModule _ _
      rwa [hg]
    exact G.unit_value (π.weight p) x val y t e g (show ψ g ≠ 0 by rwa [hg])
      (show (ψ g)⁻¹ ∈ G.ring y.q y.x by rwa [hg]) (hx g gd)
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  obtain ⟨N,h⟩ := mem
  refine ⟨N,?_⟩
  rw [← map_pow]
  exact h

end Ericksen.AppendixJ
