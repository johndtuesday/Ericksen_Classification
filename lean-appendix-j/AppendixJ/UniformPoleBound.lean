import AppendixJ.PoleClearing

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open LinearMap Module

theorem uniform_image {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (f : V →ₗ[ℂ] W) (fin : FiniteImage f) (L : ℕ → Submodule ℂ V)
    (inc : Monotone L) (all : ∀ x, ∃ n, ∃ y ∈ L n, f y = f x) :
    ∃ n, ∀ x, ∃ y ∈ L n, f y = f x := by
  classical
  haveI := (Submodule.fg_iff_finiteDimensional _).mp fin
  let b := Module.finBasis ℂ (LinearMap.range f)
  choose x hx using fun i => (b i).property
  choose m y hy eq using fun i => all (x i)
  let n := Finset.univ.sup m
  refine ⟨n, fun v => ⟨∑ i, b.repr (f.rangeRestrict v) i • y i, ?_, ?_⟩⟩
  · exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (inc (Finset.le_sup (f := m) hi) (hy i)))
  · have u := congrArg (LinearMap.range f).subtype (b.sum_repr (f.rangeRestrict v))
    simp only [map_sum,map_smul,eq,hx]
    simp only [map_sum,map_smul] at u
    exact u

variable {Y K : Type} [Field K] [Algebra ℂ K] {O : Y → Subring K}
  (U : ∀ y, ResidueCoordinate (O y)) (S : Finset Y) (h : K)

/-- Lift an entire band of principal parts with a single bound on
the auxiliary poles. The image of the band has finite rank. -/
theorem uniform_pole_bound (inside : ∀ y ∈ S, h ∉ O y) (away : ∀ y ∉ S, h ∈ O y)
    (nz : h ≠ 0) (poles : ∀ a : K, {y | a ∉ O y}.Finite)
    (approx : ∀ v : ↥S → K, ∃ a : K, ∀ i : ↥S, v i - a ∈ O i.val) :
    ∃ n : ℕ, ∀ x : (i : ↥S) → (U i.val).space, ∃ b : K,
      (∀ y ∉ S, h^n * b ∈ O y) ∧ ∀ i : ↥S, h * ((x i : K) - b) ∈ O i.val := by
  let W := selectedCoordinates U S
  let L := fun n => (shiftedSpace U S h n).comap (regularInclusion W)
  have inc : Monotone L := fun _ _ le =>
    Submodule.comap_mono (shiftedSpace_increase U S h away le)
  have all : ∀ x, ∃ n, ∃ y ∈ L n, blockPolar W h y = blockPolar W h x := by
    intro x
    obtain ⟨n,b,p,r⟩ := match_principal_band U S h inside away nz poles approx x
    let w : (i : ↥S) → (U i.val).space := fun i => ⟨b,(r i).1⟩
    refine ⟨n,w,⟨b,p,fun _ => rfl⟩,?_⟩
    symm
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (blockPolar_zero W h _).mpr fun i => (r i).2
  obtain ⟨n,lift⟩ := uniform_image _ (blockPolar_finite W h) L inc all
  refine ⟨n,fun x => ?_⟩
  obtain ⟨y,⟨b,p,e⟩,eq⟩ := lift x
  refine ⟨b,p,fun i => ?_⟩
  let z : (k : ↥S) → (W k).space := x
  have r := (blockPolar_zero W h (z-y)).mp (by rw [map_sub,eq,show z = x from rfl,sub_self]) i
  rw [← e i]
  exact r

end Ericksen.AppendixJ
