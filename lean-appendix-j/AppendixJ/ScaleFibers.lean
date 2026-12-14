import AppendixJ.ScaleFiberPivot

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Y : Type*} [Field K] {m : ℕ} {S : ScaleAtlas K Y m}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}
variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}

/-- On a trivialization the three spatial columns are regular. Their
residues are the tangent columns of a closed frame state, read in a
basis including the scale direction. No minor choices occur here. -/
structure ScaleFiber (S : ScaleAtlas K Y m) (A : Matrix (Fin m) (Fin 3) K)
    (h : Fin 3 → K) (Z : Ideal P) (B : Matrix (Fin 17) (Fin 3) P) (y : Y) where
  ρ : S.O y →+* ℂ
  units : DetectsUnits ρ
  L : Matrix (Fin m) (Fin 3) (S.O y)
  b : Fin 3 → S.O y
  hor : L.map (S.O y).subtype = localProjected S A y
  ver : (S.O y).subtype ∘ b = localVertical S A h y
  x : Fin 17 → ℂ
  chart : ChartImmersion Z B (eval x) (L.map ρ) (ρ ∘ b)

variable {y : Y} {φ : P →+* K}

def fiberMatrix (C : ScaleFiber S A h Z B y) :
    Matrix (Option (Fin m)) (Fin 3) (S.O y)
  | none => C.b
  | some i => C.L i

theorem fiberMatrix_generic (C : ScaleFiber S A h Z B y) :
    (fiberMatrix C).map (S.O y).subtype =
      spatialRows (localProjected S A y) (localVertical S A h y) := by
  rw [← C.hor,← C.ver]
  ext i j
  cases i <;> rfl

theorem fiberMatrix_closed (C : ScaleFiber S A h Z B y) :
    (fiberMatrix C).map C.ρ = spatialRows (C.L.map C.ρ) (C.ρ ∘ C.b) := by
  ext i j
  cases i <;> rfl

theorem fiber_ranks (G : ChartImmersion Z B φ A h) (fixed : FixedRanks Z B)
    (C : ScaleFiber S A h Z B y) :
    (C.L.map C.ρ).rank = (localProjected S A y).rank ∧
      ((fiberMatrix C).map C.ρ).rank = (spatialRows A h).rank := by
  have hit : C.x ∈ zeroLocus Z := fun _ hp => C.chart.hit hp
  obtain ⟨i,ni⟩ := C.chart.nonvertex
  rw [eval_X] at ni
  have off : C.x ≠ 0 := fun e => ni (congrFun e i)
  rw [local_projected_rank,fiberMatrix_closed]
  exact equal_chart_ranks (rank_comparison_of_immersion G (fixed _ hit off))
    (rank_comparison_of_immersion C.chart (fixed _ hit off))

/-- A single pair of constant ranks yields the projected minor at every
rank, all three columns in the full-rank case, and the flag cover in
the rank-two case. -/
theorem scale_ranks_of_fibers (G : ChartImmersion Z B φ A h) (fixed : FixedRanks Z B)
    (fiber : ∀ y, ScaleFiber S A h Z B y) :
    ScaleRanks S A h ∧ ((spatialRows A h).rank = 2 → FlagCover S A h) := by
  have vert (y i) : localVertical S A h y i ∈ S.O y := by
    rw [← (fiber y).ver]
    exact ((fiber y).b i).property
  refine ⟨⟨vert,?_,?_⟩,?_⟩
  · intro y
    let C := fiber y
    have r := (fiber_ranks G fixed C).1
    rw [← C.hor] at r
    dsimp only
    rw [← C.hor]
    exact pivot_of_fiber_rank C.units C.L r
  · intro three y
    let C := fiber y
    rw [← fiberMatrix_generic C]
    exact full_pivot_of_fiber_rank C.units _ ((fiber_ranks G fixed C).2.trans three)
  · intro two y
    let C := fiber y
    refine ⟨fun i j => ?_,vert y,?_⟩
    · rw [← C.hor]
      exact (C.L i j).property
    · rw [← fiberMatrix_generic C]
      exact pivot_of_fiber_rank C.units _ ((fiber_ranks G fixed C).2.trans two)

end Ericksen.AppendixJ
