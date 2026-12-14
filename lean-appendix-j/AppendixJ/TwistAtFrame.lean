import AppendixJ.MotionCofactor
import AppendixJ.FlagGrid

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1450000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} {A : ConeDifferential Z B}
  {G : GenericSlice K Z} {unit : G.globalUnits} (F : SliceFrames A (G.cover unit))
  {h p v : Fin 3 → K} (C : ScaleFlag F.atlas F.T.A h)
  (hp : F.T.A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : F.T.A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0)

include C hp ep hv ev

/-- The regular vertical coordinate is a local solution with output
weight one. It annihilates the kernel and evaluates to the scale on p. -/
theorem SliceFrames.dilation_local : LocalTwist G (dilationTest v p) 0 1 := by
  intro y
  let b := localVertical F.atlas F.T.A h y
  have a : v ⬝ᵥ b = 0 := by unfold b; rw [flag_weight y v hv,ev,mul_zero]
  have g : p ⬝ᵥ b = (G.φ (X y.q))⁻¹ := by
    unfold b
    rw [flag_weight y p hp,ep,mul_one]
    rfl
  refine ⟨b,(C.pivot y).row₂,?_⟩
  change _ ⬝ᵥ _ = (0:K) ∧ _ ⬝ᵥ _ = _
  rw [pow_one,pow_zero,dotProduct_smul,dotProduct_smul,a,g,smul_zero,smul_eq_mul,
    mul_inv_cancel₀ (G.survives y.slice)]
  trivial

theorem SliceFrames.kernel_local (i : Fin 3) :
    LocalTwist G (kernelTest v (motionCofactor p v i)) 1 0 := by
  intro y
  obtain ⟨u,reg,eq⟩ := motionCofactor_local C hp ep hv ev y i
  refine ⟨u,reg,?_⟩
  change v ⬝ᵥ (_ • u) = _ * _
  rw [pow_zero,one_smul,pow_one,eq]
  change ((G.φ (X y.q))⁻¹)⁻¹ * _ = _
  rw [inv_inv]

/-- A common threshold for the scale lift and the three lifts of
motion coordinates. It is independent of the motion index. -/
theorem SliceFrames.flag_cutoffs (cover : CoversPuncture Z) :
    ∃ N, (∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) ∧
      ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤
        (kernelTest v (motionCofactor p v i)).lifts (gradeImage G n) := by
  obtain ⟨b,hb⟩ := twist_cutoff G _ 0 1 cover (F.dilation_local C hp ep hv ev)
  choose k hk using fun i => twist_cutoff G _ 1 0 cover (F.kernel_local C hp ep hv ev i)
  refine ⟨max b (Finset.univ.sup k),fun n hn => hb n ((le_max_left _ _).trans hn),?_⟩
  intro n hn i
  exact hk i n ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans ((le_max_right _ _).trans hn))

end Ericksen.AppendixJ
