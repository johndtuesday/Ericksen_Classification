import Ericksen.ScrewOrderedWords
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)
/-- Fixed-coordinate Gram entries obey the source rotation identity throughout
a neighborhood; the marked ruler is held constant during differentiation. -/
theorem screw_gram_turn_germ {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (pr : 0<r) (ss : s.spin≠0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) (i j : Fin 3) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    let ω := Real.sqrt (dot s.spin s.spin)
    lieReading (fun y => sourceGram f D y i j) s.field =ᶠ[𝓝 f.chart.base.coords]
      fun y => ω*(slotSign i*sourceGram f D y (rotatedIndex i) j+slotSign j*sourceGram f D y i (rotatedIndex j)) := by
  intro D ω
  filter_upwards [based_meridian_rebase f,eventually_eventually_nhds.mpr push] with x re matchQ
  obtain ⟨hx,g,chart,_⟩ := re
  have pushq : forwardMatch g s t := by unfold forwardMatch; rw [chart]; exact matchQ
  have eq := matched_gram_rate g s t pushq (D i) (D j)
  unfold placed at eq
  rw [chart] at eq
  let L := fderiv ℝ (placed f.chart) x
  change lieReading (fun y => sourceGram f D y i j) s.field x=
    -(dot (L (s.rotation (D i))) (L (D j))+dot (L (D i)) (L (s.rotation (D j)))) at eq
  rw [eq,screw_rotation_word_slot f pos inj s ss pr i,screw_rotation_word_slot f pos inj s ss pr j,map_smul,map_smul]
  change -(((_ • _) ⬝ᵥ _)+(_ ⬝ᵥ (_ • _)))=_
  rw [smul_dotProduct,dotProduct_smul]
  change -((-ω*slotSign i)*(_ ⬝ᵥ _)+(-ω*slotSign j)*(_ ⬝ᵥ _))=ω*(slotSign i*(_ ⬝ᵥ _)+slotSign j*(_ ⬝ᵥ _))
  ring

/-- The original material Gram obeys angular equivariance through every
ordered Cartesian derivative, with a rotation term for each slot. -/
theorem screw_word_turn_germ {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (pr : 0<r) (ss : s.spin≠0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (w : List (Fin 3)) (i j : Fin 3) :
    let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
    let F := fun w i j => rulerWord D (fun y => sourceGram f D y i j) w
    let ω := Real.sqrt (dot s.spin s.spin)
    lieReading (F w i j) s.field =ᶠ[𝓝 f.chart.base.coords]
      fun y => ω*turnWord w i j (fun v a b => F v a b y) := by
  intro D F ω
  induction w with
  | nil => exact screw_gram_turn_germ f s t pr ss pos inj push i j
  | cons a w ih =>
    filter_upwards [ih.eventuallyEq_nhds,f.chart.openSource.mem_nhds f.chart.hasBase] with x germ hx
    have reg (v k l) : DifferentiableAt ℝ (F v k l) x := (source_word_smooth f D hx v k l).differentiableAt (by simp)
    have law := spin_constant_commutation s (D a) (F w i j) ((source_word_smooth f D hx w i j).of_le (by decide))
    rw [germ.fderiv_eq,((turn_word_diff w i j reg).hasFDerivAt.const_mul ω).fderiv,screw_rotation_word_slot f pos inj s ss pr a,map_smul,smul_eq_mul] at law
    change lieReading (F (a::w) i j) s.field x=ω*fderiv ℝ (fun y => turnWord w i j (fun v k l => F v k l y)) x (D a)-
      (-ω*slotSign a)*F (rotatedIndex a::w) i j x at law
    rw [turn_word_derivative w i j reg] at law
    change _=ω*(slotSign a*F (rotatedIndex a::w) i j x+turnWord w i j (fun v k l => fderiv ℝ (F v k l) x (D a)))
    rw [law]; ring


end
end Ericksen.Plane.CylinderModes
