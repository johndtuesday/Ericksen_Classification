import Ericksen.HelicityTransportJet
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
open scoped ComplexConjugate
local notation "D" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- The positively oriented complex coordinate for a Cartesian pair. -/
def planarComplexCoord : D ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

/-- Linear and antilinear coefficients of the oriented real matrix. -/
def planarComplexParts (L : M) : ℂ × ℂ :=
  (⟨(L 0 0+L 1 1)/2,(L 1 0-L 0 1)/2⟩,⟨(L 0 0-L 1 1)/2,(L 1 0+L 0 1)/2⟩)

/-- In the oriented coordinate Lz is αz+β conjugate(z); the determinant
is exactly the difference of the two squared coefficient lengths. -/
theorem planar_complex_split (L : M) :
    let (α,β):=planarComplexParts L
    (∀ z : ℂ,planarComplexCoord (L.mulVec (planarComplexCoord.symm z))=α*z+β*conj z) ∧
    L.det=‖α‖^2-‖β‖^2 := by
  dsimp only [planarComplexParts]
  constructor
  · intro z
    have coord (v : D) : planarComplexCoord v=⟨v 0,v 1⟩:=by
      apply Complex.ext <;> simp [planarComplexCoord,Complex.equivRealProdCLM_symm_apply]
    rw [coord];apply Complex.ext <;>
      simp [planarComplexCoord,mulVec,dotProduct,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring
  · rw [Complex.sq_norm,Complex.sq_norm];simp [Complex.normSq_apply,det_fin_two];ring

/-- A negative determinant gives strict dominance of the reflected part,
including a quantitative positive margin to absorb a nonlinear remainder. -/
theorem planar_orientation_margin (L : M) (det : L.det<0) :
    ‖(planarComplexParts L).1‖ < ‖(planarComplexParts L).2‖ := by
  have h:=(planar_complex_split L).2
  change L.det=‖(planarComplexParts L).1‖^2-‖(planarComplexParts L).2‖^2 at h
  exact lt_of_not_ge fun bad=>by
    have sq:=pow_le_pow_left₀ (norm_nonneg _) bad 2
    linarith only [h,det,sq]

/-- The translated nonlinear field in the positive complex coordinate. -/
def planarComplexField (X : D → D) (p : D) (z : ℂ) : ℂ :=
  planarComplexCoord (X (planarComplexCoord.symm z+p))

/-- At a differentiable zero of negative determinant, the actual field is
strictly closer to β conjugate(z) than its distance to zero on a punctured disk. -/
theorem planar_reflection_disk {X : D → D} (p : D) (L : M) (zero : X p=0)
    (dx : HasFDerivAt X L.mulVecLin.toContinuousLinearMap p) (det : L.det<0) :
    let F:=planarComplexField X p;let β:=(planarComplexParts L).2
    ∃ R : ℝ,0<R ∧ ∀ z : ℂ,0<‖z‖ → ‖z‖<R → ‖F z-β*conj z‖<‖β*conj z‖ := by
  intro F β
  let α:=(planarComplexParts L).1
  let ε:=(‖β‖-‖α‖)/2
  have ep : 0<ε:=by dsimp [ε];linarith only [planar_orientation_margin L det]
  have at0 : HasFDerivAt (fun z : ℂ=>planarComplexCoord.symm z+p) planarComplexCoord.symm.toContinuousLinearMap 0 :=
    planarComplexCoord.symm.hasFDerivAt.add_const p
  have xp : planarComplexCoord.symm (0:ℂ)+p=p := by simp
  have der:=planarComplexCoord.hasFDerivAt.comp 0 ((xp.symm ▸ dx : HasFDerivAt X _ (planarComplexCoord.symm 0+p)).comp 0 at0)
  have est:=der.isLittleO.bound ep
  have own : F 0=0:=by simp [F,planarComplexField,zero]
  have localest : ∀ᶠ z in 𝓝 (0:ℂ),‖F z-(α*z+β*conj z)‖≤ε*‖z‖ := by
    filter_upwards [est] with z hz
    change ‖F z-F 0-planarComplexCoord (L.mulVec (planarComplexCoord.symm (z-0)))‖≤_ at hz
    simpa only [own,sub_zero,(planar_complex_split L).1] using hz
  obtain ⟨R,hr,ball⟩:=Metric.mem_nhds_iff.mp localest
  refine ⟨R,hr,fun z nz small=>?_⟩
  have err:=ball (by simpa [Metric.mem_ball] using small)
  calc
    ‖F z-β*conj z‖ = ‖(F z-(α*z+β*conj z))+α*z‖ := by congr 1;ring
    _ ≤ ‖F z-(α*z+β*conj z)‖+‖α*z‖ := norm_add_le .. 
    _ ≤ ε*‖z‖+‖α‖*‖z‖ := by rw [norm_mul];exact add_le_add_right err _
    _ < ‖β*conj z‖ := by
      rw [norm_mul,Complex.norm_conj,←add_mul]
      apply mul_lt_mul_of_pos_right _ nz
      dsimp [ε,α,β];linarith only [planar_orientation_margin L det]

end
end Ericksen.Plane.Dilation
