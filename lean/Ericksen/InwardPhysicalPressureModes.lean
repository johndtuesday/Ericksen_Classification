import Ericksen.InwardRiccatiGerm
import Ericksen.FiniteSpectralRoots

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Freezing a mixed physical strain block fixes the signs of its two normalized
scales and excludes a zero determinant in the pressure elimination. -/
theorem inward_physical_pressure_range {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l α β δ p : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ) :
    0<α/δ ∧ 0<β/δ ∧ inwardPressureDelta (α/δ) (β/δ) p≠0 := by
  have diag (i : Fin 3) : 0<mixedStrainBlock (α+β*p^2) β (β*p) δ i i :=
    block ▸ physical_strain_diagonal_pos pos inj mem i
  have pb : 0<β := diag 1
  have pd : 0<δ := diag 2
  have spec (t : ℝ) : (δ-t)*transversePencil α β p t=(d 0-t)*(d 1-t)*(d 2-t) := by
    have h := frame_pencil_det _ d (physical_direction_matrix pos inj mem) t
    rw [←(show cylindricalMatrix d G o=_ from strain_factor d G o),block] at h
    rw [Fin.prod_univ_three] at h
    rw [←h]
    simp [transversePencil,mixedStrainBlock,det_fin_three,Matrix.one_apply]
    ring
  have total : 0<α*β*δ := by
    have h := spec 0
    simp only [sub_zero,transversePencil] at h
    nlinarith only [h,mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)]
  have pa : 0<α := pos_of_mul_pos_left (pos_of_mul_pos_left total pd.le) pb.le
  refine ⟨div_pos pa pd,div_pos pb pd,fun zero => simple_spectrum_gap α β δ p d inj spec ?_⟩
  unfold inwardPressureDelta at zero
  unfold axialGap
  field_simp [pd.ne'] at zero
  apply (mul_eq_zero.mp (show ((α-δ)*(β-δ)-β*δ*p^2)*δ=0 by linear_combination zero)).resolve_right pd.ne'

/-- Resolve the actual radial-axial and angular-axial strain components into
the two growing modes, in the manuscript's order (E,b). -/
def inwardModePair {d : V} {G H k l : ℝ} {o} (C : IdealTangentChart (actualLocus d G H k l) o)
    (β δ p : ℝ) :
    growingSpace (fderiv ℝ (chartField C (stateField d G 0)) 0) →L[ℝ] ℝ×ℝ :=
  let A := fderiv ℝ (chartField C (stateField d G 0)) 0
  let M := (observedDifferential d G H k l o).toContinuousLinearMap.comp (growingSpace A).subtypeL
  let read := fun i : Fin 5 => (ContinuousLinearMap.proj (φ:=fun _ : Fin 5 => ℝ) i).comp M
  (δ⁻¹ • (read 3-p • read 2)).prod (β⁻¹ • read 2)

/-- These two explicitly normalized strain differentials detect every growing
ideal-tangent mode, including on a singular fixed-data locus. -/
theorem inward_physical_mode_pair_injective {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l α β δ p : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock (α+β*p^2) β (β*p) δ) (mix : β*p≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (C : IdealTangentChart (actualLocus d G H k l) o) : Function.Injective (inwardModePair C β δ p) := by
  let V := observedDifferential d G H k l o
  let A := fderiv ℝ (chartField C (stateField d G 0)) 0
  have lin := (physical_chart_field_laws pos inj C 0 rf).2.2.1
  have fix (u : growingSpace A) : V u.val=responseGenerator (angularResponseFactor (α+β*p^2) β (β*p)) (V u.val) := by
    have h := mixed_observed_radial pos inj mem block mix rf zf u.val
    dsimp only at h
    rw [←lin,show fderiv ℝ (chartField C (stateField d G 0)) 0 u.val=u.val from sub_eq_zero.mp u.property] at h
    exact h
  have diag (i : Fin 3) : 0<mixedStrainBlock (α+β*p^2) β (β*p) δ i i :=
    block ▸ physical_strain_diagonal_pos pos inj mem i
  have βn : β≠0 := (diag 1).ne'
  have δn : δ≠0 := (diag 2).ne'
  intro u v h
  have b : β⁻¹*(V u.val 2)=β⁻¹*(V v.val 2) := congrArg Prod.snd h
  have e : δ⁻¹*(V u.val 3-p*(V u.val 2))=δ⁻¹*(V v.val 3-p*(V v.val 2)) := congrArg Prod.fst h
  have two := mul_left_cancel₀ (inv_ne_zero βn) b
  have three : V u.val 3=V v.val 3 := by
    rw [two] at e; linarith only [mul_left_cancel₀ (inv_ne_zero δn) e]
  apply Subtype.ext
  apply mixed_five_readings_faithful pos inj mem block mix rf zf
  have zeros (t : growingSpace A) : V t.val 0=0 ∧ V t.val 1=0 ∧ V t.val 4=V t.val 3 := by
    have zero := congrFun (fix t) 0
    have one := congrFun (fix t) 1
    exact ⟨by change V t.val 0= -2*(V t.val 0) at zero; linarith,
      by change V t.val 1= -(V t.val 1) at one; linarith,congrFun (fix t) 4⟩
  funext i; fin_cases i
  exacts [(zeros u).1.trans (zeros v).1.symm,(zeros u).2.1.trans (zeros v).2.1.symm,two,three,
    (zeros u).2.2.trans (three.trans (zeros v).2.2.symm)]

end
end Ericksen.Plane.CylinderModes
