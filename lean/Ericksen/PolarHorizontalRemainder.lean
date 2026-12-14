import Ericksen.PolarStressRemainder

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- The doubled angle has the normalized traceless dyad as its real and
imaginary components in the fixed horizontal Cartesian basis. -/
theorem horizontal_line_angle_components (D : V → V) (x : V) :
    (horizontalLineAngle D x).re = ((D x 0)^2-(D x 1)^2)/horizontalLengthSq (D x) ∧
    (horizontalLineAngle D x).im = 2*(D x 0)*(D x 1)/horizontalLengthSq (D x) := by
  unfold horizontalLineAngle
  rw [Complex.div_ofReal_re,Complex.div_ofReal_im]
  constructor <;> congr 1 <;> simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring

/-- The constant-plus-traceless block is the transverse reference weight
times the identity plus the gap times the normalized horizontal dyad. -/
theorem planar_angle_block_entry (w v u : ℝ) (D : V → V) {x : V} (nz : 0 < horizontalLengthSq (D x))
    (a b : Fin 2) :
    planarAngleStress ((v+w)/2) ((v-w)/2) u (horizontalLineAngle D) x a.castSucc b.castSucc =
      w*(1:Mat) a.castSucc b.castSucc + (v-w)*(D x a.castSucc*D x b.castSucc)/horizontalLengthSq (D x) := by
  have den := nz.ne'
  unfold horizontalLengthSq at den
  obtain ⟨hr,hi⟩ := horizontal_line_angle_components D x
  fin_cases a <;> fin_cases b <;>
    simp [planarAngleStress,hr,hi,horizontalLengthSq,pow_two,one_apply] <;>
    field_simp [show D x 0*D x 0+D x 1*D x 1≠0 by simpa only [pow_two] using den] <;> ring

/-- Removing the third projector by completeness gives an exact expression
for each horizontal residual entry on the physical chart. Its two terms
are the axial label's horizontal dyad and the transverse axial component squared. -/
theorem pole_horizontal_remainder_entry {d} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∀ᶠ x in 𝓝 f.chart.base.coords, 0 < horizontalLengthSq (poleDirector f j x) →
      ∀ a b : Fin 2,
      let A := fun s => poleDirector f s x
      poleAngleRemainder f i j k x a.castSucc b.castSucc =
        ((d i)⁻¹-(d k)⁻¹)*(A i a.castSucc*A i b.castSucc) -
        ((d j)⁻¹-(d k)⁻¹)*(A j 2)^2*(A j a.castSucc*A j b.castSucc)/horizontalLengthSq (A j) := by
  filter_upwards [pole_inverse_dyad_germ f pos inj,pole_complete_dyad_germ f pos inj,pole_director_germ pos inj f]
    with x spec full gram nz a b A
  let M : V := fun s => A s a.castSucc * A s b.castSucc
  have three (u : V) : ∑ s,u s = u i+u j+u k := by
    rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp only [Fin.isValue,Fin.reduceFinMk] <;> ring)
  have id := (three M).symm.trans (full a.castSucc b.castSucc)
  have row := spec a.castSucc b.castSucc
  rw [three] at row
  have unit : horizontalLengthSq (A j)+(A j 2)^2=1 := by
    simpa [horizontalLengthSq,A,Fin.sum_univ_three,pow_two] using gram.1 j j
  change (pullMetric (placed f.chart) x).adjugate a.castSucc b.castSucc - _ = _
  rw [row,planar_angle_block_entry _ _ _ _ nz,←id]
  change _ - ((d k)⁻¹*(M i+M j+M k)+ ((d j)⁻¹-(d k)⁻¹)*M j/horizontalLengthSq (A j)) =
    ((d i)⁻¹-(d k)⁻¹)*M i-((d j)⁻¹-(d k)⁻¹)*(A j 2)^2*M j/horizontalLengthSq (A j)
  change (d i)⁻¹*M i+(d j)⁻¹*M j+(d k)⁻¹*M k - _ = _
  field_simp [show horizontalLengthSq (A j) ≠ 0 from nz.ne']
  linear_combination ((d j)⁻¹-(d k)⁻¹)*M j*unit

end
end Ericksen.Plane.Dilation
