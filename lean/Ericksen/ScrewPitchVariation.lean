import Ericksen.PitchedCylinderControl

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix Meridian

/-- A symmetric strain increment coupling the axial direction to the
radial and circumferential directions in the physical unit frame. -/
def axialCross (R T : ℝ) : Mat := !![0,0,R;0,0,T;R,T,0]

/-- Material Gram of the pitched control, expressed through the three
entries of the unpitched transverse block, axial scale b and shear u. -/
def pitchGram (X Y Z b u : ℝ) : Mat := !![X,Y,0;Y,Z+u^2,b*u;0,b*u,b^2]

/-- Evaluation of the Gram at the block derived from the polar placement. -/
theorem pitch_block_gram (a κ σ b u : ℝ) :
    (pitchBlock a κ σ b u).transpose*pitchBlock a κ σ b u =
      pitchGram (a^2+(a*σ)^2) (a^2*σ*κ) ((a*κ)^2) b u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pitchBlock,pitchGram,mul_apply,Fin.sum_univ_three] <;> ring

/-- The entire change of either stress is linear plus a quadratic diagonal
term. For the reciprocal stress the isochoric expression is the adjugate. -/
theorem pitch_stress_increments (X Y Z b u : ℝ) :
    pitchGram X Y Z b u=pitchGram X Y Z b 0 + u • axialCross 0 b +
      u^2 • Matrix.diagonal (![0,1,0]:V) ∧
    (pitchGram X Y Z b u).adjugate=(pitchGram X Y Z b 0).adjugate +
      u • axialCross (Y*b) (-(X*b)) + u^2 • Matrix.diagonal (![0,0,X]:V) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pitchGram,axialCross,adjugate_fin_three,Matrix.diagonal,smul_eq_mul] <;> ring

/-- Actual first variations of the two unit-frame stresses under u=ε m/r.
Only axial shear entries survive for either stress. -/
theorem pitch_first_stress_jets (X Y Z b m r : ℝ) (i j : Fin 3) :
    HasDerivAt (fun ε : ℝ => pitchGram X Y Z b (ε*(m/r)) i j)
      ((m/r)*axialCross 0 b i j) 0 ∧
    HasDerivAt (fun ε : ℝ => (pitchGram X Y Z b (ε*(m/r))).adjugate i j)
      ((m/r)*axialCross (Y*b) (-(X*b)) i j) 0 := by
  have lin := (hasDerivAt_id' (0:ℝ)).mul_const (m/r)
  have jet (v l c : ℝ) : HasDerivAt (fun ε : ℝ => v+ε*(m/r)*l+(ε*(m/r))^2*c) ((m/r)*l) 0 := by
    simpa using ((lin.mul_const l).const_add v).add ((lin.pow 2).mul_const c)
  constructor
  · convert jet (pitchGram X Y Z b 0 i j) (axialCross 0 b i j) (Matrix.diagonal (![0,1,0]:V) i j) using 1
    ext ε; exact congrArg (fun A : Mat=>A i j) (pitch_stress_increments X Y Z b (ε*(m/r))).1
  · convert jet ((pitchGram X Y Z b 0).adjugate i j) (axialCross (Y*b) (-(X*b)) i j)
      (Matrix.diagonal (![0,0,X]:V) i j) using 1
    ext ε; exact congrArg (fun A : Mat=>A i j) (pitch_stress_increments X Y Z b (ε*(m/r))).2

/-- The characteristic polynomial differs by an explicit quadratic pitch
term at every spectral parameter, before any spectral assumption. -/
theorem pitch_characteristic_correction (X Y Z b u μ : ℝ) :
    (pitchGram X Y Z b u-μ • (1:Mat)).det =
      (pitchGram X Y Z b 0-μ • (1:Mat)).det-μ*(X-μ)*u^2 := by
  simp [pitchGram,det_fin_three,one_apply,smul_eq_mul]; ring

/-- Every coefficient of the pencil is stationary to first order in the
pitch control, expressed as a zero derivative at every spectral parameter. -/
theorem pitch_characteristic_first_jet (X Y Z b m r μ : ℝ) :
    HasDerivAt (fun ε : ℝ => (pitchGram X Y Z b (ε*(m/r))-μ • (1:Mat)).det) 0 0 := by
  simp_rw [pitch_characteristic_correction X Y Z b (_*_) μ]
  simpa using (((((hasDerivAt_id' (0:ℝ)).mul_const (m/r)).pow 2).const_mul (μ*(X-μ))).const_sub
    ((pitchGram X Y Z b 0-μ • (1:Mat)).det))

private theorem trace_control (X Y Z b u : ℝ) : (pitchGram X Y Z b u).trace = X+Z+b^2+u^2 := by
  simp [pitchGram,Matrix.trace,Fin.sum_univ_three]; ring

/-- At finite pitch, constant strain trace at two distinct positive radii
already forces zero mismatch in this particular placement family. -/
theorem pitch_control_trace_obstruction (a κ σ b h : ℝ) {p q : V} (hp : 0<p 0) (hq : 0<q 0)
    (diff : p 0≠q 0)
    (eq : (cylindricalGram (pitchControl a κ σ b h) p).trace =
      (cylindricalGram (pitchControl a κ σ b h) q).trace) : h=0 := by
  rw [pitch_control_gram _ _ _ _ _ hp,pitch_control_gram _ _ _ _ _ hq,
    pitch_block_gram,pitch_block_gram,trace_control,trace_control] at eq
  have mag : (h/(p 0))^2=(h/(q 0))^2 := by linarith
  by_contra nz
  field_simp [hp.ne',hq.ne'] at mag
  exact diff mag.symm

end
end Ericksen.Plane.CylinderModes
