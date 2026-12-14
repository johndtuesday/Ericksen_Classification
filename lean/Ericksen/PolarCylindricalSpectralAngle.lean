import Ericksen.PolarLogRealRigidity
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Remove the polar basis rotation before applying the spectral polynomial. -/
def poleCylTensor (θ : ℝ) (M : Mat) : Mat := BlockStress.conjugate (F3.rotation θ).transpose M

/-- A centered rotating block has exactly the same entries in the
cylindrical basis at every radius, angle, and height. -/
theorem pole_cyl_tensor_cancel (θ : ℝ) (M : Mat) :
    poleCylTensor θ (BlockStress.conjugate (F3.rotation θ) M)=M := by
  simp [poleCylTensor,BlockStress.conjugate,Matrix.mul_assoc,←Matrix.mul_assoc (F3.rotation θ).transpose (F3.rotation θ),F3.rotation_transpose_mul]

/-- Horizontal trace of a projector, the squared horizontal length of its director. -/
def poleLineTrace (P : Mat) : ℝ := P 0 0+P 1 1

/-- Complex trace-free part of a horizontal dyad, normalized by its trace. -/
def poleDyadRatio (P : Mat) : ℂ :=
  (((P 0 0-P 1 1:ℝ):ℂ)+Complex.I*((P 0 1+P 1 0:ℝ):ℂ))/(poleLineTrace P:ℂ)

/-- The cylindrical spectral projector as a joint observable of a real
lifted angle and the Cartesian inverse strain. -/
def poleSpectralReading (d : V) (j : Fin 3) (z : ℝ × (Fin 3 → V)) : Mat :=
  principalProjector d (poleCylTensor z.1 z.2).adjugate j

/-- Spectral reading commutes with changing from Cartesian to cylindrical axes. -/
theorem pole_spectral_reading_pose (d : V) (j : Fin 3) (θ : ℝ) (M : Mat) :
    poleSpectralReading d j (θ,M)=poleCylTensor θ (principalProjector d M.adjugate j) := by
  let R := (F3.rotation θ).transpose
  have ort : R.transpose*R=1 := by simpa [R] using mul_eq_one_comm.mp (F3.rotation_transpose_mul θ)
  change principalProjector d (BlockStress.conjugate R M).adjugate j=_
  rw [BlockStress.adjugate_conj _ _ ort,pole_projector_conjugate _ _ _ _ ort];rfl

/-- At an actual developed mark the cofactor of the tracked inverse
strain is the material Gram matrix. -/
theorem pole_material_cofactor {d} (f : BasedFrame d) :
    (inverseStrain (placed f.chart) f.chart.base.coords).adjugate=pullMetric (placed f.chart) f.chart.base.coords := by
  let F:=placed f.chart
  let x:=f.chart.base.coords
  obtain ⟨_,_,mem,_,vol⟩:=f.inc.1
  have v : (jac F x).det=1 := vol _ mem
  have det : (inverseStrain F x).det=1 := by simp [inverseStrain,det_mul,det_transpose,det_adjugate,v]
  have reg := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).differentiableAt (by decide)
  simpa only [Matrix.inv_def,det,Ring.inverse_one,one_smul] using pole_strain_pullback F x reg v

/-- A de-rotated physical dyad is the dyad of the de-rotated director. -/
theorem pole_cyl_dyad (θ : ℝ) (v : V) : poleCylTensor θ (vecMulVec v v)=
    vecMulVec ((F3.rotation θ).transpose.mulVec v) ((F3.rotation θ).transpose.mulVec v) := by
  ext a b;simp [poleCylTensor,BlockStress.conjugate,mul_apply,vecMulVec,mulVec,dotProduct,Fin.sum_univ_three];ring

/-- Horizontal norm is preserved exactly when changing to cylindrical coordinates. -/
theorem pole_cyl_dyad_trace (θ : ℝ) (v : V) : poleLineTrace (poleCylTensor θ (vecMulVec v v))=horizontalLengthSq v := by
  rw [pole_cyl_dyad]
  simp [poleLineTrace,horizontalLengthSq,vecMulVec,F3.rotation,mulVec,dotProduct,Fin.sum_univ_three]
  linear_combination (v 0^2+v 1^2)*(Real.sin_sq_add_cos_sq θ)

/-- Reading the de-rotated dyad gives the twice-rotating complex line angle. -/
theorem pole_cyl_dyad_angle (θ : ℝ) (v : V) : poleDyadRatio (poleCylTensor θ (vecMulVec v v)) =
    poleUndoSpin θ^2*(poleHorizontalNumber v^2/(horizontalLengthSq v:ℂ)) := by
  unfold poleDyadRatio
  rw [pole_cyl_dyad_trace,pole_cyl_dyad]
  have fac : poleUndoSpin θ=(Real.cos θ:ℂ)-Complex.I*(Real.sin θ:ℂ) := by
    rw [poleUndoSpin,show -Complex.I*(θ:ℂ)=(-θ:ℂ)*Complex.I by ring,Complex.exp_mul_I];simp;ring
  rw [fac]
  simp [vecMulVec,F3.rotation,mulVec,dotProduct,Fin.sum_univ_three,poleHorizontalNumber,div_eq_mul_inv]
  ring_nf;simp [Complex.I_sq];ring

/-- The tensor observable computes the chart-based angle on a physical plane
for every label and every angular winding, including at a vanishing projection. -/
theorem pole_zoom_spectral_angle {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (δ h : ℝ) (k : ℤ) (p : P) :
    let z:=poleZoomLabel δ h k (sliceMap p)
    let f:=g.frame z
    let θ:=p 1
    let Pj:=poleSpectralReading d j (θ,poleZoomStrain g δ h k (sliceMap p))
    poleLineTrace Pj=horizontalLengthSq (poleDirector f j f.chart.base.coords) ∧
    poleDyadRatio Pj=poleFixedAngle g h j ![Real.log δ+p 0,p 1+(k:ℝ)*(2*Real.pi)] := by
  intro z f θ Pj
  have ht : z=![Real.log δ+p 0,p 1+(k:ℝ)*(2*Real.pi),h] := by ext a;fin_cases a <;> simp [z,poleZoomLabel,sliceMap]
  let v:=poleDirector f j f.chart.base.coords
  have eq : Pj=poleCylTensor θ (vecMulVec v v) := by
    rw [show Pj=poleCylTensor θ (principalProjector d (Matrix.adjugate (poleZoomStrain g δ h k (sliceMap p))) j) from pole_spectral_reading_pose ..]
    apply congrArg (poleCylTensor θ)
    change principalProjector d (inverseStrain (placed f.chart) (tubeLogPosition z)).adjugate j=_
    have mark : f.chart.base.coords=tubeLogPosition z := g.mark z
    rw [←mark,pole_material_cofactor]
    exact (pole_director_germ pos inj f).self_of_nhds.2 j
  have deck : poleUndoSpin (p 1+(k:ℝ)*(2*Real.pi))=poleUndoSpin (p 1) := by
    have repr (x : ℝ) : poleUndoSpin x=(Real.cos x:ℂ)-Complex.I*(Real.sin x:ℂ) := by
      rw [poleUndoSpin,show -Complex.I*(x:ℂ)=(-x:ℂ)*Complex.I by ring,Complex.exp_mul_I];simp;ring
    simp [repr,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  refine ⟨eq ▸ pole_cyl_dyad_trace θ v,?_⟩
  rw [eq,pole_cyl_dyad_angle,pole_fixed_is_lifted]
  change _=poleLiftedAngle g j ![Real.log δ+p 0,p 1+(k:ℝ)*(2*Real.pi),h]
  rw [←ht,poleLiftedAngle,poleLiftedMoment,pole_normalize_moment]
  change _=poleUndoSpin (p 1+(k:ℝ)*(2*Real.pi))^2*_
  rw [deck,←g.mark z];rfl
end
end Ericksen.Plane.Dilation
