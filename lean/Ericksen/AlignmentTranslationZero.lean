import Ericksen.AlignmentNormalization

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior OrbitPair

/-- An affine physical germ with ordered simple spectrum has all nine measured brackets zero.
The local sign choices are fixed by continuity of the actual diagonalizer. -/
theorem affine_physical_brackets_zero {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (aff : affinePositive f.chart) : brackets f.state=0 := by
  obtain ⟨M,flat⟩:=affine_spatial_strain_constant f.chart aff
  have frame:=f.frame.self_of_nhds
  obtain ⟨s,_,law⟩:=spectral_column_sign_germ (A:=fun _=>f.axes f.point) (B:=f.axes) inj
    (fun _ _=>continuousAt_const) (fun i j=>(frame.2.2.2 i j).continuousAt)
    (show ∀ᶠ z in 𝓝 f.point, _ from by
      filter_upwards [f.frame,flat] with z sp hz
      exact ⟨frame.2.1,sp.2.1,frame.2.2.1.symm.trans (flat.self_of_nhds.trans (hz.symm.trans sp.2.2.1))⟩)
  have der (i : Fin 3) : fderiv ℝ (eigenFrame d f.axes i) f.point=0 := by
    let b : V:=fun j=>f.axes f.point j i*s i*Real.sqrt (d i)
    have eq : eigenFrame d f.axes i =ᶠ[𝓝 f.point] fun _=>b :=
      law.mono fun z h=>funext fun j=>by change f.axes z j i*_=b j;rw [h j i]
    simpa only [fderiv_const] using eq.fderiv_eq (𝕜:=ℝ)
  funext j
  simp only [brackets,BasedFrame.state,state17,state15,into17,into15,Fin.append_left]
  change measured (eigenFrame d f.axes) d f.point j=0
  simp [measured,bracket,der,dot]

/-- With a nonzero bracket the material vector of a matched nonzero translation pair
belongs to a principal line. H.S3 supplies the contradiction on the affine branch. -/
theorem translation_principal_of_brackets {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (nz : brackets f.state≠0) {u v : V} (nu : u≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x u=v) :
    principalSource f.chart f.chart.base.coords u := by
  have back:=(forward_inverse_translation f.chart u v).mp push |>.self_of_nhds
  have nv : v≠0:=by intro eq;apply nu;rw [←back,eq,map_zero]
  by_contra bad
  let k:=tracePair (diagonal d)
  have pair:=based_material_trace_pair f
  have two : (![k 0,k 1]:P)=k:=by ext j;fin_cases j <;> rfl
  exact nz (affine_physical_brackets_zero f inj (nonprincipal_translation_affine f.chart f.inc u v (k 0) (k 1) nu nv push
    (by rw [two];exact pair) bad))

/-- An eigenvector of a real symmetric matrix with an ordered simple orthogonal
diagonalizer is a scalar multiple of a single specified column. -/
theorem eigenvector_is_column {d : V} (inj : Function.Injective d) (A : Mat) (ort : A.transpose*A=1)
    {v : V} (nv : v≠0) {μ : ℝ} (eig : (BlockStress.conjugate A (diagonal d)).mulVec v=μ • v) :
    ∃ i : Fin 3,∃ t : ℝ,d i=μ ∧ v=t • A.mulVec (basisVector i) := by
  let w:=A.transpose.mulVec v
  have eq:=congrArg (A.transpose.mulVec ·) eig
  simp only [BlockStress.conjugate,mulVec_mulVec,←Matrix.mul_assoc,ort,one_mul,mulVec_smul] at eq
  have diag (i : Fin 3) : d i*w i=μ*w i:=by
    simpa only [←mulVec_mulVec,mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun eq i
  have restore : A.mulVec w=v:=by simp [w,mulVec_mulVec,mul_eq_one_comm.mp ort]
  obtain ⟨i,wi⟩ : ∃ i,w i≠0 := by
    by_contra! all
    exact nv (restore.symm.trans (by rw [show w=0 from funext all,mulVec_zero]))
  have di : d i=μ:=mul_right_cancel₀ wi (diag i)
  have only : w=w i • basisVector i := by
    funext j;by_cases h : j=i
    · subst j;simp [basisVector]
    · have prod : (d j-μ)*w j=0:=by linear_combination diag j
      simp [basisVector,h,(mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr fun e=>h (inj (e.trans di.symm)))]
  exact ⟨i,w i,di,restore.symm.trans (by conv_lhs=>rw [only];rw [mulVec_smul])⟩

/-- Physical zero-set inclusion for translations, expressed by vanishing of a measured
material line sine. The statement needs no rank regularity and no polar hypothesis. -/
theorem translation_zero_sine {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (nz : brackets f.state≠0) {u v : V} (nu : u≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x u=v) :
    ∃ i : Fin 3,directorSine f u i=0 := by
  have back:=(forward_inverse_translation f.chart u v).mp push |>.self_of_nhds
  have nv : v≠0:=by intro eq;apply nu;rw [←back,eq,map_zero]
  have eig:=spatial_translation_eigen f.chart f.chart.hasBase nu push.self_of_nhds (translation_principal_of_brackets f inj nz nu push)
  change (spatialB f.chart f.point).mulVec v=_ at eig
  rw [show spatialB f.chart f.point=_ from f.frame.self_of_nhds.2.2.1] at eig
  obtain ⟨i,t,_,line⟩:=eigenvector_is_column inj _ f.frame.self_of_nhds.2.1 nv eig
  have axis : eigenFrame d f.axes i f.point=Real.sqrt (d i) • (f.axes f.point).mulVec (basisVector i) := by
    ext j; simp [eigenFrame,mulVec,dotProduct,basisVector,mul_comm]
  have restore : v=(t/Real.sqrt (d i)) • eigenFrame d f.axes i f.point := by
    rw [axis,smul_smul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pos i)).ne'];exact line
  have uline : u=(t/Real.sqrt (d i)) • materialColumns f f.point i := by
    rw [←back,restore,map_smul];rfl
  refine ⟨i,?_⟩
  unfold directorSine
  conv_lhs => arg 1;arg 1;arg 2;rw [uline]
  simp [smul_smul,map_smul,readingLength]

/-- Vanishing Hilbert–Schmidt derivative makes a similarity a constant Cartesian
translation on all of space, including when its rate was initially unspecified. -/
theorem zero_hs_translation {k : ℝ} (g : Generator k) (z : similarityHS g=0) :
    k=0 ∧ ∀ x,g.field x=g.translation := by
  have hk : k=0:=abs_nonpos_iff.mp (z ▸ similarityHS_ge_rate g)
  have h:=similarityHS_sq g
  subst k
  rw [z] at h
  have spin : g.spin=0:=dotProduct_self_eq_zero.mp (show dot g.spin g.spin=0 by linarith)
  exact ⟨rfl,fun x=>by simp [Generator.field,Generator.rotation_eq_cross,spin]⟩

/-- For any physical matched pair, zero derivative sum, nonzero velocity and nonzero
brackets force zero angle to one of the ordered material lines. -/
theorem physical_alignment_zero_set {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (nz : brackets f.state≠0) (ny : Y.field f.chart.base.coords≠0)
    (zero : similarityHS Y+similarityHS D=0) : ∃ i : Fin 3,directorSine f (Y.field f.chart.base.coords) i=0 := by
  have yy:=zero_hs_translation Y (by linarith [show 0≤similarityHS Y from Real.sqrt_nonneg _,show 0≤similarityHS D from Real.sqrt_nonneg _])
  have dd:=zero_hs_translation D (by linarith [show 0≤similarityHS Y from Real.sqrt_nonneg _,show 0≤similarityHS D from Real.sqrt_nonneg _])
  simp only [yy.2,dd.2] at law ny ⊢
  exact translation_zero_sine f pos inj nz ny law

end
end Ericksen.Plane.Dilation
