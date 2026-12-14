import Ericksen.KillingFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame KillingFlow
noncomputable section

theorem labels_slice (x : P) : orbitProjection (sliceMap x)=x := by funext i; fin_cases i <;> rfl
theorem time_slice (x : P) : sliceMap x 2=0 := rfl

/-- Euclidean orbit coordinates constructed directly from the normalized
generator and a Cartesian section. The third coordinate is flow time. -/
def OrbitSection.flowChart (s : OrbitSection) (z : V) :=
  act s.zoomGenerator (z 2) (s.position (orbitProjection z))

theorem flow_slice (s : OrbitSection) (x : P) : s.flowChart (sliceMap x)=s.position x := by
  simp [OrbitSection.flowChart,time_slice,labels_slice,act_zero]

theorem flow_chart_regular (s : OrbitSection) (z : V) (n : ℕ)
    (h : ContDiffAt ℝ n s.position (orbitProjection z)) : ContDiffAt ℝ n s.flowChart z := by
  have t := ((smooth s.zoomGenerator n).comp (ContinuousLinearMap.proj (R := ℝ) 2 : V →L[ℝ] ℝ).contDiff).contDiffAt (x := z)
  exact (t.clm_apply ((h.comp z orbitProjection.contDiff.contDiffAt).prodMk contDiffAt_const)).fst

/-- Splits the derivative into two section directions and the orbit velocity,
all transported by the same orthogonal linear map. -/
theorem flow_chart_derivative (s : OrbitSection) (z w : V)
    (h : DifferentiableAt ℝ s.position (orbitProjection z)) :
    fderiv ℝ s.flowChart z w=linearPart s.zoomGenerator (z 2)
      (fderiv ℝ s.position (orbitProjection z) (orbitProjection w)+w 2 • s.velocity (orbitProjection z)) := by
  let g := s.zoomGenerator
  let T := (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)
  have et := (hasDerivAt_exp_smul_const (liftGen g) (z 2)).hasFDerivAt.comp z T.hasFDerivAt
  have pos := (h.hasFDerivAt.comp z orbitProjection.hasFDerivAt).prodMk (hasFDerivAt_const (1 : ℝ) z)
  have chain := (ContinuousLinearMap.fst ℝ V ℝ).hasFDerivAt.comp z (et.clm_apply pos)
  refine (DFunLike.congr_fun chain.fderiv w).trans ?_
  have eq : liftGen g (s.position (orbitProjection z),1)=(s.velocity (orbitProjection z),0) := by
    ext j <;> simp [liftGen,← section_generator,Generator.field,g]
  change (evolution g (z 2) (fderiv ℝ s.position (orbitProjection z) (orbitProjection w),0) +
    (w 2 • (evolution g (z 2)*liftGen g)) (s.position (orbitProjection z),1)).1=_
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,eq,map_add,map_smul]
  rfl

theorem flow_chart_jac (s : OrbitSection) (z : V) (h : DifferentiableAt ℝ s.position (orbitProjection z)) :
    chartJac s.flowChart z = rotationMatrix s.zoomGenerator (z 2)*s.axes (orbitProjection z) := by
  have reg : DifferentiableAt ℝ s.flowChart z := by
    have E := ((smooth s.zoomGenerator 1).differentiable le_rfl).differentiableAt.comp z
      (ContinuousLinearMap.proj (R := ℝ) 2 : V →L[ℝ] ℝ).differentiableAt
    exact (E.clm_apply ((h.comp z orbitProjection.differentiableAt).prodMk (differentiableAt_const 1))).fst
  rw [chartJac_eq reg]
  ext i j
  change fderiv ℝ s.flowChart z (basisVector j) i=(rotationMatrix s.zoomGenerator (z 2)).mulVec ((s.axes (orbitProjection z)).transpose j) i
  rw [flow_chart_derivative s z _ h,matrix_action]
  apply congrArg (fun v : V => linearPart s.zoomGenerator (z 2) v i)
  fin_cases j
  · have p : orbitProjection (basisVector 0)=(basisVector 0 : P) := by funext k; fin_cases k <;> rfl
    change fderiv ℝ s.position _ (orbitProjection (basisVector 0))+(0:ℝ) • _=s.tangent 0 _
    rw [zero_smul,add_zero,p]; rfl
  · have p : orbitProjection (basisVector 1)=(basisVector 1 : P) := by funext k; fin_cases k <;> rfl
    change fderiv ℝ s.position _ (orbitProjection (basisVector 1))+(0:ℝ) • _=s.tangent 1 _
    rw [zero_smul,add_zero,p]; rfl
  · have p : orbitProjection (basisVector 2)=0 := by funext i; fin_cases i <;> rfl
    change fderiv ℝ s.position _ (orbitProjection (basisVector 2))+(1:ℝ) • _=s.velocity _
    rw [p,map_zero,one_smul,zero_add]

theorem rotation_matrix_zero (g : Generator 0) : rotationMatrix g 0=1 := by
  ext i j; change linearPart g 0 (basisVector j) i=_
  simp [rotation_zero,basisVector,Matrix.one_apply,eq_comm]

theorem flow_chart_basis (s : OrbitSection) (x : P) (h : DifferentiableAt ℝ s.position x) :
    chartJac s.flowChart (sliceMap x)=s.axes x := by
  rw [flow_chart_jac s _ (by rwa [labels_slice]),labels_slice,time_slice,rotation_matrix_zero,one_mul]

theorem density_square (s : OrbitSection) (x : P) (speed : s.speed x≠0) :
    s.density x^2=s.speed x*discr (s.metric x) := by
  have det := congrArg Matrix.det (axes_gram s x speed)
  rw [det_mul,det_transpose,axes_det] at det
  rw [pow_two,det]; simp [orbitGram,det_fin_three,discr]; ring

theorem flow_chart_det (s : OrbitSection) (z : V) (h : DifferentiableAt ℝ s.position (orbitProjection z)) :
    (chartJac s.flowChart z).det=s.density (orbitProjection z) := by
  rw [flow_chart_jac s z h,det_mul,rotation_det,one_mul,axes_det]

/-- At a transverse section point the constructed coordinates give a local
homeomorphism. Transversality is measured by the actual Gram denominators. -/
theorem flow_chart_local (s : OrbitSection) (x : P) (h : ContDiffAt ℝ 2 s.position x)
    (u : s.speed x≠0) (k : discr (s.metric x)≠0) :
    ∃ e : PartialHomeomorph V V, (e : V → V)=s.flowChart ∧ sliceMap x∈e.source ∧ s.position x∈e.target := by
  let z := sliceMap x
  have reg := flow_chart_regular s z 2 (by simpa only [z,labels_slice] using h)
  have hd := reg.differentiableAt (by norm_num)
  have nz : s.density x≠0 := by
    intro zero; have eq := density_square s x u
    rw [zero,zero_pow (by decide : 2≠0)] at eq; exact (mul_ne_zero u k) eq.symm
  have dm : IsUnit (Cartesian.jac s.flowChart z) := by
    apply (isUnit_iff_isUnit_det _).mpr; rw [← chartJac_eq hd,flow_chart_basis s x (h.differentiableAt (by norm_num)),axes_det]
    exact isUnit_iff_ne_zero.mpr nz
  let L := fderiv ℝ s.flowChart z
  have actL : (Cartesian.jac s.flowChart z).mulVec=L := funext (Cartesian.mat_action _ _)
  have inj : Function.Injective L := actL ▸ Matrix.mulVec_injective_iff_isUnit.mpr dm
  have surj : Function.Surjective L := actL ▸ Matrix.mulVec_surjective_iff_isUnit.mpr dm
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt s.flowChart (e : V →L[ℝ] V) z := reg.hasStrictFDerivAt (by norm_num)
  exact ⟨strict.toPartialHomeomorph _,rfl,strict.mem_toPartialHomeomorph_source,
    flow_slice s x ▸ strict.image_mem_toPartialHomeomorph_target⟩

end
end Ericksen.Phase
