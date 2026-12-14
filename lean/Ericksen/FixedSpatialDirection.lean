import Ericksen.ScrewCoreClassification
import Ericksen.PrincipalTranslationTangent

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility OrbitPair

/-- A fixed nonzero eigenvector of a simple spatial strain germ annihilates
the twist of its own principal direction at the mark. -/
theorem fixed_eigenvector_zero_twist {d : V} (inj : Function.Injective d) {A T : V → Mat} {x v : V}
    (spec : spectralGerm d T A x) (nv : v≠0) {μ : ℝ}
    (eigen : ∀ᶠ y in 𝓝 x,(T y).mulVec v=μ • v) :
    ∃ i,d i=μ ∧ principalTwist A i x=0 := by
  classical
  let w := fun y=>(A y).transpose.mulVec v
  have diag : ∀ᶠ y in 𝓝 x,∀ j,d j*w y j=μ*w y j := by
    filter_upwards [spec,eigen] with y sp eq
    have h := congrArg ((A y).transpose.mulVec ·) eq
    change (A y).transpose.mulVec ((T y).mulVec v)=(A y).transpose.mulVec (μ • v) at h
    rw [sp.2.1,BlockStress.conjugate,mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,sp.1,one_mul,←mulVec_mulVec,mulVec_smul] at h
    intro j; simpa [mulVec_diagonal,w] using congrFun h j
  have restore : (A x).mulVec (w x)=v := by
    simp [w,mulVec_mulVec,mul_eq_one_comm.mp spec.self_of_nhds.1]
  have nz : ∃ i,w x i≠0 := by
    by_contra! z
    have wz : w x=0 := funext z
    exact nv (restore.symm.trans (by rw [wz,mulVec_zero]))
  obtain ⟨i,wi⟩ := nz
  have val : d i=μ := mul_right_cancel₀ wi (diag.self_of_nhds i)
  have van {j : Fin 3} (ne : j≠i) : (fun y=>w y j) =ᶠ[𝓝 x] fun _=>0 :=
    diag.mono fun y h=>(mul_eq_zero.mp (show (d j-μ)*w y j=0 by linarith only [h j,sub_mul (d j) μ (w y j)])).resolve_left
      (sub_ne_zero.mpr (fun eq=>ne (inj (eq.trans val.symm))))
  have base : w x=w x i • basisVector i := by
    funext j; by_cases h : j=i
    · subst j; simp [basisVector]
    · simp [basisVector,h,van h |>.self_of_nhds]
  let L : V →L[ℝ] ℝ := ∑ k : Fin 3,v k • (ContinuousLinearMap.proj k : V →L[ℝ] ℝ)
  have applyL (a : V) : L a=dotProduct v a := by simp [L,dotProduct,ContinuousLinearMap.sum_apply]
  have col (j : Fin 3) : (fun y=>L (principalColumn A j y))=fun y=>w y j := by
    funext y; rw [applyL]; simp [w,mulVec,dotProduct,principalColumn_apply,mul_comm]
  have project {j : Fin 3} (ne : j≠i) (a : V) : L (fderiv ℝ (principalColumn A j) x a)=0 := by
    have df : DifferentiableAt ℝ (principalColumn A j) x := differentiableAt_pi.mpr fun k=>by
      simpa only [principalColumn_apply] using (spec.self_of_nhds.2.2 k j).differentiableAt (by simp)
    have eq : L ∘ principalColumn A j =ᶠ[𝓝 x] fun _=>0 := by
      change (fun y=>L (principalColumn A j y)) =ᶠ[𝓝 x] _
      rw [col j]; exact van ne
    have deriv := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) a
    rw [fderiv_comp x L.differentiableAt df,L.fderiv,fderiv_const] at deriv
    exact deriv
  have n : Spectrum.nextIndex i≠i := by fin_cases i <;> decide
  have k : Spectrum.lastIndex i≠i := by fin_cases i <;> decide
  have b : dotProduct v (bracket (principalColumn A (Spectrum.nextIndex i)) (principalColumn A (Spectrum.lastIndex i)) x)=0 := by
    rw [←applyL,bracket,map_sub,project k,project n,sub_self]
  rw [←restore,base,mulVec_smul,smul_dotProduct] at b
  exact ⟨i,val,(mul_eq_zero.mp b).resolve_left wi⟩

/-- A locally constant simple strain has zero spatial twist in every
principal direction, by inversion about the point of evaluation. -/
theorem constant_strain_zero_twists {d : V} (inj : Function.Injective d) {A T : V → Mat} {x : V}
    (spec : spectralGerm d T A x) {M : Mat} (law : T =ᶠ[𝓝 x] fun _=>M) :
    ∀ i,principalTwist A i x=0 := by
  let g : Motion := ⟨-1,by simp,x+x⟩
  have fix : g.act x=x := by change (- (1:Mat)).mulVec x+(x+x)=x; rw [neg_mulVec,one_mulVec]; abel
  have cont := (g.act_deriv x).continuousAt.tendsto
  rw [fix] at cont
  apply twists_zero_of_reversing_motion inj spec g fix (by norm_num [g,Matrix.det_neg])
  filter_upwards [cont.eventually law,law] with y h eq
  simp [h,eq,g,BlockStress.conjugate]

end
end Ericksen.Plane.CylinderModes
