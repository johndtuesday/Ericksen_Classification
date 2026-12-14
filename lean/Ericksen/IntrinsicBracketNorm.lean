import Ericksen.PrincipalFrameSigns

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Matrix Compatibility
open scoped ContDiff

/-- A smooth orthogonal diagonalization of the strain as a germ at one target point. -/
def spectralGerm (d : Vec 3) (T A : V → Mat) (x : V) : Prop :=
  ∀ᶠ z in 𝓝 x, (A z).transpose*A z=1 ∧ T z=BlockStress.conjugate (A z) (diagonal d) ∧
    ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z

/-- The norm of the nine measured brackets in one ordered physical eigenframe. -/
def frameBracketNorm (d : Vec 3) (A : V → Mat) (x : V) : ℝ :=
  ‖measured (eigenFrame d A) d x‖

/-- The marked state reads precisely the measured bracket norm of its chosen axes. -/
theorem frameBracketNorm_at_mark {d} (g : BasedFrame d) :
    frameBracketNorm d g.axes g.point=‖brackets g.state‖ := by
  have eq : brackets g.state=measured (eigenFrame d g.axes) d g.point := by
    funext i; simp [BasedFrame.state,brackets,into17,into15,state17,state15]
  exact congrArg norm eq.symm

private theorem dot_scaled (a b : ℝ) (v w : V) : dot (a • v) (b • w)=(a*b)*dot v w := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

/-- A locally constant rescaling of the frame vectors multiplies each measured
bracket entry by the product of its two input factors and its output factor. -/
theorem measured_signed_germ {d} {e f : Fin 3 → V → V} {x : V} (s : Vec 3)
    (agree : ∀ i,f i =ᶠ[𝓝 x] fun z => s i • e i z)
    (reg : ∀ i,DifferentiableAt ℝ (e i) x) (m : Fin 9) :
    let ij := unpack (m:=3) (n:=3) m
    measured f d x m=(s (lo ij.1)*s (hi ij.1)*s ij.2)*measured e d x m := by
  have der (i) : fderiv ℝ (f i) x=s i • fderiv ℝ (e i) x :=
    (agree i).fderiv_eq.trans (fderiv_const_smul (reg i) _)
  have br (i j) : bracket (f i) (f j) x=(s i*s j) • bracket (e i) (e j) x := by
    simp only [bracket,der,(agree _).self_of_nhds,ContinuousLinearMap.smul_apply,map_smul,smul_smul,smul_sub]
    rw [mul_comm (s j)]
  dsimp only [measured]; rw [br,(agree _).self_of_nhds,dot_scaled]; ring

/-- The Cartesian bracket norm is independent of the smooth ordered principal
frame for a simple spectrum on a common strain germ. -/
theorem frameBracketNorm_eq {d} (inj : Function.Injective d) {T A B : V → Mat} {x : V}
    (a : spectralGerm d T A x) (b : spectralGerm d T B x) :
    frameBracketNorm d A x=frameBracketNorm d B x := by
  obtain ⟨s,unit,same⟩ := spectral_column_sign_germ inj
    (fun i j => (a.self_of_nhds.2.2 i j).continuousAt) (fun i j => (b.self_of_nhds.2.2 i j).continuousAt)
    ((a.and b).mono fun _ h => ⟨h.1.1,h.2.1,h.1.2.1.symm.trans h.2.2.1⟩)
  have reg (i) : ContDiffAt ℝ ∞ (eigenFrame d A i) x :=
    contDiffAt_pi.mpr (fun j => (a.self_of_nhds.2.2 j i).mul contDiffAt_const)
  have signed (i) : eigenFrame d B i =ᶠ[𝓝 x] fun z => s i • eigenFrame d A i z := by
    filter_upwards [same] with z hz; funext k
    simp only [eigenFrame,Pi.smul_apply,smul_eq_mul,hz]; ring
  have absEq (m) : ‖measured (eigenFrame d B) d x m‖=‖measured (eigenFrame d A) d x m‖ := by
    rw [measured_signed_germ s signed (fun i => (reg i).differentiableAt (by simp)) m]
    simp only [norm_mul,unit,one_mul]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (absEq i).symm.le.trans (norm_le_pi_norm _ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (absEq i).le.trans (norm_le_pi_norm _ i)

/-- The bracket norm read from the strain germ. Its value outside points carrying
a smooth spectral frame is immaterial to the collar construction. -/
def intrinsicBracketNorm (d : Vec 3) (T : V → Mat) (x : V) : ℝ := by
  classical
  exact if h : ∃ A,spectralGerm d T A x then frameBracketNorm d h.choose x else 0

/-- On a genuine spectral germ the pointwise intrinsic norm agrees near the mark
with one fixed smooth frame's reading. The norm itself is continuous at the mark. -/
theorem intrinsic_bracket_germ {d} (inj : Function.Injective d) {T A : V → Mat} {x : V}
    (g : spectralGerm d T A x) :
    intrinsicBracketNorm d T =ᶠ[𝓝 x] frameBracketNorm d A ∧ ContinuousAt (intrinsicBracketNorm d T) x := by
  have near : intrinsicBracketNorm d T =ᶠ[𝓝 x] frameBracketNorm d A := by
    filter_upwards [eventually_eventually_nhds.mpr g] with z hz
    have h : ∃ B,spectralGerm d T B z := ⟨A,hz⟩
    exact (dif_pos h).trans (frameBracketNorm_eq inj h.choose_spec hz)
  have sm (i) : ContDiffAt ℝ ∞ (eigenFrame d A i) x :=
    contDiffAt_pi.mpr (fun j => (g.self_of_nhds.2.2 j i).mul contDiffAt_const)
  have ct : ContinuousAt (fun z => measured (eigenFrame d A) d z) x :=
    continuousAt_pi.mpr fun i => (measured_smooth _ _ _ sm i).continuousAt
  exact ⟨near,ct.norm.congr near.symm⟩

/-- A universally incompressible chart with the specified inverse germ supplies
a spectral germ for its adjugate strain, and reads the intrinsic norm at its mark. -/
theorem actual_intrinsic_bracket {d} (inj : Function.Injective d) (g : BasedFrame d)
    {H : V → V} (agree : inverseCoord g.chart =ᶠ[𝓝 g.point] H) :
    spectralGerm d (inverseStrain H) g.axes g.point ∧
    intrinsicBracketNorm d (inverseStrain H) g.point=‖brackets g.state‖ ∧
    ContinuousAt (intrinsicBracketNorm d (inverseStrain H)) g.point := by
  have spec : spectralGerm d (inverseStrain H) g.axes g.point := by
    filter_upwards [g.frame,inverse_strain_germ g.chart g.inc.1,agree.fderiv (𝕜:=ℝ)] with z fr st der
    have j : Cartesian.jac (inverseCoord g.chart) z=Cartesian.jac H z :=
      congrArg (fun L : V →L[ℝ] V => fun i j => L (basisVector j) i) der
    have t : inverseStrain H z=inverseStrain (inverseCoord g.chart) z :=
      congrArg (fun A : Mat => A.adjugate*A.adjugate.transpose) j.symm
    exact ⟨fr.2.1,t.trans (st.2.trans fr.2.2.1),fr.2.2.2⟩
  obtain ⟨near,ct⟩ := intrinsic_bracket_germ inj spec
  exact ⟨spec,near.self_of_nhds.trans (frameBracketNorm_at_mark g),ct⟩

end
end Ericksen.Plane
