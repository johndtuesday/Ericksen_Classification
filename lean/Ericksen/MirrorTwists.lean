import Ericksen.IntrinsicBracketNorm

namespace Ericksen.Plane
open Set Filter Topology Local Frame Compatibility Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The spatial unit eigenvectors and their three cyclic Frobenius coefficients. -/
def principalColumn (A : V → Mat) (i : Fin 3) (z : V) : V := (A z).mulVec (basisVector i)
def principalTwist (A : V → Mat) (i : Fin 3) (z : V) : ℝ :=
  dot (principalColumn A i z)
    (bracket (principalColumn A (Spectrum.nextIndex i)) (principalColumn A (Spectrum.lastIndex i)) z)

theorem principalColumn_apply (A : V → Mat) (i j : Fin 3) (z : V) :
    principalColumn A i z j=A z j i := by simp [principalColumn,mulVec,dotProduct,basisVector]

theorem principalTwist_continuousAt {A : V → Mat} {z : V}
    (sm : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) z) (i : Fin 3) :
    ContinuousAt (principalTwist A i) z := by
  have col (j) : ContDiffAt ℝ ∞ (principalColumn A j) z :=
    contDiffAt_pi.mpr fun k => by simpa only [principalColumn_apply] using sm k j
  have dv (j k) : ContinuousAt (fun p => fderiv ℝ (principalColumn A j) p (principalColumn A k p)) z :=
    (((col j).fderiv_right (m := 0) (by simp)).clm_apply ((col k).of_le (by simp))).continuousAt
  unfold principalTwist bracket dot
  have term (k : Fin 3) := ((continuous_apply k).continuousAt.comp (col i).continuousAt).mul
    ((continuous_apply k).continuousAt.comp ((dv (Spectrum.lastIndex i) (Spectrum.nextIndex i)).sub (dv (Spectrum.nextIndex i) (Spectrum.lastIndex i))))
  simp only [Fin.sum_univ_three]
  exact ((term 0).add (term 1)).add (term 2)

/-- A motion fixing a simple spectral germ transports each eigenvector by a
locally constant sign. Their product equals the orientation of the motion. -/
theorem spectral_motion_signs {d : Vec 3} (inj : Function.Injective d) {A T : V → Mat} {x : V}
    (germ : spectralGerm d T A x) (m : Motion) (fix : m.act x=x)
    (symm : ∀ᶠ z in 𝓝 x, T (m.act z)=BlockStress.conjugate m.Q (T z)) :
    ∃ s : Vec 3, s 0*s 1*s 2=m.Q.det ∧ ∀ i,
      (fun z => m.Q.mulVec (principalColumn A i z)) =ᶠ[𝓝 x]
        fun z => s i • principalColumn A i (m.act z) := by
  let B := fun z => m.Q*A z
  let H := fun z => A (m.act z)
  have tend : Tendsto m.act (𝓝 x) (𝓝 x) := by simpa only [fix] using (m.act_deriv x).continuousAt.tendsto
  have ha (i j) := (germ.self_of_nhds.2.2 i j).continuousAt
  have hb (i j) : ContinuousAt (fun z => B z i j) x := by
    change ContinuousAt (fun z => ∑ k, m.Q i k*A z k j) x
    simp only [Fin.sum_univ_three]
    exact ((continuousAt_const.mul (ha 0 j)).add (continuousAt_const.mul (ha 1 j))).add (continuousAt_const.mul (ha 2 j))
  have hh (i j) : ContinuousAt (fun z => H z i j) x := by
    change Tendsto _ _ (𝓝 (A (m.act x) i j))
    rw [fix]; exact (ha i j).tendsto.comp tend
  have data : ∀ᶠ z in 𝓝 x, (H z).transpose*H z=1 ∧ (B z).transpose*B z=1 ∧
      BlockStress.conjugate (H z) (diagonal d)=BlockStress.conjugate (B z) (diagonal d) := by
    filter_upwards [germ,tend.eventually germ,symm] with z a h eq
    refine ⟨h.1,?_,?_⟩
    · simp only [B,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc m.Q.transpose m.Q,m.orthogonal,one_mul,a.1]
    · rw [show H z=A (m.act z) from rfl,← h.2.1,eq,a.2.1]
      simp [B,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  obtain ⟨s,_,sign⟩ := spectral_column_sign_germ inj hh hb data
  have mat : m.Q*A x=A x*diagonal s := by
    ext i j
    simpa only [B,H,fix,mul_diagonal] using sign.self_of_nhds i j
  have detA : (A x).det≠0 := by
    have p := congrArg Matrix.det germ.self_of_nhds.1
    simp only [det_mul,det_transpose,det_one] at p
    intro h; simp [h] at p
  have det := congrArg Matrix.det mat
  simp only [det_mul,det_diagonal,Fin.prod_univ_three] at det
  refine ⟨s,?_,fun i => ?_⟩
  · apply mul_left_cancel₀ detA
    linear_combination -det
  · filter_upwards [sign] with z hz
    change m.Q.mulVec ((A z).mulVec _) = _
    rw [mulVec_mulVec]
    funext j
    simpa [H,B,principalColumn,mulVec,dotProduct,basisVector,mul_comm] using hz j i

/-- The bracket transforms by the product of the two input signs, including
when the source and target Cartesian axes are differently oriented. -/
theorem signed_motion_bracket {u v : V → V} {x : V} (m : Motion) (fix : m.act x=x)
    {a b : ℝ} (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x)
    (eu : (fun z => m.Q.mulVec (u z)) =ᶠ[𝓝 x] fun z => a • u (m.act z))
    (ev : (fun z => m.Q.mulVec (v z)) =ᶠ[𝓝 x] fun z => b • v (m.act z)) :
    m.Q.mulVec (bracket u v x)=(a*b) • bracket u v x := by
  have direction (f : V → V) (c : ℝ) (df : DifferentiableAt ℝ f x)
      (eq : (fun z => m.Q.mulVec (f z)) =ᶠ[𝓝 x] fun z => c • f (m.act z)) (w : V) :
      m.Q.mulVec (fderiv ℝ f x w)=c • fderiv ℝ f x (m.Q.mulVec w) := by
    have dy : DifferentiableAt ℝ f (m.act x) := by rwa [fix]
    have left := ((linear m.Q).hasFDerivAt.comp x df.hasFDerivAt).fderiv
    have right := ((dy.hasFDerivAt.comp x (m.act_deriv x)).const_smul c).fderiv
    have h := eq.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ ((linear m.Q) ∘ f) x = fderiv ℝ (fun z => c • (f ∘ m.act) z) x at h
    rw [left,right] at h
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,fix,linear_apply] using
      congrArg (fun L : V →L[ℝ] V => L w) h
  have U := eu.self_of_nhds
  have V' := ev.self_of_nhds
  simp only [fix] at U V'
  simp only [bracket,mulVec_sub,direction v b dv ev,direction u a du eu,U,V',map_smul,smul_smul,smul_sub]
  rw [mul_comm b a]

/-- At a fixed point of an orientation-reversing local strain symmetry all
three principal Frobenius coefficients vanish for a smooth simple frame. -/
theorem twists_zero_of_reversing_motion {d : Vec 3} (inj : Function.Injective d) {A T : V → Mat} {x : V}
    (germ : spectralGerm d T A x) (m : Motion) (fix : m.act x=x) (rev : m.Q.det = -1)
    (symm : ∀ᶠ z in 𝓝 x, T (m.act z)=BlockStress.conjugate m.Q (T z)) :
    ∀ i, principalTwist A i x=0 := by
  obtain ⟨s,parity,sign⟩ := spectral_motion_signs inj germ m fix symm
  have df (i) : DifferentiableAt ℝ (principalColumn A i) x :=
    differentiableAt_pi.mpr fun j => by
      simpa only [principalColumn_apply] using (germ.self_of_nhds.2.2 j i).differentiableAt (by simp)
  have isom (v w : V) : dot (m.Q.mulVec v) (m.Q.mulVec w)=dot v w := by
    change dotProduct _ _ = _
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,m.orthogonal,one_mulVec]; rfl
  intro i
  let j := Spectrum.nextIndex i
  let k := Spectrum.lastIndex i
  have prod : s i*(s j*s k)= -1 := by
    rw [←rev,←parity]
    fin_cases i <;> dsimp [j,k,Spectrum.nextIndex,Spectrum.lastIndex] <;> ring
  have eq := isom (principalColumn A i x) (bracket (principalColumn A j) (principalColumn A k) x)
  have atx : m.Q.mulVec (principalColumn A i x)=s i • principalColumn A i x := by simpa only [fix] using (sign i).self_of_nhds
  rw [signed_motion_bracket m fix (df j) (df k) (sign j) (sign k),atx] at eq
  change dotProduct (_ • _) (_ • _) = _ at eq
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,prod] at eq
  change -1*principalTwist A i x=principalTwist A i x at eq
  linarith
end
end Ericksen.Plane
