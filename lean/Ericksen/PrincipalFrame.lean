import Ericksen.ChartCompatibility
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility Matrix Cartesian
open scoped ContDiff

private def columnSeed (c : Chart) (d : Vec 3) (A : Mat) (i : Fin 3) (y : V) : V :=
  (Local.Spectrum.projector c d i y).mulVec (fun b => A b i)

private lemma seed_in_frame (c : Chart) (d : Vec 3) (distinct : Function.Injective d) (A U : Mat)
    (i : Fin 3) (y : V) (unit : U.transpose*U=1)
    (spectral : spatialB c y = BlockStress.conjugate U (diagonal d)) (a : Fin 3) :
    columnSeed c d A i y a = U a i * ∑ b, U b i * A b i := by
  unfold columnSeed
  rw [Local.Spectrum.projector_eq c d distinct i y U unit spectral]
  simp [BlockStress.conjugate,Matrix.mulVec,dotProduct,Matrix.mul_apply,diagonal_apply,
    basisVector,Finset.mul_sum,mul_assoc]

private lemma seed_smooth (c : Chart) (d : Vec 3) (A : Mat) (i a : Fin 3) {y : V} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (fun z => columnSeed c d A i z a) y := by
  unfold columnSeed Local.Spectrum.projector Local.Spectrum.pencil
  simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiffAt.sum
  intro j _
  obtain ⟨h,k⟩ := strain_entries_smooth c y hy a j
  exact (((contDiffAt_const.mul h).add (contDiffAt_const.mul k)).add contDiffAt_const).mul contDiffAt_const

/-- A fixed simple spectrum in the pointwise orthogonal orbit admits a smooth
orthogonal diagonalizer on a current neighborhood of the marked point. -/
theorem smooth_eigenframe (c : Chart) (d : Vec 3) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, ∀ᶠ y in 𝓝 (c.place c.base).coords, (U y).transpose * U y = 1 ∧
      spatialB c y = BlockStress.conjugate (U y) (diagonal d) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun z => U z i j) y := by
  let o := (c.place c.base).coords
  obtain ⟨A,ha,hb⟩ := fixed.self_of_nhds
  let v := columnSeed c d A
  let m := fun i y => ∑ a, (v i y a)^2
  let U := fun (y : V) (a i : Fin 3) => v i y a / Real.sqrt (m i y)
  have normcol (M : Mat) (ho : M.transpose*M=1) (i : Fin 3) : ∑ b, M b i * M b i = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun K : Mat => K i i) ho
  have nbase (i) : m i o = 1 := by
    simp only [m,v,seed_in_frame c d distinct A A i o ha hb,normcol A ha i,mul_one,pow_two]
  have sm (i) {z} (hz : z ∈ c.target) : ContDiffAt ℝ ∞ (m i) z :=
    ContDiffAt.sum fun a _ => (seed_smooth c d A i a hz).pow 2
  have ht : o ∈ c.target := c.mapsTo _ c.hasBase
  have pos : ∀ᶠ y in 𝓝 o, ∀ i, 0 < m i y := Filter.eventually_all.mpr fun i =>
    (sm i ht).continuousAt.eventually (lt_mem_nhds (by rw [nbase]; norm_num : 0 < m i o))
  refine ⟨U,?_⟩
  filter_upwards [fixed,pos,c.openTarget.mem_nhds ht] with y hy hp ht'
  obtain ⟨M,hm,hs⟩ := hy
  let c₁ := fun i => ∑ b, M b i*A b i
  have vec (i a) : v i y a = M a i*c₁ i := seed_in_frame c d distinct A M i y hm hs a
  have len (i) : m i y = c₁ i ^ 2 := by
    simp only [m,vec,mul_pow,← Finset.sum_mul]
    simp only [pow_two,normcol M hm,one_mul]
  let scale := fun i => c₁ i/Real.sqrt (m i y)
  have ss (i) : scale i*scale i=1 := by
    rw [show scale i*scale i = (c₁ i*c₁ i)/(Real.sqrt (m i y)*Real.sqrt (m i y)) from by
      dsimp [scale]; ring,Real.mul_self_sqrt (hp i).le,← pow_two,← len,div_self (hp i).ne']
  let D : Mat := diagonal scale
  have mat : U y = M*D := by
    ext a i
    simp [U,D,Matrix.mul_diagonal,vec,scale,div_eq_mul_inv,mul_assoc]
  have DD : D*D=1 := by
    rw [show D*D=diagonal (fun i => scale i*scale i) from diagonal_mul_diagonal _ _]
    simp [ss,diagonal_one]
  have gap : D*diagonal d = diagonal d*D := by simp [D,diagonal_mul_diagonal,mul_comm]
  have Dt : D.transpose = D := diagonal_transpose _
  refine ⟨?_,?_,fun a i => (seed_smooth c d A i a ht').div ((sm i ht').sqrt (hp i).ne')
    (Real.sqrt_pos.mpr (hp i)).ne'⟩
  · rw [mat,transpose_mul,Dt,Matrix.mul_assoc,← Matrix.mul_assoc M.transpose,hm,one_mul,DD]
  · rw [hs,mat]
    simp only [BlockStress.conjugate,transpose_mul,Dt,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal d),← gap,Matrix.mul_assoc D,← Matrix.mul_assoc D,DD,one_mul]

/-- Orient the diagonalizer by multiplying its first column by its determinant.
This works throughout the same smooth orthogonal germ. -/
theorem oriented_eigenframe (c : Chart) (d : Vec 3) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, ∀ᶠ y in 𝓝 (c.place c.base).coords, (U y).det = 1 ∧
      (U y).transpose*U y=1 ∧ spatialB c y = BlockStress.conjugate (U y) (diagonal d) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun z => U z i j) y := by
  obtain ⟨A,hA⟩ := smooth_eigenframe c d distinct fixed
  let s := fun y => (![ (A y).det,1,1] : Vec 3)
  let D := fun y => diagonal (s y)
  refine ⟨fun y => A y * D y,?_⟩
  filter_upwards [hA] with y hy
  have h := BlockStress.det_square (A y) hy.1
  have ss (i) : s y i * s y i = 1 := by fin_cases i <;> simp [s,h]
  have sq : D y * D y = 1 := by simp [D,diagonal_mul_diagonal,ss,diagonal_one]
  have comm : D y * diagonal d = diagonal d * D y := by simp [D,diagonal_mul_diagonal,mul_comm]
  have det : (D y).det = (A y).det := by simp [D,s,det_diagonal,Fin.prod_univ_three]
  have dt : (D y).transpose=D y := diagonal_transpose _
  refine ⟨by rwa [det_mul,det],?_,?_,?_⟩
  · rw [transpose_mul,dt,Matrix.mul_assoc,← Matrix.mul_assoc (A y).transpose,hy.1,one_mul,sq]
  · rw [hy.2.1]
    simp only [BlockStress.conjugate,transpose_mul,dt,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal d),← comm,Matrix.mul_assoc (D y),← Matrix.mul_assoc (D y),sq,one_mul]
  · intro i j
    have hd : ContDiffAt ℝ ∞ (fun z => (A z).det) y := by
      simp only [Matrix.det_fin_three]
      repeat' first | exact hy.2.2 _ _ | apply ContDiffAt.sub | apply ContDiffAt.add | apply ContDiffAt.mul
    simp only [D,Matrix.mul_diagonal]
    apply (hy.2.2 i j).mul
    fin_cases j
    · exact hd
    · exact contDiffAt_const
    · exact contDiffAt_const

/-- A genuine incompressible chart with fixed positive simple spectrum has
an actual smooth signed principal frame whose state lies in the complex
reduced compatibility zero set throughout a real neighborhood. -/
theorem fixed_spectrum_compatibility (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose*U z = 1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧ ∀ Q ∈ ideal d,
      MvPolynomial.eval (fun j =>
        (state17 (eigenFrame d U) (measured (eigenFrame d U) d) z j : ℂ)) Q = 0 := by
  obtain ⟨U,hU⟩ := oriented_eigenframe c d distinct fixed
  obtain ⟨N,op,b,_,eq⟩ := chart_compatibility c inc d positive distinct U (hU.mono fun _ h => h.2)
  refine ⟨U,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [hU,op.mem_nhds b] with z hz hn
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,eq z hn⟩

end
end Ericksen.Frame
