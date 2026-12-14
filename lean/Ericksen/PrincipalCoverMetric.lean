import Ericksen.PhysicalUniformWork
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- The dual coframe of the three material components in (s,t,ℓ)
coordinates. Its readings are s+ℓ, t+ℓ, and ℓ on a displacement. -/
def principalCoverRead (i : Fin 3) : V →L[ℝ] ℝ :=
  if i=2 then ContinuousLinearMap.proj 2 else (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)+(ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)

/-- Constant coordinate vectors of Z₁, Z₂, and Z₃ = X−Z₁−Z₂. -/
def principalCoverAxis (i : Fin 3) : V :=
  ![basisVector 0,basisVector 1,basisVector 2-basisVector 0-basisVector 1] i

/-- Each material component reads one on its own dual covector and
zero on the other two. -/
theorem principal_cover_duality (i j : Fin 3) :
    principalCoverRead i (principalCoverAxis j) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp +decide [principalCoverRead,principalCoverAxis,basisVector]

/-- The three clock readings jointly distinguish all tangent vectors. -/
theorem principal_cover_separates (u : V) (h : ∀ i,principalCoverRead i u=0) : u=0 := by
  have c : u 2=0:=by simpa [principalCoverRead] using h 2
  ext i;fin_cases i
  · simpa [principalCoverRead,c] using h 0
  · simpa [principalCoverRead,c] using h 1
  · exact c

/-- Speed coefficient on the three-parameter cover, including its
homogeneous dependence on the common-similarity parameter. -/
def principalCoverSpeed (S : ℝ × ℝ → Vec 6 × V) (γ : ℝ) (i : Fin 3) (z : V) :=
  Real.exp (-γ*z 2)*(S (z 0,z 1)).2 i

/-- The two candidate rulers on the parameter cover use the same speed
coefficients and coframe, with the respective constant metric weights. -/
def principalCoverMetric (S : ℝ × ℝ → Vec 6 × V) (γ : ℝ) (w z u v : V) :=
  ∑ i,w i*(principalCoverSpeed S γ i z)^2*principalCoverRead i u*principalCoverRead i v

/-- An analytic speed plane gives analytic speed coefficients at every
point of the parameter cover. -/
theorem principal_cover_speed_analytic {S : ℝ × ℝ → Vec 6 × V} (reg : ∀ p,AnalyticAt ℝ S p)
    (γ : ℝ) (i : Fin 3) (z : V) : AnalyticAt ℝ (principalCoverSpeed S γ i) z := by
  have coord (j : Fin 3) := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt z
  exact (analyticAt_const.mul (coord 2)).rexp'.mul (analyticAt_pi_iff.mp
    (analyticAt_snd.comp ((reg (z 0,z 1)).comp (f:=fun y : V=>(y 0,y 1)) ((coord 0).prod (coord 1)))) i)

/-- Every matrix coefficient of a cover ruler is analytic on all of ℝ³. -/
theorem principal_cover_metric_analytic {S : ℝ × ℝ → Vec 6 × V} (reg : ∀ p,AnalyticAt ℝ S p)
    (γ : ℝ) (w u v z : V) : AnalyticAt ℝ (fun y=>principalCoverMetric S γ w y u v) z :=
  Finset.univ.analyticAt_sum fun i _=>(((analyticAt_const.mul ((principal_cover_speed_analytic reg γ i z).pow 2)).mul
    analyticAt_const).mul analyticAt_const)

/-- Positive speed and metric weights make the cover ruler positive
definite for every finite value of the three parameters. -/
theorem principal_cover_metric_positive {S : ℝ × ℝ → Vec 6 × V} (positive : ∀ p i,0<(S p).2 i)
    (γ : ℝ) {w : V} (weight : ∀ i,0<w i) (z u : V) (ne : u≠0) : 0<principalCoverMetric S γ w z u u := by
  obtain ⟨i,hi⟩ : ∃ i,principalCoverRead i u≠0 := by
    by_contra! all;exact ne (principal_cover_separates u all)
  have hs (i) : 0<principalCoverSpeed S γ i z:=mul_pos (Real.exp_pos _) (positive _ _)
  unfold principalCoverMetric
  simp_rw [mul_assoc (w _*_) (principalCoverRead _ u)]
  apply Finset.sum_pos' (fun j _=>mul_nonneg (mul_pos (weight j) (sq_pos_of_pos (hs j))).le (mul_self_nonneg _))
  exact ⟨i,Finset.mem_univ _,mul_pos (mul_pos (weight i) (sq_pos_of_pos (hs i))) (mul_self_pos.mpr hi)⟩

/-- The rescaled fields Zᵢ divided by their cover speeds form the
specified orthogonal principal frame for every choice of weights. -/
theorem principal_cover_frame_metric {S : ℝ × ℝ → Vec 6 × V} (positive : ∀ p i,0<(S p).2 i)
    (γ : ℝ) (w z : V) (i j : Fin 3) :
    principalCoverMetric S γ w z ((principalCoverSpeed S γ i z)⁻¹ • principalCoverAxis i)
      ((principalCoverSpeed S γ j z)⁻¹ • principalCoverAxis j)=if i=j then w i else 0 := by
  have hs (k) : principalCoverSpeed S γ k z≠0:=(mul_pos (Real.exp_pos _) (positive _ _)).ne'
  unfold principalCoverMetric
  simp only [map_smul,principal_cover_duality,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h : i=j
  · subst j;simp [hs,pow_two,mul_assoc]
  · simp [h,Ne.symm h]
end
end Ericksen.OneTwist
