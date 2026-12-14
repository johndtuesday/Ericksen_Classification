import Ericksen.FinitePolynomialSigns

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric SignType

/-- Write a two-variable polynomial in the vertical coordinate with horizontal polynomial coefficients. -/
def planeIteratedPolynomial : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X,Polynomial.X]

/-- The iterated and multivariate presentations have exactly the same values. -/
theorem iterated_plane_evaluation (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    planePolynomialValue (planeIteratedPolynomial p) x y=MvPolynomial.eval ![x,y] p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [planePolynomialValue,planeIteratedPolynomial]
  | add p q hp hq=>simpa [planePolynomialValue] using congrArg₂ (·+·) hp hq
  | mul_X p i hp=>
    simp only [map_mul,MvPolynomial.eval_X,planePolynomialValue,Polynomial.eval₂_mul] at *
    rw [hp]
    congr 1
    fin_cases i <;> simp [planeIteratedPolynomial]

/-- Away from zero the sign of a continuous real function is locally constant. -/
theorem continuous_local_sign {f : ℝ→ℝ} {x : ℝ} (ct : ContinuousAt f x) (nz : f x≠0) :
    ∀ᶠ t in 𝓝 x,sign (f t)=sign (f x) := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · filter_upwards [ct.eventually (Iio_mem_nhds neg)] with t ht
    exact (sign_neg ht).trans (sign_neg neg).symm
  · filter_upwards [ct.eventually (Ioi_mem_nhds pos)] with t ht
    exact (sign_pos ht).trans (sign_pos pos).symm

/-- For any quantifier-free plane set one nonzero polynomial contains every
attained vertical fiber minimum. The polynomial works simultaneously over all
fibers, including isolated fibers and lower-dimensional sets. -/
theorem sign_description_boundary {K : Set (ℝ×ℝ)}
    (desc : finiteSignDescription {u : Fin 2→ℝ | (u 0,u 1)∈K}) :
    ∃ p : Polynomial (Polynomial ℝ),p≠0 ∧ ∀ x y,fiberLowest K x y → planePolynomialValue p x y=0 := by
  classical
  obtain ⟨T,hT⟩:=desc
  let F:= (T.image planeIteratedPolynomial).erase 0
  refine ⟨∏ p∈F,p,Finset.prod_ne_zero_iff.mpr (fun p hp=>Finset.ne_of_mem_erase hp),?_⟩
  intro x y low
  by_contra nz
  have nzf (p) (hp : p∈F) : planePolynomialValue p x y≠0 := by
    intro z
    apply nz
    simp only [planePolynomialValue,Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero hp z
  have stable (p) (hp : p∈T) : ∀ᶠ t in 𝓝 y,
      sign (MvPolynomial.eval ![x,t] p)=sign (MvPolynomial.eval ![x,y] p) := by
    simp only [←iterated_plane_evaluation]
    by_cases zero : planeIteratedPolynomial p=0
    · simp [zero,planePolynomialValue]
    · exact continuous_local_sign ((planePolynomialValue_continuous _).comp (continuous_const.prodMk continuous_id)).continuousAt
        (nzf _ (Finset.mem_erase.mpr ⟨zero,Finset.mem_image_of_mem _ hp⟩))
  have nb : ∀ᶠ t in 𝓝 y,(x,t)∈K := by
    filter_upwards [(eventually_all_finset T).mpr stable] with t ht
    exact (hT ![x,t] ![x,y] ht).mpr low.1
  obtain ⟨ε,pe,sub⟩:=Metric.mem_nhds_iff.mp nb
  have ht:=sub (show y-ε/2∈ball y ε by rw [Metric.mem_ball,Real.dist_eq]; rw [abs_lt];constructor <;> linarith)
  have bad:=low.2 _ ht
  linarith

/-- Unconditional compact plane power inequality for every finite Boolean
sign description. Degenerate atoms and empty sets require no extra input. -/
theorem compact_sign_plane_power {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    (signs : ∀ z∈K,0≤z.1 ∧ 0≤z.2 ∧ (z.2=0 → z.1=0))
    (desc : finiteSignDescription {u : Fin 2→ℝ | (u 0,u 1)∈K}) :
    ∃ C>0,∃ n : ℕ,1≤n ∧ ∀ z∈K,z.1^n≤C*z.2 := by
  obtain ⟨p,nz,bdy⟩:=sign_description_boundary desc
  exact compact_plane_power_of_boundary compact signs nz (fun x y _ _=>bdy x y)

end
end Ericksen.Plane.Dilation
