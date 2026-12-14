import Ericksen.RankExceptionalPolynomials

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes Polynomial

/-- The polynomial end gives the actual leading coefficients of the rational
functions along s=1/z as z approaches zero from either side, with fixed u.
Both functions here are formal scalar expressions. -/
theorem rank_leading_limits (L K u : ℝ) (nu : u≠0) :
    Tendsto (fun z : ℝ=>z*shearSquare L K u z⁻¹) (𝓝[≠] 0) (𝓝 (-1/(4*u^2))) ∧
    Tendsto (fun z : ℝ=>z*(rankMatrix L K u z⁻¹).det) (𝓝[≠] 0) (𝓝 (-3/(8*u))) := by
  have en:=rank_polynomial_end L K u nu
  let H:=scaledShear L K u
  let D:=scaledRankDet L K u
  have hc := H.continuous.continuousAt (x:=0)
  have dc := D.continuous.continuousAt (x:=0)
  have nz : H.eval 0≠0:=by rw [show H.eval 0=_ from en.1];exact div_ne_zero (by norm_num) (by positivity)
  have punct : ∀ᶠ z : ℝ in 𝓝[≠] 0,z≠0 := self_mem_nhdsWithin
  have near : ∀ᶠ z : ℝ in 𝓝[≠] 0,H.eval z≠0 := nhdsWithin_le_nhds (hc.eventually_ne nz)
  have eq : ∀ᶠ z : ℝ in 𝓝[≠] 0,H.eval z=z*shearSquare L K u z⁻¹ ∧ D.eval z/H.eval z=z*(rankMatrix L K u z⁻¹).det := by
    filter_upwards [punct,near] with z n good
    have a:=(reciprocal_shape_values L K u z⁻¹ nu (inv_ne_zero n)).2.2.1
    simp only [inv_inv] at a
    have g : shearSquare L K u z⁻¹≠0:=right_ne_zero_of_mul (a ▸ good)
    have b:=reciprocal_rank_determinant L K u z⁻¹ nu (inv_ne_zero n) g
    simp only [inv_inv] at b
    exact ⟨a,(div_eq_iff good).mpr b⟩
  constructor
  · rw [←en.1];exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (eq.mono fun _ h=>h.1)
  · rw [←en.2.2];exact ((dc.div hc nz).tendsto.mono_left nhdsWithin_le_nhds).congr' (eq.mono fun _ h=>h.2)

/-- Regular values of (u,s) with nonzero shear square and Cramer determinant. -/
def regularRankValues (L K : ℝ) : Set (ℝ × ℝ) :=
  {v | v.1≠0 ∧ 0<v.2 ∧ shearSquare L K v.1 v.2≠0 ∧ (rankMatrix L K v.1 v.2).det≠0}

/-- The nonvanishing conditions persist in a real two-dimensional
neighborhood of each regular value. -/
theorem regular_rank_values_open (L K : ℝ) : IsOpen (regularRankValues L K) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨u,s⟩ ⟨nu,ps,nm,nd⟩
  have ns:=ps.ne'
  have hD : ContinuousAt (fun z : ℝ × ℝ=>transverseShape L K z.1 z.2) (u,s) := by unfold transverseShape;fun_prop (disch:=assumption)
  have hA : ContinuousAt (fun z : ℝ × ℝ=>longitudinalShape L K z.1 z.2) (u,s) := by unfold longitudinalShape;fun_prop (disch:=first | assumption | positivity)
  have hH : ContinuousAt (fun z : ℝ × ℝ=>shearSquare L K z.1 z.2) (u,s) := by unfold shearSquare;fun_prop (disch:=first | assumption | positivity)
  have hd : ContinuousAt (fun z : ℝ × ℝ=>transverseS L K z.1 z.2) (u,s) := by unfold transverseS;fun_prop (disch:=first | assumption | positivity)
  have ha : ContinuousAt (fun z : ℝ × ℝ=>longitudinalS L K z.1 z.2) (u,s) := by unfold longitudinalS;fun_prop (disch:=first | assumption | positivity)
  have hs : ContinuousAt (fun z : ℝ × ℝ=>shearSquareS L K z.1 z.2) (u,s) := by unfold shearSquareS;fun_prop
  have ht : ContinuousAt (fun z : ℝ × ℝ=>(rankMatrix L K z.1 z.2).det) (u,s) := by
    simp only [rankMatrix,det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    fun_prop (disch:=first | assumption | exact mul_ne_zero (by norm_num) nm | exact mul_ne_zero (by norm_num) nu | positivity)
  exact ((continuous_fst.continuousAt.eventually_ne nu).and ((continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds ps)).and
    ((hH.eventually_ne nm).and (ht.eventually_ne nd))))

/-- Every open image containing a value with u nonzero and s positive contains
a nonempty real open subimage on which the two exceptional factors never
vanish. A prescribed fixed-u vertical line supplies the regular point. -/
theorem regular_open_subimage {ι : Type*} (data : ι → ℝ × ℝ) (region : Set ι)
    (L K u s : ℝ) (nu : u≠0) (ps : 0<s) (inside : (u,s)∈interior (data '' region)) :
    ∃ W : Set (ℝ × ℝ),IsOpen W ∧ W⊆data '' region ∧ W⊆regularRankValues L K ∧
      ∃ t : ℝ,(u,t)∈W := by
  obtain ⟨Z,fin,good⟩:=rank_exceptional_finite L K u nu
  have continuousLine : Continuous (fun t : ℝ=>(u,t)):=continuous_const.prodMk continuous_id
  have near : ∀ᶠ t : ℝ in 𝓝 s,(u,t)∈interior (data '' region) :=
    continuousLine.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds inside)
  obtain ⟨e,he,sub⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨t,ht,nz⟩:=((Set.Ioo_infinite (show s<s+e by linarith)).diff fin).nonempty
  have ball : t∈Metric.ball s e:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith [ht.1] : 0<t-s)];linarith [ht.2]
  have mem:=sub ball
  have pt:0<t:=lt_trans ps ht.1
  have g:=good t pt.ne' nz
  exact ⟨interior (data '' region)∩regularRankValues L K,isOpen_interior.inter (regular_rank_values_open ..),
    fun _ h=>interior_subset h.1,fun _ h=>h.2,t,mem,nu,pt,g⟩

end
end Ericksen.Plane.Dilation
