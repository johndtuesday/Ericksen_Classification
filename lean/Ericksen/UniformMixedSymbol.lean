import Ericksen.NeoHookeanAnalyticReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

open Ericksen.Repeated

/-- Euclidean squared length of a matrix-vector product is bounded by
the squared Frobenius norm of the matrix times the input squared length. -/
theorem matrix_row_energy_bound (A : Mat) (v : V) :
    dot (A.mulVec v) (A.mulVec v) ≤ (∑ i,dot (A i) (A i))*dot v v := by
  unfold dot
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  simpa [Matrix.mulVec,dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v

/-- A determinant-one Cartesian derivative gives a quantitative lower
bound for the cofactor action, uniform in the real covector. -/
theorem cofactor_energy_bound (J : Mat) (vol : J.det=1) (v : V) :
    dot v v ≤ (∑ i,dot (J.transpose i) (J.transpose i)) *
      dot (J.adjugate.transpose.mulVec v) (J.adjugate.transpose.mulVec v) := by
  have back : J.transpose*J.adjugate.transpose=1 := by rw [←transpose_mul,adjugate_mul,vol,one_smul,transpose_one]
  have h:=matrix_row_energy_bound J.transpose (J.adjugate.transpose.mulVec v)
  rwa [mulVec_mulVec,back,one_mulVec] at h

/-- Uniform ellipticity on a physical material neighborhood for the
weighted B.18 determinant. A single positive constant works for every
point of a smaller ball and every real covector, including zero. -/
theorem uniform_mixed_symbol_lower_bound {F : V→V} {x : V} (sf : ContDiffAt ℝ 3 F x)
    (vol : ∀ᶠ y in 𝓝 x,(chartJac F y).det=1) :
    ∃ (r c : ℝ),0<r ∧ 0<c ∧ ∀ y∈Metric.ball x r,∀ ξ : V,
      c*(dot ξ ξ)^3 ≤ (mixedSymbol (dot ξ ξ) ((chartJac F y).adjugate.transpose.mulVec ξ)).det := by
  let N:=fun y=>∑ i,dot ((chartJac F y).transpose i) ((chartJac F y).transpose i)
  have ct (i j : Fin 3) : ContinuousAt (fun y=>chartJac F y i j) x :=
    (((contDiffAt_pi.mp sf i).fderiv_right (m:=0) (by decide)).clm_apply (contDiffAt_const (c:=basisVector j))).continuousAt
  have cn : ContinuousAt N x := by
    dsimp only [N,dot,Fin.sum_univ_three,transpose_apply]; fun_prop (disch := exact ct _ _)
  have nn : 0≤N x := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun j _=>mul_self_nonneg _
  let K:=N x+1
  have pos : 0<K := by dsimp [K];linarith
  have bound : ∀ᶠ y in 𝓝 x,N y<K := cn.eventually (Iio_mem_nhds (show N x<K by dsimp [K];linarith))
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp (vol.and bound)
  refine ⟨r,K⁻¹,pr,inv_pos.mpr pos,?_⟩
  intro y hy ξ
  let v:=(chartJac F y).adjugate.transpose.mulVec ξ
  have vx : 0≤dot v v := Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have h : dot ξ ξ ≤ K*dot v v := (cofactor_energy_bound _ (sub hy).1 ξ).trans
    (mul_le_mul_of_nonneg_right (sub hy).2.le vx)
  have low : K⁻¹*dot ξ ξ ≤ dot v v := by
    rw [←div_eq_inv_mul]; exact (div_le_iff₀ pos).mpr (by simpa [mul_comm] using h)
  rw [mixed_symbol_det]
  calc
    _ = (dot ξ ξ)^2*(K⁻¹*dot ξ ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (sq_nonneg _)

/-- Explicit inverse for the frozen mixed displacement-pressure equations.
Every right-hand side has a unique amplitude pair at a nonzero real
covector. The two derivative orders are visible in h and u. -/
theorem mixed_amplitude_inverse {h : ℝ} (nh : h≠0) {u : V} (nu : u≠0) (f : V) (k : ℝ) :
    let p:=(h*k-dot f u)/dot u u
    let v:=h⁻¹ • (f+p • u)
    (h • v-p • u=f ∧ dot v u=k) ∧
      ∀ (w : V) (q : ℝ), h • w-q • u=f → dot w u=k → w=v ∧ q=p := by
  intro p v
  have nz : dot u u≠0 := fun e=>nu (dotProduct_self_eq_zero.mp e)
  have solve : p*dot u u=h*k-dot f u := div_mul_cancel₀ _ nz
  have first : h • v-p • u=f := by dsimp only [v];rw [smul_smul,mul_inv_cancel₀ nh,one_smul,add_sub_cancel_right]
  have second : dot v u=k := by
    change dotProduct (h⁻¹ • (f+p • u)) u=k
    rw [smul_dotProduct,add_dotProduct,smul_dotProduct]
    change h⁻¹*(dot f u+p*dot u u)=k
    rw [solve];field_simp [nh]
  refine ⟨⟨first,second⟩,?_⟩
  intro w q row div
  have e:=congrArg (fun a:V=>dotProduct a u) row
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at e
  change h*dot w u-q*dot u u=dot f u at e
  have same : q=p := mul_right_cancel₀ nz (by rw [solve]; rw [div] at e; linarith)
  subst q
  constructor
  · have eq : h • w = h • v := sub_left_inj.mp (row.trans first.symm)
    ext i;exact mul_left_cancel₀ nh (congrFun eq i)
  · rfl

end
end Ericksen.Variable
