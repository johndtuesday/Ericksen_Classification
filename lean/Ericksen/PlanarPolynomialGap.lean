import Ericksen.FullIncidencePowerReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial Set Filter Topology Metric

/-- An iterated real polynomial evaluated at horizontal and vertical coordinates. -/
def planePolynomialValue (p : Polynomial (Polynomial ℝ)) (x y : ℝ) : ℝ :=
  p.eval₂ (Polynomial.evalRingHom x) y

/-- Joint continuity in both plane coordinates, including at the origin. -/
theorem planePolynomialValue_continuous (p : Polynomial (Polynomial ℝ)) :
    Continuous (fun z : ℝ × ℝ => planePolynomialValue p z.1 z.2) := by
  unfold planePolynomialValue
  simp only [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply continuous_finset_sum
  intro i _
  exact ((p.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

/-- Factor at the first nonzero coefficient, over an arbitrary nontrivial
commutative ring. The cofactor has nonzero constant coefficient. -/
theorem polynomial_initial_factor {R : Type*} [CommRing R] [Nontrivial R]
    (p : Polynomial R) (hp : p≠0) :
    ∃ q : Polynomial R,p=X^p.natTrailingDegree*q ∧ q.coeff 0≠0 := by
  obtain ⟨q,h⟩:=(Polynomial.X_pow_dvd_iff (f:=p) (n:=p.natTrailingDegree)).mpr (by
    intro i hi;by_contra hn;exact Nat.not_le_of_gt hi (p.natTrailingDegree_le_of_ne_zero hn))
  have eq : (X^p.natTrailingDegree*q).coeff p.natTrailingDegree=q.coeff 0 := by
    simpa using Polynomial.coeff_X_pow_mul q p.natTrailingDegree 0
  exact ⟨q,h,fun hz=> (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) ((congrArg (fun t : Polynomial R=>t.coeff p.natTrailingDegree) h).trans (eq.trans hz))⟩

/-- A nonzero univariate polynomial dominates a positive multiple of its
initial power on the positive side of zero. -/
theorem polynomial_initial_lower (p : Polynomial ℝ) (hp : p≠0) :
    ∃ a>0,∃ δ>0,∀ x : ℝ,0<x → x<δ → a*x^p.natTrailingDegree≤|p.eval x| := by
  obtain ⟨q,fac,hq⟩:=polynomial_initial_factor p hp
  let a:=|q.coeff 0|/2
  have pa : 0<a:=half_pos (abs_pos.mpr hq)
  have nb : ∀ᶠ x in 𝓝 (0:ℝ),a < |q.eval x| :=q.continuous.abs.continuousAt.eventually
    (Ioi_mem_nhds (by change |q.coeff 0| / 2 < |q.eval 0|; rw [←Polynomial.coeff_zero_eq_eval_zero]; exact half_lt_self (abs_pos.mpr hq)))
  obtain ⟨δ,pδ,hδ⟩:=Metric.mem_nhds_iff.mp nb
  refine ⟨a,pa,δ,pδ,fun x px sx=>?_⟩
  have h:=hδ (show x∈ball (0:ℝ) δ by simpa [Real.dist_eq,abs_of_pos px] using sx)
  calc
    _ ≤ |q.eval x| * x^p.natTrailingDegree := mul_le_mul_of_nonneg_right (le_of_lt h) (pow_nonneg px.le _)
    _ = |p.eval x| := by
      conv_rhs => rw [fac,eval_mul,eval_pow,eval_X,abs_mul,abs_of_nonneg (pow_nonneg px.le _)]
      ring

/-- For a nonzero bivariate polynomial there is a power wedge near the
positive horizontal axis containing no positive root. Both pure and mixed
polynomials, and arbitrary multiplicities of the vertical coordinate, are covered. -/
theorem plane_polynomial_root_gap (p : Polynomial (Polynomial ℝ)) (hp : p≠0) :
    ∃ n : ℕ,1≤n ∧ ∃ c>0,∃ δ>0,∀ x y : ℝ,0<x → x<δ → 0<y → y<c*x^n →
      planePolynomialValue p x y≠0 := by
  obtain ⟨q,fac,hq⟩:=polynomial_initial_factor p hp
  let a:=q.coeff 0
  obtain ⟨b,pb,e,pe,lower⟩:=polynomial_initial_lower a hq
  let B:=|planePolynomialValue q.divX 0 0|+1
  have pB : 0<B:=by dsimp [B];positivity
  have nb : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0),|planePolynomialValue q.divX z.1 z.2|<B :=
    (planePolynomialValue_continuous q.divX).abs.continuousAt.eventually (Iio_mem_nhds (by dsimp [B];linarith))
  obtain ⟨ε,pε,neigh⟩:=Metric.mem_nhds_iff.mp nb
  let c:=min (b/B) ε
  let δ:=min 1 (min e ε)
  refine ⟨a.natTrailingDegree+1,by omega,c,lt_min (div_pos pb pB) pε,δ,lt_min zero_lt_one (lt_min pe pε),?_⟩
  intro x y px sx py sy root
  have x1 : x≤1:=(lt_of_lt_of_le sx (min_le_left ..)).le
  have xe : x<e:=lt_of_lt_of_le sx ((min_le_right ..).trans (min_le_left ..))
  have xε : x<ε:=lt_of_lt_of_le sx ((min_le_right ..).trans (min_le_right ..))
  have ye : y<ε:=lt_of_lt_of_le sy ((mul_le_of_le_one_right (le_of_lt (lt_min (div_pos pb pB) pε)) (pow_le_one₀ px.le x1)).trans (min_le_right ..))
  have small : |planePolynomialValue q.divX x y|<B:=neigh (show (x,y)∈ball (0,0) ε by
    simpa [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_of_pos px,abs_of_pos py] using And.intro xε ye)
  have qz : planePolynomialValue q x y=0 := by
    unfold planePolynomialValue at root ⊢
    rw [fac,eval₂_mul,eval₂_pow,eval₂_X] at root
    exact (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ py.ne')
  have decomp := congrArg (fun t : Polynomial (Polynomial ℝ)=>planePolynomialValue t x y) q.X_mul_divX_add
  change planePolynomialValue (X*q.divX+C a) x y=planePolynomialValue q x y at decomp
  simp only [planePolynomialValue,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,coe_evalRingHom] at decomp qz
  rw [qz] at decomp
  have eq : |a.eval x|=y*|planePolynomialValue q.divX x y|:=by
    have h : a.eval x= -(y*planePolynomialValue q.divX x y):=by dsimp only [planePolynomialValue];linarith
    rw [h,abs_neg,abs_mul,abs_of_pos py]
  have yc : y < b/B*x^a.natTrailingDegree := by
    apply lt_of_lt_of_le sy
    apply mul_le_mul (min_le_left ..) _ (pow_nonneg px.le _) (div_nonneg pb.le pB.le)
    rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg px.le _) x1
  have yB : y*B<b*x^a.natTrailingDegree :=by
    calc
      _ < (b/B*x^a.natTrailingDegree)*B := mul_lt_mul_of_pos_right yc pB
      _ = _ := by field_simp
  have lo:=lower x px xe
  rw [eq] at lo
  linarith [mul_lt_mul_of_pos_left small py]

end
end Ericksen.Plane.Dilation
