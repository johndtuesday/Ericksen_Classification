import Ericksen.CommonSimilarity

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility
open scoped ContDiff

/-- Constant symmetric part of the Cartesian derivative. -/
def rate (A : V →L[ℝ] V) (γ : ℝ) : Prop := ∀ v w : V,
  dot (A v) w + dot v (A w) = 2*γ*dot v w

/-- Translation plus a scalar dilation and a skew Cartesian generator. -/
structure Generator (γ : ℝ) where
  translation : V
  rotation : V →L[ℝ] V
  skew : ∀ v w, dot (rotation v) w + dot v (rotation w) = 0

def Generator.field {γ : ℝ} (g : Generator γ) (z : V) :=
  γ • z + g.rotation z + g.translation

private lemma dot_sub_left (a b c : V) : dot (a-b) c = dot a c-dot b c := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
private lemma dot_sub_right (a b c : V) : dot a (b-c) = dot a b-dot a c := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]
private lemma dot_scale_left (a b : V) (t : ℝ) : dot (t • a) b = t * dot a b := by
  simp [dot,Finset.mul_sum,mul_assoc]
private lemma dot_scale_right (a b : V) (t : ℝ) : dot a (t • b) = t * dot a b := by
  simp [dot,Finset.mul_sum,mul_left_comm]
private lemma dot_sum_left (a : Fin 3 → V) (b : V) : dot (∑ i, a i) b = ∑ i, dot (a i) b := by
  simp only [dot,Finset.sum_apply,Finset.sum_mul]; exact Finset.sum_comm
private lemma dot_sum_right (a : V) (b : Fin 3 → V) : dot a (∑ i, b i) = ∑ i, dot a (b i) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum]; exact Finset.sum_comm

/-- Testing the symmetric gradient on a constant orthogonal frame tests all vectors. -/
theorem rate_of_frame (A : V →L[ℝ] V) (γ : ℝ) (d : Vec 3) (b : Fin 3 → V)
    (gramB : gram b d) (units : ∀ i, d i ≠ 0)
    (test : ∀ i j, dot (A (b i)) (b j) + dot (b i) (A (b j)) = 2*γ*dot (b i) (b j)) :
    rate A γ := by
  intro v w
  rw [← ruler_expansion d b gramB units v,← ruler_expansion d b gramB units w]
  simp only [map_sum,dot_sum_left,dot_sum_right,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [map_smul,dot_scale_left,dot_scale_right]
  linear_combination (rulerCoords d b v j * rulerCoords d b w i) * test j i

def generatorOfRate (A : V →L[ℝ] V) (b : V) (γ : ℝ) (h : rate A γ) : Generator γ where
  translation := b
  rotation := A - γ • ContinuousLinearMap.id ℝ V
  skew v w := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      dot_sub_left,dot_sub_right,dot_scale_left,dot_scale_right]
    linarith [h v w]

theorem generatorOfRate_field (A : V →L[ℝ] V) (b : V) (γ : ℝ) (h : rate A γ) (z : V) :
    (generatorOfRate A b γ h).field z = A z+b := by simp [generatorOfRate,Generator.field]

def cartesianEntry (f : V → V) (i j : Fin 3) (z : V) := along (fun _ => basisVector j) (fun y => f y i) z

private lemma entry_diff {f : V → V} {z : V} (sf : ContDiffAt ℝ 2 f z) (i j : Fin 3) :
    DifferentiableAt ℝ (cartesianEntry f i j) z :=
  (((contDiffAt_pi.mp sf i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private lemma entry_value {f : V → V} {z : V} (df : DifferentiableAt ℝ f z) (i j : Fin 3) :
    cartesianEntry f i j z = fderiv ℝ f z (basisVector j) i :=
  DFunLike.congr_fun (hasFDerivAt_pi'.mp df.hasFDerivAt i).fderiv (basisVector j)

private lemma matrix_rate {f : V → V} {z : V} (df : DifferentiableAt ℝ f z) {γ : ℝ}
    (r : rate (fderiv ℝ f z) γ) (i j : Fin 3) :
    cartesianEntry f i j z + cartesianEntry f j i z = (if i=j then 2*γ else 0) := by
  simpa [entry_value df,dot,basisVector,eq_comm] using r (basisVector j) (basisVector i)

/-- The cyclic differences of the constant-rate Killing equation annihilate
every Cartesian Hessian entry of a C² velocity field. -/
theorem killing_hessian {P : Set V} (op : IsOpen P) (f : V → V) (γ : ℝ)
    (sf : ∀ z ∈ P, ContDiffAt ℝ 2 f z) (r : ∀ z ∈ P, rate (fderiv ℝ f z) γ)
    {z : V} (hz : z ∈ P) (i j k : Fin 3) : fderiv ℝ (cartesianEntry f i j) z (basisVector k) = 0 := by
  let H := fun i j k => fderiv ℝ (cartesianEntry f i j) z (basisVector k)
  have sym (a b c) : H a b c = H a c b := by
    have cmt := commutes_on_scalar (fun _ => basisVector c) (fun _ => basisVector b)
      (fun y => f y a) z (contDiffAt_pi.mp (sf z hz) a) (differentiableAt_const _) (differentiableAt_const _)
    simpa [H,cartesianEntry,along,bracket,sub_eq_zero] using cmt
  have skew (a b c) : H a b c + H b a c = 0 := by
    have eq : (fun y => cartesianEntry f a b y + cartesianEntry f b a y) =ᶠ[𝓝 z] fun _ => if a=b then 2*γ else 0 :=
      Filter.mem_of_superset (op.mem_nhds hz) fun y hy =>
        matrix_rate ((sf y hy).differentiableAt (by norm_num)) (r y hy) a b
    have dd := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (basisVector c)
    simpa only [H,fderiv_add (entry_diff (sf z hz) a b) (entry_diff (sf z hz) b a),fderiv_const,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply] using dd
  change H i j k = 0
  linarith [skew i j k,skew j k i,skew k i j,sym i j k,sym j i k,sym k j i]

private theorem derivative_entries {f : V → V} {p z : V} (df : DifferentiableAt ℝ f z)
    (dg : DifferentiableAt ℝ f p) (eq : ∀ i j, cartesianEntry f i j z = cartesianEntry f i j p) :
    fderiv ℝ f z = fderiv ℝ f p := by
  apply ContinuousLinearMap.ext; intro v
  rw [← Cartesian.basis_sum v,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [map_smul,map_smul]; congr 1
  funext i
  simpa only [entry_value df,entry_value dg] using eq i j

/-- Integrate the Euclidean constant-rate equation on a ball and decompose
the affine field into translation, dilation, and skew parts. -/
theorem generator_of_killing_germ (f : V → V) (p : V) (γ : ℝ)
    (germ : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 f z ∧ rate (fderiv ℝ f z) γ) :
    ∃ g : Generator γ, f =ᶠ[𝓝 p] g.field := by
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp germ
  let B := Metric.ball p ε
  have op : IsOpen B := Metric.isOpen_ball
  have pc : IsPreconnected B := (convex_ball p ε).isPreconnected
  have hp : p ∈ B := Metric.mem_ball_self pos
  have sf (z) (hz : z ∈ B) := (ball hz).1
  have r (z) (hz : z ∈ B) := (ball hz).2
  have df (z) (hz : z ∈ B) := (sf z hz).differentiableAt (by norm_num)
  have fixed (z) (hz : z ∈ B) (i j) : cartesianEntry f i j z = cartesianEntry f i j p := by
    apply op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) pc _ _ hz hp
    · exact fun q hq => (entry_diff (sf q hq) i j).differentiableWithinAt
    · intro q hq
      apply ContinuousLinearMap.ext; intro v
      rw [← Cartesian.basis_sum v,map_sum]
      simp only [map_smul,killing_hessian op f γ sf r hq,smul_zero,Finset.sum_const_zero,
        ContinuousLinearMap.zero_apply]
      rfl
  let A := fderiv ℝ f p
  obtain ⟨b,hb⟩ := op.exists_eq_add_of_fderiv_eq pc (f := f) (g := fun z => A z)
    (fun z hz => (df z hz).differentiableWithinAt) A.differentiable.differentiableOn
    (fun z hz => (derivative_entries (df z hz) (df p hp) (fixed z hz)).trans A.hasFDerivAt.fderiv.symm)
  exact ⟨generatorOfRate A b γ (r p hp),Filter.mem_of_superset (op.mem_nhds hp) fun z hz =>
    (hb hz).trans (generatorOfRate_field A b γ (r p hp) z).symm⟩

end
end Ericksen.Frame
