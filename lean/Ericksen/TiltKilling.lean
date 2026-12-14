import Ericksen.TiltField

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Compatibility Cartesian Frame
open scoped ContDiff

def axes (θ : V → ℝ) (i : Fin 3) : V → V := ![normal θ,tangent θ,axial] i

theorem axes_orthonormal (θ : V → ℝ) (x : V) : gram (fun i => axes θ i x) (fun _ => 1) := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [axes,normal,tangent,axial,basisVector,Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq (θ x)]

private theorem read_diff (Y Z : V → V) {x : V} (dy : DifferentiableAt ℝ Y x) (dz : DifferentiableAt ℝ Z x) :
    DifferentiableAt ℝ (fun z => dot (Y z) (Z z)) x :=
  DifferentiableAt.sum fun i _ => (differentiableAt_pi.mp dy i).mul (differentiableAt_pi.mp dz i)

theorem dot_derivative (K Y Z : V → V) {x : V} (dy : DifferentiableAt ℝ Y x) (dz : DifferentiableAt ℝ Z x) :
    along K (fun z => dot (Y z) (Z z)) x=dot (dir K Y x) (Z x)+dot (Y x) (dir K Z x) := by
  have H (i : Fin 3) : DifferentiableAt ℝ (fun z => Y z i*Z z i) x := (differentiableAt_pi.mp dy i).mul (differentiableAt_pi.mp dz i)
  have h (i : Fin 3) := along_product K (differentiableAt_pi.mp dy i) (differentiableAt_pi.mp dz i)
  change fderiv ℝ (fun z => ∑ i,Y z i*Z z i) x (K x)=_
  simp only [fderiv_sum (fun i _ => H i),ContinuousLinearMap.sum_apply,dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [dir_comp _ _ dy,dir_comp _ _ dz]; change along K (fun z => Y z i*Z z i) x=_
  rw [h]; ring

private theorem axes_diff {θ : V → ℝ} {x : V} (d : DifferentiableAt ℝ θ x) (i : Fin 3) :
    DifferentiableAt ℝ (axes θ i) x := by
  fin_cases i
  · exact (angle_frame_diff _ d).1
  · exact (angle_frame_diff _ d).2
  · exact differentiableAt_const _

private theorem swap_dir {K Y : V → V} {x : V} (b : bracket Y K x=0) :
    dir K Y x=fderiv ℝ K x (Y x) := (sub_eq_zero.mp b).symm

theorem euclidean_killing (θ : V → ℝ) (K : V → V) {x : V} (hθ : DifferentiableAt ℝ θ x)
    (comm : ∀ i,bracket (axes θ i) K x=0) : rate (fderiv ℝ K x) 0 := by
  apply rate_of_frame _ 0 _ _ (axes_orthonormal θ x) (by simp)
  intro i j
  have fixed : (fun z => dot (axes θ i z) (axes θ j z))=fun _ : V => if i=j then (1:ℝ) else 0 :=
    funext fun z => axes_orthonormal θ z i j
  have test := dot_derivative K (axes θ i) (axes θ j) (axes_diff hθ i) (axes_diff hθ j)
  rw [fixed,swap_dir (comm i),swap_dir (comm j)] at test
  simpa [along] using test.symm

/-- A metric specified by its covariant components in the adapted orthonormal frame. -/
def profileRuler (θ τ : V → ℝ) (H : ℝ → Mat) (x v w : V) :=
  ∑ i,∑ j,H (τ x) i j*dot (axes θ i x) v*dot (axes θ j x) w

/-- Cartesian formula for the Lie derivative of a covariant two-tensor on
constant test vectors. -/
def kills (G : V → V → V → ℝ) (K : V → V) (x : V) : Prop :=
  ∀ v w, along K (fun y => G y v w) x+G x (fderiv ℝ K x v) w+G x v (fderiv ℝ K x w)=0

theorem kills_profile_ruler (θ τ : V → ℝ) (K : V → V) (H : ℝ → Mat) {x : V}
    (dθ : DifferentiableAt ℝ θ x) (dτ : DifferentiableAt ℝ τ x)
    (dH : ∀ i j,DifferentiableAt ℝ (fun z => H z i j) (τ x)) (fixed : along K τ x=0)
    (comm : ∀ i,bracket (axes θ i) K x=0) : kills (profileRuler θ τ H) K x := by
  have skew := euclidean_killing θ K dθ comm
  intro v w
  let h := fun i j y => H (τ y) i j
  let E := fun i (v y : V) => dot (axes θ i y) v
  have de (i v) : DifferentiableAt ℝ (E i v) x := read_diff _ (fun _ => v) (axes_diff dθ i) (differentiableAt_const _)
  have dh (i j) : DifferentiableAt ℝ (h i j) x := (dH i j).comp x dτ
  have dcoef (i j) : along K (h i j) x=0 := by
    change along K ((fun z => H z i j) ∘ τ) x=_
    rw [along_profile _ dτ (dH i j).hasDerivAt,fixed,mul_zero]
  have dE (i v) : along K (E i v) x= -E i (fderiv ℝ K x v) x := by
    have d := dot_derivative K (axes θ i) (fun _ => v) (axes_diff dθ i) (differentiableAt_const _)
    rw [swap_dir (comm i)] at d
    have zero : dir K (fun _ => v) x=0 := by simp [dir]
    rw [zero] at d; simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at d
    have sk := skew (axes θ i x) v; simp only [mul_zero,zero_mul] at sk
    exact d.trans (eq_neg_of_add_eq_zero_left sk)
  let term := fun i j y => h i j y*E i v y*E j w y
  have dt (i j) : DifferentiableAt ℝ (term i j) x := ((dh i j).mul (de i v)).mul (de j w)
  have diff (i j) := along_product K ((dh i j).mul (de i v)) (de j w)
  have ds (i j) := along_product K (dh i j) (de i v)
  have D : along K (fun y => profileRuler θ τ H y v w) x=∑ i,∑ j,along K (term i j) x := by
    change fderiv ℝ (fun y => ∑ i,∑ j,term i j y) x (K x)=_
    simp only [fderiv_sum (fun i _ => DifferentiableAt.sum fun j _ => dt i j),fderiv_sum (fun j _ => dt _ j),ContinuousLinearMap.sum_apply,along]
  rw [D]; unfold profileRuler
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
  change along K (fun y => h i j y*E i v y*E j w y) x+
    h i j x*E i (fderiv ℝ K x v) x*E j w x+h i j x*E i v x*E j (fderiv ℝ K x w) x=0
  rw [diff,ds,dcoef,dE,dE]; ring

/-- Components of the full three-dimensional pullback h+k(dz+dψ)^2. -/
def pullbackProfile (s : Profiles) (z : ℝ) : Mat :=
  !![s.A z+s.k*z^2,s.M z,s.k*z; s.M z,s.D z,0; s.k*z,0,s.k]

theorem QuotientEquilibrium.second_common_killing {s : Profiles} {U : Set V} (q : QuotientEquilibrium s U)
    {o : V} (ho : o∈U) (speed : q.a o^2+q.b o^2≠0)
    (regularLevels : ∀ x∈U, (s.jet (q.tilt x)).leading≠0)
    (vertical : ∀ x∈U,along axial q.tilt x=0 ∧ along axial q.angle x=0) :
    ∃ K : V → V, ∀ᶠ x in 𝓝 o, DifferentiableAt ℝ K x ∧ along K q.tilt x=0 ∧
      bracket axial K x=0 ∧ (∀ c : ℝ,K x≠c • axial x) ∧ rate (fderiv ℝ K x) 0 ∧
      kills (profileRuler q.angle q.tilt (pullbackProfile s)) K x := by
  obtain ⟨k⟩ := q.second_field ho speed regularLevels vertical
  refine ⟨k.field,?_⟩
  filter_upwards [k.properties,q.openSet.mem_nhds ho] with x hk hx
  obtain ⟨dk,f,n,t,z,ind⟩ := hk
  have comm (i : Fin 3) : bracket (axes q.angle i) k.field x=0 := by fin_cases i <;> first | exact n | exact t | exact z
  have d := (q.angleSmooth x hx).differentiableAt (by norm_num)
  have reg := q.regular x hx
  refine ⟨dk,f,z,ind,euclidean_killing _ _ d comm,kills_profile_ruler _ _ _ _ d ((q.tiltSmooth x hx).differentiableAt (by norm_num)) ?_ f comm⟩
  intro i j; fin_cases i <;> fin_cases j
  all_goals first | exact (reg.A.differentiableAt (by norm_num)).add ((differentiableAt_const _).mul (differentiableAt_id.pow 2)) | exact reg.M.differentiableAt (by norm_num) | exact reg.D.differentiableAt (by norm_num) | exact (differentiableAt_const _).mul differentiableAt_id | exact differentiableAt_const _

end
end Ericksen.Tilt
