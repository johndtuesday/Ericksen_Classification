import Ericksen.PhaseLimit
import Ericksen.PhaseSchur

namespace Ericksen.Phase
open Filter Matrix Topology
noncomputable section

theorem affine_null (Q H : Sym) (v : ℝ) (e : P) (invQ : discr Q ≠ 0) (invH : discr H ≠ 0)
    (null : ∀ z, quad Q (affinePhase v H e z)=0) : v=0 ∧ quad Q e=0 := by
  have hv : v=0 := by
    by_cases hv : v=0
    · exact hv
    exfalso
    have onto (x : P) : ∃ z, affinePhase v H e z=x := by
      let u := x 0-e 0
      let w := x 1-e 1
      refine ⟨![(H 2*u-H 1*w)/(v*discr H),(H 0*w-H 1*u)/(v*discr H)],?_⟩
      funext i; fin_cases i <;> simp [affinePhase,u,w] <;> field_simp [hv,invH] <;> unfold discr <;> ring
    have allnull (x : P) : quad Q x=0 := by obtain ⟨z,rfl⟩ := onto x; exact null z
    have a := allnull ![1,0]; have c := allnull ![0,1]; have b := allnull ![1,1]
    simp [quad] at a b c
    apply invQ
    simp [discr,a,c,show Q 1=0 by linarith]
  have eq : affinePhase v H e 0=e := by ext i; fin_cases i <;> simp [affinePhase,hv]
  exact ⟨hv,eq ▸ null 0⟩

/-- From the manuscript's amplitude definition, the normalized zeroth and
first jets together with the square root of the reciprocal ratio have sum one. -/
theorem amplitude_identity {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : E) (J : F) (δ : ℝ) (hδ : 0<δ) :
    let m := ‖b‖+‖J‖+Real.sqrt δ
    0<m ∧ δ/m^2 ∈ Set.Ioc (0:ℝ) 1 ∧
    ‖m⁻¹ • b‖ + ‖m⁻¹ • J‖ + Real.sqrt (δ/m^2)=1 := by
  dsimp only
  set m := ‖b‖+‖J‖+Real.sqrt δ
  have hm : 0<m := by dsimp [m]; positivity
  have le : Real.sqrt δ ≤ m := by dsimp [m]; linarith [norm_nonneg b,norm_nonneg J]
  have bound : δ ≤ m^2 := by
    nlinarith [Real.sq_sqrt hδ.le,mul_self_le_mul_self (Real.sqrt_nonneg δ) le]
  refine ⟨hm,⟨div_pos hδ (sq_pos_of_pos hm),(div_le_one (sq_pos_of_pos hm)).mpr bound⟩,?_⟩
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),Real.sqrt_div hδ.le,Real.sqrt_sq hm.le]
  field_simp; dsimp [m]

/-- The limit of the normalized identity prevents a zero phase once its
derivative and the reciprocal amplitude ratio vanish. -/
theorem normalized_nonzero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (b : ℕ → E) (J : ℕ → F) (r : ℕ → ℝ) (e : E)
    (scale : ∀ᶠ n in atTop, ‖b n‖+‖J n‖+Real.sqrt (r n)=1)
    (hb : Tendsto b atTop (𝓝 e)) (hJ : Tendsto J atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) : ‖e‖=1 := by
  have lim := (hb.norm.add hJ.norm).add (Real.continuous_sqrt.continuousAt.tendsto.comp hr)
  simpa using tendsto_nhds_unique lim ((tendsto_congr' scale).mpr tendsto_const_nhds)

def speedDiff (U V : ℕ → P → ℝ) (d : ℝ) (n : ℕ) (z : P) := V n z-d*U n z

def linearSpeed (a b c d M L : ℝ) (z : P) := Real.exp (z 0)*speedWave a b c d M L z

/-- On any subsequence with the indicated chart limits, the exact determinant
and based speed variation give the local analytic identity. Neither that
identity nor the value of the base speed difference is assumed. -/
theorem cylinder_subsequence (p e : P) (G H : Sym) (v s d a b c k M L r : ℝ)
    (A : ℕ → P → Sym) (B : ℕ → P → P) (U V : ℕ → P → ℝ) (m δ : ℕ → ℝ)
    (invG : discr G ≠ 0) (invH : discr H ≠ 0) (speed : s ≠ 0)
    (ang : M ≠ 0) (nonaff : L ≠ 0 ∨ M^2 ≠ 1) (nonzero : ¬(a=0 ∧ b=0 ∧ c=0 ∧ k=0))
    (positive : ∀ᶠ n in atTop, 0<m n ∧ 0<δ n)
    (ratio : Tendsto (fun n => δ n/m n^2) atTop (𝓝 r))
    (chart : ∀ᶠ z in 𝓝 p,
      (∀ᶠ n in atTop, (relativeBlock (A n z) (B n z) (U n z) (V n z) d).det=0) ∧
      Tendsto (fun n => A n z) atTop (𝓝 (Real.exp (2*z 0) • G)) ∧
      Tendsto (fun n => (m n)⁻¹ • B n z) atTop (𝓝 (affinePhase v H e z)) ∧
      Tendsto (fun n => V n z) atTop (𝓝 s) ∧
      Tendsto (fun n => (speedDiff U V d n z-speedDiff U V d n p)/δ n) atTop
        (𝓝 (linearSpeed a b c k M L z-linearSpeed a b c k M L p))) :
    r=0 ∧ Tendsto (fun n => m n^2/δ n) atTop atTop ∧ v=0 ∧ quad (inverseForm G) e=0 := by
  let Q : Sym := s^2 • inverseForm G
  have scaled (x : P) : quad Q x = s^2*quad (inverseForm G) x := by simp [Q,quad]; ring
  let T (z : P) := Real.exp (-(2*z 0))*quad Q (affinePhase v H e z)
  have sc : ∀ᶠ z in 𝓝 p, Tendsto (fun n => speedDiff U V d n z/m n^2) atTop (𝓝 (T z)) := by
    filter_upwards [chart] with z h
    simpa only [T,scaled,speedDiff] using schur_limit (fun n => A n z) (fun n => B n z)
      (fun n => U n z) (fun n => V n z) m d (z 0) s G (affinePhase v H e z) invG
      (positive.mono fun n hn => hn.1.ne') h.1 h.2.1 h.2.2.1 h.2.2.2.1
  let C := T p-r*linearSpeed a b c k M L p
  have cmp : (fun z => quad Q (affinePhase v H e z)) =ᶠ[𝓝 p]
      fun z => Real.exp (z 0)^2*(C+r*(Real.exp (z 0)*speedWave a b c k M L z)) := by
    filter_upwards [chart,sc] with z h hz
    have lim := ratio.mul h.2.2.2.2
    have eq : (fun n => (δ n/m n^2)*((speedDiff U V d n z-speedDiff U V d n p)/δ n)) =ᶠ[atTop]
        fun n => speedDiff U V d n z/m n^2-speedDiff U V d n p/m n^2 := by
      filter_upwards [positive] with n hn
      field_simp [hn.1.ne',hn.2.ne']; ring
    have sim := tendsto_nhds_unique ((tendsto_congr' eq).mp lim) (hz.sub sc.self_of_nhds)
    change quad Q (affinePhase v H e z) = Real.exp (z 0)^2*(C+r*linearSpeed a b c k M L z)
    have front : Real.exp (z 0)^2*Real.exp (-(2*z 0))=1 := by
      rw [Real.exp_neg,← Real.exp_nat_mul]; simp
    calc
      _ = Real.exp (z 0)^2*T z := by dsimp [T]; rw [← mul_assoc,front,one_mul]
      _ = _ := by dsimp [C]; rw [show T z = _ from sub_eq_iff_eq_add.mp sim.symm]; ring
  obtain ⟨r0,_,null⟩ := schur_speed_rigidity Q H e p v C r a b c k M L ang nonaff nonzero cmp
  have nonsingular : discr Q ≠ 0 := by
    have scale : discr Q = (s^2)^2 * discr (inverseForm G) := by simp [Q,discr]; ring
    rw [scale,inverse_discr _ invG]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ speed)) (inv_ne_zero invG)
  obtain ⟨v0,eq⟩ := affine_null Q H v e nonsingular invH null
  rw [scaled] at eq
  refine ⟨r0,?_,v0,(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ speed)⟩
  subst r
  have gt : ∀ᶠ n in atTop, 0<δ n/m n^2 := positive.mono (fun n hn => div_pos hn.2 (sq_pos_of_pos hn.1))
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ratio,gt⟩)

end
end Ericksen.Phase
