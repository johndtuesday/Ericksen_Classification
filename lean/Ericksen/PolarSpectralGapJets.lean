import Ericksen.PolarFrozenSliceJets
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix
variable {T : Type*} {r : T → ℝ} {x : T → V} {p : ℕ}

/-- Finite sums of germs of the same two-jet order preserve that order. -/
theorem pole_order_sum {I : Type*} (s : Finset I) (F : I → T → V → ℝ)
    (h : ∀ i ∈ s,PoleJetOrder r x p (F i)) :
    PoleJetOrder r x p (fun t y => ∑ i∈s,F i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,le_rfl,fun t => by simpa using pole_jet_const (r t) (x t) 0⟩
  | insert a s n ih =>
    simpa [Finset.sum_insert,n] using pole_order_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- Subtract two families of marked germs of equal two-jet order. -/
theorem pole_order_sub {F G : T → V → ℝ} (h : PoleJetOrder r x p F) (k : PoleJetOrder r x p G) :
    PoleJetOrder r x p (fun t y => F t y-G t y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using pole_order_add h (pole_order_scale k (-1))

/-- A uniform absolute spectral gap at the marks suffices for division
of two-jets. The denominator may have either sign on different charts. -/
theorem pole_order_div_gap {F G : T → V → ℝ} (h : PoleJetOrder r x p F) (k : PoleJetOrder r x 0 G)
    {δ : ℝ} (pd : 0<δ) (lo : ∀ t, δ≤|G t (x t)|) :
    PoleJetOrder r x p (fun t y => F t y/G t y) := by
  let c := (δ^2)⁻¹
  have sq := pole_order_scale (pole_order_mul k k) c
  have top := pole_order_scale (pole_order_mul h k) c
  have floor (t) : 1/2 ≤ c*(G t (x t)*G t (x t)) := by
    have v := (sq_le_sq₀ pd.le (abs_nonneg _)).mpr (lo t)
    rw [sq_abs] at v
    rw [show c*(G t (x t)*G t (x t))=G t (x t)^2/δ^2 by simp [c,div_eq_inv_mul,pow_two]]
    exact (by norm_num : (1:ℝ)/2≤1).trans ((one_le_div (sq_pos_of_pos pd)).mpr v)
  apply pole_order_congr (pole_order_div top sq floor)
  intro t;apply Eventually.of_forall;intro y
  by_cases nz : G t y=0
  · simp [nz]
  · dsimp [c];field_simp [pd.ne',nz];ring

/-- Radius-sized horizontal residuals and orthogonality to a velocity with
separated axial component control the full residual two-jet. -/
theorem pole_full_residual_orders {v b : T → V → V}
    (vel : ∀ a,PoleJetOrder r x 0 (fun t y => v t y a))
    (hor : ∀ a : Fin 2,PoleJetOrder r x 1 (fun t y => b t y a.castSucc))
    {δ : ℝ} (pd : 0<δ) (height : ∀ t,δ≤|v t (x t) 2|)
    (orth : ∀ t,∀ᶠ y in 𝓝 (x t),dot (v t y) (b t y)=0) :
    ∀ a,PoleJetOrder r x 1 (fun t y => b t y a) := by
  intro a;refine Fin.lastCases (motive:=fun k => PoleJetOrder r x 1 (fun t y => b t y k)) ?_ hor a
  change PoleJetOrder r x 1 (fun t y => b t y 2)
  have num := pole_order_scale (pole_order_add (pole_order_mul (hor 0) (vel 0)) (pole_order_mul (hor 1) (vel 1))) (-1)
  apply pole_order_congr (pole_order_div_gap num (vel 2) pd height)
  intro t
  obtain ⟨_,_,hj⟩ := vel 2
  have nz : v t (x t) 2≠0 := abs_pos.mp (pd.trans_le (height t))
  filter_upwards [(hj t).1.continuousAt.eventually_ne nz,orth t] with y nonzero eq
  rw [div_eq_iff nonzero]
  simp only [dot,dotProduct,Fin.sum_univ_three] at eq
  change (-1:ℝ)*(b t y 0*v t y 0+b t y 1*v t y 1) = b t y 2*v t y 2
  linear_combination -eq

/-- At separated complementary eigenvalues, a radius-sized strain residual
and raw order-zero projectors give the sharper projected-velocity two-jets.
The eigenrelation is a germ identity at each mark. -/
theorem pole_complement_projected_orders {P : T → V → Mat} {v b : T → V → V} {R : T → V → ℝ}
    (d : ℝ) (raw : ∀ a j,PoleJetOrder r x 0 (fun t y => P t y a j))
    (res : ∀ j,PoleJetOrder r x 1 (fun t y => b t y j)) (ratio : PoleJetOrder r x 0 R)
    {δ : ℝ} (pd : 0<δ) (gap : ∀ t,δ≤|d-R t (x t)|)
    (law : ∀ t,∀ᶠ y in 𝓝 (x t),∀ a,(d-R t y)*(P t y).mulVec (v t y) a=(P t y).mulVec (b t y) a)
    (a : Fin 3) : PoleJetOrder r x 1 (fun t y => (P t y).mulVec (v t y) a) := by
  have sum := pole_order_sum Finset.univ (fun j t y => P t y a j*b t y j)
    (fun j _ => pole_order_mul (raw a j) (res j))
  have den := pole_order_sub (pole_order_coeff r x (fun _ => d) (abs_nonneg d) (fun _ => le_rfl)) ratio
  apply pole_order_congr (pole_order_div_gap sum den pd gap)
  intro t;obtain ⟨_,_,hj⟩ := den
  have nz : d-R t (x t)≠0 := abs_pos.mp (pd.trans_le (gap t))
  filter_upwards [(hj t).1.continuousAt.eventually_ne nz,law t] with y nonzero eq
  rw [div_eq_iff nonzero,mul_comm];exact (eq a).symm

/-- Completeness recovers the selected signed horizontal component from
the complementary projected velocities and a separated selected reading. -/
theorem pole_selected_director_order {i : Fin 3} {Vh D anchor : T → V → ℝ} {P : Fin 3 → T → V → ℝ}
    (vel : PoleJetOrder r x 1 Vh) (other : ∀ j,j≠i → PoleJetOrder r x 1 (P j))
    (A : PoleJetOrder r x 0 anchor) {δ : ℝ} (pd : 0<δ) (gap : ∀ t,δ≤|anchor t (x t)|)
    (law : ∀ t,∀ᶠ y in 𝓝 (x t), ∑ j,P j t y=Vh t y ∧ P i t y=D t y*anchor t y) :
    PoleJetOrder r x 1 D := by
  classical
  have rest := pole_order_sum (Finset.univ.erase i) P (fun j hj => other j (Finset.mem_erase.mp hj).1)
  apply pole_order_congr (pole_order_div_gap (pole_order_sub vel rest) A pd gap)
  intro t;obtain ⟨_,_,hj⟩ := A
  have nz := abs_pos.mp (pd.trans_le (gap t))
  filter_upwards [(hj t).1.continuousAt.eventually_ne nz,law t] with y nonzero eq
  have sum := Finset.sum_erase_add (s:=Finset.univ) (fun j => P j t y) (Finset.mem_univ i)
  rw [div_eq_iff nonzero];dsimp only at sum; linarith only [sum,eq.1,eq.2]
end
end Ericksen.Plane.Dilation
