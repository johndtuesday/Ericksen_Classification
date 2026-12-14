import Ericksen.ProperSymbolLimits

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Phase Matrix

/-- One derivative of the measured split rows and a determinant margin
control each order of the prolonged rows, uniformly in the unit direction. -/
theorem proper_prolonged_row_jets {S : Set P} (op : IsOpen S) (T : ℕ → SplitRows) (k : ℕ)
    (h : ∀ i j a,UniformJets (k+1) S (fun n x=>(T n).row i j x a))
    (sep : Separated S (fun n x=>discr ((T n).H x))) :
    UniformJets k S (fun (n : ℕ × UnitDirection) x=>(T n.1).rows n.2.1 x) := by
  have hn (a : Fin 3) : UniformJets (k+1) S (fun n x => (T n).H x a) := by
    fin_cases a
    · exact h 0 0 2
    · exact h 0 1 2
    · exact h 1 1 2
  have den := (discr_jets op hn).lower.inv op sep
  have rhs (j : Fin 2) (a : Fin 4) : UniformJets k S (fun n x => (T n).rhs j x a) := by
    let D := fun k i j => (h i j a).basisPartial k
    let C (i j : Fin 2) (k : Fin 3) := fun n x => (T n).coeff i j k x
    have cf (i j : Fin 2) (l : Fin 3) : UniformJets k S (C i j l) := by
      fin_cases l
      · exact (h i j 0).lower
      · exact (h i j 1).lower
      · exact (h i j 3).lower
    exact (((((D 1 0 j).sub op (D 0 1 j)).add op ((cf 0 j 0).mul op (h 1 0 a).lower)).add op
      ((cf 0 j 1).mul op (h 1 1 a).lower)).sub op ((cf 1 j 0).mul op (h 0 0 a).lower)).sub op
      ((cf 1 j 1).mul op (h 0 1 a).lower)
  have vr (i : Fin 2) (a : Fin 4) : UniformJets k S (fun n x => (T n).vrow i x a) := by
    fin_cases i <;> exact den.mul op (((hn _).lower.mul op (rhs 1 a)).sub op ((hn _).lower.mul op (rhs 0 a)))
  let I := ℕ × UnitDirection
  have u (i : Fin 2) : UniformJets k S (fun (n : I) _ => (n.2.1 i)) :=
    UniformJets.param _ ⟨1,zero_le_one,fun n => (norm_le_pi_norm n.2.1 i).trans n.2.2⟩
  have rows : UniformJets k S (fun (n : I) x => (T n.1).rows n.2.1 x) := by
    apply UniformJets.pi op; intro j
    apply UniformJets.pi op; intro a
    fin_cases j
    · exact ((u 0).mul op ((h 0 0 a).lower.reindex Prod.fst)).add op ((u 1).mul op ((h 1 0 a).lower.reindex Prod.fst))
    · exact ((u 0).mul op ((h 0 1 a).lower.reindex Prod.fst)).add op ((u 1).mul op ((h 1 1 a).lower.reindex Prod.fst))
    · exact ((u 0).mul op ((vr 0 a).reindex Prod.fst)).add op ((u 1).mul op ((vr 1 a).reindex Prod.fst))
  exact rows

/-- Grönwall on each radial segment propagates a single based bound to a
uniform value bound throughout the open disk for the augmented system. -/
theorem proper_state_values {p : P} {R C : ℝ} (T : ℕ → SplitRows) (Z : ℕ → P → State)
    (base : ∀ n,‖Z n p‖≤C)
    (smooth : ∀ n z,z∈ball p R → DifferentiableAt ℝ (Z n) z)
    (rows : ∀ i j a,UniformJets 3 (ball p R) (fun n x=>(T n).row i j x a))
    (sep : Separated (ball p R) (fun n x=>discr ((T n).H x)))
    (law : ∀ n z,z∈ball p R → ∀ u,dir u (Z n) z=(T n).linear u z (Z n z)+(T n).force u z) :
    UniformValues (ball p R) Z := by
  obtain ⟨K,hK,bd⟩:=solved_row_bounds _ isOpen_ball T rows sep
  have hC : 0≤C:=(norm_nonneg _).trans (base 0)
  refine ⟨(C+1)*Real.exp (K*R),by positivity,?_⟩
  intro n z hz
  have inside : closedBall p (dist z p)⊆ball p R:=closedBall_subset_ball hz
  have unit (x) (hx : x∈ball p R) (u : P) (hu : ‖u‖=1) : ‖dir u (Z n) x‖≤K*‖Z n x‖+K:=by
    rw [law n x hx u]
    exact (norm_add_le ..).trans (add_le_add (((T n).linear u x).le_of_opNorm_le ((bd n u hu).1.value x hx) _) ((bd n u hu).2.value x hx))
  have est (x) (hx : x∈closedBall p (dist z p)) (u : P) : ‖fderiv ℝ (Z n) x u‖≤K*‖u‖*(‖Z n x‖+1):=by
    have e : ‖fderiv ℝ (Z n) x‖≤K*‖Z n x‖+K:=ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (unit x (inside hx))
    calc
      _ ≤ (K*‖Z n x‖+K)*‖u‖ := (fderiv ℝ (Z n) x).le_of_opNorm_le e u
      _ = _ := by ring
  exact (prolonged_bound _ p (dist z p) K 1 hK zero_le_one (fun x hx=>smooth n x (inside hx)) est (Metric.mem_closedBall.mpr le_rfl)).trans
    (mul_le_mul (add_le_add_right (base n) 1) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hK)) (Real.exp_pos _).le (by positivity))

/-- The prolonged physical system gives bounds of every fixed order on the
same disk from a based value bound and all-order bounds on its split rows. -/
theorem proper_state_jets {p : P} {R C : ℝ} (T : ℕ → SplitRows) (Z : ℕ → P → State)
    (base : ∀ n,‖Z n p‖≤C)
    (smooth : ∀ k : ℕ,∀ n z,z∈ball p R → ContDiffAt ℝ k (Z n) z)
    (rows : ∀ k i j a,UniformJets k (ball p R) (fun n x=>(T n).row i j x a))
    (sep : Separated (ball p R) (fun n x=>discr ((T n).H x)))
    (law : ∀ n z,z∈ball p R → ∀ u,dir u (Z n) z=(T n).linear u z (Z n z)+(T n).force u z) :
    ∀ k,UniformJets k (ball p R) Z := by
  have val:=proper_state_values T Z base (fun n z hz=>(smooth 1 n z hz).differentiableAt (by norm_num)) (rows 3) sep law
  intro k;induction k with
  | zero => exact ⟨smooth 0,val⟩
  | succ k ih =>
    let S:=ball p R
    have op : IsOpen S:=isOpen_ball
    have r:=proper_prolonged_row_jets op T k (rows (k+1)) sep
    let I:=ℕ × UnitDirection
    let rr (i : Fin 3) (j : Fin 4) := (r.map op (ContinuousLinearMap.proj i)).map op (ContinuousLinearMap.proj j)
    have zz:=ih.reindex (fun q : I=>q.1)
    have front:=zz.map op (ContinuousLinearMap.fst ℝ P ℝ)
    have last:=zz.map op (ContinuousLinearMap.snd ℝ P ℝ)
    have ev (i : Fin 3) : UniformJets k S (fun (q : I) x=>evaluate ((T q.1).rows q.2.1 x i) (Z q.1 x)) :=
      ((((rr i 0).mul op (front.map op (ContinuousLinearMap.proj 0))).add op
        ((rr i 1).mul op (front.map op (ContinuousLinearMap.proj 1)))).add op ((rr i 2).mul op last)).add op (rr i 3)
    have first := UniformJets.pi op (fun i : Fin 2=>ev i.castSucc)
    have pair := (first.map op (ContinuousLinearMap.inl ℝ P ℝ)).add op ((ev 2).map op (ContinuousLinearMap.inr ℝ P ℝ))
    refine ⟨smooth (k+1),val,((pair.congrOn op ?_) : UniformJets k S (spatialDerivative Z)).bounds⟩
    intro q x hx
    rw [spatialDerivative,law _ _ hx]
    apply Prod.ext
    · funext i;change evaluate _ _+0=_;rw [add_zero];rfl
    · change 0+evaluate _ _=_;rw [zero_add];rfl

end
end Ericksen.Plane.Dilation
