import Ericksen.MeasuredJetBounds

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
noncomputable section

private def linearOutput : (Fin 3 → Row) →L[ℝ] (State →L[ℝ] State) := LinearMap.toContinuousLinearMap {
  toFun := fun R => (ContinuousLinearMap.pi (fun i : Fin 2 => rowLinear (R i.castSucc))).prod (rowLinear (R 2))
  map_add' := by
    intro a b; ext s j <;> simp [rowLinear,add_mul] <;> ring
  map_smul' := by
    intro r a; ext s j <;> simp [rowLinear,mul_add,mul_assoc] }

private def forceOutput : (Fin 3 → Row) →L[ℝ] State := LinearMap.toContinuousLinearMap {
  toFun := fun R => (fun i : Fin 2 => R i.castSucc 3,R 2 3)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

theorem solved_row_bounds (S : Set P) (op : IsOpen S) (T : ℕ → SplitRows)
    (h : ∀ i j a, UniformJets 3 S (fun n x => (T n).row i j x a))
    (sep : Separated S (fun n x => discr ((T n).H x))) :
    ∃ K : ℝ, 0≤K ∧ ∀ n u, ‖u‖=1 →
      CoefficientBounds ((T n).linear u) S K ∧ CoefficientBounds ((T n).force u) S K := by
  have hn (a : Fin 3) : UniformJets 3 S (fun n x => (T n).H x a) := by
    fin_cases a
    · exact h 0 0 2
    · exact h 0 1 2
    · exact h 1 1 2
  have den := (discr_jets op hn).lower.inv op sep
  have rhs (j : Fin 2) (a : Fin 4) : UniformJets 2 S (fun n x => (T n).rhs j x a) := by
    let D := fun k i j => (h i j a).basisPartial k
    let C (i j : Fin 2) (k : Fin 3) := fun n x => (T n).coeff i j k x
    have cf (i j : Fin 2) (l : Fin 3) : UniformJets 2 S (C i j l) := by
      fin_cases l
      · exact (h i j 0).lower
      · exact (h i j 1).lower
      · exact (h i j 3).lower
    exact (((((D 1 0 j).sub op (D 0 1 j)).add op ((cf 0 j 0).mul op (h 1 0 a).lower)).add op
      ((cf 0 j 1).mul op (h 1 1 a).lower)).sub op ((cf 1 j 0).mul op (h 0 0 a).lower)).sub op
      ((cf 1 j 1).mul op (h 0 1 a).lower)
  have vr (i : Fin 2) (a : Fin 4) : UniformJets 2 S (fun n x => (T n).vrow i x a) := by
    fin_cases i <;> exact den.mul op (((hn _).lower.mul op (rhs 1 a)).sub op ((hn _).lower.mul op (rhs 0 a)))
  let I := ℕ × UnitDirection
  have u (i : Fin 2) : UniformJets 2 S (fun (n : I) _ => (n.2.1 i)) :=
    UniformJets.param _ ⟨1,zero_le_one,fun n => (norm_le_pi_norm n.2.1 i).trans n.2.2⟩
  have rows : UniformJets 2 S (fun (n : I) x => (T n.1).rows n.2.1 x) := by
    apply UniformJets.pi op; intro j
    apply UniformJets.pi op; intro a
    fin_cases j
    · exact ((u 0).mul op ((h 0 0 a).lower.reindex Prod.fst)).add op ((u 1).mul op ((h 1 0 a).lower.reindex Prod.fst))
    · exact ((u 0).mul op ((h 0 1 a).lower.reindex Prod.fst)).add op ((u 1).mul op ((h 1 1 a).lower.reindex Prod.fst))
    · exact ((u 0).mul op ((vr 0 a).reindex Prod.fst)).add op ((u 1).mul op ((vr 1 a).reindex Prod.fst))
  obtain ⟨A,ha,lin⟩ := (rows.map op linearOutput).coefficientBounds
  obtain ⟨B,hb,force⟩ := (rows.map op forceOutput).coefficientBounds
  have enlarge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E} {m c : ℝ}
      (p : CoefficientBounds f S m) (le : m≤c) : CoefficientBounds f S c :=
    ⟨p.smooth,fun x hx => (p.value x hx).trans le,fun x hx v hv => (p.first x hx v hv).trans le,
      fun x hx v w hv hw => (p.second x hx v w hv hw).trans le⟩
  exact ⟨max A B,ha.trans (le_max_left ..),fun n u hu =>
    ⟨enlarge (lin (n,⟨u,hu.le⟩)) (le_max_left ..),enlarge (force (n,⟨u,hu.le⟩)) (le_max_right ..)⟩⟩

theorem controlled_of_raw_jets {c : Cylinder} {q : ℕ → Zoom} (raw : OrbitEquations c q)
    (h : RawCoefficientJets raw) (pos : ∀ n, 0<(q n).δ) (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0))
    (breg : ∀ n, ∀ x∈c.patch, ContDiffAt ℝ 4 (q n).b x)
    (ell : ∀ n, ∀ x∈c.patch, 0<(q n).a x 0 ∧ 0<discr ((q n).a x)) : raw.Controlled := by
  have j := split_row_jets raw h pos small
  refine ⟨breg,?_,fun n x hx => (ell n x hx).1,fun n x hx => (ell n x hx).2,?_,
    fun n x hx i l a => ((j i l a).regular n x hx).differentiableAt (by norm_num),
    solved_row_bounds _ isOpen_ball raw.split j h.normal_det⟩
  · intro n x hx
    apply contDiffAt_pi.mpr; intro i
    fin_cases i
    · exact (j 0 0 2).regular n x hx
    · exact (j 0 1 2).regular n x hx
    · exact (j 1 1 2).regular n x hx
  · intro n x hx zero
    obtain ⟨a,ha,H⟩ := h.normal_sq
    have e := H n x hx
    change a≤|dot (normal _ _) (normal _ _)| at e
    simp [zero,dot] at e; linarith

end
end Ericksen.Phase
