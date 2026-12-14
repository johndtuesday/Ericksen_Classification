import Ericksen.DevelopedTangent

namespace Ericksen.Phase
open Set Filter Topology Ericksen.Local
noncomputable section

abbrev UnitDirection := {u : P // ‖u‖ ≤ 1}

variable {I J : Type} {S : Set P} {k : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialDerivative (f : I → P → E) (i : I × UnitDirection) : P → E := dir i.2.1 (f i.1)

def UniformValues (S : Set P) (f : I → P → E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ S → ‖f i x‖ ≤ B

/-- Each order has one bound for every member of the family, every point of
the patch and every ordered tuple of directions in the closed unit ball. -/
def spatialBounds (S : Set P) : (k : ℕ) → {I : Type} → (I → P → E) → Prop
  | 0, _, f => UniformValues S f
  | n+1, _, f => UniformValues S f ∧ spatialBounds S n (spatialDerivative f)

structure UniformJets (k : ℕ) (S : Set P) (f : I → P → E) : Prop where
  regular : ∀ i x, x ∈ S → ContDiffAt ℝ k (f i) x
  bounds : spatialBounds S k f

namespace UniformJets

theorem values {f : I → P → E} (h : UniformJets k S f) : UniformValues S f := by
  cases k with
  | zero => exact h.bounds
  | succ n => exact h.bounds.1

theorem derivative {f : I → P → E} (h : UniformJets (k+1) S f) :
    UniformJets k S (spatialDerivative f) :=
  ⟨fun i x hx => ((h.regular i.1 x hx).fderiv_right (m := k) (by simp)).clm_apply contDiffAt_const,h.bounds.2⟩

private theorem pullBounds {f : I → P → E} (h : spatialBounds S k f) (a : J → I) :
    spatialBounds S k (fun j => f (a j)) := by
  induction k generalizing I J with
  | zero => obtain ⟨B,pos,le⟩ := h; exact ⟨B,pos,fun j => le (a j)⟩
  | succ n ih =>
    obtain ⟨⟨B,pos,le⟩,d⟩ := h
    exact ⟨⟨B,pos,fun j => le (a j)⟩,ih d (fun i : J × UnitDirection => (a i.1,i.2))⟩

theorem reindex {f : I → P → E} (h : UniformJets k S f) (a : J → I) :
    UniformJets k S (fun j => f (a j)) := ⟨fun j => h.regular (a j),pullBounds h.bounds a⟩

theorem lower {f : I → P → E} (h : UniformJets (k+1) S f) : UniformJets k S f := by
  induction k generalizing I with
  | zero => exact ⟨fun i x hx => (h.regular i x hx).of_le (by norm_num),h.values⟩
  | succ n ih =>
    exact ⟨fun i x hx => (h.regular i x hx).of_le (by exact_mod_cast Nat.le_succ (n+1)),
      h.values,(ih h.derivative).bounds⟩

theorem congrOn (op : IsOpen S) {f g : I → P → E} (h : UniformJets k S f)
    (eq : ∀ i x, x ∈ S → f i x=g i x) : UniformJets k S g := by

  induction k generalizing I
  all_goals
    have near (i) (x) (hx : x ∈ S) : g i =ᶠ[𝓝 x] f i :=
      Filter.mem_of_superset (op.mem_nhds hx) fun y hy => (eq i y hy).symm
    have reg (i x) (hx : x ∈ S) := (h.regular i x hx).congr_of_eventuallyEq (near i x hx)
    obtain ⟨B,pos,le⟩ := h.values
    have val : UniformValues S g := ⟨B,pos,fun i x hx => (eq i x hx) ▸ le i x hx⟩
  case zero => exact ⟨reg,val⟩
  case succ n ih =>
    refine ⟨reg,val,(ih h.derivative (g := spatialDerivative g) ?_).bounds⟩
    intro i x hx
    exact DFunLike.congr_fun (near i.1 x hx).fderiv_eq.symm i.2.1

private theorem constantBounds (k : ℕ) (a : I → E) (h : ∃ B : ℝ, 0≤B ∧ ∀ i, ‖a i‖≤B) :
    spatialBounds S k (fun i _ => a i) := by
  obtain ⟨B,pos,le⟩ := h
  have val : UniformValues S (fun i _ => a i) := ⟨B,pos,fun i _ _ => le i⟩
  induction k generalizing I
  case zero => exact val
  case succ n ih =>
    refine ⟨val,?_⟩
    have eq : spatialDerivative (fun i (_ : P) => a i) = fun (_ : I × UnitDirection) (_ : P) => (0 : E) := by
      funext i x; simp [spatialDerivative,dir]
    rw [eq]
    exact ih _ (fun _ => by simpa using pos) ⟨0,le_rfl,fun _ _ _ => by simp⟩

theorem param (a : I → E) (h : ∃ B : ℝ, 0≤B ∧ ∀ i, ‖a i‖≤B) :
    UniformJets k S (fun i _ => a i) := ⟨fun _ _ _ => contDiffAt_const,constantBounds _ _ h⟩

theorem const (a : E) : UniformJets k S (fun (_ : I) _ => a) :=
  param _ ⟨‖a‖,norm_nonneg _,fun _ => le_rfl⟩

theorem add (op : IsOpen S) {f g : I → P → E} (h : UniformJets k S f) (l : UniformJets k S g) :
    UniformJets k S (fun i x => f i x+g i x) := by

  induction k generalizing I
  all_goals
    obtain ⟨A,hA,hf⟩ := h.values
    obtain ⟨B,hB,hg⟩ := l.values
    have v : UniformValues S (fun i x => f i x+g i x) :=
      ⟨A+B,add_nonneg hA hB,fun i x hx => (norm_add_le ..).trans (add_le_add (hf i x hx) (hg i x hx))⟩
    have reg (i x) (hx : x ∈ S) := (h.regular i x hx).add (l.regular i x hx)
  case zero => exact ⟨reg,v⟩
  case succ n ih =>
    have d := ih h.derivative l.derivative
    refine ⟨reg,v,(d.congrOn op (g := spatialDerivative (fun i x => f i x+g i x)) ?_).bounds⟩
    intro i x hx
    simp [spatialDerivative,dir,fderiv_add ((h.regular i.1 x hx).differentiableAt (by simp))
      ((l.regular i.1 x hx).differentiableAt (by simp))]

theorem map (op : IsOpen S) (T : E →L[ℝ] F) {f : I → P → E} (h : UniformJets k S f) :
    UniformJets k S (fun i x => T (f i x)) := by

  induction k generalizing I
  all_goals
    obtain ⟨B,hB,le⟩ := h.values
    have v : UniformValues S (fun i x => T (f i x)) := ⟨‖T‖*B,mul_nonneg (norm_nonneg _) hB,
      fun i x hx => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le i x hx) (norm_nonneg _))⟩
    have reg (i x) (hx : x ∈ S) := T.contDiff.contDiffAt.comp x (h.regular i x hx)
  case zero => exact ⟨reg,v⟩
  case succ n ih =>
    have d := ih h.derivative
    refine ⟨reg,v,(d.congrOn op (g := spatialDerivative (fun i x => T (f i x))) ?_).bounds⟩
    intro i x hx
    exact (DFunLike.congr_fun (T.hasFDerivAt.comp x
      ((h.regular i.1 x hx).differentiableAt (by simp)).hasFDerivAt).fderiv i.2.1).symm

theorem mul (op : IsOpen S) {f g : I → P → ℝ} (h : UniformJets k S f) (l : UniformJets k S g) :
    UniformJets k S (fun i x => f i x*g i x) := by

  induction k generalizing I
  all_goals
    obtain ⟨A,hA,hf⟩ := h.values
    obtain ⟨B,hB,hg⟩ := l.values
    have v : UniformValues S (fun i x => f i x*g i x) := ⟨A*B,mul_nonneg hA hB,
      fun i x hx => (norm_mul_le ..).trans (mul_le_mul (hf i x hx) (hg i x hx) (norm_nonneg _) hA)⟩
    have reg (i x) (hx : x ∈ S) := (h.regular i x hx).mul (l.regular i x hx)
  case zero => exact ⟨reg,v⟩
  case succ n ih =>
    have d := (ih (h.lower.reindex (Prod.fst (β := UnitDirection))) l.derivative).add op
      (ih (l.lower.reindex (Prod.fst (β := UnitDirection))) h.derivative)
    refine ⟨reg,v,(d.congrOn op (g := spatialDerivative (fun i x => f i x*g i x)) ?_).bounds⟩
    intro i x hx
    simp [spatialDerivative,dir,fderiv_mul ((h.regular i.1 x hx).differentiableAt (by simp))
      ((l.regular i.1 x hx).differentiableAt (by simp))]

theorem neg (op : IsOpen S) {f : I → P → E} (h : UniformJets k S f) :
    UniformJets k S (fun i x => -f i x) := h.map op (-ContinuousLinearMap.id ℝ E)

theorem sub (op : IsOpen S) {f g : I → P → E} (h : UniformJets k S f) (l : UniformJets k S g) :
    UniformJets k S (fun i x => f i x-g i x) := by simpa only [sub_eq_add_neg] using h.add op (l.neg op)

theorem inv (op : IsOpen S) {f : I → P → ℝ} (h : UniformJets k S f)
    (sep : ∃ a : ℝ, 0<a ∧ ∀ i x, x∈S → a≤|f i x|) : UniformJets k S (fun i x => (f i x)⁻¹) := by

  induction k generalizing I
  all_goals
    obtain ⟨a,ha,lo⟩ := sep
    have nz (i x) (hx : x ∈ S) : f i x≠0 := abs_pos.mp (ha.trans_le (lo i x hx))
    have v : UniformValues S (fun i x => (f i x)⁻¹) := ⟨a⁻¹,(inv_pos.mpr ha).le,fun i x hx => by
      rw [Real.norm_eq_abs,abs_inv]; exact inv_anti₀ ha (lo i x hx)⟩
    have reg (i x) (hx : x∈S) := (h.regular i x hx).inv (nz i x hx)
  case zero => exact ⟨reg,v⟩
  case succ n ih =>
    have g := (ih h.lower ⟨a,ha,lo⟩).reindex (Prod.fst (β := UnitDirection))
    have d := ((g.mul op g).mul op h.derivative).neg op
    refine ⟨reg,v,(d.congrOn op (g := spatialDerivative (fun i x => (f i x)⁻¹)) ?_).bounds⟩
    intro i x hx
    have chain := (hasDerivAt_inv (nz i.1 x hx)).hasFDerivAt.comp x
      ((h.regular i.1 x hx).differentiableAt (by simp)).hasFDerivAt
    change _ = fderiv ℝ (Inv.inv ∘ f i.1) x i.2.1
    rw [chain.fderiv]; simp [spatialDerivative,dir,pow_two]; ring

theorem basisPartial {f : I → P → E} (h : UniformJets (k+1) S f) (j : Fin 2) :
    UniformJets k S (fun i => dir (basisVector j) (f i)) := by
  have hnorm : ‖(basisVector j : P)‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by simp [basisVector]; split <;> norm_num)
  exact h.derivative.reindex (fun i => (i,⟨_,hnorm⟩))

theorem coefficientBounds {f : I → P → E} (h : UniformJets 2 S f) :
    ∃ K : ℝ, 0≤K ∧ ∀ i, CoefficientBounds (f i) S K := by
  obtain ⟨A,hA,a⟩ := h.values
  obtain ⟨B,hB,b⟩ := h.derivative.values
  obtain ⟨C,hC,c⟩ := h.derivative.derivative.values
  refine ⟨A+B+C,by positivity,fun i => ⟨h.regular i,fun x hx => (a i x hx).trans (by linarith),?_,?_⟩⟩
  · intro x hx v hv
    exact (b (i,⟨v,hv.le⟩) x hx).trans (by linarith)
  · intro x hx v w hv hw
    exact (c ((i,⟨v,hv.le⟩),⟨w,hw.le⟩) x hx).trans (by linarith)

end UniformJets
end
end Ericksen.Phase
