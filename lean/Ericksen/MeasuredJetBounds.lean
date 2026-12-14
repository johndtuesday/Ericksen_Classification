import Ericksen.UniformSpatialJets

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
noncomputable section

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {S : Set P}

theorem UniformJets.sum (op : IsOpen S) (s : Finset A) (f : A → I → P → E)
    (h : ∀ a ∈ s, UniformJets k S (f a)) : UniformJets k S (fun i x => ∑ a ∈ s, f a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (UniformJets.const (k := k) (S := S) (I := I) (0 : E))
  | @insert a s ha ih =>
    simpa [ha] using (h a (Finset.mem_insert_self ..)).add op
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem UniformJets.pi [Fintype A] (op : IsOpen S) {f : I → P → A → E}
    (h : ∀ a, UniformJets k S (fun i x => f i x a)) : UniformJets k S f := by
  classical
  let T (a : A) : E →L[ℝ] (A → E) := ContinuousLinearMap.single ℝ (fun _ : A => E) a
  have hs := UniformJets.sum op Finset.univ (fun a i x => T a (f i x a)) (fun a _ => (h a).map op (T a))
  apply hs.congrOn op
  intro i x _
  funext j; simp [T,Finset.sum_apply,Pi.single_apply]

private lemma cross_jets (op : IsOpen S) {a b : I → P → Sym}
    (ha : ∀ j, UniformJets k S (fun n x => a n x j)) (hb : ∀ j, UniformJets k S (fun n x => b n x j)) (j : Fin 3) :
    UniformJets k S (fun n x => crossProduct (a n x) (b n x) j) := by
  fin_cases j <;> simp only [crossProduct,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
    exact ((ha _).mul op (hb _)).sub op ((ha _).mul op (hb _))

private lemma symbol_jets (op : IsOpen S) {a : I → P → Sym} (ha : ∀ j, UniformJets k S (fun n x => a n x j)) (j : Fin 3) :
    UniformJets k S (fun n x => symbol (a n x) j) := by
  fin_cases j
  · exact ha 0
  · exact (UniformJets.const 2).mul op (ha 1)
  · exact ha 2

private lemma norm_jets (op : IsOpen S) {a b : I → P → Sym}
    (ha : ∀ j, UniformJets k S (fun n x => a n x j)) (hb : ∀ j, UniformJets k S (fun n x => b n x j)) (j : Fin 3) :
    UniformJets k S (fun n x => normal (a n x) (b n x) j) :=
  cross_jets op (symbol_jets op ha) (symbol_jets op hb) j

theorem discr_jets (op : IsOpen S) {a : I → P → Sym} (ha : ∀ j, UniformJets k S (fun n x => a n x j)) :
    UniformJets k S (fun n x => discr (a n x)) := by
  simpa only [discr,pow_two] using ((ha 0).mul op (ha 2)).sub op ((ha 1).mul op (ha 1))

def Separated (S : Set P) (f : I → P → ℝ) : Prop := ∃ a : ℝ, 0<a ∧ ∀ i x, x∈S → a≤|f i x|

private lemma dot_jets (op : IsOpen S) {a : I → P → Sym} (h : ∀ j, UniformJets k S (fun n x => a n x j)) :
    UniformJets k S (fun n x => dot (a n x) (a n x)) :=
  UniformJets.sum op Finset.univ _ (fun j _ => (h j).mul op (h j))

private lemma particular_jets (op : IsOpen S) {a b : I → P → Sym} {r s t : I → P → ℝ}
    (ha : ∀ j, UniformJets k S (fun n x => a n x j)) (hb : ∀ j, UniformJets k S (fun n x => b n x j))
    (sep : Separated S (fun n x => dot (normal (a n x) (b n x)) (normal (a n x) (b n x))))
    (hr : UniformJets k S r) (hs : UniformJets k S s) (ht : UniformJets k S t) (i j : Fin 2) :
    UniformJets k S (fun n x => particular (a n x) (b n x) (r n x) (s n x) (t n x) i j) := by
  have hn := norm_jets op ha hb
  have inverse := (dot_jets op hn).inv op sep
  let coeff := fun (n : I) x (l : Fin 3) => ((s n x-a n x 1*r n x)*crossProduct (symbol (b n x)) (normal (a n x) (b n x)) l +
    (t n x-b n x 1*r n x)*crossProduct (normal (a n x) (b n x)) (symbol (a n x)) l) /
      dot (normal (a n x) (b n x)) (normal (a n x) (b n x))
  have hc (l : Fin 3) : UniformJets k S (fun n x => coeff n x l) := by
    simp only [coeff,div_eq_mul_inv]
    exact (((hs.sub op ((ha 1).mul op hr)).mul op (cross_jets op (symbol_jets op hb) hn l)).add op
      ((ht.sub op ((hb 1).mul op hr)).mul op (cross_jets op hn (symbol_jets op ha) l))).mul op inverse
  fin_cases i <;> fin_cases j
  · exact hc 0
  · exact hc 1
  · exact (hc 1).add op hr
  · exact hc 2

/-- A third-order raw coefficient estimate. The sources carry their original
zoom factor. The two reciprocal margins apply to the contraction symbols themselves. -/
structure RawCoefficientJets {c : Cylinder} {q : ℕ → Zoom} (raw : OrbitEquations c q) : Prop where
  symbol₀ : ∀ j, UniformJets 3 c.patch (fun n x => (q n).a x j)
  symbol₁ : ∀ j, UniformJets 3 c.patch (fun n x => (q n).c x j)
  lower₀ : ∀ j, UniformJets 3 c.patch (fun n x => raw.lower₀ n x j)
  lower₁ : ∀ j, UniformJets 3 c.patch (fun n x => raw.lower₁ n x j)
  source : ∀ j, UniformJets 3 c.patch (fun n x => raw.source n x j / (q n).δ)
  normal_sq : Separated c.patch (fun n x => dot ((raw.split n).H x) ((raw.split n).H x))
  normal_det : Separated c.patch (fun n x => discr ((raw.split n).H x))

theorem zoom_amplitude_bounded (q : ℕ → Zoom) (p : P) (pos : ∀ n, 0<(q n).δ)
    (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) :
    ∃ B : ℝ, 0≤B ∧ ∀ n, ‖(q n).δ / (q n).m p‖≤B := by
  have conv := Real.continuous_sqrt.continuousAt.tendsto.comp small
  obtain ⟨B,le⟩ := (isBounded_range_of_tendsto _ conv).bddAbove
  have bound (n) : Real.sqrt (q n).δ ≤ B := le (mem_range_self n)
  refine ⟨B,(Real.sqrt_nonneg _).trans (bound 0),?_⟩
  intro n
  have hm : 0<(q n).m p := (amplitude_identity _ _ _ (pos n)).1
  have low : Real.sqrt (q n).δ ≤ (q n).m p := by unfold Zoom.m; linarith [norm_nonneg ((q n).b p),norm_nonneg (D (q n).b p)]
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (pos n) hm)]
  apply le_trans _ (bound n); apply (div_le_iff₀ hm).mpr
  nlinarith only [Real.sq_sqrt (pos n).le,mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg (q n).δ)]

theorem split_row_jets {c : Cylinder} {q : ℕ → Zoom} (raw : OrbitEquations c q) (h : RawCoefficientJets raw)
    (pos : ∀ n, 0<(q n).δ) (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) (i j : Fin 2) (d : Fin 4) :
    UniformJets 3 c.patch (fun n x => (raw.split n).row i j x d) := by
  have op : IsOpen c.patch := isOpen_ball
  have normed (a : Fin 3) : UniformJets 3 c.patch (fun n x => ((q n).m c.base)⁻¹*raw.source n x a) := by
    have p := (UniformJets.param _ (zoom_amplitude_bounded q c.base pos small)).mul op (h.source a)
    apply p.congrOn op; intro n x _
    change (q n).δ / (q n).m c.base * (raw.source n x a / (q n).δ) = _
    have hm : (q n).m c.base ≠ 0 := (amplitude_identity _ _ _ (pos n)).1.ne'
    field_simp [(pos n).ne',hm]; ring
  have p0 (l : Fin 2) := particular_jets op h.symbol₀ h.symbol₁ h.normal_sq (UniformJets.const 0)
    ((h.lower₀ l).neg op) ((h.lower₁ l).neg op) i j
  have ps := particular_jets op h.symbol₀ h.symbol₁ h.normal_sq (normed 0) (normed 1) (normed 2) i j
  have hn := norm_jets op h.symbol₀ h.symbol₁
  fin_cases d
  · exact p0 0
  · exact p0 1
  · fin_cases i <;> fin_cases j <;> exact hn _
  · exact ps

end
end Ericksen.Phase
