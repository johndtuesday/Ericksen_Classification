import AppendixJ.ScaleTrace

/-!
# Higher-dimensional scale trace via omitted vertices

The geometric nonvanishing statement is explicit in FaceNonvanishing.
-/

set_option maxHeartbeats 1600000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] [Algebra ℂ K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

/-- Determinant of a list of row-valued functions, taken pointwise. -/
noncomputable def rowVolume (r : Fin m → (Fin (m+1) → X) → Fin m → K) :
    (Fin (m+1) → X) → K :=
  fun x => (Matrix.of (fun i => r i x)).det

omit [Algebra ℂ K] in
theorem rowVolume_update_add (r : R) (k : I) (a b : V → W) :
    rowVolume (Function.update r k (a + b)) =
      rowVolume (Function.update r k a) + rowVolume (Function.update r k b) := by
  funext x
  let M : Matrix I I K := Matrix.of fun i => r i x
  have upd (f : V → W) : rowVolume (Function.update r k f) x =
      (M.updateRow k (f x)).det := by
    unfold rowVolume
    congr 1
    ext i j
    by_cases h : i = k
    · subst i
      simp [updateRow_apply]
    · simp [M,updateRow_apply,h]
  rw [Pi.add_apply,upd,upd,upd,Pi.add_apply,det_updateRow_add]

omit [Algebra ℂ K] in
theorem rowVolume_split (r : R) (k : I) (a b : V → W) (e : r k = a - b) :
    rowVolume r = rowVolume (Function.update r k a) -
      rowVolume (Function.update r k b) := by
  have h : Function.update r k (a - b) = r := by
    rw [← e,Function.update_eq_self]
  have add := rowVolume_update_add r k (a-b) b
  rw [sub_add_cancel,h] at add
  rw [add,add_sub_cancel_right]

/-- An anchored determinant uses m slots, possibly with repetition.
The anchor is itself among the slots. This restriction matters when
choosing a vertex which does not occur in the determinant. -/
noncomputable def faceRows (S : ScaleAtlas K X m) (k : I) (f : I → J)
    (b : I → X → W) : R :=
  fun i x => scaleForm S (b i) (x (f i)) - S.g (x (f k))

variable (S : ScaleAtlas K X m)

/-- Complex span, since scaling by arbitrary rational functions can
introduce poles on the omitted chart. -/
def faceSpace (S : ScaleAtlas K X m) : Submodule ℂ ((Fin (m+1) → X) → K) :=
  Submodule.span ℂ {u | ∃ (k : I) (f : I → J) (b : I → X → W),
    (∀ i x j, b i x j ∈ S.O x) ∧ u = rowVolume (faceRows S k f b)}

omit [Algebra ℂ K] in
theorem face_omits (k : I) (f : I → J) (b : I → X → W) :
    ∃ q : J, ∀ (x z : V), (∀ j, j ≠ q → x j = z j) →
      rowVolume (faceRows S k f b) x = rowVolume (faceRows S k f b) z := by
  have ns : ¬Function.Surjective f := by
    intro h
    have le := Fintype.card_le_of_surjective f h
    simp only [Fintype.card_fin] at le
    omega
  have miss : ∃ q : J, ∀ i, f i ≠ q := by
    by_contra! onto
    exact ns onto
  obtain ⟨q,hq⟩ := miss
  refine ⟨q,fun x z e => ?_⟩
  have eq (i : I) : x (f i) = z (f i) := e _ (hq i)
  unfold rowVolume
  congr 1
  ext i j
  simp only [Matrix.of_apply,faceRows,eq]

/-- The edge and the two endpoints after subtracting the same anchor. -/
noncomputable def anchoredRow (b : I → X → W) (p : J) (i : I) (q : J) : V → W :=
  fun x => scaleForm S (b i) (x q) - S.g (x p)

noncomputable def edgeRow (b : I → X → W) (i : I) : V → W :=
  fun x => scaleForm S (b i) (x i.succ) - scaleForm S (b i) (x i.castSucc)

omit [Algebra ℂ K] in
theorem edge_as_difference (b : I → X → W) (p : J) (i : I) :
    edgeRow S b i =
      anchoredRow S b p i i.succ - anchoredRow S b p i i.castSucc := by
  funext x
  rw [Pi.sub_apply]
  unfold edgeRow anchoredRow
  abel

/-- Peel off one edge at a time. The fixed row k is already
an endpoint, so the induction never discards the anchor. -/
theorem anchored_expansion (b : I → X → W) (reg : ∀ i x j, b i x j ∈ S.O x)
    (k : I) (p : J) (s : Finset I) (out : k ∉ s) (r : R)
    (fixed : r k = anchoredRow S b p k p)
    (edge : ∀ i ∈ s, r i = edgeRow S b i)
    (done : ∀ i ∉ s, ∃ q : J, r i = anchoredRow S b p i q) :
    rowVolume r ∈ faceSpace S := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    choose t ht using fun i => done i (by simp)
    let f : I → J := Function.update t k p
    have fk : f k = p := Function.update_self ..
    refine Submodule.subset_span ⟨k,f,b,reg,?_⟩
    apply congrArg rowVolume
    funext i x
    unfold faceRows
    rw [fk]
    by_cases e : i = k
    · subst i
      rw [fixed,fk]
      rfl
    · rw [ht i,show f i = t i from Function.update_of_ne e _ _]
      rfl
  | @insert i s hi ih =>
    have ks : k ∉ s := fun h => out (Finset.mem_insert_of_mem h)
    have ki : k ≠ i := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    have step (q : J) :
        rowVolume (Function.update r i (anchoredRow S b p i q)) ∈ faceSpace S := by
      apply ih ks
      · rw [Function.update_of_ne ki,fixed]
      · intro j hj
        have ji : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne ji,edge _ (Finset.mem_insert_of_mem hj)]
      · intro j hj
        by_cases ji : j = i
        · subst j
          exact ⟨q,Function.update_self ..⟩
        · rw [Function.update_of_ne ji]
          exact done _ (fun h => hj ((Finset.mem_insert.mp h).resolve_left ji))
    have h := (edge i (Finset.mem_insert_self _ _)).trans (edge_as_difference S b p i)
    rw [rowVolume_split r i _ _ h]
    exact (faceSpace S).sub_mem (step i.succ) (step i.castSucc)

/-- All remaining edges may be expanded once one endpoint is chosen. -/
theorem anchored_endpoint (b : I → X → W) (reg : ∀ i x j, b i x j ∈ S.O x)
    (k : I) (p : J) (r : R) (edge : ∀ i, i ≠ k → r i = edgeRow S b i) :
    rowVolume (Function.update r k (anchoredRow S b p k p)) ∈ faceSpace S := by
  apply anchored_expansion S b reg k p (Finset.univ.erase k)
  · simp
  · exact Function.update_self ..
  · intro i hi
    have e := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne e,edge i e]
  · intro i hi
    have e : i = k := Classical.byContradiction fun n =>
      hi (Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩)
    subst i
    exact ⟨p,Function.update_self ..⟩

/-- This is precisely the family of boundary terms in ScaleTrace.lean.
No choice of parameters or assumption on the dimension is needed. -/
theorem mixed_boundary_in_faces (b : I → X → W)
    (reg : ∀ i x j, b i x j ∈ S.O x) (k : I) (c : X → W)
    (rc : ∀ x j, c x j ∈ S.O x) :
    (fun x => (mixedCup (Function.update
      (fun i => scaleForm S (b i)) k (logCorrection S c)) x).det) ∈ faceSpace S := by
  let d := Function.update b k c
  have rd (i x j) : d i x j ∈ S.O x := by
    by_cases h : i = k
    · subst i
      simpa [d] using rc x j
    · simpa [d,h] using reg i x j
  let a := Function.update (fun i => scaleForm S (b i)) k (logCorrection S c)
  let r : R := fun i x => a i (x i.succ) - a i (x i.castSucc)
  have edges (i : I) (ne : i ≠ k) : r i = edgeRow S d i := by
    funext x
    simp [r,a,d,edgeRow,ne]
  have atK : r k =
      anchoredRow S d k.succ k k.succ - anchoredRow S d k.castSucc k k.castSucc := by
    funext x
    simp [r,a,d,anchoredRow,scaleForm,logCorrection]
  change rowVolume r ∈ faceSpace S
  rw [rowVolume_split r k _ _ atK]
  exact (faceSpace S).sub_mem
    (anchored_endpoint S d rd k k.succ r edges)
    (anchored_endpoint S d rd k k.castSucc r edges)

/-- Separation only requires the complex vector space quotient.
The functional is normalized to take value one at w. -/
theorem separate_volume {E : Type} [AddCommGroup E] [Module ℂ E] (L : Submodule ℂ E)
    (w : E) (h : w ∉ L) :
    ∃ t : E →ₗ[ℂ] ℂ, t w = 1 ∧ ∀ z ∈ L, t z = 0 := by
  let q := L.mkQ
  have nz : q w ≠ 0 := fun e => h ((Submodule.Quotient.mk_eq_zero L).mp e)
  let j : ℂ →ₗ[ℂ] (E ⧸ L) :=
    { toFun := fun c => c • q w
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact (smul_eq_zero.mp (show c • q w = 0 from hc)).resolve_right nz
  obtain ⟨t,ht⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨t.comp q,?_,fun z hz => ?_⟩
  · have e : t (j 1) = 1 := DFunLike.congr_fun ht 1
    have a : j 1 = q w := one_smul ℂ _
    rw [a] at e
    exact e
  · have zero : q z = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hz
    rw [LinearMap.comp_apply,zero,map_zero]

def FaceNonvanishing (S : ScaleAtlas K X m) : Prop :=
  (fun x => (mixedCup (fun _ => S.g) x).det) ∉ faceSpace S

/-- The constructed trace satisfies every mixed boundary identity,
including those with different corrections in different rows. -/
theorem scale_trace_of_faces (h : FaceNonvanishing S) :
    Nonempty (ScaleTrace S) := by
  obtain ⟨t,norm,van⟩ := separate_volume (faceSpace S)
    (fun x => (mixedCup (fun _ => S.g) x).det) h
  let T := (algebraMap ℂ K).toAddMonoidHom.comp t.toAddMonoidHom
  refine ⟨⟨T,?_,?_⟩⟩
  · change algebraMap ℂ K (t (fun x => (mixedCup (fun _ => S.g) x).det)) ≠ 0
    rw [norm,map_one]
    exact one_ne_zero
  · intro b reg k c rc
    exact (congrArg (algebraMap ℂ K) (van _ (mixed_boundary_in_faces S b reg k c rc))).trans
      (map_zero _)

theorem scale_top_of_faces (h : FaceNonvanishing S) : ScaleTop S := by
  obtain ⟨T⟩ := scale_trace_of_faces S h
  exact scale_top_of_trace T

/-- A putative relation involves only finitely many generators. -/
theorem volume_finite_span {E : Type} [AddCommGroup E] [Module ℂ E]
    (G : Set E) (v : E) (hv : v ∈ Submodule.span ℂ G) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ G) ∧ v ∈ Submodule.span ℂ (↑t : Set E) := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    refine ⟨{x},?_,Submodule.subset_span (by simp)⟩
    simpa using hx
  | zero => exact ⟨∅,by simp,Submodule.zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨s,hs,vs⟩ := hv
    obtain ⟨t,ht,wt⟩ := hw
    refine ⟨s ∪ t,fun x hx => ?_,?_⟩
    · exact (Finset.mem_union.mp hx).elim (hs x) (ht x)
    · have a : (↑s : Set E) ⊆ (↑(s ∪ t) : Set E) := by
        intro x h
        exact Finset.mem_union.mpr (Or.inl h)
      have b : (↑t : Set E) ⊆ (↑(s ∪ t) : Set E) := by
        intro x h
        exact Finset.mem_union.mpr (Or.inr h)
      exact Submodule.add_mem _ (Submodule.span_mono a vs) (Submodule.span_mono b wt)
  | smul c v _ hv =>
    obtain ⟨t,h,u⟩ := hv
    exact ⟨t,h,Submodule.smul_mem _ c u⟩

/-- Only the action on a finite list is prescribed. The map used
to test that list is allowed to depend on the list. -/
theorem volume_outside_span {E : Type} [AddCommGroup E] [Module ℂ E]
    (G : Set E) (v : E) (L : Submodule ℂ K) (w : K) (hw : w ∉ L)
    (test : ∀ t : Finset E, (∀ x ∈ t, x ∈ G) →
      ∃ p : E →ₗ[ℂ] K, p v - w ∈ L ∧ ∀ x ∈ t, p x ∈ L) :
    v ∉ Submodule.span ℂ G := by
  intro h
  obtain ⟨t,ht,vt⟩ := volume_finite_span G v h
  obtain ⟨p,e,hp⟩ := test t ht
  have sub : Submodule.span ℂ (↑t : Set E) ≤ L.comap p :=
    Submodule.span_le.mpr (fun x hx => hp x hx)
  have pv : p v ∈ L := sub vt
  exact hw (by simpa only [sub_sub_cancel] using L.sub_mem pv e)

def IsScaleFace (S : ScaleAtlas K X m) (u : V → K) : Prop :=
  ∃ (k : I) (f : I → J) (b : I → X → W),
    (∀ i x j, b i x j ∈ S.O x) ∧ u = rowVolume (faceRows S k f b)

/-- The remaining geometric test can be conducted in the function
field, modulo forms extending across at least one missing divisor. -/
theorem scale_trace_of_finite_tests (L : Submodule ℂ K) (w : K) (hw : w ∉ L)
    (test : ∀ t : Finset (V → K), (∀ u ∈ t, IsScaleFace S u) →
      ∃ p : (V → K) →ₗ[ℂ] K,
        p (fun x => (mixedCup (fun _ => S.g) x).det) - w ∈ L ∧
        ∀ u ∈ t, p u ∈ L) :
    Nonempty (ScaleTrace S) := by
  apply scale_trace_of_faces S
  exact volume_outside_span {u | IsScaleFace S u}
    (fun x => (mixedCup (fun _ => S.g) x).det) L w hw test

/-- A finite linear combination of evaluations. The coefficients
belong to K. Only complex linearity of the functional is required. -/
noncomputable def volumeSample {Y : Type} (s : Finset Y)
    (points : Y → V) (a : Y → K) : (V → K) →ₗ[ℂ] K where
  toFun f := ∑ y ∈ s, a y * f (points y)
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ y ∈ s, a y * (c • f (points y))) = c • (∑ y ∈ s, a y * f (points y))
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun y _ => mul_smul_comm _ _ _)

/-- This statement exposes exactly the two sampling identities
one needs to establish on a finite projection. -/
theorem scale_trace_of_samples (L : Submodule ℂ K) (w : K) (hw : w ∉ L)
    (test : ∀ t : Finset (V → K), (∀ u ∈ t, IsScaleFace S u) →
      ∃ (Y : Type) (s : Finset Y) (x : Y → V) (a : Y → K),
        (∑ y ∈ s, a y * (mixedCup (fun _ => S.g) (x y)).det) - w ∈ L ∧
        ∀ u ∈ t, ∑ y ∈ s, a y * u (x y) ∈ L) :
    Nonempty (ScaleTrace S) := by
  apply scale_trace_of_finite_tests S L w hw
  intro t h
  obtain ⟨Y,s,x,a,v,faces⟩ := test t h
  exact ⟨volumeSample s x a,v,faces⟩

end Ericksen.AppendixJ
