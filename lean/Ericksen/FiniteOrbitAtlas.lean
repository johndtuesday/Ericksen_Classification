import Ericksen.FiniteChartArea

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Function

/-- Coordinate expression of a homeomorphism from one open chart to another. -/
def orbitChartChange {X : Type} [TopologicalSpace X] (e g : PartialHomeomorph X OrbitPlane)
    (T : X ≃ₜ X) (u : OrbitPlane) : OrbitPlane := g (T (e.symm u))

/-- Borel subsets of an open chart domain have measurable coordinate images. -/
theorem orbit_chart_image_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : PartialHomeomorph X OrbitPlane) (S : Set X) (hs : MeasurableSet S) (sub : S ⊆ e.source) :
    MeasurableSet (e '' S) := by
  let k : e.target → X := fun u => e.symm u.val
  have cont : Continuous k := continuousOn_iff_continuous_restrict.mp e.continuousOn_symm
  have meas := (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image'
    (cont.measurable hs)
  rw [e.image_eq_target_inter_inv_preimage sub]
  have equal : e.target ∩ e.symm ⁻¹' S = Subtype.val '' (k ⁻¹' S) := by
    ext u
    constructor
    · intro h
      exact ⟨⟨u,h.1⟩,h.2,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨v.property,h⟩
  exact equal ▸ meas

/-- In chart coordinates a Borel partition and a homeomorphism yield the
outgoing and incoming partitions for change of variables. -/
theorem orbit_atlas_area_balance {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] (e : ι → PartialHomeomorph X OrbitPlane) (T : X ≃ₜ X) (V : ι → Set X)
    (hs : ∀ i, MeasurableSet (V i)) (inside : ∀ i, V i ⊆ (e i).source)
    (disj : Pairwise (Disjoint on V)) (cover : ∀ x, ∃ i, x ∈ V i)
    (A : ι → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (D : ι → ι → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane) (c : ℝ) (hc : 0 ≤ c)
    (df : ∀ i j x, x ∈ V i → T x ∈ V j → HasFDerivAt (orbitChartChange (e i) (e j) T) (D i j (e i x)) (e i x))
    (jac : ∀ i j x, x ∈ V i → T x ∈ V j → |(D i j (e i x)).det| * chartFrameDensity (A j (e j (T x))) =
      c * chartFrameDensity (A i (e i x))) :
    (∑ i, chartFrameMass (A i) (e i '' V i)) = ENNReal.ofReal c * ∑ i, chartFrameMass (A i) (e i '' V i) := by
  let U := fun i j => e i '' (V i ∩ T ⁻¹' V j)
  let f := fun i j => orbitChartChange (e i) (e j) T
  have eval (i j) (x) (hx : x ∈ V i) : f i j (e i x) = e j (T x) := by
    simp [f,orbitChartChange,(e i).left_inv (inside i hx)]
  have images (i j) : f i j '' U i j = e j '' (V j ∩ T '' V i) := by
    ext z; constructor
    · rintro ⟨_,⟨x,⟨hi,hj⟩,rfl⟩,rfl⟩
      exact ⟨T x,⟨hj,x,hi,rfl⟩,(eval i j x hi).symm⟩
    · rintro ⟨_,⟨hj,x,hi,rfl⟩,rfl⟩
      exact ⟨e i x,⟨x,⟨hi,hj⟩,rfl⟩,eval i j x hi⟩
  refine finite_chart_area_balance A _ U f D ?_ ?_ ?_ ?_ ?_ c hc ?_
  · intro i j; exact orbit_chart_image_measurable _ _ ((hs i).inter (T.continuous.measurable (hs j)))
      (inter_subset_left.trans (inside i))
  · intro i; constructor
    · ext u; constructor
      · rintro h; obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp h
        exact ⟨x,hx.1,rfl⟩
      · rintro ⟨x,hx,rfl⟩; obtain ⟨j,hj⟩ := cover (T x)
        exact mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,rfl⟩
    · intro j k ne; apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
      have eq := (e i).injOn (inside i hy.1) (inside i hx.1) same
      exact disjoint_left.mp (disj ne) hx.2 (eq ▸ hy.2)
  · intro j; simp_rw [images]; constructor
    · ext u; constructor
      · intro h; obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
        exact ⟨x,hx.1,rfl⟩
      · rintro ⟨y,hy,rfl⟩; obtain ⟨i,hi⟩ := cover (T.symm y)
        exact mem_iUnion.mpr ⟨i,y,⟨hy,T.symm y,hi,T.apply_symm_apply y⟩,rfl⟩
    · intro i k ne; apply disjoint_left.mpr
      rintro _ ⟨_,⟨hj,x,hx,rfl⟩,rfl⟩ ⟨_,⟨hj',y,hy,rfl⟩,same⟩
      have eq := T.injective ((e j).injOn (inside j hj') (inside j hj) same)
      exact disjoint_left.mp (disj ne) hx (eq ▸ hy)
  · rintro i j _ ⟨x,hx,rfl⟩; exact (df i j x hx.1 hx.2).hasFDerivWithinAt
  · intro i j; rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ same
    rw [eval i j x hx.1,eval i j y hy.1] at same
    exact congrArg (e i) (T.injective ((e j).injOn (inside j hx.2) (inside j hy.2) same))
  · rintro i j _ ⟨x,hx,rfl⟩
    rw [eval i j x hx.1]; exact jac i j x hx.1 hx.2

/-- On a finite open atlas with precompact regular chart pieces, a
homeomorphism cannot contract the frame area by the same positive-time
radial factor everywhere. The measurable partition is constructed
from the ordered open cover, and no global invariant measure is assumed. -/
theorem finite_orbit_atlas_obstruction {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (e : Fin (n+1) → PartialHomeomorph X OrbitPlane) (T : X ≃ₜ X)
    (O : Fin (n+1) → Set X) (opened : ∀ i, IsOpen (O i)) (nonempty : (O 0).Nonempty)
    (domain : ∀ i, O i ⊆ (e i).source) (cover : ∀ x, ∃ i, x ∈ O i)
    (C : Fin (n+1) → Set OrbitPlane) (compact : ∀ i, IsCompact (C i))
    (bounded : ∀ i, e i '' O i ⊆ C i) (A : Fin (n+1) → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (cont : ∀ i, ContinuousOn (A i) (C i)) (reg : ∀ i x, x ∈ C i → (A i x).det ≠ 0)
    (D : Fin (n+1) → Fin (n+1) → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (t : ℝ) (ht : 0 < t)
    (df : ∀ i j x, x ∈ O i → T x ∈ O j → HasFDerivAt (orbitChartChange (e i) (e j) T) (D i j (e i x)) (e i x))
    (jac : ∀ i j x, x ∈ O i → T x ∈ O j → |(D i j (e i x)).det| * chartFrameDensity (A j (e j (T x))) =
      Real.exp (-t) * chartFrameDensity (A i (e i x))) : False := by
  let V := disjointed O
  have sub (i) : V i ⊆ O i := disjointed_le O i
  have meas (i) : MeasurableSet (V i) := by
    change MeasurableSet (O i \ (Finset.Iio i).sup O)
    apply (opened i).measurableSet.diff
    simp only [Finset.sup_eq_iSup]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (opened j).measurableSet
  have whole (x : X) : ∃ i, x ∈ V i := by
    apply mem_iUnion.mp
    rw [show (⋃ i, V i) = ⋃ i, O i from iUnion_disjointed]
    exact mem_iUnion.mpr (cover x)
  have positive : 0 < volume (e 0 '' V 0) := by
    have first : V 0 = O 0 := disjointed_bot O
    rw [first]
    exact ((e 0).isOpen_image_of_subset_source (opened 0) (domain 0)).measure_pos volume (nonempty.image _)
  apply radial_total_area_obstruction A (fun i => e i '' V i) C
    (fun i => orbit_chart_image_measurable _ _ (meas i) ((sub i).trans (domain i)))
    (fun i => (image_mono (sub i)).trans (bounded i)) compact cont reg ⟨0,positive⟩ t ht
  apply orbit_atlas_area_balance e T V meas (fun i => (sub i).trans (domain i))
    (disjoint_disjointed O) whole A D _ (Real.exp_pos _).le
  · exact fun i j x hi hj => df i j x (sub i hi) (sub j hj)
  · exact fun i j x hi hj => jac i j x (sub i hi) (sub j hj)

/-- Compactness furnishes a finite cover by chart balls with their
closed balls still in chart range. Thus the obstruction only needs a
regular coordinate neighborhood at each point of the compact space. -/
theorem compact_atlas_area_obstruction {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] [CompactSpace X] (e : X → PartialHomeomorph X OrbitPlane) (mark : ∀ x, x ∈ (e x).source)
    (T : X ≃ₜ X) (A : X → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane)
    (cont : ∀ i, ContinuousOn (A i) (e i).target) (reg : ∀ i u, u ∈ (e i).target → (A i u).det ≠ 0)
    (D : X → X → OrbitPlane → OrbitPlane →L[ℝ] OrbitPlane) (t : ℝ) (ht : 0 < t)
    (df : ∀ i j x, x ∈ (e i).source → T x ∈ (e j).source →
      HasFDerivAt (orbitChartChange (e i) (e j) T) (D i j (e i x)) (e i x))
    (jac : ∀ i j x, x ∈ (e i).source → T x ∈ (e j).source →
      |(D i j (e i x)).det| * chartFrameDensity (A j (e j (T x))) =
        Real.exp (-t) * chartFrameDensity (A i (e i x))) : False := by
  classical
  choose r hr ball using fun x => Metric.mem_nhds_iff.mp ((e x).open_target.mem_nhds ((e x).map_source (mark x)))
  let B := fun x => Metric.ball (e x x) (r x/2)
  let C := fun x => Metric.closedBall (e x x) (r x/2)
  have subC (x) : C x ⊆ (e x).target := (Metric.closedBall_subset_ball (half_lt_self (hr x))).trans (ball x)
  have subB (x) : B x ⊆ (e x).target := Metric.ball_subset_closedBall.trans (subC x)
  let O := fun x => (e x).symm '' B x
  have opened (x) : IsOpen (O x) := (e x).isOpen_image_symm_of_subset_target Metric.isOpen_ball (subB x)
  have center (x) : x ∈ O x := ⟨e x x, Metric.mem_ball_self (half_pos (hr x)),(e x).left_inv (mark x)⟩
  have domain (x) : O x ⊆ (e x).source := by
    rintro _ ⟨u,hu,rfl⟩; exact (e x).map_target (subB x hu)
  have bounded (x) : e x '' O x ⊆ C x := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [(e x).right_inv (subB x hu)]; exact Metric.ball_subset_closedBall hu
  obtain ⟨s,subcover⟩ := isCompact_univ.elim_finite_subcover O opened
    (fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  have pick (x : X) : ∃ a : s, x ∈ O a.val := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (subcover (mem_univ x))
    obtain ⟨hy',mem⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,hy'⟩,mem⟩
  letI : Nonempty s := (pick (Classical.arbitrary X)).elim (fun y _ => ⟨y⟩)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=s)).ne'
  let enum := (Fintype.equivFinOfCardEq hn).symm
  let I := fun i : Fin (n+1) => (enum i).val
  refine finite_orbit_atlas_obstruction (fun i => e (I i)) T (fun i => O (I i))
    (fun i => opened (I i)) ⟨_,center (I 0)⟩ (fun i => domain (I i)) ?_
    (fun i => C (I i)) (fun _ => isCompact_closedBall _ _) (fun i => bounded (I i))
    (fun i => A (I i)) (fun i => (cont _).mono (subC (I i)))
    (fun i u hu => reg _ _ (subC (I i) hu)) (fun i j => D (I i) (I j)) t ht ?_ ?_
  · intro x; obtain ⟨a,ha⟩ := pick x
    exact ⟨enum.symm a,by simpa [I] using ha⟩
  · exact fun i j x hi hj => df _ _ x (domain _ hi) (domain _ hj)
  · exact fun i j x hi hj => jac _ _ x (domain _ hi) (domain _ hj)

end
end Ericksen.Plane
