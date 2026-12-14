import Ericksen.ScrewExteriorContinuation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology unitInterval Local Phase

/-- Every escaping sequence of based labels admits a subsequence whose image
converges to a member of the prescribed cylinder set. -/
def finiteLimitData {r : ℝ} {Y : Type*} [MetricSpace Y] (f : Domain r → Y) (F : Set Y) : Prop :=
  ∀ p : ℕ → Domain r, Tendsto (fun n=>(p n).val 0) atTop atTop →
    ∃ a ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n=>f (p (φ n))) atTop (𝓝 a)

private theorem join_escape {r : ℝ} {p q : ℕ → Domain r} (u : ℕ → I)
    (hp : Tendsto (fun n=>(p n).val 0) atTop atTop)
    (hq : Tendsto (fun n=>(q n).val 0) atTop atTop) :
    Tendsto (fun n=>(straight (p n) (u n) (q n)).val 0) atTop atTop := by
  refine tendsto_atTop.2 fun b=>?_
  filter_upwards [hp.eventually_ge_atTop b,hq.eventually_ge_atTop b] with n hn hm
  change b≤(1-(u n:ℝ))*(p n).val 0+(u n:ℝ)*(q n).val 0
  nlinarith only [mul_nonneg (sub_nonneg.mpr (u n).2.2) (sub_nonneg.mpr hn),
    mul_nonneg (u n).2.1 (sub_nonneg.mpr hm)]

/-- Two limits along exterior sequences of arbitrary axial labels coincide
when the continuous field has finite candidate limits and sequential compactness. -/
theorem escaping_limits_eq {r : ℝ} {Y : Type*} [MetricSpace Y] (f : C(Domain r,Y))
    {F : Set Y} (finiteF : F.Finite) (data : finiteLimitData f F)
    {p q : ℕ → Domain r} (hp : Tendsto (fun n=>(p n).val 0) atTop atTop)
    (hq : Tendsto (fun n=>(q n).val 0) atTop atTop) {a b : Y}
    (pa : Tendsto (fun n=>f (p n)) atTop (𝓝 a)) (qb : Tendsto (fun n=>f (q n)) atTop (𝓝 b)) :
    a=b := by
  by_contra ne
  have pos : 0<dist b a:=dist_pos.mpr (Ne.symm ne)
  obtain ⟨c,cin,cout⟩ : ∃ c∈Ioo 0 (dist b a),c∉(fun y=>dist y a) '' F := by
    exact Set.not_subset.mp (fun incl => (Ioo_infinite pos) ((finiteF.image _).subset incl))
  have lo : ∀ᶠ n in atTop, dist (f (p n)) a<c := by
    have dl : Tendsto (fun n=>dist (f (p n)) a) atTop (𝓝 0) := by simpa using pa.dist (tendsto_const_nhds (x:=a))
    exact dl.eventually_lt_const cin.1
  have hi : ∀ᶠ n in atTop,c<dist (f (q n)) a :=
    (qb.dist (tendsto_const_nhds (x:=a))).eventually_const_lt cin.2
  have mid : ∀ᶠ n in atTop, ∃ u : I,dist (f (straight (p n) u (q n))) a=c := by
    filter_upwards [lo,hi] with n l h
    let curve := fun u : I=>dist (f (straight (p n) u (q n))) a
    have ct : Continuous curve := (f.continuous.comp ((straight_continuous (p n)).comp
      (continuous_id.prodMk continuous_const))).dist continuous_const
    apply intermediate_value_univ (0:I) (1:I) ct
    simpa [curve,straight_start,straight_finish] using And.intro l.le h.le
  classical
  let u : ℕ → I := fun n=>if ex : ∃ u : I, dist (f (straight (p n) u (q n))) a=c
    then ex.choose else 0
  have eq : ∀ᶠ n in atTop, dist (f (straight (p n) (u n) (q n))) a=c := by
    filter_upwards [mid] with n hn
    simpa only [u,dif_pos hn] using hn.choose_spec
  obtain ⟨v,hv,φ,mono,lim⟩:=data _ (join_escape u hp hq)
  have distlim:=lim.dist (tendsto_const_nhds (x:=a))
  have fixed : Tendsto (fun n=>dist (f (straight (p (φ n)) (u (φ n)) (q (φ n)))) a) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' ((mono.tendsto_atTop.eventually eq).mono fun _ h=>h.symm)
  exact cout ⟨v,hv,tendsto_nhds_unique distlim fixed⟩

/-- One candidate attracts the whole tail, uniformly over all axial labels.
Existence of a global field and compactness with classified limits are inputs. -/
theorem uniform_exterior_limit {r : ℝ} {Y : Type*} [MetricSpace Y] (f : C(Domain r,Y))
    {F : Set Y} (finiteF : F.Finite) (data : finiteLimitData f F) :
    ∃ a ∈ F, ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ p : Domain r, R≤p.val 0 → dist (f p) a<ε := by
  let q : ℕ → Domain r := fun n=>⟨![r+1+(n:ℝ),0],by
    change r<r+1+(n:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have esc : Tendsto (fun n=>(q n).val 0) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨a,ha,φ,mono,lim⟩:=data q esc
  refine ⟨a,ha,?_⟩
  intro ε hε
  classical
  apply Classical.byContradiction
  intro hno
  have fail (B : ℝ) : ∃ p : Domain r, B≤p.val 0 ∧ ε≤dist (f p) a := by
    apply Classical.byContradiction
    intro absent
    apply hno
    refine ⟨B,fun p hp=>lt_of_not_ge (fun he=>absent ⟨p,hp,he⟩)⟩
  choose p beyond far using fun n : ℕ=>fail (n:ℝ)
  have escp : Tendsto (fun n=>(p n).val 0) atTop atTop :=
    tendsto_atTop_mono beyond tendsto_natCast_atTop_atTop
  obtain ⟨b,_,ψ,incr,close⟩:=data p escp
  have e : a=b:=escaping_limits_eq f finiteF data (p:=q∘φ) (q:=p∘ψ)
    (esc.comp mono.tendsto_atTop) (escp.comp incr.tendsto_atTop) lim close
  subst b
  have near : ∀ᶠ n in atTop, dist (f (p (ψ n))) a<ε := (Metric.tendsto_nhds.mp close) ε hε
  obtain ⟨n,hn⟩:=near.exists
  exact (not_lt_of_ge (far (ψ n))) hn

/-- A compact enclosure of the field on one exterior tail and classification of
all convergent escaping sequences imply one limit uniform in the axial label. -/
theorem uniform_of_compact_exterior {r : ℝ} {Y : Type*} [MetricSpace Y] (f : C(Domain r,Y))
    {F K : Set Y} (finiteF : F.Finite) (compactK : IsCompact K) (R : ℝ)
    (enclosure : ∀ p : Domain r, R≤p.val 0 → f p∈K)
    (classified : ∀ (p : ℕ → Domain r) (v : Y), Tendsto (fun n=>(p n).val 0) atTop atTop →
      Tendsto (fun n=>f (p n)) atTop (𝓝 v) → v∈F) :
    ∃ a ∈ F, ∀ ε : ℝ, 0<ε → ∃ B : ℝ, ∀ p : Domain r, B≤p.val 0 → dist (f p) a<ε := by
  apply uniform_exterior_limit f finiteF
  intro p escape
  have inside : ∀ᶠ n in atTop, f (p n)∈K :=
    (escape.eventually_ge_atTop R).mono (fun n hn=>enclosure (p n) hn)
  obtain ⟨v,_,φ,incr,lim⟩:=compactK.tendsto_subseq' inside.frequently
  exact ⟨v,classified (p∘φ) v (escape.comp incr.tendsto_atTop) lim,φ,incr,lim⟩

end
end Ericksen.Plane.ScrewExterior
