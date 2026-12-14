import Ericksen.MaterialAttainedLoop
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility
open scoped unitInterval

/-- A moving material loop with geometric data only. The continuous compact
parametrization need not be arclength. A single neighborhood of the moving
circles carries a continuous retraction in each time slice. -/
structure MaterialLoopSweep (c : MaterialCircleBand) where
  loop : I → MaterialLoop c
  trace : I × I → V
  continuous_trace : Continuous trace
  covers : ∀ t,range (fun a : I=>trace (t,a))=range (loop t).point
  domain : Set (I × V)
  open_domain : IsOpen domain
  projection : I × V → V
  continuous_projection : ContinuousOn projection domain
  lands : ∀ z∈domain,projection z∈range (loop z.1).point
  fixes : ∀ t x,x∈range (loop t).point → (t,x)∈domain ∧ projection (t,x)=x

/-- Compactness gives a uniform time step: every point of every intermediate
loop lies inside the extension window of the initial loop. The physical
radius is supplied first and no uniform derivative of the moving family is used. -/
theorem material_sweep_windows {c} (S : MaterialLoopSweep c) {r : ℝ} (pr : 0<r) :
    ∃ δ>0,∃ U : I → Set V,(∀ t,IsOpen (U t) ∧ range (S.loop t).point⊆U t ∧
      ContinuousOn (fun y=>S.projection (t,y)) (U t) ∧
      MapsTo (fun y=>S.projection (t,y)) (U t) (range (S.loop t).point) ∧
      ∀ y∈U t,y∈ball (S.projection (t,y)) r) ∧
      ∀ t u : I, dist t u<δ → range (S.loop u).point⊆U t := by
  let W : Set (I × V) := {z | z∈S.domain ∧ dist z.2 (S.projection z)<r}
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr; intro z hz
    have dom := S.open_domain.mem_nhds hz.1
    exact inter_mem dom ((continuous_snd.continuousAt.dist
      ((S.continuous_projection z hz.1).continuousAt dom)).eventually_lt continuousAt_const hz.2)
  have inside t x (hx : x∈range (S.loop t).point) : (t,x)∈W := by
    obtain ⟨h,fix⟩ := S.fixes t x hx; exact ⟨h, by simpa [fix] using pr⟩
  let T : I × (I × I) → I × V := fun z=>(z.1,S.trace z.2)
  have ct : Continuous T := continuous_fst.prodMk (S.continuous_trace.comp continuous_snd)
  let diag : I × I → I × (I × I) := fun a=>(a.1,a)
  have compact : IsCompact (range diag) := isCompact_range (continuous_fst.prodMk continuous_id)
  have hit : range diag ⊆ T ⁻¹' W := by
    rintro _ ⟨⟨t,a⟩,rfl⟩
    exact inside t _ ((S.covers t) ▸ mem_range_self a)
  obtain ⟨δ,pδ,near⟩ := compact.exists_thickening_subset_open (op.preimage ct) hit
  refine ⟨δ,pδ,fun t=> (fun y=>(t,y)) ⁻¹' W,?_,?_⟩
  · intro t
    have inc : Continuous (fun y : V=>(t,y)) := continuous_const.prodMk continuous_id
    exact ⟨op.preimage inc,inside t,S.continuous_projection.comp inc.continuousOn (fun y h=>h.1),
      fun y h=>S.lands _ h.1,fun y h=>h.2⟩
  · intro t u short x hx
    rw [←S.covers] at hx
    obtain ⟨a,rfl⟩ := hx
    have mem : (t,(u,a))∈thickening δ (range diag) :=
      mem_thickening_iff.mpr ⟨diag (u,a),mem_range_self _,by simpa [diag,Prod.dist_eq] using And.intro short pδ⟩
    exact near mem

/-- All loops in one short time window are attained by a common analytic
placement on an open set. It agrees with the prior field along every mark of
the initial loop, even if the original germ neighborhoods have unequal sizes. -/
theorem material_sweep_step {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c} (S : MaterialLoopSweep c) :
    ∃ δ>0,∀ t : I,∀ old : V → V,(∀ x∈range (S.loop t).point,materialRealizedAt d c old x) →
      ∃ (U : Set V) (F : V → V),IsOpen U ∧ AnalyticOnNhd ℝ F U ∧
        (∀ x∈range (S.loop t).point,F =ᶠ[𝓝 x] old) ∧
        (∀ x∈U,(jac F x).det=1 ∧ materialRealizedAt d c F x) ∧
        ∀ u : I,dist t u<δ → range (S.loop u).point⊆U := by
  obtain ⟨r,pr,ext⟩ := material_attained_extension pos inj c
  obtain ⟨δ,pδ,U,windows,near⟩ := material_sweep_windows S pr
  refine ⟨δ,pδ,?_⟩; intro t old actual
  obtain ⟨op,inc,ct,lands,small⟩ := windows t
  obtain ⟨F,an,agree,real⟩ := ext _ old _ _ actual op inc ct lands (fun x h=>(S.fixes t x h).2) small
  exact ⟨U t,F,op,an,agree,real,near t⟩

end
end Ericksen.Plane.Dilation
