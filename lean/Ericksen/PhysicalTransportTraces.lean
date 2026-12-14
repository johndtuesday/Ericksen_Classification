import Ericksen.RegularShearRectangle
import Ericksen.SeparatedTransportReadings
namespace Ericksen.OneTwist
open Filter Topology Set Metric Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Evaluating either coordinate derivative of a physical field on a
translated leaf square gives the corresponding one-variable derivative. -/
theorem rectangle_reading_derivatives {f : V → ℝ} {z : V} {x y : ℝ}
    (s : DifferentiableAt ℝ f (leafRectangleMap z (x,y))) :
    HasDerivAt (fun t=>f (leafRectangleMap z (t,y))) (pd 1 f (leafRectangleMap z (x,y))) x ∧
    HasDerivAt (fun t=>f (leafRectangleMap z (x,t))) (pd 2 f (leafRectangleMap z (x,y))) y := by
  constructor
  · apply s.hasFDerivAt.comp_hasDerivAt
    exact ((fixed_leaf_line_calculus z 1).2.1 x).add_const (y • basisVector 2)
  · apply s.hasFDerivAt.comp_hasDerivAt
    exact (fixed_leaf_line_calculus (z+x • basisVector 1) 2).2.1 y

/-- A reading with zero horizontal partial throughout an open square
equals its axis trace everywhere on that square, for either direction. -/
theorem rectangle_reading_traces {f : V → ℝ} {z : V} {r : ℝ} (hr : 0<r)
    (sm : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,DifferentiableAt ℝ f (leafRectangleMap z (x,y))) :
    let w:=fun x y=>leafRectangleMap z (x,y)
    ((∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,pd 2 f (w x y)=0) →
      ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,f (w x y)=f (w x 0)) ∧
    ((∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,pd 1 f (w x y)=0) →
      ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,f (w x y)=f (w 0 y)) := by
  intro w
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  constructor
  · intro cut x hx y hy
    have d (t) (ht : t∈Ioo (-r) r):=(rectangle_reading_derivatives (sm x hx t ht)).2
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun t ht=>(d t ht).differentiableAt.differentiableWithinAt) (fun t ht=>(d t ht).deriv.trans (cut x hx t ht)) hy hz
  · intro cut x hx y hy
    have d (t) (ht : t∈Ioo (-r) r):=(rectangle_reading_derivatives (sm t ht y hy)).1
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun t ht=>(d t ht).differentiableAt.differentiableWithinAt) (fun t ht=>(d t ht).deriv.trans (cut t ht y hy)) hx hz

/-- A nonzero derivative at the origin supplies two distinct shift
values in every open interval about the origin. -/
theorem distinct_shift_values {g : ℝ → ℝ} {d r : ℝ} (hr : 0<r) (nd : d≠0)
    (dg : HasDerivAt g d 0) : ∃ t∈Ioo (-r) r,g t≠g 0 := by
  by_contra! eq
  have loc : g =ᶠ[𝓝 0] fun _=>g 0 := (show ∀ᶠ t in 𝓝 0,t∈Ioo (-r) r from Ioo_mem_nhds (neg_lt_zero.mpr hr) hr).mono fun t ht=>eq t ht
  exact nd (dg.unique ((hasDerivAt_const 0 (g 0)).congr_of_eventuallyEq loc))

/-- The readings needed in normalized transport on one ordered axis.
A time derivative appears among the fields required to be spatially
constant in the complementary direction. -/
def transportAxisAt (i j : Fin 3) (f Q : V → ℝ) (z : V) : Prop :=
  ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ Q z ∧ pd j Q z=0 ∧ pd j f z=0 ∧
  pd j (pd i Q) z=0 ∧ pd j (pd i f) z=0 ∧ pd j (pd 0 f) z=0

/-- Codazzi separation and shift independence give all the required
transverse derivatives of the readings, including the time derivative. -/
theorem transport_axis_data {i j : Fin 3} {f Q : V → ℝ} {z : V}
    (sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y) (sq : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ Q y)
    (fj : pd j f =ᶠ[𝓝 z] fun _=>0) (qj : pd j Q =ᶠ[𝓝 z] fun _=>0) :
    ∀ᶠ y in 𝓝 z,transportAxisAt i j f Q y := by
  filter_upwards [sf,sq,qj,fj,zero_partial_jet i sq qj,zero_partial_jet i sf fj,zero_partial_jet 0 sf fj] with y s t q f m n o
  exact ⟨s,t,q,f,m,n,o⟩

/-- Normalized time and space derivatives of the first conserved
weight use the opposite shift derivative, as in the separated transport. -/
def normalizedReading (f Q : V → ℝ) (i k : Fin 3) (z : V) : ℝ :=
  pd k f z/Real.sqrt |f z*pd i Q z|

/-- On an actual square the first two normalized readings and their
shift depend only on x; the other two readings and shift depend only on y. -/
theorem normalized_rectangle_traces {f g Q P : V → ℝ} {z : V} {r : ℝ} (hr : 0<r)
    (data : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      let w:=leafRectangleMap z (x,y)
      transportAxisAt 1 2 f Q w ∧ transportAxisAt 2 1 g P w) :
    let w:=fun x y=>leafRectangleMap z (x,y)
    ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      Q (w x y)=Q (w x 0) ∧ P (w x y)=P (w 0 y) ∧
      (∀ k : Fin 3,k=0 ∨ k=1 → normalizedReading f Q 1 k (w x y)=normalizedReading f Q 1 k (w x 0)) ∧
      ∀ k : Fin 3,k=0 ∨ k=2 → normalizedReading g P 2 k (w x y)=normalizedReading g P 2 k (w 0 y) := by
  intro w
  have traceX (h : V → ℝ) (assumeData : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      ContDiffAt ℝ ∞ h (w x y) ∧ pd 2 h (w x y)=0) :=
    (rectangle_reading_traces hr (fun x hx y hy=>(assumeData x hx y hy).1.differentiableAt (by decide))).1
      (fun x hx y hy=>(assumeData x hx y hy).2)
  have traceY (h : V → ℝ) (assumeData : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      ContDiffAt ℝ ∞ h (w x y) ∧ pd 1 h (w x y)=0) :=
    (rectangle_reading_traces hr (fun x hx y hy=>(assumeData x hx y hy).1.differentiableAt (by decide))).2
      (fun x hx y hy=>(assumeData x hx y hy).2)
  intro x hx y hy
  have X (h) (e : ∀ s∈Ioo (-r) r,∀ t∈Ioo (-r) r,ContDiffAt ℝ ∞ h (w s t) ∧ pd 2 h (w s t)=0):=traceX h e x hx y hy
  have Y (h) (e : ∀ s∈Ioo (-r) r,∀ t∈Ioo (-r) r,ContDiffAt ℝ ∞ h (w s t) ∧ pd 1 h (w s t)=0):=traceY h e x hx y hy
  have f0:=X f (fun s hs t ht=>let h:=(data s hs t ht).1;⟨h.1,h.2.2.2.1⟩)
  have g0:=Y g (fun s hs t ht=>let h:=(data s hs t ht).2;⟨h.1,h.2.2.2.1⟩)
  have q1:=X (pd 1 Q) (fun s hs t ht=>let h:=(data s hs t ht).1;⟨pd_smooth h.2.1 1,h.2.2.2.2.1⟩)
  have p2:=Y (pd 2 P) (fun s hs t ht=>let h:=(data s hs t ht).2;⟨pd_smooth h.2.1 2,h.2.2.2.2.1⟩)
  refine ⟨X Q (fun s hs t ht=>let h:=(data s hs t ht).1;⟨h.2.1,h.2.2.1⟩),
    Y P (fun s hs t ht=>let h:=(data s hs t ht).2;⟨h.2.1,h.2.2.1⟩),?_,?_⟩
  · intro k hk
    have rate:=X (pd k f) (fun s hs t ht=>by
      have h:=(data s hs t ht).1
      refine ⟨pd_smooth h.1 k,?_⟩
      rcases hk with rfl|rfl;exact h.2.2.2.2.2.2;exact h.2.2.2.2.2.1)
    unfold normalizedReading;rw [rate,f0,q1]
  · intro k hk
    have rate:=Y (pd k g) (fun s hs t ht=>by
      have h:=(data s hs t ht).2
      refine ⟨pd_smooth h.1 k,?_⟩
      rcases hk with rfl|rfl;exact h.2.2.2.2.2.2;exact h.2.2.2.2.2.1)
    unfold normalizedReading;rw [rate,g0,p2]
end
end Ericksen.OneTwist
