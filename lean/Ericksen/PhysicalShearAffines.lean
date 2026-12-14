import Ericksen.PhysicalTransportTraces
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- All four affine evaluations in the manuscript, with the same four
constants for both horizontal labels and both time and space readings. -/
def shearAffinesAt (f g P Q : V → ℝ) (a b a₀ a₁ b₀ b₁ : ℝ) (w : V) : Prop :=
  normalizedReading f Q 1 0 w=a₀+a₁*Q w ∧ normalizedReading f Q 1 1 w=b₀+b₁*Q w ∧
  normalizedReading g P 2 0 w=a/b*(-a₀+b₀*P w) ∧ normalizedReading g P 2 2 w=a/b*(a₁-b₁*P w)

/-- On a regular shear square, the actual measured time and spatial
readings have the four affine expressions throughout the square. -/
theorem measured_affine_square {f g P Q : V → ℝ} {a b : ℝ} {z : V} {r : ℝ}
    (hr : 0<r) (na : a≠0) (nb : b≠0)
    (data : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      let w:=leafRectangleMap z (x,y)
      transportAxisAt 1 2 f Q w ∧ transportAxisAt 2 1 g P w ∧ pd 2 P w≠0 ∧ pd 1 Q w≠0 ∧
      a*(normalizedReading f Q 1 0 w-P w*normalizedReading f Q 1 1 w)+
      b*(normalizedReading g P 2 0 w-Q w*normalizedReading g P 2 2 w)=0) :
    ∃ a₀ a₁ b₀ b₁ : ℝ,∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      shearAffinesAt f g P Q a b a₀ a₁ b₀ b₁ (leafRectangleMap z (x,y)) := by
  let w:=fun x y=>leafRectangleMap z (x,y)
  let I:=Ioo (-r) r
  have hz : 0∈I:=⟨neg_lt_zero.mpr hr,hr⟩
  let o : I:=⟨0,hz⟩
  have h:=data 0 hz 0 hz
  obtain ⟨x₁,hx₁,qx⟩:=distinct_shift_values hr h.2.2.2.1
    (rectangle_reading_derivatives (h.1.2.1.differentiableAt (by decide))).1
  obtain ⟨y₁,hy₁,py⟩:=distinct_shift_values hr h.2.2.1
    (rectangle_reading_derivatives (h.2.1.2.1.differentiableAt (by decide))).2
  have traces:=normalized_rectangle_traces hr (fun x hx y hy=>let d:=data x hx y hy;⟨d.1,d.2.1⟩)
  let q:=fun x : I=>Q (w x 0)
  let p:=fun y : I=>P (w 0 y)
  let u:=fun k (x : I)=>normalizedReading f Q 1 k (w x 0)
  let v:=fun k (y : I)=>normalizedReading g P 2 k (w 0 y)
  have sep (x y : I) : a*(u 0 x-p y*u 1 x)+b*(v 0 y-q x*v 2 y)=0 := by
    have tr:=traces x x.2 y y.2
    have eq:=(data x x.2 y y.2).2.2.2.2
    rwa [tr.1,tr.2.1,tr.2.2.1 0 (Or.inl rfl),tr.2.2.1 1 (Or.inr rfl),tr.2.2.2 0 (Or.inl rfl),tr.2.2.2 2 (Or.inr rfl)] at eq
  obtain ⟨a₀,a₁,b₀,b₁,ur,vr⟩:=separated_transport_affines (x₀:=o) (y₀:=o) (x₁:=⟨x₁,hx₁⟩) (y₁:=⟨y₁,hy₁⟩)
    (Q:=q) (P:=p) na nb qx py sep
  refine ⟨a₀,a₁,b₀,b₁,fun x hx y hy=>?_⟩
  have tr:=traces x hx y hy
  unfold shearAffinesAt
  rw [tr.1,tr.2.1,tr.2.2.1 0 (Or.inl rfl),tr.2.2.1 1 (Or.inr rfl),tr.2.2.2 0 (Or.inl rfl),tr.2.2.2 2 (Or.inr rfl)]
  exact ⟨(ur ⟨x,hx⟩).1,(ur ⟨x,hx⟩).2,vr ⟨y,hy⟩⟩

/-- Every physical two-active-shear germ yields, in any prescribed
neighborhood, a fixed-label square with both spatial weight derivatives
nonzero and all four affine readings. The constants are local to the
chosen square; no uniform choice over the leaf label is assumed. -/
theorem physical_shear_affine_rectangle {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0)
    {U : Set V} (near : U∈𝓝 F.base.coords) :
    let f:=crossWeight (fun t=> -u t-v t) P 2
    let g:=crossWeight v Q 1
    ∃ z : V, ∃ r a₀ a₁ b₀ b₁ : ℝ,0<r ∧ ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
      let w:=leafRectangleMap z (x,y)
      w∈U ∧ sharedPairMetrics F J u v P Q d₁ d₂ d₃ w ∧ pd 2 P w≠0 ∧ pd 1 Q w≠0 ∧
      pd 1 f w≠0 ∧ pd 2 g w≠0 ∧ shearAffinesAt f g P Q (d₃-d₁) (d₃-d₂) a₀ a₁ b₀ b₁ w := by
  intro f g
  have ev:=developed_pair_evolution base p₁ p₂ p₃ law
  have ga:=developed_pair_gauss_codazzi base p₁ p₂ p₃ d12 law
  have dl:=((law.and ga).and ev).mono fun y h=>measured_directional_laws (h.1.1.1.of_le (by decide))
    (h.1.1.2.1.of_le (by decide)) d12 h.1.2 h.2
  have fx:=transport_axis_data (i:=1) (j:=2) (f:=f) (Q:=Q)
    (law.mono fun y h=>cross_weight_smooth 2 (h.1.neg.sub h.2.1) h.2.2.1) (law.mono fun _ h=>h.2.2.2.1)
    (dl.mono fun _ h=>h.1) (law.mono fun _ h=>h.2.2.2.2.2.1)
  have gy:=transport_axis_data (i:=2) (j:=1) (f:=g) (Q:=P)
    (law.mono fun y h=>cross_weight_smooth 1 h.2.1 h.2.2.2.1) (law.mono fun _ h=>h.2.2.1)
    (dl.mono fun _ h=>h.2.1) (law.mono fun _ h=>h.2.2.2.2.1)
  let W:={w : V | w∈U ∧ transportAxisAt 1 2 f Q w ∧ transportAxisAt 2 1 g P w ∧
    directionalShearLaws 1 2 (fun t=> -u t-v t) v P Q d₁ d₂ d₃ w}
  have inW : W∈𝓝 F.base.coords:=(show ∀ᶠ w in 𝓝 F.base.coords,w∈U from near).and (fx.and (gy.and dl))
  obtain ⟨z,r,hr,box⟩:=regular_shear_rectangle base p₁ p₂ p₃ d12 d31 d32 law p q inW
  have readings (x) (hx : x∈Ioo (-r) r) (y) (hy : y∈Ioo (-r) r):=(box x y (abs_lt.mpr hx) (abs_lt.mpr hy)).2.2.2
  obtain ⟨a₀,a₁,b₀,b₁,aff⟩:=measured_affine_square hr (sub_ne_zero.mpr d31) (sub_ne_zero.mpr d32)
    (f:=f) (g:=g) (P:=P) (Q:=Q) (z:=z) (fun x hx y hy=>by
      have h:=readings x hx y hy
      exact ⟨h.1.2.1,h.1.2.2.1,h.2.2.1,h.2.2.2.1,normalized_shear_transport h.1.2.2.2 h.2.2.1 h.2.2.2.1⟩)
  refine ⟨z,r,a₀,a₁,b₀,b₁,hr,fun x hx y hy=>?_⟩
  have h:=readings x hx y hy
  exact ⟨h.1.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,aff x hx y hy⟩
end
end Ericksen.OneTwist
