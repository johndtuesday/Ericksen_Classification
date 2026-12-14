import Ericksen.MeasuredSeparatedGauss
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A positive weight-root reading on the x axis through the center of the square. -/
def xShearRoot (s : V) (f : V → ℝ) (x : ℝ) := shearRoot (f (leafRectangleMap s (x,0)))

/-- A positive weight-root reading on the y axis through the center of the square. -/
def yShearRoot (s : V) (g : V → ℝ) (y : ℝ) := shearRoot (g (leafRectangleMap s (0,y)))

/-- The signed x-profile z, with the orientation of the first shift at s. -/
def signedShiftX (s : V) (P Q : V → ℝ) (x : ℝ) := shearOrientation (pd 2 P s)/2*xShearRoot s (pd 1 Q) x

/-- The signed y-profile w, including the ratio of the two spectral gaps. -/
def signedShiftY (s : V) (P Q : V → ℝ) (a b y : ℝ) := shearOrientation (pd 1 Q s)*a/(2*b)*yShearRoot s (pd 2 P) y

/-- Equations on one selected physical square. Both the affine readings
and (D.3) use the same center, radius, spectral gaps, and profiles. -/
structure PhysicalGaussSquare (F J : Chart) (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ)
    (U : Set V) (s : V) (r a₀ a₁ b₀ b₁ : ℝ) : Prop where
  radius : 0<r
  onSquare : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,
    let a:=fun t=> -u t-v t
    let f:=crossWeight a P 2
    let g:=crossWeight v Q 1
    let m:=leafRectangleMap s (x,y)
    let ε:=shearOrientation (pd 2 P s)
    let η:=shearOrientation (pd 1 Q s)
    m∈U ∧ sharedPairMetrics F J u v P Q d₁ d₂ d₃ m ∧ ShearSquareData a v P Q d₁ d₂ d₃ ε η m ∧
    pd 2 P m≠0 ∧ pd 1 Q m≠0 ∧ pd 1 f m≠0 ∧ pd 2 g m≠0 ∧
    shearAffinesAt f g P Q (d₃-d₁) (d₃-d₂) a₀ a₁ b₀ b₁ m ∧
    separatedGaussAt (xShearRoot s f) (signedShiftX s P Q) (yShearRoot s g)
      (signedShiftY s P Q (d₃-d₁) (d₃-d₂)) d₁ d₂ d₃ ε η x y

/-- From the two actual Euclidean developments and two active shears,
every neighborhood contains a fixed-label square satisfying the printed
four-coefficient Gauss equation, all four affine readings, and fixed
shift orientations. No unit-product assumption is required. -/
theorem physical_separated_gauss {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0)
    {U : Set V} (near : U∈𝓝 F.base.coords) :
    ∃ s : V,∃ r a₀ a₁ b₀ b₁ : ℝ,PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁ := by
  let a:=fun y=> -u y-v y
  let f:=crossWeight a P 2
  let g:=crossWeight v Q 1
  let ε:=shearOrientation (pd 2 P F.base.coords)
  let η:=shearOrientation (pd 1 Q F.base.coords)
  have dl:=((law.and (developed_pair_gauss_codazzi base p₁ p₂ p₃ d12 law)).and (developed_pair_evolution base p₁ p₂ p₃ law)).mono
    fun y h=>measured_directional_laws (h.1.1.1.of_le (by decide)) (h.1.1.2.1.of_le (by decide)) d12 h.1.2 h.2
  have fx:=transport_axis_data (i:=1) (j:=2) (f:=f) (Q:=Q)
    (law.mono fun _ h=>cross_weight_smooth 2 (h.1.neg.sub h.2.1) h.2.2.1) (law.mono fun _ h=>h.2.2.2.1)
    (dl.mono fun _ h=>h.1) (law.mono fun _ h=>h.2.2.2.2.2.1)
  have gy:=transport_axis_data (i:=2) (j:=1) (f:=g) (Q:=P)
    (law.mono fun _ h=>cross_weight_smooth 1 h.2.1 h.2.2.2.1) (law.mono fun _ h=>h.2.2.1)
    (dl.mono fun _ h=>h.2.1) (law.mono fun _ h=>h.2.2.2.2.1)
  let W:={t : V | t∈U ∧ ShearSquareData a v P Q d₁ d₂ d₃ ε η t}
  have wNear : W∈𝓝 F.base.coords := by
    filter_upwards [near,law,dl,fx,gy,shear_orientation_germ (pd_smooth law.self_of_nhds.2.2.1 2).continuousAt p,
      shear_orientation_germ (pd_smooth law.self_of_nhds.2.2.2.1 1).continuousAt q] with y h l d i j e n
    exact ⟨h,⟨l.1.neg.sub l.2.1,l.2.1,i,j,d,e,n⟩⟩
  obtain ⟨s,r,a₀,a₁,b₀,b₁,hr,box⟩:=physical_shear_affine_rectangle base p₁ p₂ p₃ d12 d31 d32 law p q wNear
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  have center : leafRectangleMap s (0,0)=s:=by simp [leafRectangleMap]
  have ps:= (box 0 hz 0 hz).1.2.firstSign
  have qs:= (box 0 hz 0 hz).1.2.secondSign
  rw [center] at ps qs
  have ga:=measured_separated_gauss hr p₁.ne' p₂.ne' d31 d32 (signed_shear_root p).2.2.1 (signed_shear_root q).2.2.1
    (fun x hx y hy=>(box x hx y hy).1.2) (fun x hx y hy=>let h:=box x hx y hy;⟨h.2.2.1,h.2.2.2.1⟩)
  refine ⟨s,r,a₀,a₁,b₀,b₁,hr,fun x hx y hy=>?_⟩
  have h:=box x hx y hy
  dsimp only
  unfold signedShiftX signedShiftY
  rw [ps,qs]
  exact ⟨h.1.1,h.2.1,h.1.2,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,ga x hx y hy⟩
end
end Ericksen.OneTwist
