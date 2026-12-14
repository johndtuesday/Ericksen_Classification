import Ericksen.CylinderRadialStationarity
import Ericksen.DevelopedCylinderWitness
import Ericksen.OutwardRotationReduction

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility Meridian RadialLift

/-- In a developed normalized quotient the physical axial zero forces the radial zero at the same mark. -/
theorem developed_axial_zero_radial {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) (hy : 0<y 0)
    (spec : ∀ i,0<d i) (inj : Function.Injective d) (spin : s.spin≠0) (push : forwardMatch f s t)
    (pure : dot s.spin s.translation=0)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin)
    {H k₀ l : ℝ} (mem : normMark f t (y 0)∈actualLocus d (dot s.spin s.spin) H k₀ l)
    (axial : stateField d (dot s.spin s.spin) 1 (normMark f t (y 0))=0)
    {R Z ψ : P → ℝ} {T κ rate B C k τ : ℝ}
    (pt : 0 < T) (hC : 0 ≤ C)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : ContDiffOn ℝ 2 Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    (target : (fun q : P => T*(R q)^2) =ᶠ[𝓝 y] speedSq t ∘ placedMeridianSlice f s y)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0)
    (trace : ∀ q : V, 0 < q 0 → (cylindricalGram (quotientPlacement R Z ψ κ rate) q).trace = τ)
    (mark : f.chart.base.coords = ![1,0,0])
    (agree : placed f.chart ∘ F3.source =ᶠ[𝓝 (![1,0,0] : V)] quotientPlacement R Z ψ κ rate)
    (closed : let force := divergence (fun y => (jac (placed f.chart) y).transpose*jac (placed f.chart) y)
      partialD 0 (fun y => force y 2) ![1,0,0] = partialD 2 (fun y => force y 0) ![1,0,0]) :
    stateField d (dot s.spin s.spin) 0 (normMark f t (y 0))=0 := by
  obtain ⟨model⟩ := marked_of_developed_quotient (fun h => spin (dotProduct_self_eq_zero.mp h)) pt hC rr rz pos axis bound area hy
    (marked_speed_jacobian f s t y hy spec inj spin push axial target) reg grad source trace mark agree closed
  exact marked_cylinder_radial_fixed f model s t y hy spin pure spec inj push radius mem

/-- Physical witnesses retain both motions, their measured spins, pitch conditions,
both pressure slopes, and the original marked deformation. -/
def witnessedMark (d : V) (G H k l : ℝ) (x : AugmentedIndex → ℝ)
    (property : BasedFrame d → Generator 0 → Generator 0 → ℝ → Prop) : Prop :=
  ∃ (f : BasedFrame d) (s t : Generator 0) (r : ℝ),
    0<r ∧ s.spin≠0 ∧ t.spin≠0 ∧ dot s.spin s.spin=G ∧ dot t.spin t.spin=H ∧
    dot s.spin s.translation=0 ∧ dot t.spin t.translation=0 ∧
    forwardMatch f s t ∧ speedSq s f.chart.base.coords=r^2*G ∧
    forceSlope (placed f.chart) s f.chart.base.coords=k ∧
    forceSlope (inverseCoord f.chart) t f.point=l ∧ x=normMark f t r ∧ property f s t r

/-- The open meridian germ in the original placement has functionally dependent squared speeds. -/
def dependentSpeedMark (d : V) (G H k l : ℝ) (x : AugmentedIndex → ℝ) : Prop :=
  witnessedMark d G H k l x fun f s t r =>
    ∃ φ : ℝ → ℝ,∀ᶠ q in 𝓝 (![r,0] : P),
      speedSq t (placedMeridianSlice f s ![r,0] q)=φ (speedSq s (sourceMeridianSlice f s ![r,0] q))

/-- A regular marked cylinder realizes the same twenty entries and all four data. -/
def cylinderWitnessMark (d : V) (G H k l : ℝ) (x : AugmentedIndex → ℝ) : Prop :=
  witnessedMark d G H k l x fun f _ _ _ => Nonempty (MarkedCylinder f.chart)

theorem witnessedMark_actual {d G H k l x P} (h : witnessedMark d G H k l x P) : x∈actualLocus d G H k l := by
  obtain ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,rad,fs,is,m,_⟩ := h
  exact ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,rad,fs,is,m⟩

/-- Every axial zero on the actual fixed-data set has a physical dependent-speed witness. -/
theorem actual_zero_speed_mark {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (hz : stateField d G 1 x=0) :
    dependentSpeedMark d G H k l x := by
  obtain ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,rad,fs,is,m⟩ := mem
  refine ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,rad,fs,is,m,?_⟩
  subst G; subst x
  exact actual_speed_factorization f s t ![r,0] hr pos inj ss sp rad push hz

/-- At every actual cylinder witness the full radial field vanishes. -/
theorem cylinder_witness_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (cyl : cylinderWitnessMark d G H k l x) : stateField d G 0 x=0 := by
  have mem := witnessedMark_actual cyl
  obtain ⟨f,s,t,r,hr,ss,ts,sg,tg,sp,tp,push,rad,fs,is,m,⟨model⟩⟩ := cyl
  subst G; subst x
  exact marked_cylinder_radial_fixed f model s t ![r,0] hr ss sp pos inj push rad mem

/-- Reduce the archived axial-to-radial implication on the possibly singular
actual set to constructing regular cylinder witnesses for its dependent-speed germs. -/
theorem axial_radial_of_cylinder_development {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l o} (develop : ∀ᶠ x in 𝓝[actualLocus d G H k l] o,
      dependentSpeedMark d G H k l x → cylinderWitnessMark d G H k l x) :
    ∀ᶠ x in 𝓝[actualLocus d G H k l] o,stateField d G 1 x=0 → stateField d G 0 x=0 := by
  filter_upwards [self_mem_nhdsWithin,develop] with x mem dev hz
  exact cylinder_witness_zero pos inj (dev (actual_zero_speed_mark pos inj mem hz))

/-- Exterior label independence from the physical development and limit-realization hypotheses. -/
theorem physical_outward_of_dependent_cylinders {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0) (C : IdealTangentChart (actualLocus d G H k l) o)
    {K : Set ℝ} (cv : Convex ℝ K) {k₀ : ℝ} (band : K∈𝓝 k₀) {D M : ℝ} (width : ∀ j∈K,‖j-k₀‖≤D) (hn : 0≤M)
    (z : ℝ → ℝ → AugmentedIndex → ℝ) (ray : Tendsto (z k₀) atTop (𝓝 o))
    (bd : ∀ᶠ r in atTop,∀ j∈K,DifferentiableAt ℝ (fun y => z y r) j ∧ ‖deriv (fun y => z y r) j‖≤M*r⁻¹)
    (hm : ∀ᶠ r in atTop,∀ j∈K,z j r∈actualLocus d G H k l)
    (rad : ∀ᶠ r in atTop,∀ j∈K,HasDerivAt (z j) (r⁻¹ • stateField d G 0 (z j r)) r)
    (labels : ∀ᶠ r in atTop,∀ j,AnalyticAt ℝ (fun y => z y r) j)
    (axial : ∀ᶠ r in atTop,∀ j,HasDerivAt (fun y => z y r) (r⁻¹ • stateField d G 1 (z j r)) j)
    (realize : ∀ᶠ x in 𝓝 o,movingAxialLimit z x → stateField d G 1 x=0 → x∈actualLocus d G H k l)
    (develop : ∀ᶠ x in 𝓝[actualLocus d G H k l] o,dependentSpeedMark d G H k l x → cylinderWitnessMark d G H k l x) :
    ∀ᶠ r in atTop,∀ j,z j r=z k₀ r :=
  physical_outward_reduction pos inj mem block mix rf zf C cv band width hn z ray bd hm rad labels axial realize
    (axial_radial_of_cylinder_development pos inj develop)

end
end Ericksen.Plane.CylinderModes
