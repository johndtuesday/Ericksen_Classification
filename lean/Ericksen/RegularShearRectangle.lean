import Ericksen.PhysicalWeightNonfreezing
namespace Ericksen.OneTwist
open Filter Topology Set Metric Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The conserved weight derivatives are simultaneously nonzero
arbitrarily close to the base point. The proof applies the two
individual exclusions at different marks in the same physical chart. -/
theorem simultaneous_shear_activity {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0) :
    ∃ᶠ y in 𝓝 F.base.coords,pd 1 (crossWeight (fun x=> -u x-v x) P 2) y≠0 ∧ pd 2 (crossWeight v Q 1) y≠0 := by
  classical
  let z:=F.base.coords
  let f:=crossWeight (fun x=> -u x-v x) P 2
  let g:=crossWeight v Q 1
  have first:= (physical_shear_nonfreezing base p₁ p₂ p₃ d12 d31 d32 law p q).1
  have freq : ∃ᶠ y in 𝓝 z,pd 1 f y≠0:=by simpa only [Filter.Frequently,not_not] using first
  have ps:=(pd_smooth law.self_of_nhds.2.2.1 2).continuousAt.eventually_ne p
  have qs:=(pd_smooth law.self_of_nhds.2.2.2.1 1).continuousAt.eventually_ne q
  have fs:=F.openSource.mem_nhds F.hasBase
  have js:=J.openSource.mem_nhds J.hasBase
  rw [base] at js
  intro empty
  obtain ⟨y,hy,near,bad,pa,qa,fy,jy⟩:=(freq.and_eventually ((eventually_eventually_nhds.mpr law).and
    ((eventually_eventually_nhds.mpr empty).and (ps.and (qs.and ((show ∀ᶠ t in 𝓝 F.base.coords,t∈F.source from fs).and js)))))).exists
  have second:= (physical_shear_nonfreezing (F:={F with base:=⟨y⟩,hasBase:=fy})
    (J:={J with base:=⟨y⟩,hasBase:=jy}) rfl p₁ p₂ p₃ d12 d31 d32 near pa qa).2
  have h:=near.self_of_nhds
  have persist:=(pd_smooth (cross_weight_smooth 2 (h.1.neg.sub h.2.1) h.2.2.1) 1).continuousAt.eventually_ne hy
  apply second
  filter_upwards [persist,bad] with t ht fail
  by_contra hn
  exact fail ⟨ht,hn⟩

/-- Translation of horizontal coordinates in a single leaf. The two
parameters are displacements from the mark in coordinates 1 and 2. -/
def leafRectangleMap (z : V) (s : ℝ × ℝ) : V := z+s.1 • basisVector 1+s.2 • basisVector 2

/-- Every neighborhood of a two-active-shear mark contains an open
fixed-label square on which both weight derivatives and both original
shift derivatives are nonzero, and the physical hypotheses persist. -/
theorem regular_shear_rectangle {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃)
    (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y)
    (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0)
    {U : Set V} (near : U∈𝓝 F.base.coords) :
    ∃ z : V, ∃ r : ℝ,0<r ∧ ∀ x y : ℝ,|x|<r → |y|<r →
      let w:=leafRectangleMap z (x,y)
      w 0=z 0 ∧ w 1=z 1+x ∧ w 2=z 2+y ∧ w∈U ∧ sharedPairMetrics F J u v P Q d₁ d₂ d₃ w ∧
      pd 2 P w≠0 ∧ pd 1 Q w≠0 ∧ pd 1 (crossWeight (fun h=> -u h-v h) P 2) w≠0 ∧ pd 2 (crossWeight v Q 1) w≠0 := by
  have freq:=simultaneous_shear_activity base p₁ p₂ p₃ d12 d31 d32 law p q
  have ps:=(pd_smooth law.self_of_nhds.2.2.1 2).continuousAt.eventually_ne p
  have qs:=(pd_smooth law.self_of_nhds.2.2.2.1 1).continuousAt.eventually_ne q
  obtain ⟨z,⟨fx,gy⟩,loc⟩:=(freq.and_eventually (eventually_eventually_nhds.mpr ((show ∀ᶠ y in 𝓝 F.base.coords,y∈U from near).and (law.and (ps.and qs))))).exists
  have h:=loc.self_of_nhds.2.1
  have fx':=(pd_smooth (cross_weight_smooth 2 (h.1.neg.sub h.2.1) h.2.2.1) 1).continuousAt.eventually_ne fx
  have gy':=(pd_smooth (cross_weight_smooth 1 h.2.1 h.2.2.2.1) 2).continuousAt.eventually_ne gy
  have cont : Continuous (leafRectangleMap z) := by unfold leafRectangleMap;fun_prop
  have orig : leafRectangleMap z 0=z:=by simp [leafRectangleMap]
  have lim : Tendsto (leafRectangleMap z) (𝓝 0) (𝓝 z):=by simpa only [orig] using (cont.continuousAt (x:=0)).tendsto
  obtain ⟨r,hr,ball⟩:=Metric.mem_nhds_iff.mp (lim.eventually (loc.and (fx'.and gy')))
  refine ⟨z,r,hr,fun x y hx hy=>?_⟩
  have b:=ball (show (x,y)∈Metric.ball (0:ℝ × ℝ) r by simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using And.intro hx hy)
  exact ⟨by simp [leafRectangleMap,basisVector],by simp [leafRectangleMap,basisVector],by simp [leafRectangleMap,basisVector],
    b.1.1,b.1.2.1,b.1.2.2.1,b.1.2.2.2,b.2⟩
end
end Ericksen.OneTwist
