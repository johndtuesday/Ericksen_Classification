import Ericksen.StationarySections

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- The stationary-point conclusion on the marked section, for any based C²
curve sequence with nonzero limiting developed speed and zero acceleration. -/
def StationarySectionLaw (A : ℕ → P → ℝ) (T : P → P) (p : P) (k : ℝ) : Prop :=
  ∀ γ : ℕ → ℝ → P,(∀ n,γ n 0=p) → (∀ n,ContDiffAt ℝ 2 (γ n) 0) →
  ∀ w : P,w≠0 → Tendsto (fun n => deriv (T ∘ γ n) 0) atTop (𝓝 w) →
  Tendsto (fun n => deriv (deriv (T ∘ γ n)) 0) atTop (𝓝 0) →
  (∀ᶠ n in atTop,deriv (A n ∘ γ n) 0=0) →
  Tendsto (fun n => deriv (deriv (A n ∘ γ n)) 0) atTop (𝓝 (k*(w 0^2+w 1^2)/Real.exp (p 0))) ∧
  ∀ᶠ n in atTop,0<deriv (deriv (A n ∘ γ n)) 0

/-- A nonzero constant physical phase limit supplies the scalar profile and
the sign law on the same subsequence. The measured reciprocal's eventual
local C² regularity follows from the physical data. -/
theorem physical_stationary_law {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n))
      (targetOrbitSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D.radius/2))) :
    let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
    let A:=fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z
    ∃ k : ℝ,0<k ∧ (∀ K : Set P,IsCompact K → K⊆ball m.label (D.radius/2) →
      ScalarC2Converges A (fun z => k*Real.exp (z 0)) K) ∧ StationarySectionLaw A (planar m.M m.K) m.label k := by
  obtain ⟨k,pk,h⟩:=reciprocal_and_local_regularity m D nz high φ mono e ne phase
  refine ⟨k,pk,fun K cp hs => (h K cp hs).1,?_⟩
  intro γ based curves w nw vel acc crit
  have sub : ({m.label}:Set P)⊆ball m.label (D.radius/2):=singleton_subset_iff.mpr (mem_ball_self (half_pos D.positive))
  obtain ⟨cv,r⟩:=h _ isCompact_singleton sub
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  exact stationary_radial_sections m.M m.K nm m.label k pk _ γ based curves (r _ (mem_singleton _)) cv w nw vel acc crit

/-- Under the original high-bracket Killing hypotheses, one physical tangent
and phase subsequence provide both the radial profile and the stationary
second-derivative sign for all section curves satisfying the stated jets. -/
theorem high_bracket_stationary_law (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d,
    (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop →
    ∀ (s t : Generator 0) (ε B : ℝ),0<ε →
    (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) →
    (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x)) → OneAngularBand g s t →
    ∀ plus minus : ℝ,(∀ n,forceSlope (placed (g n).chart) s (g n).chart.base.coords=plus) →
    (∀ n,forceSlope (inverseCoord (g n).chart) t (g n).point=minus) →
    ∃ q : AnalyticTranslationTangent box g s t,
      ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v 0,
      ∃ m : AlignedCylinder a.frame.chart q.u q.v,∃ D : SliceDisk q m.toMarkedCylinder,∃ i j k : Fin 3,
        let C:=phaseCylinder m s t D.radius (d j) (d k)
        let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
        d i=m.E^2 ∧ d j<d i ∧ d i<d k ∧ Tendsto (fun n => (Z n).m m.label^2/(Z n).δ) atTop atTop ∧
        ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ e : P,‖e‖=1 ∧ quad (inverseForm C.pencil) e=0 ∧
          C2Converges (fun n => (Z (φ n)).phase m.label) (fun _ => e) C.inner.patch ∧
          ∃ k₀ : ℝ,0<k₀ ∧ (∀ K : Set P,IsCompact K → K⊆C.inner.patch →
            ScalarC2Converges (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
              (fun z => k₀*Real.exp (z 0)) K) ∧
            StationarySectionLaw (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
              (planar m.M m.K) m.label k₀ := by
  obtain ⟨box,get⟩:=high_bracket_physical_phase d iso pos inj
  refine ⟨box,?_⟩
  intro g nz high s t ε B ep speeds push band plus minus sp tp
  obtain ⟨q,a,m,D,i,j,k,ax,left,right,large,φ,mono,e,unit,null,phase⟩:=
    get g nz high s t ε B ep speeds push band plus minus sp tp
  have ne : e≠0:=by intro h; rw [h,norm_zero] at unit; norm_num at unit
  exact ⟨q,a,m,D,i,j,k,ax,left,right,large,φ,mono,e,unit,null,phase,
    physical_stationary_law m D nz high φ mono e ne phase⟩

end
end Ericksen.Plane
