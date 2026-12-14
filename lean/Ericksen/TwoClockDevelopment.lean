import Ericksen.SignedClockTransport

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- States attained by a finite axial segment followed by a finite radial
segment, both starting from the prescribed data and solving the original
physical equations on their own time intervals. -/
def finiteMeridianStates (A : Set E) (R Z : E → E) (x : E) : Set E :=
  {p | ∃ y,ClockSegment A Z x y ∧ ClockSegment A R y p}

/-- The two complete cutoff clocks through a physical seed. At source
radius r₀, an axial translation of length i takes normalized time i/r₀. -/
def clockMeridian {K : Set E} {R Z : E → E} (W : CompactFieldCutoff K R)
    (U : CompactFieldCutoff K Z) (x : E) (r₀ i r : ℝ) :=
  cutoffFlow W (Real.log r-Real.log r₀,cutoffFlow U (i/r₀,x))

/-- One compact trap for finite axial-then-radial segments constructs both
complete meridian equations through the original state. The bracket is
needed only on the physical set; no two-parameter continuation is assumed. -/
theorem finite_meridian_development [FiniteDimensional ℝ E] {A K : Set E} {R Z : E → E}
    (closed : IsClosed A) (compact : IsCompact K) (hr : ContDiff ℝ ∞ R) (hz : ContDiff ℝ ∞ Z)
    (gr : ∀ y∈A,∀ t : ℝ,∃ a : ℝ → E,a t=y ∧ ∀ᶠ s in 𝓝 t,a s∈A ∧ HasDerivAt a (R (a s)) s)
    (gz : ∀ y∈A,∀ t : ℝ,∃ a : ℝ → E,a t=y ∧ ∀ᶠ s in 𝓝 t,a s∈A ∧ HasDerivAt a (Z (a s)) s)
    (bracket : ∀ y∈A,fderiv ℝ Z y (R y)-fderiv ℝ R y (Z y)=Z y)
    {x : E} (hx : x∈A) {r₀ : ℝ} (p₀ : 0<r₀) (trap : finiteMeridianStates A R Z x ⊆ K) :
    ∃ z : ℝ → ℝ → E,z 0 r₀=x ∧ (∀ i r : ℝ,0<r → z i r∈finiteMeridianStates A R Z x) ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • R (z i r)) r) ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun j => z j r) (r⁻¹ • Z (z i r)) i) := by
  obtain ⟨W⟩ := exists_compact_field_cutoff K R compact hr
  obtain ⟨U⟩ := exists_compact_field_cutoff K Z compact hz
  have axial := continue_finite_clock U closed hz.continuous x hx gz (fun y seg => by
    have phys : y∈A := by
      obtain ⟨t,f,_,endpt,law⟩ := seg
      exact endpt ▸ (law t right_mem_uIcc).1
    exact trap ⟨y,seg,clock_segment_self (gr y phys 0)⟩)
  let a := fun i : ℝ => cutoffFlow U (i/r₀,x)
  have radial (i t : ℝ) := continue_finite_clock W closed hr.continuous (a i) (axial (i/r₀)).2.1 gr
    (fun _ h => trap ⟨_,(axial (i/r₀)).1,h⟩) t
  let z := clockMeridian W U x r₀
  refine ⟨z,by simp [z,clockMeridian,cutoff_flow_zero],fun i r _ => ⟨_,(axial (i/r₀)).1,(radial i _).1⟩,?_,?_⟩
  · intro r pr i
    exact ((radial i _).2.2.2).scomp r ((Real.hasDerivAt_log pr.ne').sub_const (Real.log r₀))
  · intro r pr i
    let b := Real.log r-Real.log r₀
    have da : HasDerivAt a (r₀⁻¹ • Z (a i)) i := by
      simpa only [a,Function.comp_def,one_div] using
        ((axial (i/r₀)).2.2.2).scomp i ((hasDerivAt_id i).div_const r₀)
    let f := fun y : E => cutoffFlow W (b,y)
    have df : DifferentiableAt ℝ f (a i) :=
      ((cutoff_flow_smooth W).differentiable (by norm_num)).differentiableAt.comp (a i)
        ((differentiableAt_const (c:=b)).prodMk differentiableAt_id)
    have push := signed_clock_axial_transport W (Z:=Z) (a i) (hr.of_le (by simp)) (hz.differentiable (by simp))
      (fun u => (radial i u).2.2.1) (fun u => bracket _ (radial i u).2.1) b
    have prod := df.hasFDerivAt.comp_hasDerivAt i da
    change HasDerivAt (fun j => z j r) (fderiv ℝ f (a i) (r₀⁻¹ • Z (a i))) i at prod
    change fderiv ℝ f (a i) (Z (a i))=_ at push
    rw [map_smul,push,smul_smul] at prod
    have scale : r₀⁻¹*Real.exp (-b)=r⁻¹ := by
      rw [show -b=Real.log r₀-Real.log r by dsimp [b]; ring,Real.exp_sub,Real.exp_log p₀,Real.exp_log pr]
      field_simp
    rwa [scale] at prod

end
end Ericksen.Plane.CylinderModes
