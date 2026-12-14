import Ericksen.ResonantAxialAmplitudes

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A norm bound along the whole real line rules out nonzero affine velocity. -/
theorem bounded_axial_affine_velocity (b v : Y) (C : ℝ)
    (bound : ∀ j : ℝ, ‖b+j • v‖≤C) : v=0 := by
  by_contra hn
  have pos : 0<‖v‖ := norm_pos_iff.mpr hn
  have cn : 0≤C := (norm_nonneg _).trans (bound 0)
  let j := (C+‖b‖+1)/‖v‖
  have hj : 0≤j := by dsimp [j]; positivity
  have tri : ‖j • v‖≤‖b+j • v‖+‖b‖ := by
    calc ‖j • v‖ = ‖b+j • v-b‖ := by congr 1; abel
         _ ≤ _ := norm_sub_le _ _
  rw [norm_smul,Real.norm_of_nonneg hj] at tri
  dsimp [j] at tri
  rw [div_mul_cancel₀ _ pos.ne'] at tri
  linarith [bound j]

/-- Uniform capture over all axial labels bounds the fast stable amplitude at
one common positive radius. Its affine slope must vanish. Only continuity of
the decoder at the limiting state is needed for this step. -/
theorem whole_line_fast_velocity {z : ℝ → ℝ → E} {q : E → X×Y}
    (lim : uniformRadialLimit univ z 0) (cont : ContinuousAt q 0)
    (Q : X →L[ℝ] X →L[ℝ] Y) (a : X) (b v : Y)
    (read : ∀ᶠ r in atTop,∀ j : ℝ,q (z j r)=stableExteriorRay Q a (b+j • v) r) : v=0 := by
  let C := ‖(q 0).2‖+1
  have nb : {x : E | ‖(q x).2‖<C}∈𝓝 (0:E) :=
    (continuous_norm.continuousAt.comp (continuous_snd.continuousAt.comp cont)).eventually_lt
      continuousAt_const (lt_add_one _)
  obtain ⟨r,hr,hq,pos⟩ := ((lim _ nb).and (read.and (eventually_gt_atTop (0:ℝ)))).exists
  apply bounded_axial_affine_velocity b v (‖r^2‖*C+‖Real.log r • Q a a‖)
  intro j
  have eq := exterior_fast_reading Q (a,b+j • v) pos.ne'
  change b+j • v=r^2 • (stableExteriorRay Q a (b+j • v) r).2-Real.log r • Q a a at eq
  rw [← hq j] at eq
  calc ‖b+j • v‖ = _ := congrArg norm eq
       _ ≤ _ := norm_sub_le _ _
       _ ≤ _ := by rw [norm_smul]; exact add_le_add_right
                     (mul_le_mul_of_nonneg_left (le_of_lt (hr j (mem_univ j))) (norm_nonneg _)) _

/-- With a trapped resonant radial normal form, uniform capture on the full
axial line and the scaled axial ODE, every sufficiently large radius carries
one identical physical state for all axial labels. -/
theorem whole_line_stationary_exterior {z : ℝ → ℝ → E} {F : X×Y → E} {Z R : E → E}
    (Q : X →L[ℝ] X →L[ℝ] Y)
    (lift : trappedRadialLift F R (fun u => (-u.1,(-2:ℝ) • u.2+Q u.1 u.1)))
    (lim : uniformRadialLimit univ z 0)
    (rad : ∀ᶠ r in atTop,∀ j : ℝ,HasDerivAt (z j) (r⁻¹ • R (z j r)) r)
    (ode : axialBandEquation univ z Z) (rz : ContDiffAt ℝ 1 Z 0) (zero : Z 0=0) :
    ∃ (a : X) (b : Y),∀ᶠ r in atTop,∀ j : ℝ,z j r=F (stableExteriorRay Q a b r) := by
  obtain ⟨q,p,reg,dec⟩ := decoded_exterior_band (K:=univ) Q lift lim
    (rad.mono fun r h j _ => h j)
  obtain ⟨a,b,v,law⟩ := decoded_amplitude_rigidity (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (0:ℝ)) lim ode rz zero reg Q (dec.mono fun r h j hj => (h j hj).1)
  have ident (j : ℝ) := law j (mem_univ j)
  have dv := whole_line_fast_velocity lim reg.continuousAt Q a b v (dec.mono fun r h j => by
    simpa only [ident] using (h j (mem_univ j)).1)
  subst v
  refine ⟨a,b,dec.mono fun r h j => ?_⟩
  obtain ⟨read,eq⟩ := h j (mem_univ j)
  simpa [read,ident] using eq.symm

/-- Stationarity of a captured state transfers to every observation of that
state at the same radius, even if the observation has no assumed regularity. -/
theorem stationary_exterior_observables {z : ℝ → ℝ → E} {u : ℝ → E}
    (tail : ∀ᶠ r in atTop,∀ j : ℝ,z j r=u r) (G : ℝ → E → Y) :
    ∀ᶠ r in atTop,∀ j : ℝ,HasDerivAt (fun t => G r (z t r)) 0 j := by
  filter_upwards [tail] with r h
  intro j
  simpa only [h] using hasDerivAt_const j (G r (u r))

end
end Ericksen.Plane.CylinderModes
