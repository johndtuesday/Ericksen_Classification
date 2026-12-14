import Ericksen.ReciprocalChart
import Ericksen.AngularSpeedRange

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix

/-- At an isochoric marked chart the material metric of the actual inverse is
the adjugate spatial strain as a germ at the spatial mark. -/
theorem inverse_gram_strain_germ (c : Chart) (iso : isochoric c) :
    pullMetric (inverseCoord c) =ᶠ[𝓝 (placed c c.base.coords)] fun y => (spatialB c y).adjugate := by
  obtain ⟨N,op,n,_,vol⟩ := iso
  have ht := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have ct : ContinuousAt (inverseCoord c) (placed c c.base.coords) := (c.smoothInverse.contDiffAt ht).continuousAt
  have atBase : inverseCoord c (placed c c.base.coords)=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  filter_upwards [ht,ct.tendsto.eventually (atBase.symm ▸ op.mem_nhds n)] with y hy hn
  exact inverse_metric_at c hy (vol _ hn)

/-- Exchanging the material and current rulers preserves the full local
incompressibility predicate on the actual constant-spectrum chart. The two
metric pressure laws, including their pressure witnesses, are used in the
reversed bodies. -/
theorem reciprocal_equilibrium {d} (g : BasedFrame d) (pos : ∀ i,0<d i) :
    incompressible (reciprocalChart g.chart) := by
  let c := g.chart
  let b := reciprocalChart c
  obtain ⟨mark,iso⟩ := reciprocal_mark_volume c g.inc.1
  obtain ⟨p,q,hp,hq⟩ := metric_pressures_of_incompressible c g.inc
  have one : pressureBalances (pullMetric (placed b)) q b.base.coords := hq
  have two : pressureBalances (pullMetric (inverseCoord b)) p (placed b b.base.coords) := by
    rw [mark]; exact hp
  have pair := (reciprocal_spectral_germ g pos).mono (fun x ⟨Q,ort,strain⟩ => by
    show tracePair (spatialB b x)=tracePair (diagonal (fun i => (d i)⁻¹))
    rw [strain,BlockStress.pair_conj _ _ ort])
  exact incompressible_of_fixed_pair_pressures b iso pair (spatial_pressure_of_material b iso q one)
    (pressure_of_stress_germ (inverse_gram_strain_germ b iso).symm two)

/-- The actual reversed placement admits a based frame for the ordered inverse
squared stretches and transports the given matched motion in reverse. -/
theorem reciprocal_matched_frame {d} (g : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (push : forwardMatch g s t) :
    ∃ h : BasedFrame (fun i => (d i)⁻¹),h.chart=reciprocalChart g.chart ∧ forwardMatch h t s := by
  have distinct : Function.Injective (fun i => (d i)⁻¹) := fun _ _ e => inj (inv_injective e)
  obtain ⟨h,eq⟩ := basedFrame_of_chart _ (reciprocal_equilibrium g pos) _ distinct (reciprocal_spectral_germ g pos)
  refine ⟨h,eq,?_⟩; unfold forwardMatch; rw [eq]
  exact inverse_push_germ g.chart s t push

/-- Two angular generators satisfying the actual chart equations obey both
sharp pitch inequalities. The reverse application takes the isolated-fibre
input at the reciprocal ordered spectrum as well. -/
theorem two_pitch_bounds {d} (iso : IsolatedBrackets d) (dual : IsolatedBrackets (fun i => (d i)⁻¹))
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {l u : ℝ} (pl : 0<l) (bounds : ∀ i,d i∈Icc l u)
    (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) (push : forwardMatch g s t) :
    l*pitchSquare s≤pitchSquare t ∧ pitchSquare t≤u*pitchSquare s := by
  refine ⟨pitch_floor_comparison iso pos inj pl.le bounds g s t ss ts push,?_⟩
  obtain ⟨h,_,rev⟩ := reciprocal_matched_frame g pos inj s t push
  have distinct : Function.Injective (fun i => (d i)⁻¹) := fun _ _ e => inj (inv_injective e)
  have pu : 0<u := (pos 0).trans_le (bounds 0).2
  have invb (i) : (d i)⁻¹∈Icc u⁻¹ l⁻¹ := ⟨inv_anti₀ (pos i) (bounds i).2,inv_anti₀ pl (bounds i).1⟩
  have other := pitch_floor_comparison dual (fun i => inv_pos.mpr (pos i)) distinct (inv_pos.mpr pu).le invb h t s ts ss rev
  rw [←div_eq_inv_mul] at other
  exact (div_le_iff₀ pu).mp other |>.trans_eq (mul_comm ..)

/-- The necessary squared-pitch ratio interval for a nonzero source pitch. -/
theorem two_pitch_interval {d} (iso : IsolatedBrackets d) (dual : IsolatedBrackets (fun i => (d i)⁻¹))
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {l u : ℝ} (pl : 0<l) (bounds : ∀ i,d i∈Icc l u)
    (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) (ps : 0<pitchSquare s)
    (push : forwardMatch g s t) : pitchSquare t/pitchSquare s∈Icc l u := by
  obtain ⟨low,high⟩ := two_pitch_bounds iso dual pos inj pl bounds g s t ss ts push
  exact ⟨(le_div_iff₀ ps).mpr low,(div_le_iff₀ ps).mpr high⟩

/-- An angular source cannot match a translation in the other ruler. -/
theorem angular_translation_exclusion {d} (dual : IsolatedBrackets (fun i => (d i)⁻¹))
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0)
    (ss : s.spin≠0) (ts : t.spin=0) : ¬forwardMatch g s t := by
  intro push
  obtain ⟨h,_,rev⟩ := reciprocal_matched_frame g pos inj s t push
  exact translation_angular_exclusion dual (fun i => inv_pos.mpr (pos i)) (fun _ _ e => inj (inv_injective e)) h t s ts ss rev

end
end Ericksen.Plane
