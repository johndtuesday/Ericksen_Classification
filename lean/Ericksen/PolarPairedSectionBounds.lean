import Ericksen.PolarImageJetBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The physical target velocity at each developed slice mark is bounded
above and below by the source velocity with one fixed spectral constant. -/
theorem pole_slice_speed_comparison {d c q U spinRate S} (pos : ∀ i,0<d i) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) : ∃ K>0,∀ {δ : ℝ},0<δ → ∀ (h : ℝ) (k : ℤ) (x : P),
    let Y:=polarRulerGenerator c.material U
    let v:=Y.field (physicalPoint (poleSourceSection δ h) x)
    let w:=c.spatial.field (polePlacedSlice g δ h k x)
    ‖w‖≤K*‖v‖ ∧ |h|≤K*‖w‖ := by
  obtain ⟨K,pk,bd⟩:=proper_matched_speed_bounds d pos
  refine ⟨K,pk,?_⟩;intro δ pd h k x Y v w
  let z:=poleZoomLabel δ h k (sliceMap x)
  have both:=bd (g.frame z) Y c.spatial (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical z).self_of_nhds
  have mark : (g.frame z).chart.base.coords=physicalPoint (poleSourceSection δ h) x:=(g.mark z).trans (pole_source_restores pd h k x).symm
  rw [mark] at both
  have vz : v 2=h:=by
    have eq:=congrFun (pole_source_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero) δ h x) 2
    rw [proper_reading_velocity] at eq;exact eq
  exact ⟨both.1,(by simpa [Real.norm_eq_abs,vz] using norm_le_pi_norm v 2 : |h|≤‖v‖).trans both.2⟩

/-- Uniform target position jets on a centered disk supply every remaining
target section bound. The input slab separates absolute height from zero.
Signed target density is inherited exactly from the source at either end. -/
theorem pole_target_section_bounds {d c q U spinRate S} (pos : ∀ i,0<d i) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (δ h : ℕ→ℝ) (k : ℕ→ℤ) (pd : ∀ n,0<δ n)
    {m M D : ℝ} (pm : 0<m) (cap : ∀ n,m≤|h n| ∧ |h n|≤M ∧ |δ n|≤D)
    (p : P) {R : ℝ} (pr : 0<R)
    (jets : ∀ j,UniformJets j (ball p R) (fun n=>(polePairedSlice g (δ n) (h n) (k n) (polePlacedSlice g (δ n) (h n) (k n) p)).position)) :
    PoleSectionBounds (ball p R) (fun n=>polePairedSlice g (δ n) (h n) (k n) (polePlacedSlice g (δ n) (h n) (k n) p)) c.spatial := by
  let Y:=polarRulerGenerator c.material U
  let s:=fun n=>poleSourceSection (δ n) (h n)
  let o:=fun n=>polePlacedSlice g (δ n) (h n) (k n) p
  let t:=fun n=>polePairedSlice g (δ n) (h n) (k n) (o n)
  have src:=pole_source_section_bounds _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero) δ h pm cap p R
  obtain ⟨K,pk,cmp⟩:=pole_slice_speed_comparison pos g H
  obtain ⟨L,pl,ub⟩:=(proper_velocity_jets isOpen_ball Y _ _ _ 0 (src.positions 0) src.marks src.scales).values
  refine ⟨jets,⟨K*L,mul_nonneg pk.le pl,?_⟩,src.scales,⟨(m/K)^2,sq_pos_of_pos (div_pos pm pk),?_⟩,?_⟩
  · intro n;apply (cmp (pd n) (h n) (k n) p).1.trans
    apply mul_le_mul_of_nonneg_left _ pk.le
    change ‖Y.field ((s n).origin+(s n).scale • (s n).position p)‖≤L
    rw [proper_zoom_velocity];exact ub n p (mem_ball_self pr)
  · intro n x _
    let w:=c.spatial.field (polePlacedSlice g (δ n) (h n) (k n) x)
    have lo : m/K≤‖w‖:=(div_le_iff₀ pk).mpr (by simpa [mul_comm] using ((cap n).1.trans (cmp (pd n) (h n) (k n) x).2))
    have sq:=(sq_le_sq₀ (div_pos pm pk).le (Real.sqrt_nonneg _)).mpr (lo.trans (sup_norm_le_readingLength w))
    have dd : 0≤dot w w:=Finset.sum_nonneg fun i _=>mul_self_nonneg _
    change (m/K)^2≤(Real.sqrt (dot w w))^2 at sq
    rw [Real.sq_sqrt dd] at sq
    have v : (properOrbitReading c.spatial (t n) x).velocity x=w:=by
      rw [proper_reading_velocity];exact congrArg c.spatial.field (pole_paired_restores g (pd n).ne' _ _ _ x)
    change (m/K)^2≤|dot _ _|;rw [v,abs_of_nonneg dd];exact sq
  · obtain ⟨b,pb,lower⟩:=src.density
    refine ⟨b,pb,fun n x hx=>?_⟩
    obtain ⟨u,v⟩:=pole_paired_densities g H (pd n) (h n) (k n) (o n) x
    exact (lower n x hx).trans_eq (congrArg abs (u.trans v.symm))

end
end Ericksen.Plane.Dilation
