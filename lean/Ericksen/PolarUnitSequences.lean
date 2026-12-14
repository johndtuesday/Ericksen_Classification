import Ericksen.UnitSectionCoordinates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Split a real longitude into a representative in one bounded interval and
an integer winding, with an exact identity in the unwrapped label. -/
theorem pole_longitude_representative (s : ℝ) :
    ∃ (t : ℝ) (k : ℤ), t∈Ico 0 (2*Real.pi) ∧ t+(k:ℝ)*(2*Real.pi)=s := by
  let P:=2*Real.pi
  have pp : 0<P:=by dsimp [P];positivity
  let k : ℤ:=⌊s/P⌋
  have lo : (k:ℝ)*P≤s:=(le_div_iff₀ pp).mp (Int.floor_le _)
  have hi : s<((k:ℝ)+1)*P:=(div_lt_iff₀ pp).mp (Int.lt_floor_add_one _)
  refine ⟨s-(k:ℝ)*P,k,⟨sub_nonneg.mpr lo,?_⟩,sub_add_cancel ..⟩
  change s-(k:ℝ)*P<P;linarith

/-- Any sequence approaching a specified pole has positive shrinking physical
radii on a fixed axial slab after subselection. Reduced longitudes converge,
and every integer winding is recorded in the equality of real labels. -/
theorem pole_unit_subsequence (z : ℕ→shellStrip) (e : ℝ) (pole : e=0 ∨ e=Real.pi)
    (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e)) :
    ∃ (σ : ℕ→ℕ) (t : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),StrictMono σ ∧ a∈Icc 0 (2*Real.pi) ∧
      Tendsto t atTop (𝓝 a) ∧ Tendsto (fun n=>Real.sin (z (σ n)).val.1) atTop (𝓝 0) ∧
      ∀ n, t n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.2 ∧
        0<Real.sin (z (σ n)).val.1 ∧ Real.sin (z (σ n)).val.1≤min 1 (1/2:ℝ) ∧
        |Real.cos (z (σ n)).val.1|∈Icc (1/2:ℝ) 1 ∧ |(z (σ n)).val.1-e|≤Real.pi/2 := by
  have sn : Real.sin e=0:=by rcases pole with rfl|rfl <;> simp
  have cs : |Real.cos e|=1:=by rcases pole with rfl|rfl <;> simp
  have small:=Real.continuous_sin.continuousAt.tendsto.comp near
  have height:=(Real.continuous_cos.continuousAt.tendsto.comp near).abs
  rw [sn] at small;rw [cs] at height
  have ae : Tendsto (fun n=>|(z n).val.1-e|) atTop (𝓝 0):=by simpa using (near.sub_const e).abs
  have good : ∀ᶠ n in atTop,Real.sin (z n).val.1≤(1/2:ℝ) ∧ 1/2≤|Real.cos (z n).val.1| ∧ |(z n).val.1-e|≤Real.pi/2:=by
    filter_upwards [small.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),height.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),ae.eventually (Iio_mem_nhds (half_pos Real.pi_pos))] with n h j v
    exact ⟨h.le,j.le,v.le⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp good
  choose t k bounds using fun n=>pole_longitude_representative (z (n+N)).val.2
  obtain ⟨a,ha,φ,hφ,cv⟩:=isCompact_Icc.tendsto_subseq (x:=t) fun n=>Ico_subset_Icc_self (bounds n).1
  let σ:=fun n=>φ n+N
  have mono : StrictMono σ:=fun _ _ h=>Nat.add_lt_add_right (hφ h) N
  refine ⟨σ,t ∘ φ,k ∘ φ,a,mono,ha,cv,small.comp mono.tendsto_atTop,?_⟩
  intro n;obtain ⟨rad,hi,cl⟩:=hN (σ n) (Nat.le_add_left ..)
  exact ⟨(bounds _).2,Real.sin_pos_of_pos_of_lt_pi (z _).property.1.1 (z _).property.1.2,le_min (rad.trans (by norm_num)) rad,⟨hi,abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩⟩,cl⟩

/-- At the moving mark the zoom label is the exact unit section, including the recorded deck transformation. -/
theorem pole_zoom_unit_label (z : shellStrip) (t : ℝ) (k : ℤ) (read : t+(k:ℝ)*(2*Real.pi)=z.val.2) :
    poleZoomLabel (Real.sin z.val.1) (Real.cos z.val.1) k ![0,t,0]=poleUnitLabel z := by
  simp [poleZoomLabel,poleUnitLabel,read]

end
end Ericksen.Plane.Dilation
