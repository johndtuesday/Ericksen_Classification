import Ericksen.PolarPairedSectionBounds
import Ericksen.PolarFiniteForcing

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Restrict every fixed spatial derivative bound to a smaller coordinate
patch while preserving the starting index for all orders. -/
theorem pole_restrict_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set P} (sub : A⊆B) {I : Type} {f : I→P→E} {j : ℕ} (h : UniformJets j B f) : UniformJets j A f := by
  induction j generalizing I with
  | zero =>
    obtain ⟨C,pC,bd⟩:=h.values
    exact ⟨fun i x hx=>h.regular i x (sub hx),C,pC,fun i x hx=>bd i x (sub hx)⟩
  | succ j ih =>
    obtain ⟨C,pC,bd⟩:=h.values
    exact ⟨fun i x hx=>h.regular i x (sub hx),⟨C,pC,fun i x hx=>bd i x (sub hx)⟩,(ih h.derivative).bounds⟩

/-- On a fixed slab with positive lower absolute height, every scale
sequence tending to zero and every winding sequence give the finite
physical balances and all fixed raw jets on the whole lifted log disk. -/
theorem pole_slab_finite_patches {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) (pd : ∀ n,0<δ n) (small : Tendsto δ atTop (𝓝 0))
    {m M D : ℝ} (pm : 0<m) (caps : ∀ᶠ n in atTop,m≤|h n| ∧ |h n|≤M ∧ |δ n|≤D) :
    PoleFinitePatches g δ h k := by
  obtain ⟨a,ha,sharp⟩:=developed_sharp_polar_brackets pos inj g H.source H.target H.ort H.det H.spin H.physical
  have ord : m≤M:=by obtain ⟨n,cap⟩:=caps.exists;exact cap.1.trans cap.2.1
  obtain ⟨C,pc,bd⟩:=sharp m M pm ord
  intro p hp
  have pr:=Real.exp_pos (p 0)
  have tiny : Tendsto (fun n=>δ n*Real.exp (p 0)) atTop (𝓝 0):=by simpa using small.mul_const (Real.exp (p 0))
  obtain ⟨J,jJ⟩:=eventually_atTop.mp (caps.and (tiny.eventually (Iio_mem_nhds (lt_min one_pos pm))))
  let δ':=fun n=>δ (n+J);let h':=fun n=>h (n+J);let k':=fun n=>k (n+J)
  have cap (n) := (jJ (n+J) (Nat.le_add_left ..)).1
  have bound (n) : δ' n*‖brackets (a (poleZoomLabel (δ' n) (h' n) (k' n) (sliceMap p))).state‖≤C/Real.exp (p 0):=by
    have b:=bd (δ' n*Real.exp (p 0)) (p 1+(k' n:ℝ)*(2*Real.pi)) (h' n) (mul_pos (pd _) pr)
      (jJ (n+J) (Nat.le_add_left ..)).2.le ⟨(cap n).1,(cap n).2.1⟩
    rw [Real.log_mul (pd _).ne' pr.ne',Real.log_exp] at b
    apply (le_div_iff₀ pr).mpr
    simpa [poleZoomLabel,sliceMap,mul_right_comm] using b
  obtain ⟨R,pR,jets⟩:=pole_image_position_jets pos inj g a ha δ' h' k' (fun _=>pd _) p (div_pos pc pr).le bound
  obtain ⟨r,pr',sub⟩:=Metric.mem_nhds_iff.mp ((pole_log_disk_open_convex _).1.mem_nhds hp)
  let ρ:=min R (r/2)
  have pρ : 0<ρ:=lt_min pR (half_pos pr')
  let o:=fun n=>polePlacedSlice g (δ' n) (h' n) (k' n) p
  let s:=fun n=>poleSourceSection (δ' n) (h' n)
  let t:=fun n=>polePairedSlice g (δ' n) (h' n) (k' n) (o n)
  let Y:=polarRulerGenerator c.material U
  let F:=fun n=>polePairForcing (s n) (t n) Y c.spatial (materialSlopePair (g.frame 0) Y c.spatial) (diagonal d).trace (diagonal d).adjugate.trace
  refine ⟨ρ,pρ,(closedBall_subset_ball ((min_le_right R (r/2)).trans_lt (half_lt_self pr'))).trans sub,J,F,?_,?_⟩
  · intro j
    have bs:=pole_source_section_bounds _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero) δ' h' pm cap p ρ
    have bt:=pole_target_section_bounds pos g H δ' h' k' (fun _=>pd _) pm cap p pρ
      (fun j=>pole_restrict_jets (ball_subset_ball (min_le_left ..)) (jets j))
    have js:=pole_pair_forcing_jets isOpen_ball s t Y c.spatial (materialSlopePair (g.frame 0) Y c.spatial)
      (diagonal d).trace (diagonal d).adjugate.trace bs bt j
    have eq (n) :=pole_paired_symbols g (pd (n+J)) (h' n) (k' n) (o n)
    refine ⟨js.1.congrOn isOpen_ball (fun n x _=>(congrArg (fun f : P→Sym×Sym=>(f x).1) (eq n)).symm),
      js.2.1.congrOn isOpen_ball (fun n x _=>(congrArg (fun f : P→Sym×Sym=>(f x).2) (eq n)).symm),
      js.2.2.1.congrOn isOpen_ball (fun n x _=>congrFun (pole_paired_phase g (pd _) (h' n) (k' n) (o n)).symm x),js.2.2.2⟩
  · intro n x _
    exact pole_physical_finite_equations g H (pd _) (abs_pos.mp (pm.trans_le (cap n).1)) (k' n) (o n) x

/-- At either pole the finite balances already hold on the original
approach sequence, before any reduced-angle or symbol-limit subselection. -/
theorem pole_approach_finite_patches {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) {e : ℝ} (pole : e=0 ∨ e=Real.pi)
    (z : ℕ→shellStrip) (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e)) (k : ℕ→ℤ) :
    PoleFinitePatches g (fun n=>Real.sin (z n).val.1) (fun n=>Real.cos (z n).val.1) k := by
  have sn : Real.sin e=0:=by rcases pole with rfl|rfl <;> simp
  have cs : |Real.cos e|=1:=by rcases pole with rfl|rfl <;> simp
  have small:=Real.continuous_sin.continuousAt.tendsto.comp near
  have height:=(Real.continuous_cos.continuousAt.tendsto.comp near).abs
  rw [sn] at small;rw [cs] at height
  apply pole_slab_finite_patches pos inj g H _ _ k (fun n=>Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2) small (m:=1/2) (M:=1) (D:=1) (by norm_num)
  filter_upwards [height.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))] with n hn
  exact ⟨hn.le,abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩⟩

/-- The Stage 14 finite-subsequence hypothesis follows from the actual
matched development, with the identity refinement for every input sequence. -/
theorem pole_developed_finite_subsequence {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) {e : ℝ} (pole : e=0 ∨ e=Real.pi) :
    PoleFiniteSubsequence g e := by
  intro z θ k a near _ _;dsimp only;intro _;exact ⟨id,strictMono_id,pole_approach_finite_patches pos inj g H pole z near k⟩

end
end Ericksen.Plane.Dilation
