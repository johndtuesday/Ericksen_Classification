import Ericksen.PolarShellDerivative

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- On each approach to this pole, one subsequence retains the winding
and has every fixed radius-normalized Cartesian jet on each lifted disk
patch. Both the patch and its tail can depend on the lifted center. -/
def PoleAnnularControl {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e : ℝ) : Prop :=
  ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) →
  ∃ (σ : ℕ→ℕ) (θ : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),StrictMono σ ∧ Tendsto θ atTop (𝓝 a) ∧
    (∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.2) ∧
    ∀ p∈poleLogDisk (Real.log (3/2)),∃ R>0,closedBall p R⊆poleLogDisk (Real.log (3/2)) ∧
      ∃ J : ℕ,∀ j,UniformJets j (ball p R) (fun n x=>
        let v:=z (σ (n+J))
        (Real.sin v.val.1)⁻¹ • poleDevelopedCartesian g (poleZoomLabel (Real.sin v.val.1) (Real.cos v.val.1) (k (n+J)) (sliceMap x)))

/-- The finite physical equations and classified end imply annular control
for the actual Cartesian components, on the same end as the linear estimate. -/
theorem pole_end_annular_control {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) {e : ℝ}
    (pole : e=0 ∨ e=Real.pi) (endctl : PoleEndPhaseControl g e) : PoleAnnularControl g e := by
  intro z near;obtain ⟨σ,θ,k,a,mono,ct,wind,lim⟩:=endctl.symbols z near
  have near':=near.comp mono.tendsto_atTop
  have finite:=pole_approach_finite_patches pos inj g H pole (z ∘ σ) near' k
  have linear:=endctl.linear_of_balances (pole_developed_finite_subsequence pos inj g H pole)
  refine ⟨σ,θ,k,a,mono,ct,wind,?_⟩;intro p hp
  obtain ⟨R,pr,sub,J,jets⟩:=pole_annular_phase_jets g pole linear (z ∘ σ) near' k finite lim p hp
  exact ⟨R,pr,sub,J,fun j=>pole_cartesian_annular_jets g (fun n=>Real.sin (z (σ n)).val.1)
    (fun n=>Real.cos (z (σ n)).val.1) k p R J j (jets j)⟩

/-- A single cap and bound for the first physical horizontal derivative at
every lifted unit-shell mark, with differentiability explicitly asserted. -/
def PoleHorizontalDerivativeControl {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e : ℝ) : Prop :=
  ∃ s>0,∃ B : ℝ,0≤B ∧ ∀ v : poleSide e,poleSideRadius v≤s →
    DifferentiableAt ℝ (poleHorizontalPhase (placed (g.frame (poleUnitLabel v.val)).chart)
      (polarRulerGenerator c.material U) c.spatial (Real.cos v.val.val.1)) (poleShellPlanarPoint v.val) ∧
    ‖poleShellPhaseJac g v.val‖≤B

/-- At every actual polar mark the horizontal derivative is uniformly
bounded near the end, including along arbitrary winding sequences. The
pointwise derivative exists as the derivative of the true Cartesian chart. -/
theorem pole_end_physical_derivative {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) {e : ℝ} (pole : e=0 ∨ e=Real.pi) (jet : PoleAnnularControl g e) :
    PoleHorizontalDerivativeControl g e := by
  by_contra fail
  have bad (n : ℕ) : ∃ v : poleSide e,poleSideRadius v≤poleDyadic n ∧
      ¬(DifferentiableAt ℝ (poleHorizontalPhase (placed (g.frame (poleUnitLabel v.val)).chart)
        (polarRulerGenerator c.material U) c.spatial (Real.cos v.val.val.1)) (poleShellPlanarPoint v.val) ∧
        ‖poleShellPhaseJac g v.val‖≤n):=by
    by_contra! no;apply fail
    exact ⟨poleDyadic n,pow_pos (by norm_num) _,n,Nat.cast_nonneg _,no⟩
  choose v rad large using bad
  let z:=fun n=>(v n).val
  have small : Tendsto (fun n=>poleSideRadius (v n)) atTop (𝓝 0):=squeeze_zero
    (fun n=>(Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2).le) rad
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
  have near:=pole_side_toward pole v small
  obtain ⟨σ,θ,k,a,mono,ct,wind,full⟩:=jet z near
  let p : P:=![0,a]
  have hp : p∈poleLogDisk (Real.log (3/2)):=Real.log_pos (by norm_num)
  obtain ⟨R,pr,_,J,jets⟩:=full p hp
  obtain ⟨B,pB,bd⟩:=(jets 1).derivative.values
  let f:=fun n x=>(Real.sin (z (σ (n+J))).val.1)⁻¹ • poleDevelopedCartesian g
    (poleZoomLabel (Real.sin (z (σ (n+J))).val.1) (Real.cos (z (σ (n+J))).val.1) (k (n+J)) (sliceMap x))
  have bound (n x) (hx : x∈ball p R) : ‖fderiv ℝ (f n) x‖≤B:=by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm pB
    intro u hu;exact bd (n,⟨u,hu.le⟩) x hx
  have loc : Tendsto (fun n=>(![0,θ (n+J)]:P)) atTop (𝓝 p):=by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · exact tendsto_const_nhds
    · exact ct.comp (tendsto_add_atTop_nat J)
  obtain ⟨N,high⟩:=exists_nat_gt (4*B)
  obtain ⟨n,inside,late⟩:=((loc.eventually (ball_mem_nhds p pr)).and (eventually_ge_atTop N)).exists
  let j:=n+J
  have height : Real.cos (z (σ j)).val.1≠0:=by
    have h:=(v (σ j)).property
    exact fun x=>by change 0<Real.cos e*Real.cos (z (σ j)).val.1 at h;rw [x,mul_zero] at h;exact h.false
  obtain ⟨df,le⟩:=pole_shell_jacobian_bound g H (z (σ j)) (θ j) (k j) (wind j) height B (bound n _ inside)
  have hi : N≤σ j:=late.trans ((Nat.le_add_right n J).trans (mono.id_le j))
  exact large (σ j) ⟨df,le.trans (high.le.trans (by exact_mod_cast hi))⟩

end
end Ericksen.Plane.Dilation
