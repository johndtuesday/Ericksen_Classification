import Ericksen.PolarCenteredAngleLimit
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The physical angle differential on the horizontal plane through a shell mark. -/
def poleShellAngleDerivative {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3) (z : shellStrip) :=
  fderiv ℝ (poleFixedAngle g (Real.cos z.val.1) j) ![Real.log (Real.sin z.val.1),z.val.2]

/-- Sequential smallness at genuine physical shell marks suffices for a
uniform cap over all real longitudes. -/
theorem pole_gradient_uniform_cap {d c q U w S e j} (g : DevelopedPolarFamily d c q U w S)
    (seq : ∀ z : ℕ → poleSide e,Tendsto (fun n => poleSideRadius (z n)) atTop (𝓝 0) →
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ Tendsto (fun n => poleShellAngleDerivative g j (z (σ n)).val) atTop (𝓝 0))
    {ε : ℝ} (pe : 0<ε) :
    ∃ r>0,∀ z : poleSide e,poleSideRadius z≤r → ‖poleShellAngleDerivative g j z.val‖≤ε := by
  by_contra fail
  have bad (n : ℕ) : ∃ z : poleSide e,poleSideRadius z≤poleDyadic n ∧ ε<‖poleShellAngleDerivative g j z.val‖ := by
    by_contra! no;exact fail ⟨poleDyadic n,pow_pos (by norm_num) _,no⟩
  choose z rad big using bad
  have small : Tendsto (fun n => poleSideRadius (z n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (Real.sin_pos_of_pos_of_lt_pi (z n).val.property.1.1 (z n).val.property.1.2).le) rad
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
  obtain ⟨σ,_,zero⟩:=seq z small
  have le := ge_of_tendsto' zero.norm (fun n => (big (σ n)).le)
  exact (not_le_of_gt pe) (by simpa using le)

/-- For a given height floor and tolerance, one log-radius cutoff works
for every admissible height, lifted angle, and transverse principal label. -/
def PoleSlabGradientDecay {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (i : Fin 3) : Prop :=
  ∀ m : ℝ,0<m → ∀ ε : ℝ,0<ε → ∃ l₀ : ℝ,∀ h : ℝ,0<Real.cos e*h → m≤|h| →
    ∀ p : P,p 0<l₀ → ∀ j,j≠i → ‖fderiv ℝ (poleFixedAngle g h j) p‖≤ε

/-- The entire signed slab inherits a uniform little-o bound from the shell.
A fixed-time translation transfers the Fréchet derivative without a change of norm. -/
theorem pole_gradient_cap_to_slab {d c q U w S e i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (cap : ∀ j,j≠i → ∀ ε : ℝ,0<ε → ∃ r>0,∀ z : poleSide e,poleSideRadius z≤r →
      ‖poleShellAngleDerivative g j z.val‖≤ε) : PoleSlabGradientDecay g e i := by
  intro m pm ε pe
  have each (j : Fin 3) : ∃ r>0,∀ z : poleSide e,poleSideRadius z≤r → j≠i → ‖poleShellAngleDerivative g j z.val‖≤ε := by
    by_cases ij : j=i
    · exact ⟨1,zero_lt_one,fun _ _ ne => (ne ij).elim⟩
    · obtain ⟨r,pr,h⟩:=cap j ij ε pe;exact ⟨r,pr,fun z hz _ => h z hz⟩
  choose r pr small using each
  let b:=min (r 0) (min (r 1) (r 2))
  have pb : 0<b := lt_min (pr 0) (lt_min (pr 1) (pr 2))
  have lower (j : Fin 3) : b≤r j := by
    fin_cases j
    · exact min_le_left .. 
    · exact (min_le_right ..).trans (min_le_left ..)
    · exact (min_le_right ..).trans (min_le_right ..)
  refine ⟨Real.log (b*m),?_⟩
  intro h side mh p left j hj
  obtain ⟨t,z,mk,rad,bd⟩:=pole_log_shell_representative w e h m side pm mh p
  have rr : poleSideRadius z≤b := rad.le.trans (bd.trans ((div_le_iff₀ pm).mpr ((Real.lt_log_iff_exp_lt (mul_pos pb pm)).mp left).le))
  have coord : p+poleLogShift w t=![Real.log (Real.sin z.val.val.1),z.val.val.2] := by
    ext a;fin_cases a
    · exact congrFun mk 0
    · exact congrFun mk 1
  have height : Real.exp t*h=Real.cos z.val.val.1 := congrFun mk 2
  rw [pole_fixed_angle_translate g pos inj H j h t,fderiv_comp_add_right,coord,height]
  exact small j z (rr.trans (lower j)) hj

/-- A classified spiral at each approaching sequence proves the uniform
first-derivative decay of the physical angle on all separated signed slabs. -/
theorem pole_spiral_slab_gradient {d c q U w S e s δ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (iso : PoleIsolatedLabel g e i s δ B) {f : V → BasedFrame (fun j => (d j)⁻¹)}
    (rep : ∀ x,(f x).chart=reciprocalChart (g.frame x).chart ∧ (f x).point=tubeLogPosition x)
    (spirals : ∀ z : ℕ → shellStrip,Tendsto (fun n => (z n).val.1) atTop (𝓝 e) → UnitPoleSpiral g f z) :
    PoleSlabGradientDecay g e i := by
  apply pole_gradient_cap_to_slab g pos inj H
  intro j hj ε pe
  exact pole_gradient_uniform_cap g (fun z small => pole_spiral_shell_angle_subsequence g pos inj H iso j hj rep z small
    (spirals _ (pole_side_toward pole z small))) pe

/-- The signed unit-height specialization has exactly the uniform gradient
conclusion used on p. 170, at either genuine pole. -/
theorem pole_gradient_signed_unit {d c q U w S e i} (g : DevelopedPolarFamily d c q U w S)
    (pole : e=0 ∨ e=Real.pi) (decay : PoleSlabGradientDecay g e i)
    (ε : ℝ) (pe : 0<ε) : ∃ l₀ : ℝ,∀ p : P,p 0<l₀ → ∀ j,j≠i → ‖fderiv ℝ (poleFixedAngle g (Real.cos e) j) p‖≤ε := by
  obtain ⟨l,h⟩:=decay 1 zero_lt_one ε pe
  refine ⟨l,h _ ?_ ?_⟩ <;> rcases pole with rfl|rfl <;> simp
end
end Ericksen.Plane.Dilation
