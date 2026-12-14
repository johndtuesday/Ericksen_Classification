import Ericksen.PolarSymbolTangentIdentification
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- For a smooth zoom limit, the two measured symbols make every limiting
principal line angle locally constant on the interior log disk. Only the
archived linear phase estimate and the signed-height hypotheses are used. -/
theorem pole_symbol_limit_stationary {d c q U w S e} (g : DevelopedPolarFamily d c q U w S)
    (H : PoleMatchedDevelopment g) (ctl : PoleLinearControl g e)
    (δ h : ℕ → ℝ) (k : ℕ → ℤ) {b : ℝ} (nb : b≠0)
    (pd : ∀ n,0<δ n) (rate : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 b))
    (sign : ∀ᶠ n in atTop,3/4≤|h n| ∧ 0<Real.cos e*h n) (symb : PoleSymbolLimits g δ h k)
    (L : V → (Fin 3 → V)) (cv : ∀ p : P,Tendsto (fun n => poleZoomStrain g (δ n) (h n) (k n) (sliceMap p)) atTop (𝓝 (L (sliceMap p))))
    (j : Fin 3) (o : P) (inside : o∈poleLogDisk (Real.log (3/2))) :
    fderiv ℝ (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) o=0 := by
  obtain ⟨N,α,β,_,_,na,_,sy⟩:=symb
  let A:=α/b
  let G:=(b/(b^2*A)) • polePackedCof (β • (![N 1 1,-N 0 1,N 0 0]:Sym))
  let M:Mat:=!![G 0,G 1,0;G 1,G 2,0;0,0,A/b^2]
  have eq : (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) =ᶠ[𝓝 o]
      fun _ => poleDyadRatio (principalProjector d M j) := by
    filter_upwards [(pole_log_disk_open_convex _).1.mem_nhds inside] with p hp
    have ident : poleCylTensor (p 1) (Matrix.adjugate (L (sliceMap p)))=M :=
      pole_symbol_identifies_tensor g H ctl δ h k nb na pd rate height sign p hp _ (cv p) (sy p).1 (sy p).2
    have ort : (F3.rotation (p 1)).transpose.transpose*(F3.rotation (p 1)).transpose=1 := by
      simpa using mul_eq_one_comm.mp (F3.rotation_transpose_mul (p 1))
    change poleDyadRatio (principalProjector d (poleCylTensor (p 1) (L (sliceMap p))).adjugate j)=_
    rw [show (poleCylTensor (p 1) (L (sliceMap p))).adjugate=_ from BlockStress.adjugate_conj _ _ ort,←ident];rfl
  rw [eq.fderiv_eq];simp

/-- Every shrinking shell sequence has a subsequence of vanishing angle
differentials under the original phase record. Compactness of the full strain
uses the physical sharp bracket bound. The two measured symbols identify its
limiting cylindrical frame on the same sheets. -/
theorem pole_record_gradient_subsequence {d c q U w S e s τ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s τ B) (j : Fin 3) (hj : j≠i)
    (z : ℕ → poleSide e) (small : Tendsto (fun n => poleSideRadius (z n)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ Tendsto (fun n => poleShellAngleDerivative g j (z (σ n)).val) atTop (𝓝 0) := by
  obtain ⟨f,rep,sharp⟩:=developed_sharp_polar_brackets pos inj g H.source H.target H.ort H.det H.spin H.physical
  have near:=pole_side_toward pole z small
  obtain ⟨σ,t,k,a,ms,ct,wind,symb⟩:=E.shell.symbols (fun n => (z n).val) near
  let δ n:=poleSideRadius (z (σ n))
  let h n:=Real.cos (z (σ n)).val.val.1
  have rate : Tendsto δ atTop (𝓝 0) := small.comp ms.tendsto_atTop
  have ht : Tendsto h atTop (𝓝 (Real.cos e)) := Real.continuous_cos.continuousAt.tendsto.comp (near.comp ms.tendsto_atTop)
  have he : |Real.cos e|=1 := by rcases pole with rfl|rfl <;> simp
  have nz : Real.cos e≠0 := abs_pos.mp (he ▸ zero_lt_one)
  have habs : Tendsto (fun n => |h n|) atTop (𝓝 1) := he ▸ ht.abs
  obtain ⟨J,big⟩:=eventually_atTop.mp (habs.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ)<1)))
  let ψ (n : ℕ) := n+J
  have mψ : StrictMono ψ := fun _ _ ab => Nat.add_lt_add_right ab J
  have sep (n) : 3/4≤|h (ψ n)| := (big _ (Nat.le_add_left J n)).le
  have pd (n) : 0<δ n := Real.sin_pos_of_pos_of_lt_pi (z (σ n)).val.property.1.1 (z (σ n)).val.property.1.2
  obtain ⟨L,φ,an,mφ,jets⟩:=physical_pole_cover_limit pos inj g f rep sharp (1/2) 1 (by norm_num) (by norm_num)
    (δ ∘ ψ) (h ∘ ψ) (k ∘ ψ) (fun n => pd _) (rate.comp mψ.tendsto_atTop)
    (fun n => ⟨(by norm_num : (1:ℝ)/2≤3/4).trans (sep n),Real.abs_cos_le_one _⟩)
  let ι:=ψ ∘ φ
  have mι : StrictMono ι:=mψ.comp mφ
  let σ' := σ ∘ ι
  let r:=δ ∘ ι
  let v:=h ∘ ι
  let K:=k ∘ ι
  have obs : PoleSymbolLimits g r v K := by
    obtain ⟨N,α,β,sy,eig,na,nb,allx⟩:=symb
    exact ⟨N,α,β,sy,eig,na,nb,fun x => ⟨((allx x).1.comp mι.tendsto_atTop),((allx x).2.comp mι.tendsto_atTop)⟩⟩
  have sign : ∀ᶠ n in atTop,3/4≤|v n| ∧ 0<Real.cos e*v n := Eventually.of_forall fun n => ⟨sep _,(z (σ' n)).property⟩
  have vals (x : P) : Tendsto (fun n => poleZoomStrain g (r n) (v n) (K n) (sliceMap x)) atTop (𝓝 (L (sliceMap x))) :=
    (jets {sliceMap x} (isCompact_singleton) []).tendsto_at (mem_singleton _)
  have floor := pole_symbol_limit_stationary g H E.transverse r v K nz (fun n => pd _) (rate.comp mι.tendsto_atTop)
    (ht.comp mι.tendsto_atTop) sign obs L vals j ![0,a] (Real.log_pos (by norm_num))
  exact ⟨σ',ms.comp mι,pole_shell_gradient_of_stationary_limit g pos inj H iso j hj rep z small σ' (ms.comp mι)
    (t ∘ ι) K a (ct.comp mι.tendsto_atTop) (fun n => wind _) L an jets floor⟩

/-- The exact archived hypotheses imply uniform gradient decay on every
selected-side slab bounded away from zero height, with a single cutoff over
all heights, azimuths, and both transverse labels. -/
theorem pole_record_slab_gradient {d c q U w S e s τ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s τ B) : PoleSlabGradientDecay g e i :=
  pole_gradient_cap_to_slab g pos inj H (fun j hj _ pe => pole_gradient_uniform_cap g
    (pole_record_gradient_subsequence g pos inj H pole E iso j hj) pe)

end
end Ericksen.Plane.Dilation
