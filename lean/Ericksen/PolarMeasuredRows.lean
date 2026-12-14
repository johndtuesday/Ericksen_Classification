import Ericksen.PolarAmplitudeComparison

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On a fixed planar patch the unnormalized connection, two density-weighted
symbols and signed forcing have uniform spatial jets. The two equations use
full flux divergence, including the derivative of the symbol. -/
structure PolarRawRows (U : Set P) (b : ℕ→P→P) (a c F : ℕ→P→Sym) (ε : ℕ→ℝ)
    (a₀ c₀ : Sym) : Prop where
  jets : ∀ k,UniformJets k U a ∧ UniformJets k U c ∧ UniformJets k U b ∧ UniformJets k U F
  firstLimit : ∀ x∈U,Tendsto (fun n=>a n x) atTop (𝓝 a₀)
  secondLimit : ∀ x∈U,Tendsto (fun n=>c n x) atTop (𝓝 c₀)
  equations : ∀ n x,x∈U → curl (phaseJac (b n) x)=ε n*F n x 0 ∧
    fluxDiv (a n) (b n) x=ε n*F n x 1 ∧ fluxDiv (c n) (b n) x=ε n*F n x 2

/-- A cofinal choice of indices preserves both physical flux equations and
all fixed orders of the unnormalized coefficient bounds. -/
theorem polar_rows_reindex {U b a c F ε a₀ c₀} (rows : PolarRawRows U b a c F ε a₀ c₀)
    (σ : ℕ→ℕ) (late : Tendsto σ atTop atTop) :
    PolarRawRows U (b ∘ σ) (a ∘ σ) (c ∘ σ) (F ∘ σ) (ε ∘ σ) a₀ c₀ :=
  ⟨fun k=>⟨((rows.jets k).1.reindex σ),((rows.jets k).2.1.reindex σ),
    ((rows.jets k).2.2.1.reindex σ),((rows.jets k).2.2.2.reindex σ)⟩,
    fun x hx=>(rows.firstLimit x hx).comp late,fun x hx=>(rows.secondLimit x hx).comp late,
    fun n=>rows.equations (σ n)⟩

/-- For a bounded physical-amplitude normalization, two independent regular
limiting symbols and bounded scale divided by amplitude give every fixed
normalized jet on a common tail. No derivative of the normalized form is an input. -/
theorem polar_amplitude_jets {p : P} {R : ℝ} (pr : 0<R) {b a c F ε a₀ c₀}
    (rows : PolarRawRows (ball p R) b a c F ε a₀ c₀) (A : ℕ→ℝ) (pa : ∀ n,0<A n)
    (pe : ∀ n,0<ε n) (scale : BddAbove (range (fun n=>ε n/A n)))
    (nd : normal a₀ c₀≠0) (det : discr (normal a₀ c₀)≠0)
    (val : UniformValues (ball p R) (fun n x=>(A n)⁻¹ • b n x)) :
    ∃ N : ℕ,∀ k,UniformJets k (ball p R) (fun n x=>(A (n+N))⁻¹ • b (n+N) x) := by
  obtain ⟨e,d,he,hd,tail⟩:=proper_normal_margins (rows.jets 1).1 (rows.jets 1).2.1 rows.firstLimit rows.secondLimit nd det
  obtain ⟨N,margin⟩:=eventually_atTop.mp tail
  let σ:=fun n : ℕ=>n+N
  have late : Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have shifted:=polar_rows_reindex rows σ late
  let η:=fun n=>‖b (σ n) p‖+|freePart (a (σ n) p) (c (σ n) p) (phaseJac (b (σ n)) p)|+ε (σ n)
  have hp : p∈ball p R:=mem_ball_self pr
  have reg n:=((rows.jets 1).2.2.1.regular (σ n) p hp).differentiableAt le_rfl
  have aug : ∀ k,UniformJets k (ball p R) (fun n x=>(η n)⁻¹ • b (σ n) x):=by
    apply proper_measured_free_bound pr (a ∘ σ) (c ∘ σ) (b ∘ σ) (F ∘ σ) (ε ∘ σ) (fun n=>pe _) shifted.jets
    · exact ⟨e,he,fun n z hz=>(margin _ (Nat.le_add_left N n) z hz).1⟩
    · exact ⟨d,hd,fun n z hz=>(margin _ (Nat.le_add_left N n) z hz).2⟩
    · exact shifted.equations
  have pη (n) : 0<η n:=by dsimp [η];exact add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (abs_nonneg _)) (pe _)
  have sb : BddAbove (range (fun n=>ε (σ n)/A (σ n))):=scale.mono (by rintro _ ⟨n,rfl⟩;exact mem_range_self (σ n))
  have bdd:=phase_amplitude_comparison pr (b ∘ σ) _ _ a₀ c₀ (ε ∘ σ) (A ∘ σ) η (fun n=>pa _) pη
    (fun _=>rfl) reg (fun n=>(pe _).le) sb
    (shifted.firstLimit _ hp) (shifted.secondLimit _ hp) nd (by
      obtain ⟨C,hC,bd⟩:=val;exact ⟨C,hC,fun n=>bd (σ n)⟩) (aug 3)
  obtain ⟨C,hC⟩:=bdd
  refine ⟨N,fun k=>UniformJets.pi isOpen_ball (fun i=>?_)⟩
  have factor : UniformJets k (ball p R) (fun n _=>η n/A (σ n)):=by
    apply UniformJets.param
    exact ⟨max C 0,le_max_right ..,fun n=>by rw [Real.norm_eq_abs,abs_of_pos (div_pos (pη _) (pa _))]
                                             exact (hC (mem_range_self n)).trans (le_max_left ..)⟩
  apply (factor.mul isOpen_ball ((aug k).map isOpen_ball (ContinuousLinearMap.proj (R:=ℝ) i))).congrOn isOpen_ball
  intro n x _
  change η n/A (σ n)*((η n)⁻¹*b (σ n) x i)=(A (σ n))⁻¹*b (σ n) x i
  field_simp [(pη n).ne',(pa (σ n)).ne'];ring

end
end Ericksen.Plane.Dilation
