import Ericksen.PolarDevelopedSymbolLimits
import Ericksen.PolarTubeAmplitudeRate

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Raw finite balance hypotheses for the actual measured symbols and phase.
The local sources must have all fixed orders bounded and the raw residuals
must equal the physical radius times those sources. Each patch may choose
its own tail. There are no limit or normalized phase assumptions. -/
def PoleFinitePatches {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (δ h : ℕ→ℝ) (k : ℕ→ℤ) : Prop :=
  let disk:=poleLogDisk (Real.log (3/2))
  ∀ p∈disk,∃ R>0,closedBall p R⊆disk ∧ ∃ (J : ℕ) (F : ℕ→P→Sym),
    let B:=ball p R
    let b:=fun n=>poleDevelopedPhase g (δ (n+J)) (h (n+J)) (k (n+J))
    let a:=fun n x=>(poleZoomSymbols g (δ (n+J)) (h (n+J)) (k (n+J)) x).1
    let c:=fun n x=>(poleZoomSymbols g (δ (n+J)) (h (n+J)) (k (n+J)) x).2
    (∀ j,UniformJets j B a ∧ UniformJets j B c ∧ UniformJets j B b ∧ UniformJets j B F) ∧
    ∀ n x,x∈B → curl (phaseJac (b n) x)=δ (n+J)*F n x 0 ∧
      fluxDiv (a n) (b n) x=δ (n+J)*F n x 1 ∧ fluxDiv (c n) (b n) x=δ (n+J)*F n x 2

/-- Geometric finite-balance obligation isolated after the spiral symbols
have been computed. A further strictly increasing subsequence is allowed.
The reduced angles must converge and record the original longitudes exactly. -/
def PoleFiniteSubsequence {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) : Prop :=
  ∀ (z : ℕ→shellStrip) (θ : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ),
    Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) → Tendsto θ atTop (𝓝 a) →
    (∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z n).val.2) →
    let δ:=fun n=>Real.sin (z n).val.1
    let h:=fun n=>Real.cos (z n).val.1
    PoleSymbolLimits g δ h k → ∃ φ : ℕ→ℕ,StrictMono φ ∧ PoleFinitePatches g (δ ∘ φ) (h ∘ φ) (k ∘ φ)

/-- A refinement carrying the finite physical equations suffices for the
raw cover in the linear contradiction. Both limiting symbols are already
derived on the preceding subsequence. -/
theorem pole_balance_limit_of_spiral {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (e : ℝ) (pole : e=0 ∨ e=Real.pi) (z : ℕ→shellStrip) (near : Tendsto (fun n=>(z n).val.1) atTop (𝓝 e))
    {h} (spiral : UnitPoleSpiral g h z) (finite : PoleFiniteSubsequence g e) : PoleBalanceLimit g z := by
  obtain ⟨σ,θ,k,a,ms,ct,wind,lim⟩:=pole_spiral_symbol_subsequence g sc cd ort det spin phys pole z near spiral
  obtain ⟨φ,mφ,patch⟩:=finite (z ∘ σ) θ k a (near.comp ms.tendsto_atTop) ct wind lim
  obtain ⟨N,α,β,sym,eig,pα,pβ,allx⟩:=lim
  refine ⟨σ ∘ φ,θ ∘ φ,k ∘ φ,a,N,α,β,ms.comp mφ,ct.comp mφ.tendsto_atTop,fun n=>wind _,sym,eig,pα,pβ,?_⟩
  intro p hp
  obtain ⟨R,pr,inside,J,F,jets,law⟩:=patch p hp
  refine ⟨R,pr,inside,J,_,_,F,jets,?_,?_,law⟩
  · exact fun x _=>((allx x).1.comp mφ.tendsto_atTop).comp (tendsto_add_atTop_nat J)
  · exact fun x _=>((allx x).2.comp mφ.tendsto_atTop).comp (tendsto_add_atTop_nat J)

/-- On a hemisphere all actual labels of positive radius satisfy the same
pointwise linear bound as a bounded physical shell envelope. -/
theorem pole_shell_linear_values {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) {C B : ℝ}
    (bound : ∀ w : poleSide e,poleSideReading g w≤B)
    (rate : ∀ t∈Ioc (0:ℝ) 1,poleEnvelope (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) t≤C*t) :
    ∀ z : poleSide e,poleSideReading g z≤C*poleSideRadius z := by
  intro z
  have p : 0<poleSideRadius z:=Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have cap : poleSideRadius z≤1:=Real.sin_le_one _
  have laws:=pole_envelope_laws (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) (fun w _ _=>bound w)
  exact ((laws.2 _ cap).2.1 z p le_rfl).trans (rate _ ⟨p,cap⟩)

end
end Ericksen.Plane.Dilation
