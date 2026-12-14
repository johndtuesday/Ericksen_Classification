import Ericksen.AxialFixedRectangle

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Phase Local Frame Cartesian Compatibility

/-- Germ equality expressing independence of the axial label while retaining the radius. -/
def axialIndependentAt {E : Type*} (X : P → E) (y : P) : Prop :=
  ∀ᶠ q in 𝓝 y,X q=X ![q 0,y 1]

theorem box_axial_independence {E : Type*} {X : P → E} {y : P} {ε : ℝ} (hε : 0<ε)
    (eq : ∀ r∈Ioo (y 0-ε) (y 0+ε),∀ j∈Ioo (y 1-ε) (y 1+ε),X ![r,j]=X ![r,y 1]) :
    axialIndependentAt X y := by
  have near (i : Fin 2) : ∀ᶠ q : P in 𝓝 y,q i∈Ioo (y i-ε) (y i+ε) :=
    (continuous_apply i).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [near 0,near 1] with q hr hj
  have pair : (![q 0,q 1] : P)=q := by ext i; fin_cases i <;> rfl
  exact pair ▸ eq _ hr _ hj

/-- Any observable of the radius and the state inherits the same axial independence. -/
theorem axialIndependentAt_read {E Y : Type*} {X : P → E} {y : P} (h : axialIndependentAt X y)
    (read : ℝ → E → Y) : axialIndependentAt (fun q => read (q 0) (X q)) y :=
  h.mono fun q eq => congrArg (read (q 0)) eq

/-- The partial in the axial direction vanishes on a neighborhood where the
scalar observation is a function of radius alone. -/
theorem axialIndependentAt_partial {f : P → ℝ} {y : P} (h : axialIndependentAt f y) :
    ∀ᶠ q in 𝓝 y,partial₂ 1 f q=0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with q eq
  by_cases diff : DifferentiableAt ℝ f q
  · let line : ℝ → P := fun j => ![q 0,j]
    have base : line (q 1)=q := by ext i; fin_cases i <;> rfl
    have dline : HasDerivAt line (basisVector 1) (q 1) := by
      apply hasDerivAt_pi.mpr; intro i; fin_cases i
      · simpa [line,basisVector] using hasDerivAt_const (q 1) (q 0)
      · simpa [line,basisVector] using hasDerivAt_id (q 1)
    have along := (base.symm ▸ diff.hasFDerivAt : HasFDerivAt f (fderiv ℝ f q) (line (q 1))).comp_hasDerivAt (q 1) dline
    have near : (f ∘ line) =ᶠ[𝓝 (q 1)] fun _ => f ![q 0,y 1] :=
      (base ▸ dline.continuousAt.tendsto : Tendsto line (𝓝 (q 1)) (𝓝 q)).eventually eq
    exact along.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq near)
  · exact congrArg (fun L : P →L[ℝ] ℝ => L (basisVector 1)) (fderiv_zero_of_not_differentiableAt diff)

theorem physical_field_contDiff (d : V) (G : ℝ) (i : Fin 2) : ContDiff ℝ 1 (stateField d G i) :=
  contDiff_pi.mpr fun _ => state_polynomial_smooth _

/-- A single axial-fixed actual state admits a joint physical patch, inside
the very same fixed-data locus, that is axially independent as a germ. -/
theorem actual_axial_fixed_patch {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (hz : stateField d G 1 x=0) :
    ∃ (y : P) (X : P → AugmentedIndex → ℝ),0<y 0 ∧ X y=x ∧ axialIndependentAt X y ∧
      ∀ᶠ q in 𝓝 y,X q∈actualLocus d G H k l ∧ ContDiffAt ℝ 2 X q ∧
        ∀ i,fderiv ℝ X q (meridianInputField i q)=stateField d G i (X q) := by
  obtain ⟨y,X,hy,base,patch⟩ := actual_locus_patch pos inj mem
  obtain ⟨ε,p,box⟩ := axial_fixed_rectangle X _ hy (fun i => (physical_field_contDiff d G i).contDiffAt)
    (base ▸ hz) (patch.mono fun _ hq => ⟨hq.2.1.differentiableAt (by norm_num),hq.2.2⟩)
  exact ⟨y,X,hy,base,box_axial_independence p box,patch⟩

end
end Ericksen.Plane.CylinderModes
