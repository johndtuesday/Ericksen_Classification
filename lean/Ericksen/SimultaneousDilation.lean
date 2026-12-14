import Ericksen.PhysicalPoleAlternative
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian Matrix

/-- Multiplication by a nonzero Cartesian length scale, as a continuous
linear equivalence. -/
def dilationEquiv {n : ℕ} (s : ℝ) (hs : s≠0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.smulOfUnit (M:=Fin n → ℝ) (Units.mk0 s hs)).toContinuousLinearEquiv

/-- Pulling any scalar reading back by a nonzero dilation multiplies
its directional derivative by the same signed factor. -/
theorem dilation_pull_derivative {n : ℕ} (g : (Fin n → ℝ) → ℝ) (s : ℝ) (hs : s≠0) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y => g (s • y)) x v=s*fderiv ℝ g (s • x) v := by
  let L := dilationEquiv (n:=n) s hs
  change fderiv ℝ (g ∘ L) x v=_
  rw [L.comp_right_fderiv]
  change fderiv ℝ g (s • x) (s • v)=_
  rw [map_smul]; rfl

/-- Simultaneous dilation of the domain and range of a Cartesian map. -/
def dilationConjugate {n j : ℕ} (s : ℝ) (f : (Fin n → ℝ) → Fin j → ℝ) :=
  fun x : Fin n → ℝ => s⁻¹ • f (s • x)

/-- The common source and target scale cancels out of the Cartesian
derivative at the corresponding points. -/
theorem dilation_conjugate_derivative {n j : ℕ} (s : ℝ) (hs : s≠0) (f : (Fin n → ℝ) → Fin j → ℝ)
    (x : Fin n → ℝ) : fderiv ℝ (dilationConjugate s f) x=fderiv ℝ f (s • x) := by
  let L := dilationEquiv (n:=n) s hs
  let H := dilationEquiv (n:=j) s⁻¹ (inv_ne_zero hs)
  change fderiv ℝ (H ∘ (f ∘ L)) x=_
  rw [H.comp_fderiv,L.comp_right_fderiv]
  ext v i
  change (s⁻¹ • fderiv ℝ f (s • x) (s • v)) i=_
  rw [map_smul,inv_smul_smul₀ hs]

/-- Simultaneously rescale the two Cartesian configurations of the
actual chart, including the source and target domains and its inverse. -/
def dilationChart (c : Chart) (s : ℝ) (hs : s≠0) : Chart where
  source := (fun x => s • x) ⁻¹' c.source
  target := (fun x => s • x) ⁻¹' c.target
  openSource := c.openSource.preimage (continuous_const.smul continuous_id)
  openTarget := c.openTarget.preimage (continuous_const.smul continuous_id)
  base := ⟨s⁻¹ • c.base.coords⟩
  hasBase := by change s • s⁻¹ • c.base.coords∈c.source; rw [smul_inv_smul₀ hs]; exact c.hasBase
  place := fun x => ⟨dilationConjugate s (placed c) x.coords⟩
  inverse := fun y => ⟨dilationConjugate s (inverseCoord c) y.coords⟩
  mapsTo := by intro x hx; change s • s⁻¹ • placed c (s • x)∈c.target; rw [smul_inv_smul₀ hs]; exact c.mapsTo _ hx
  inverseMapsTo := by intro y hy; change s • s⁻¹ • inverseCoord c (s • y)∈c.source; rw [smul_inv_smul₀ hs]; exact c.inverseMapsTo _ hy
  leftInv := by
    intro x hx; apply congrArg Material.mk
    change s⁻¹ • inverseCoord c (s • s⁻¹ • placed c (s • x))=x
    rw [smul_inv_smul₀ hs,show inverseCoord c (placed c (s • x))=s • x from congrArg Material.coords (c.leftInv _ hx),inv_smul_smul₀ hs]
  rightInv := by
    intro x hx; apply congrArg Current.mk
    change s⁻¹ • placed c (s • s⁻¹ • inverseCoord c (s • x))=x
    rw [smul_inv_smul₀ hs,show placed c (inverseCoord c (s • x))=s • x from congrArg Current.coords (c.rightInv _ hx),inv_smul_smul₀ hs]
  smooth := (c.smooth.comp (contDiff_const.smul contDiff_id).contDiffOn (fun _ h => h)).const_smul _
  smoothInverse := (c.smoothInverse.comp (contDiff_const.smul contDiff_id).contDiffOn (fun _ h => h)).const_smul _
  oriented := by
    intro x hx
    have same : gradient (fun X => ⟨dilationConjugate s (placed c) X.coords⟩) x=gradient c.place (s • x) := by
      ext i j; exact congrFun (DFunLike.congr_fun (dilation_conjugate_derivative s hs (placed c) x) _) i
    rw [same]; exact c.oriented _ hx

/-- The spatial left Cauchy–Green tensor at the rescaled point is
the original tensor at its corresponding spatial point. -/
theorem dilation_spatial_tensor (c : Chart) (s : ℝ) (hs : s≠0) (y : V) :
    spatialB (dilationChart c s hs) y=spatialB c (s • y) := by
  have grad (x : V) : gradient (dilationChart c s hs).place x=gradient c.place (s • x) := by
    ext i j; exact congrFun (DFunLike.congr_fun (dilation_conjugate_derivative s hs (placed c) x) _) i
  unfold spatialB; dsimp only
  rw [grad]
  have back : s • ((dilationChart c s hs).inverse ⟨y⟩).coords=inverseCoord c (s • y) := smul_inv_smul₀ hs _
  rw [back]; rfl

/-- For every admissible energy the full Cauchy elastic stress pulls
back under simultaneous rescaling. -/
theorem dilation_elastic (c : Chart) (s : ℝ) (hs : s≠0) (W : Pair → ℝ) (y : V) :
    elastic (dilationChart c s hs) W y=elastic c W (s • y) := by
  simp only [elastic,dilation_spatial_tensor]

/-- Simultaneous rescaling preserves the original universal
incompressibility predicate, with the pressure pulled back separately
for each trial energy on its own neighborhood. -/
theorem dilation_incompressible (c : Chart) (inc : incompressible c) (s : ℝ) (hs : s≠0) :
    incompressible (dilationChart c s hs) := by
  let b := dilationChart c s hs
  have act : Continuous (fun x : V => s • x) := continuous_const.smul continuous_id
  obtain ⟨N,opN,xN,subN,eq⟩ := inc.1
  have mark : s • b.base.coords=c.base.coords := smul_inv_smul₀ hs _
  have image : s • (b.place b.base).coords=(c.place c.base).coords := by
    change s • s⁻¹ • placed c (s • s⁻¹ • c.base.coords)=_
    rw [smul_inv_smul₀ hs,smul_inv_smul₀ hs]; rfl
  refine ⟨⟨(fun x => s • x) ⁻¹' N,opN.preimage act,by change s • b.base.coords∈N; rwa [mark],fun _ h => subN h,?_⟩,?_⟩
  · intro x hx
    have grad : gradient b.place x=gradient c.place (s • x) := by
      ext i j; exact congrFun (DFunLike.congr_fun (dilation_conjugate_derivative s hs (placed c) x) _) i
    change (gradient b.place x).det=1
    rw [grad]; exact eq _ hx
  · intro Ω W op hw reg
    rw [dilation_spatial_tensor,image] at hw
    obtain ⟨p,U,opU,mem,sub,law⟩ := inc.2 Ω W op hw reg
    refine ⟨fun y => p (s • y),(fun x => s • x) ⁻¹' U,opU.preimage act,by change s • (b.place b.base).coords∈U; rwa [image],fun _ h => sub h,?_⟩
    intro y hy
    obtain ⟨en,dp,force⟩ := law _ hy
    refine ⟨(dilation_spatial_tensor c s hs y).symm ▸ en,dp.comp y (dilationEquiv s hs).differentiableAt,?_⟩
    intro i
    rw [dilation_pull_derivative p s hs,←force i]
    unfold divergence; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro j _
    have eqf : (fun q => elastic b W q i j)=(fun q => elastic c W (s • q) i j) := funext fun q => congrFun (congrFun (dilation_elastic c s hs W q) i) j
    rw [eqf]; exact dilation_pull_derivative (fun z => elastic c W z i j) s hs y _

end
end Ericksen.Plane
