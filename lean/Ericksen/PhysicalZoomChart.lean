import Ericksen.DilatedPressure

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Coordinates of a physical point in the common dilation about o. -/
def zoomAt (o : V) (δ : ℝ) (y : V) := δ⁻¹ • (y-o)

theorem zoomAt_undilate (o : V) {δ : ℝ} (nz : δ≠0) (x : V) : zoomAt o δ (undilate o δ x)=x := by
  simp [zoomAt,undilate,smul_smul,nz]

theorem undilate_zoomAt (o : V) {δ : ℝ} (nz : δ≠0) (y : V) : undilate o δ (zoomAt o δ y)=y := by
  simp [zoomAt,undilate,smul_smul,nz]

private lemma un_reg (o : V) (δ : ℝ) : ContDiff ℝ ∞ (undilate o δ) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

private lemma zoom_reg (o : V) (δ : ℝ) : ContDiff ℝ ∞ (zoomAt o δ) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

def zoomMap (f : V → V) (o u : V) (δ : ℝ) := zoomAt u δ ∘ f ∘ undilate o δ

theorem zoomMap_match (f : V → V) (o u : V) {δ : ℝ} (nz : δ≠0) :
    undilate u δ ∘ zoomMap f o u δ=f ∘ undilate o δ :=
  funext fun _ => undilate_zoomAt _ nz _

theorem zoomMap_derivative {f : V → V} (o u : V) {δ : ℝ} (nz : δ≠0) {x : V}
    (df : DifferentiableAt ℝ f (undilate o δ x)) : fderiv ℝ (zoomMap f o u δ) x=fderiv ℝ f (undilate o δ x) := by
  have du : HasFDerivAt (undilate o δ) (δ • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul δ).const_add o
  have dz (y : V) : HasFDerivAt (zoomAt u δ) (δ⁻¹ • ContinuousLinearMap.id ℝ V) y :=
    ((hasFDerivAt_id y).sub_const u).const_smul δ⁻¹
  have d := (dz _).comp x (df.hasFDerivAt.comp x du)
  ext v i
  change (fderiv ℝ (zoomAt u δ ∘ f ∘ undilate o δ) x) v i=_
  rw [d.fderiv]; simp [smul_smul,nz]

/-- The actual two-sided chart in equally dilated coordinates. Its base is
the original marked point expressed in the source zoom. -/
def zoomChart (c : Chart) (o u : V) (δ : ℝ) (nz : δ≠0) : Chart where
  source := undilate o δ ⁻¹' c.source
  target := undilate u δ ⁻¹' c.target
  openSource := c.openSource.preimage (un_reg o δ).continuous
  openTarget := c.openTarget.preimage (un_reg u δ).continuous
  base := ⟨zoomAt o δ c.base.coords⟩
  hasBase := by change undilate o δ (zoomAt o δ c.base.coords)∈c.source; rw [undilate_zoomAt _ nz]; exact c.hasBase
  place X := ⟨zoomMap (placed c) o u δ X.coords⟩
  inverse y := ⟨zoomMap (inverseCoord c) u o δ y.coords⟩
  mapsTo x hx := by change undilate u δ (zoomAt u δ (placed c (undilate o δ x)))∈c.target; rw [undilate_zoomAt _ nz]; exact c.mapsTo _ hx
  inverseMapsTo y hy := by change undilate o δ (zoomAt o δ (inverseCoord c (undilate u δ y)))∈c.source; rw [undilate_zoomAt _ nz]; exact c.inverseMapsTo _ hy
  leftInv x hx := by
    have eq := congrArg Material.coords (c.leftInv _ hx)
    change Material.mk (zoomAt o δ (inverseCoord c (undilate u δ (zoomAt u δ (placed c (undilate o δ x))))))=_
    rw [undilate_zoomAt _ nz,show inverseCoord c (placed c (undilate o δ x))=undilate o δ x from eq,zoomAt_undilate _ nz]
  rightInv x hx := by
    have eq := congrArg Current.coords (c.rightInv _ hx)
    change Current.mk (zoomAt u δ (placed c (undilate o δ (zoomAt o δ (inverseCoord c (undilate u δ x))))))=_
    rw [undilate_zoomAt _ nz,show placed c (inverseCoord c (undilate u δ x))=undilate u δ x from eq,zoomAt_undilate _ nz]
  smooth := (zoom_reg u δ).comp_contDiffOn (c.smooth.comp (un_reg o δ).contDiffOn (fun _ h => h))
  smoothInverse := (zoom_reg o δ).comp_contDiffOn (c.smoothInverse.comp (un_reg u δ).contDiffOn (fun _ h => h))
  oriented x hx := by
    have df : DifferentiableAt ℝ (placed c) (undilate o δ x) :=
      (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
    have eq := zoomMap_derivative o u nz df
    change 0<Matrix.det (fun i j : Fin 3 => fderiv ℝ (zoomMap (placed c) o u δ) x (basisVector j) i)
    rw [eq]; exact c.oriented _ hx

theorem zoomChart_gradient (c : Chart) (o u : V) {δ : ℝ} (nz : δ≠0) {x : V} (hx : undilate o δ x∈c.source) :
    gradient (zoomChart c o u δ nz).place x=gradient c.place (undilate o δ x) := by
  have df : DifferentiableAt ℝ (placed c) (undilate o δ x) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  ext i j; exact congrFun (DFunLike.congr_fun (zoomMap_derivative o u nz df) _) i

theorem zoomChart_spatial (c : Chart) (o u : V) {δ : ℝ} (nz : δ≠0) {y : V} (hy : undilate u δ y∈c.target) :
    spatialB (zoomChart c o u δ nz) y=spatialB c (undilate u δ y) := by
  let w := inverseCoord c (undilate u δ y)
  have eq := undilate_zoomAt o nz w
  have mem : undilate o δ (zoomAt o δ w)∈c.source := eq.symm ▸ c.inverseMapsTo _ hy
  unfold spatialB
  change gradient (zoomChart c o u δ nz).place (zoomAt o δ w)*(gradient (zoomChart c o u δ nz).place (zoomAt o δ w)).transpose=_
  rw [zoomChart_gradient c o u nz mem,eq]; rfl

theorem zoomGenerator_field (s : OrbitSection) (z : V) :
    s.zoomGenerator.field z=s.generator.field (undilate s.origin s.scale z) := by
  simp [OrbitSection.zoomGenerator,Generator.field,undilate,map_add,map_smul]; abel

/-- Physical section matching, unit determinant at the section and local
differential intertwining before dilation construct the required OrbitPlacement. -/
def physicalPlacement {S : Set P} (c : Chart) (s t : OrbitSection) (nz : s.scale≠0) (sc : t.scale=s.scale)
    (inside : ∀ x∈S, undilate s.origin s.scale (s.position x)∈c.source)
    (matched : ∀ x∈S, placed c (undilate s.origin s.scale (s.position x))=undilate t.origin s.scale (t.position x))
    (volume : ∀ x∈S, (gradient c.place (undilate s.origin s.scale (s.position x))).det=1)
    (push : ∀ x∈S, ∀ᶠ y in 𝓝 (undilate s.origin s.scale (s.position x)),
      fderiv ℝ (placed c) y (s.generator.field y)=t.generator.field (placed c y)) : OrbitPlacement S s t where
  chart := zoomChart c s.origin t.origin s.scale nz
  inside := inside
  on_section x hx := by
    change zoomAt t.origin s.scale (placed c (undilate s.origin s.scale (s.position x)))=_
    rw [matched x hx,zoomAt_undilate _ nz]
  volume x hx := by rw [zoomChart_gradient c _ _ nz (inside x hx),volume x hx]
  push x hx := by
    let D := undilate s.origin s.scale
    have pull := (un_reg s.origin s.scale).continuous.continuousAt (x := s.position x)
    filter_upwards [pull.tendsto.eventually ((push x hx).and (c.openSource.mem_nhds (inside x hx)))] with y h
    rw [zoomGenerator_field,zoomGenerator_field,sc]
    change fderiv ℝ (zoomMap (placed c) s.origin t.origin s.scale) y _=
      t.generator.field (undilate t.origin s.scale (zoomAt t.origin s.scale (placed c (D y))))
    rw [undilate_zoomAt _ nz,zoomMap_derivative (f := placed c) s.origin t.origin nz ((c.smooth.contDiffAt (c.openSource.mem_nhds h.2)).differentiableAt (by simp))]
    exact h.1

end
end Ericksen.Phase
