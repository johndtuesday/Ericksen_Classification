import Ericksen.AffineGerm

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility Matrix
open scoped ContDiff

abbrev cartesianCoords (a : Fin 3) (z : V) := z a
abbrev materialCoords (c : Chart) (a : Fin 3) (z : V) := inverseCoord c z a

private lemma cart_velocity (e : Fin 3 → V → V) (i a : Fin 3) :
    velocity e cartesianCoords i a = fun z => e i z a := by
  funext z
  change fderiv ℝ (ContinuousLinearMap.proj a : V →L[ℝ] ℝ) z (e i z) = _
  rw [(ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.fderiv]
  rfl

/-- In a constant orthogonal Cartesian ruler the Koszul coefficients are the
actual Cartesian derivatives of the basis vectors. -/
theorem cartesian_connection {P : Set V} (op : IsOpen P) (e : Fin 3 → V → V)
    (x : V → Vec 9) (d : Vec 3) (units : ∀ i, d i ≠ 0)
    (he : ∀ z ∈ P, ∀ i, ContDiffAt ℝ ∞ (e i) z)
    (hb : ∀ z ∈ P, ∀ i j, bracket (e i) (e j) z = ∑ k, coeff (x z) i j k • e k z)
    (gramC : ∀ z ∈ P, gram (fun i => e i z) d) : frameConnection P e x d := by
  let cur := of_development op e x cartesianCoords d units he
    (fun _ _ b => (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt) hb
    (fun z hz => by simpa only [cart_velocity] using gramC z hz)
  intro z hz i j
  funext a
  have eq := DFunLike.congr_fun (((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.comp z
    ((he z hz j).differentiableAt (by simp)).hasFDerivAt).fderiv) (e i z)
  have cn := cur.connection z hz i j a
  simp only [cur,of_development,cart_velocity,along] at cn
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq.symm.trans cn

/-- One affine field in the current Cartesian chart generates the prescribed motion
in both Euclidean developments on a single open neighborhood. The material displacement
is the derivative of the actual inverse chart applied to that same field. -/
def commonMotion (c : Chart) (d : Vec 3) (e : Fin 3 → V → V) (y v : V) (γ : ℝ) : Prop :=
  ∃ A : V →L[ℝ] V, ∃ b : V, affineField A b y = v ∧ near c.target y (fun z =>
    (∀ i, bracket (e i) (affineField A b) z = γ • e i z) ∧
    rulerRate e cartesianCoords (affineField A b) γ d z ∧
    rulerRate e (materialCoords c) (affineField A b) γ (fun _ => 1) z)

/-- Cartesian physical velocity corresponding to the first three entries of a kernel tuple. -/
def spatialPart (e : Fin 3 → V → V) (y : V) (u : Vec 4) : V := ∑ a : Fin 3, u a.castSucc • e a y

private theorem restricted {P O : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}
    (h : SmoothSystem P e x d) (op : IsOpen O) (sub : O ⊆ P) : SmoothSystem O e x d :=
  ⟨op,h.spec,fun z hz => h.hx z (sub hz),fun z hz => h.he z (sub hz),
    fun z hz => h.hb z (sub hz),fun z hz => h.raw z (sub hz)⟩

/-- Realize a specified kernel tuple in the supplied ordered frame on its actual patch. -/
theorem realize_frame_kernel {P : Set V} (c : Chart) (d : Vec 3) (e : Fin 3 → V → V)
    (h : SmoothSystem P e (measured e d) d) (cn : frameConnection P e (measured e d) d)
    (sub : P ⊆ c.target) (units : ∀ i, d i ≠ 0)
    (gc : ∀ z ∈ P, gram (fun i => e i z) d)
    (gm : ∀ z ∈ P, gram (fun i a => velocity e (materialCoords c) i a z) (fun _ => 1))
    {y : V} (hy : y ∈ P) (u : Vec 4) (ker : motionColumns d (state17 e (measured e d) y) u = 0) :
    commonMotion c d e y (spatialPart e y u) (u 3) := by
  have rep := variation_columns h hy (fun _ a => u a.castSucc) (u 3)
  have sn : Fin.snoc (fun a : Fin 3 => u a.castSucc) (u 3) = u := Fin.snoc_init_self u
  rw [sn,ker] at rep
  obtain ⟨A,b,base,eq⟩ := prescribed_affine_motion h cn gc units hy (spatialPart e y u) (u 3) rep
  refine ⟨A,b,base,BlockStress.near_of_eventually c.openTarget (sub hy) ?_⟩
  filter_upwards [eq] with z hz
  have he (i) := (h.he z hz.1 i).differentiableAt (by simp)
  have dy := (affineField_hasFDerivAt A b z).differentiableAt
  have metricC : ∀ᶠ q in 𝓝 z, gram (fun i a => velocity e cartesianCoords i a q) d := by
    filter_upwards [h.op.mem_nhds hz.1] with q hq using by simpa only [cart_velocity] using gc q hq
  have metricM : ∀ᶠ q in 𝓝 z, gram (fun i a => velocity e (materialCoords c) i a q) (fun _ => 1) :=
    Filter.mem_of_superset (h.op.mem_nhds hz.1) gm
  refine ⟨hz.2.2,development_rate e _ _ _ _ z he (fun a =>
    (ContinuousLinearMap.proj a : V →L[ℝ] ℝ).contDiff.contDiffAt) dy metricC hz.2.2,?_⟩
  apply development_rate e _ _ _ _ z he _ dy metricM hz.2.2
  intro a
  have sm := c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hz.1))
  exact ((ContinuousLinearMap.proj a : V →L[ℝ] ℝ).contDiff.contDiffAt.comp z sm).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

/-- On the original fixed-spectrum chart, every specified kernel tuple extends
to a common similarity with its original velocity and rate, including at a singular
image point. No dimension assumption is used for this extension. -/
theorem actual_prescribed_similarity (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose*U z=1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧
      let e := eigenFrame d U
      let s := state17 e (measured e d) z
      (∀ u : Vec 4, motionColumns d s u = 0 → commonMotion c d e z (spatialPart e z u) (u 3)) ∧
      (DimensionBound d → ∃ u : Vec 4, u ≠ 0 ∧ motionColumns d s u = 0) ∧
      (∀ u : Vec 4, s ≠ 0 → u ≠ 0 → motionColumns d s u = 0 → spatialPart e z u ≠ 0) := by
  obtain ⟨U,hu⟩ := oriented_eigenframe c d distinct fixed
  obtain ⟨P,base,sub,h⟩ := chart_smooth_system c inc d positive distinct U (hu.mono fun _ hh => hh.2)
  obtain ⟨O,op,bo,_,ort⟩ := BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) hu
  let K := P ∩ O
  let e := eigenFrame d U
  have sys : SmoothSystem K e (measured e d) d := restricted h (h.op.inter op) inter_subset_left
  have units (i) := (positive i).ne'
  have grams (y) (hy : y ∈ K) := chart_grams c d positive U (sub hy.1) (ort y hy.2).2.1 (ort y hy.2).2.2.1
  have hb (y) (hy : y ∈ K) := measured_brackets e d units y (grams y hy).1
  have conn := cartesian_connection sys.op e (measured e d) d units sys.he hb (fun y hy => (grams y hy).1)
  refine ⟨U,K,sys.op,⟨base,bo⟩,fun _ hk => sub hk.1,?_⟩
  intro z hz
  have o := ort z hz.2
  refine ⟨o.1,o.2.1,o.2.2.1,o.2.2.2,?_,fun bound => kernel_at d bound sys hz,?_⟩
  · exact realize_frame_kernel c d e sys conn (fun _ hk => sub hk.1) units
      (fun y hy => (grams y hy).1) (fun y hy => (grams y hy).2) hz
  · intro u nv nz ker
    exact kernel_velocity_ne_zero d _ nv _ (grams z hz).1 units u nz ker

/-- The fixed-spectrum dimension input produces one common local Euclidean
similarity at every nonvertex point of the actual patch, with nonzero base velocity. -/
theorem actual_common_similarity (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) (bound : DimensionBound d) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose*U z=1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧
      let e := eigenFrame d U
      state17 e (measured e d) z ≠ 0 → ∃ v : V, v ≠ 0 ∧ ∃ γ : ℝ, commonMotion c d e z v γ := by
  obtain ⟨U,N,op,base,sub,all⟩ := actual_prescribed_similarity c inc d positive distinct fixed
  refine ⟨U,N,op,base,sub,?_⟩
  intro z hz
  obtain ⟨ori,orth,diag,sm,transport,rank,moving⟩ := all z hz
  refine ⟨ori,orth,diag,sm,?_⟩
  dsimp only
  intro nv
  obtain ⟨u,nz,ker⟩ := rank bound
  exact ⟨_,moving u nv nz ker,u 3,transport u ker⟩

end
end Ericksen.Frame
