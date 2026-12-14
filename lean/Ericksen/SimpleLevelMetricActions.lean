import Ericksen.PhysicalSpectralLines
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The inverse ruler and the measured orthogonal projector entries on a physical
spectral patch. The pointwise orthonormal frames need no regularity or sign choice. -/
def spectralInverseRuler (c : Chart) (u : V → ℝ) (d : Fin 3 → ℝ → ℝ)
    (P : Fin 3 → V → Mat) (z : V) : Prop :=
  z ∈ c.target ∧ (∀ i j k, ContDiffAt ℝ ∞ (fun x => P i x j k) z) ∧
  ∀ᶠ x in 𝓝 z, (∃ e : Fin 3 → V, gram e (fun _ => 1) ∧ ∀ i, P i x = axialTensor 0 1 (e i)) ∧
    pullMetric (inverseCoord c) x = ∑ i, (d i (u x))⁻¹ • P i x

/-- Congruence of both tangent projectors and equality of the invariant imply
congruence of the entire inverse ruler. The normal projector follows by completeness. -/
theorem inverse_ruler_from_tangent_actions {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V} {G : Motion → Prop}
    (patch : simpleNormalSpectralBalance u d P p q z) (physical : spectralInverseRuler c u d P z)
    (actions : ∀ (i : Fin 3), i ≠ 0 → ∀ (m : V → V), ContDiffAt ℝ ∞ m z →
      (∀ᶠ x in 𝓝 z, P i x = axialTensor 0 1 (m x) ∧ dot (m x) (m x) = 1 ∧
        dot (m x) (increasingLevelNormal u x) = 0) →
      ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, G φ →
        ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x ∧ m (φ.act x) = φ.Q.mulVec (m x)) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, G φ → ∀ x ∈ U, φ.act x ∈ U →
      φ.Q.transpose * pullMetric (inverseCoord c) (φ.act x) * φ.Q = pullMetric (inverseCoord c) x := by
  have each (i : Fin 3) (hi : i ≠ 0) : ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ φ : Motion, G φ →
      ∀ x ∈ U, φ.act x ∈ U → u (φ.act x) = u x ∧ φ.Q.transpose * P i (φ.act x) * φ.Q = P i x := by
    obtain ⟨m,sm,line⟩ := measured_tangent_section patch hi (physical.2.1 i) (physical.2.2.mono fun x h => by
      obtain ⟨e,ort,meas⟩ := h.1
      exact ⟨e i,by simpa using ort i i,meas i⟩)
    obtain ⟨U,op,hz,act⟩ := actions i hi m sm line
    obtain ⟨S,sub,os,hs⟩ := mem_nhds_iff.mp (Filter.Eventually.and (p := fun x => x ∈ U) (op.mem_nhds hz) line)
    refine ⟨S,os,hs,?_⟩
    intro φ hf x hx hy
    obtain ⟨eq,mv⟩ := act φ hf x (sub hx).1 (sub hy).1
    refine ⟨eq,?_⟩
    rw [(sub hy).2.1,(sub hx).2.1,mv,motion_projector_pullback]
  obtain ⟨U,op,hz,one⟩ := each 1 (by decide)
  obtain ⟨V',ov,zv,two⟩ := each 2 (by decide)
  have data : ∀ᶠ x in 𝓝 z, (∑ i,P i x) = 1 ∧ pullMetric (inverseCoord c) x = ∑ i,(d i (u x))⁻¹ • P i x :=
    (patch.2.2.2.and physical.2.2).mono fun _ h => ⟨h.1.2.2.2.1,h.2.2⟩
  obtain ⟨S,sub,os,hs⟩ := mem_nhds_iff.mp (Filter.Eventually.and (p := fun x => x ∈ (U ∩ V') ∩ c.target)
    (((op.inter ov).inter c.openTarget).mem_nhds ⟨⟨hz,zv⟩,physical.1⟩) data)
  refine ⟨S,os,hs,fun _ h => (sub h).1.2,?_⟩
  intro φ hf x hx hy
  have ax := one φ hf x (sub hx).1.1.1 (sub hy).1.1.1
  have bx := two φ hf x (sub hx).1.1.2 (sub hy).1.1.2
  let Q := φ.Q
  have zero : Q.transpose * P 0 (φ.act x) * Q = P 0 x := by
    have eq : Q.transpose * (∑ i,P i (φ.act x)) * Q = ∑ i,P i x := by
      rw [(sub hy).2.1,(sub hx).2.1,mul_one,φ.orthogonal]
    simp only [Fin.sum_univ_three,mul_add,add_mul,ax.2,bx.2,Q] at eq
    exact add_right_cancel (add_right_cancel eq)
  rw [(sub hy).2.2,(sub hx).2.2,ax.1]
  simp only [Fin.sum_univ_three,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,ax.2,bx.2,zero,Q]

/-- On a physical simply split cylindrical spectral patch, all axial translations
and coaxial rotations preserve the actual inverse metric on one common neighborhood. -/
theorem simple_cylinder_inverse_metric {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat}
    {p q ρ : ℝ → ℝ} {z Z C : V} (patch : simpleNormalSpectralBalance u d P p q z)
    (physical : spectralInverseRuler c u d P z) (simple : ∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x)))
    (unit : dot Z Z = 1) (cyl : ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (increasingLevelNormal u x) = 0 ∧
      ∃ t : ℝ, x = C + t • Z + ρ (u x) • increasingLevelNormal u x) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, preservesCylinderColumns φ Z C →
      ∀ x ∈ U, φ.act x ∈ U →
        φ.Q.transpose * pullMetric (inverseCoord c) (φ.act x) * φ.Q = pullMetric (inverseCoord c) x :=
  inverse_ruler_from_tangent_actions patch physical (fun i _ _ sm line => simple_cylindrical_director_action patch simple i sm line unit cyl)

/-- A smooth invariant with a fixed normal is a one-variable function of
Cartesian height on a neighborhood. Its values agree at any two equal heights there. -/
theorem planar_invariant_fibres {u : V → ℝ} {z N : V} (su : ContDiffAt ℝ ∞ u z)
    (reg : invariantGradient u z ≠ 0) (unit : dot N N = 1) (plane : ∀ᶠ x in 𝓝 z, increasingLevelNormal u x = N) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, dot N x = dot N y → u x = u y := by
  let T := axisForm N
  have height (x : V) : invariantGradient T x = N := by
    ext i
    change fderiv ℝ T x (basisVector i) = N i
    rw [T.hasFDerivAt.fderiv]
    simp [T,axisForm_apply,dot,basisVector]
  have live : invariantGradient T z ≠ 0 := by
    rw [height]; intro bad; rw [bad] at unit; simp [dot] at unit
  obtain ⟨_,_,norm⟩ := regular_gradient_normalization su reg
  obtain ⟨a,_,profile⟩ := regular_scalar_factor T.contDiff.contDiffAt live su (by
    filter_upwards [norm,plane] with x hx eq
    intro v hv
    rw [invariant_differential,height] at hv
    rw [invariant_differential,hx.2.1,eq]
    exact (smul_dotProduct ..).trans (by change _ * dot N v = 0; rw [hv,mul_zero]))
  obtain ⟨U,sub,op,hz⟩ := mem_nhds_iff.mp profile
  refine ⟨U,op,hz,fun x hx y hy eq => (sub hx).trans ((congrArg a ?_).trans (sub hy).symm)⟩
  simpa only [T,axisForm_apply] using eq

/-- Parallel translations of simple planar spectral levels preserve the measured
inverse metric. The translation can be arbitrary provided both endpoints lie in U. -/
theorem simple_plane_inverse_metric {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat}
    {p q : ℝ → ℝ} {z N : V} (patch : simpleNormalSpectralBalance u d P p q z)
    (physical : spectralInverseRuler c u d P z) (simple : ∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x)))
    (unit : dot N N = 1) (plane : ∀ᶠ x in 𝓝 z, increasingLevelNormal u x = N) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, φ.Q = 1 ∧ dot N φ.offset = 0 →
      ∀ x ∈ U, φ.act x ∈ U → φ.Q.transpose * pullMetric (inverseCoord c) (φ.act x) * φ.Q = pullMetric (inverseCoord c) x := by
  apply inverse_ruler_from_tangent_actions patch physical
  intro i _ m sm line
  obtain ⟨M,_,prof⟩ := simple_planar_director_profile patch simple i sm line plane
  obtain ⟨U,op,hz,fib⟩ := planar_invariant_fibres patch.1 patch.2.1 unit plane
  obtain ⟨S,sub,os,hs⟩ := mem_nhds_iff.mp (Filter.Eventually.and (p := fun x => x ∈ U) (op.mem_nhds hz) prof)
  refine ⟨S,os,hs,?_⟩
  intro φ hf x hx hy
  have th : dot N (φ.act x) = dot N x := by
    rw [Motion.act,hf.1,one_mulVec]
    exact (dotProduct_add ..).trans (by change dot N x + dot N φ.offset = _; rw [hf.2,add_zero])
  have eq := fib _ (sub hy).1 _ (sub hx).1 th
  exact ⟨eq,by rw [(sub hy).2,(sub hx).2,eq,hf.1,one_mulVec]⟩
end
end Ericksen.Variable
