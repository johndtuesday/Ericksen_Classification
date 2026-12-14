import Ericksen.NormalFootGeometry
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- A real symmetric Cartesian matrix with zero squared trace norm vanishes. -/
theorem symmetric_square_trace_zero {A : Mat} (sym : A.transpose = A) (h : (A*A).trace = 0) :
    A = 0 := by
  have sums : ∑ i, ∑ j, (A i j)^2 = 0 := by
    change ∑ i, ∑ j, A i j * A j i = 0 at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have eq : A j i = A i j := congrFun (congrFun sym i) j
    rw [eq, sq]
  ext i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (A a b)))).mp sums i (Finset.mem_univ i)
  have entry := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (A i b))).mp row j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp entry

/-- Subtracting the mean tangential curvature yields a symmetric matrix whose
squared trace norm is half the tangential discriminant. -/
theorem tangential_trace_variance {J : Mat} {n : V} (sym : J.transpose = J)
    (unit : dot n n = 1) (kill : J.mulVec n = 0) :
    let T : Mat := 1 - vecMulVec n n
    let D := J - (J.trace/2) • T
    D.transpose = D ∧ (D*D).trace = (J*J).trace - J.trace^2/2 ∧
      ∀ v : V, dot n v = 0 → T.mulVec v = v := by
  dsimp only
  let P := vecMulVec n n
  let T : Mat := 1 - P
  let k := J.trace/2
  have symP : P.transpose = P := by ext i j; exact mul_comm _ _
  have applyP (v : V) : P.mulVec v = dot n v • n := by
    ext i
    change ∑ j, n i * n j * v j = (∑ j, n j * v j) * n i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have rightP (A : Mat) (i j : Fin 3) : (A*P) i j = A.mulVec n i * n j := by
    change ∑ h, A i h * (n h * n j) = (∑ h, A i h * n h) * n j
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have jp : J*P = 0 := by ext i j; rw [rightP,kill]; simp
  have pj : P*J = 0 := by simpa only [transpose_mul,symP,sym,transpose_zero] using congrArg Matrix.transpose jp
  have pp : P*P = P := by ext i j; rw [rightP,applyP,unit,one_smul]; rfl
  have jt : J*T = J := by simp [T,mul_sub,jp]
  have tj : T*J = J := by simp [T,sub_mul,pj]
  have tt : T*T = T := by simp [T,mul_sub,sub_mul,pp]
  have tp : P.trace = 1 := unit
  have tr : T.trace = 2 := by norm_num [T,trace_sub,tp,trace_one]
  let D := J - k • T
  have ds : D.transpose = D := by simp [D,T,transpose_sub,transpose_smul,sym,symP]
  change D.transpose = D ∧ (D*D).trace = _ ∧ ∀ v : V, dot n v = 0 → T.mulVec v = v
  refine ⟨ds, ?_, ?_⟩
  · simp only [D,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,jt,tj,tt,
      trace_sub,trace_smul,smul_eq_mul,tr,k]
    ring
  · intro v tangent
    change (1 - P : Mat).mulVec v = v
    simp only [sub_mulVec,one_mulVec,applyP,tangent,zero_smul,sub_zero]

/-- A symmetric endomorphism annihilating a unit normal acts by half its trace
on the tangent plane when twice the squared trace norm equals the trace squared. -/
theorem umbilic_shape_from_traces {J : Mat} {n : V} (sym : J.transpose = J) (unit : dot n n = 1)
    (kill : J.mulVec n = 0) (disc : 2 * (J*J).trace = J.trace^2) :
    ∀ v : V, dot n v = 0 → J.mulVec v = (J.trace/2) • v := by
  let T : Mat := 1 - vecMulVec n n
  let k := J.trace/2
  let D := J - k • T
  obtain ⟨ds, size, tangent_id⟩ := tangential_trace_variance sym unit kill
  change ∀ v : V, dot n v = 0 → T.mulVec v = v at tangent_id
  have zero : (D*D).trace = 0 := size.trans (by linarith only [disc])
  have ret := sub_eq_zero.mp (symmetric_square_trace_zero ds zero : J - k • T = 0)
  intro v tangent
  calc
    J.mulVec v = (k • T).mulVec v := congrArg (fun A : Mat => A.mulVec v) ret
    _ = k • v := by simp only [smul_mulVec_assoc,tangent_id v tangent]

/-- If the two measured tangential curvatures agree at the marked point,
the entire simple-normal physical germ has parallel planes or concentric
spheres as levels. Only the discriminant at the single mark is assumed zero. -/
theorem simple_normal_umbilic_return {u : V → ℝ} {d : Fin 3 → ℝ → ℝ}
    {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V}
    (patch : simpleNormalSpectralBalance u d P p q z)
    (disc : let J := jac (increasingLevelNormal u) z; 2*(J*J).trace = J.trace^2) :
    let n := increasingLevelNormal u
    (∃ N : V, dot N N = 1 ∧ ∀ᶠ x in 𝓝 z, n x = N) ∨
      (∃ (C : V) (ρ : ℝ → ℝ), ∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • n x) := by
  intro n
  obtain ⟨_, sn, unit⟩ := regular_gradient_normalization patch.1 patch.2.1
  obtain ⟨g,R,H,_,sR,base,_,dist,rays⟩ := simple_normal_spectral_distance patch
  let s := R ∘ u
  have ds : ContDiffAt ℝ ∞ s z := sR.comp z patch.1
  have normal : invariantGradient s =ᶠ[𝓝 z] n := dist.mono fun _ h => h.2.1
  let k := H 0 / 2
  have atmark := dist.self_of_nhds
  have d0 : 2*(-deriv H 0) = (H 0)^2 := by
    simpa only [atmark.2.2.2.2.1, atmark.2.2.2.2.2, base] using disc
  have shape : ∀ᶠ y in 𝓝 z, s y = 0 → ∀ v : V, dot (n y) v = 0 → fderiv ℝ n y v = k • v := by
    filter_upwards [dist, normal.eventuallyEq_nhds,
      (ds.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)] with y h eq sy
    intro level
    have sym : (jac n y).transpose = jac n y := by
      ext i j
      have t := invariant_gradient_symmetric sy (basisVector i) (basisVector j)
      rw [eq.fderiv_eq] at t
      simpa [jac,dot,basisVector,dotProduct] using t
    have ker : (jac n y).mulVec (n y) = 0 := (mat_action ..).trans h.2.2.2.1
    have tr : (jac n y).trace = H 0 := h.2.2.2.2.1.trans (congrArg H level)
    have sqr : ((jac n y)*(jac n y)).trace = -deriv H 0 :=
      h.2.2.2.2.2.trans (congrArg (fun t => -deriv H t) level)
    intro v tangent
    rw [←mat_action]
    simpa only [tr,k] using umbilic_shape_from_traces sym h.2.2.1 ker (by rw [tr,sqr]; exact d0) v tangent
  obtain ⟨plane,sphere⟩ := umbilic_marked_level_return ds sn base normal rays shape
  by_cases zero : k = 0
  · exact Or.inl ⟨n z, unit.self_of_nhds.2.2, plane zero⟩
  · obtain ⟨C, levels⟩ := sphere zero
    exact Or.inr ⟨C, fun t => R t + k⁻¹, levels⟩
end
end Ericksen.Variable
