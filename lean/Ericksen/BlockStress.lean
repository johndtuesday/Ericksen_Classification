import Ericksen.F3Chart
import Ericksen.FrameStress
import Ericksen.RadialStress
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Ericksen.Local.BlockStress
noncomputable section
open Set Filter Topology Matrix F3

-- Components in the current orthonormal cylindrical frame.
structure Block where
  rr : ℝ
  tt : ℝ
  tz : ℝ
  zz : ℝ

def Block.mat (v : Block) : Mat := !![v.rr,0,0;0,v.tt,v.tz;0,v.tz,v.zz]
private def Block.adj (v : Block) : Block :=
  ⟨v.tt*v.zz-v.tz*v.tz, v.rr*v.zz, -(v.rr*v.tz),v.rr*v.tt⟩
private def Block.sum (v : Block) := v.rr + v.tt + v.zz
def Block.pair (v : Block) : Pair := ![v.sum, v.adj.sum]
private def Block.combine (v w : Block) (l m : ℝ) : Block :=
  ⟨l*v.rr-m*w.rr,l*v.tt-m*w.tt,l*v.tz-m*w.tz,l*v.zz-m*w.zz⟩
def Block.stress (v : Block) (W : Pair → ℝ) : Block :=
  v.combine v.adj (2 * fderiv ℝ W v.pair (basisVector 0)) (2 * fderiv ℝ W v.pair (basisVector 1))

def rotated (φ : ℝ) (B : Mat) := rotation φ * B * (rotation φ).transpose
private lemma adj_mat (v : Block) : v.mat.adjugate = v.adj.mat := by
  ext i j
  rw [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [Block.mat, Block.adj]
private lemma adj_rot (θ : ℝ) : (rotation θ).adjugate = (rotation θ).transpose := by
  have h : (rotation θ).transpose * (rotation θ * (rotation θ).adjugate) =
      (rotation θ).transpose := by rw [mul_adjugate, rotation_det, one_smul, mul_one]
  rwa [← Matrix.mul_assoc, rotation_transpose_mul, one_mul] at h
private lemma adj_rotated (θ : ℝ) (v : Block) : (rotated θ v.mat).adjugate = rotated θ v.adj.mat := by
  simp only [rotated, adjugate_mul_distrib, ← adjugate_transpose, adj_rot, transpose_transpose, adj_mat, Matrix.mul_assoc]
private lemma tr_rotated (θ : ℝ) (v : Block) : tr (rotated θ v.mat) = v.sum := by
  change Matrix.trace (_ * _ * _) = _
  rw [trace_mul_cycle, rotation_transpose_mul, one_mul]
  simp [Matrix.trace, Matrix.diag, Block.mat, Block.sum, Fin.sum_univ_three]
lemma pair_rotated (θ : ℝ) (v : Block) : tracePair (rotated θ v.mat) = v.pair := by
  simp [tracePair, tr_rotated, adj_rotated, Block.pair]
private lemma combine_mat (v w : Block) (l m : ℝ) :
    (v.combine w l m).mat = l • v.mat - m • w.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Block.mat, Block.combine]
lemma radius_cyl (r θ z : ℝ) : radiusSq (cyl r θ z) = r^2 := by
  simp [radiusSq, cyl]
  linear_combination r^2 * Real.sin_sq_add_cos_sq θ

def conjugate (Q : Mat) (M : Mat) := Q*M*Q.transpose

lemma det_square (Q : Mat) (unit : Q.transpose*Q = 1) : Q.det * Q.det = 1 := by
  simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det unit

theorem adjugate_conj (Q M : Mat) (unit : Q.transpose*Q = 1) :
    (conjugate Q M).adjugate = conjugate Q M.adjugate := by
  have adj : Q.adjugate = Q.det • Q.transpose := by
    calc
      _ = Q.transpose * (Q * Q.adjugate) := by rw [← Matrix.mul_assoc, unit, one_mul]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
  simp only [conjugate, adjugate_mul_distrib, ← adjugate_transpose, adj, transpose_smul,
    transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, smul_smul, det_square Q unit,
    one_smul, Matrix.mul_assoc]

lemma pair_conj (Q M : Mat) (unit : Q.transpose*Q = 1) :
    tracePair (conjugate Q M) = tracePair M := by
  have trEq (D : Mat) : tr (conjugate Q D) = tr D := by
    change Matrix.trace (Q*D*Q.transpose) = _
    rw [trace_mul_cycle, unit, one_mul]
    rfl
  simp only [tracePair, adjugate_conj Q M unit, trEq]

lemma stress_in_frames (c : Chart) (W : Pair → ℝ) (h : Motion) {y : V} {θ : ℝ} {v : Block}
    (hB : spatialB c y = conjugate h.Q (rotated θ v.mat)) :
    elastic c W y = conjugate h.Q (rotated θ (v.stress W).mat) := by
  simp only [elastic, hB, pair_conj _ _ h.orthogonal, pair_rotated, adjugate_conj _ _ h.orthogonal,
    adj_rotated]
  simp only [Block.stress, combine_mat, rotated, conjugate, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

lemma pair_mat (v : Block) : tracePair v.mat = v.pair := by
  simpa [rotated, show rotation 0 = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotation, one_apply]] using pair_rotated 0 v

/-- Evaluate isotropic elasticity in any pointwise orthonormal strain frame. -/
theorem stress_conj (c : Chart) (W : Pair → ℝ) (h : Motion) {y : V} {U : Mat} {v : Block}
    (unit : U.transpose * U = 1) (eq : spatialB c y = conjugate h.Q (conjugate U v.mat)) :
    elastic c W y = conjugate h.Q (conjugate U (v.stress W).mat) := by
  simp only [elastic,eq,pair_conj _ _ h.orthogonal,pair_conj _ _ unit,pair_mat,
    adjugate_conj _ _ h.orthogonal,adjugate_conj _ _ unit,adj_mat]
  simp only [Block.stress,combine_mat,conjugate,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem stress_spherical (a b : ℝ) (W : Pair → ℝ) :
    let v : Block := ⟨a,b,0,b⟩
    (v.stress W).tz = 0 ∧ (v.stress W).zz = (v.stress W).tt := by
  simp [Block.stress, Block.adj, Block.combine]

lemma gram_right (M Q : Mat) (unit : Q.transpose * Q = 1) :
    (M*Q.transpose)*(M*Q.transpose).transpose = M*M.transpose := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose,
    unit, one_mul]

lemma gram_left (Q M : Mat) :
    (Q*M)*(Q*M).transpose = conjugate Q (M*M.transpose) := by
  simp only [conjugate, transpose_mul, Matrix.mul_assoc]

/-- Converting the rotated orthonormal block to its Cartesian radial profiles. -/
lemma rotated_tensor (v : ℝ → Block) (r θ z : ℝ) (hr : 0 < r) :
    rotated θ (v (r^2)).mat =
    cylindricalStress (fun u => (v u).tt) (fun u => ((v u).rr-(v u).tt)/u)
      (fun u => (v u).tz/Real.sqrt u) (fun u => (v u).zz) (cyl r θ z) := by
  ext i j
  simp only [cylindricalStress, radius_cyl, Real.sqrt_sq hr.le]
  fin_cases i <;> fin_cases j <;>
    simp [rotated, rotation, Block.mat, Matrix.mul_apply, Fin.sum_univ_three, cyl] <;>
    field_simp [hr.ne'] <;>
    ring_nf <;> linear_combination r^2 * (v (r^2)).tt * Real.sin_sq_add_cos_sq θ

-- All four coefficients are smooth on the actual radius interval, including for A<0.
def SmoothBlockAt (v : ℝ → Block) (u : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x => (v x).rr) u ∧ DifferentiableAt ℝ (fun x => (v x).tt) u ∧
  DifferentiableAt ℝ (fun x => (v x).tz) u ∧ DifferentiableAt ℝ (fun x => (v x).zz) u

private lemma adj_diff {v : ℝ → Block} {u : ℝ} (h : SmoothBlockAt v u) :
    SmoothBlockAt (fun x => (v x).adj) u := by
  obtain ⟨r,t,s,z⟩ := h
  exact ⟨(t.mul z).sub (s.mul s), r.mul z, (r.mul s).neg, r.mul t⟩

lemma pair_diff {v : ℝ → Block} {u : ℝ} (h : SmoothBlockAt v u) :
    DifferentiableAt ℝ (fun x => (v x).pair) u := by
  obtain ⟨r',t',_,z'⟩ := adj_diff h
  obtain ⟨r,t,_,z⟩ := h
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (r.add t).add z
  · exact (r'.add t').add z'

lemma stress_diff {v : ℝ → Block} {u : ℝ} (h : SmoothBlockAt v u) {W : Pair → ℝ}
    (hw : ContDiffAt ℝ 3 W (v u).pair) : SmoothBlockAt (fun x => (v x).stress W) u := by
  have cost (i : Fin 2) : DifferentiableAt ℝ (fun x => 2*fderiv ℝ W (v x).pair (basisVector i)) u := by
    have hd := (hw.fderiv_right (m := 1) (by exact_mod_cast (show (1:ℕ)+1 ≤ 3 by decide))).clm_apply (contDiffAt_const (c := basisVector i))
    exact ((hd.differentiableAt le_rfl).comp u (pair_diff h)).const_mul 2
  obtain ⟨r',t',s',z'⟩ := adj_diff h
  obtain ⟨r,t,s,z⟩ := h
  exact ⟨((cost 0).mul r).sub ((cost 1).mul r'), ((cost 0).mul t).sub ((cost 1).mul t'),
    ((cost 0).mul s).sub ((cost 1).mul s'), ((cost 0).mul z).sub ((cost 1).mul z')⟩

lemma near_of_eventually {U : Set V} {x : V} {P : V → Prop} (hU : IsOpen U)
    (hx : x ∈ U) (h : ∀ᶠ y in 𝓝 x, P y) : near U x P := by
  obtain ⟨N,hN,hopen,hxN⟩ := mem_nhds_iff.mp (h.and (hU.mem_nhds hx))
  exact ⟨N,hopen,hxN,fun _ hy => (hN hy).2,fun _ hy => (hN hy).1⟩

end
end Ericksen.Local.BlockStress
