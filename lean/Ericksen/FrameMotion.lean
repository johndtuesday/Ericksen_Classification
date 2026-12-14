import Ericksen.FrameTransport

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility
open scoped ContDiff

/-- Spatial part of a motion in the given physical frame. -/
def assemble (e : Fin 3 → V → V) (u : V → Vec 3) (y : V) : V := ∑ a, u y a • e a y

/-- A nonzero kernel vector at a nonvertex has nonzero physical velocity. -/
theorem kernel_velocity_ne_zero (d : Vec 3) (s : Vec 17) (nonvertex : s ≠ 0)
    (b : Fin 3 → V) (metric : gram b d) (units : ∀ i, d i ≠ 0)
    (v : Vec 4) (nz : v ≠ 0) (ker : motionColumns d s v = 0) :
    ∑ a : Fin 3, v a.castSucc • b a ≠ 0 := by
  intro zero
  have h := (basis_tests metric units).1 (fun a => v a.castSucc) (fun j => by
    simpa [Finset.sum_apply] using congrFun zero j)
  have sp (a : Fin 3) : v a.castSucc = 0 := congrFun h a
  have gt : v 3 ≠ 0 := by
    intro hg
    apply nz
    funext a
    induction a using Fin.lastCases
    · exact hg
    · exact sp _
  apply nonvertex
  funext j
  have pos : ∀ k : Fin 17, 0 < weight k := by decide
  have unit : (weight j : ℝ) ≠ 0 := by exact_mod_cast (pos j).ne'
  have k := congrFun ker j
  simpa [motionColumns,sp,gt,unit] using k

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

/-- Cartesian variation is precisely the four-column action on the coefficient tuple. -/
theorem variation_columns (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (u : V → Vec 3) (γ : ℝ) :
    variation (state17 e x) (assemble e u) γ y =
      motionColumns d (state17 e x y) (Fin.snoc (u y) γ) := by
  let S := state17 e x
  have ds := (h.state_smooth hy).differentiableAt (by simp)
  funext j
  have proj := DFunLike.congr_fun (hasFDerivAt_pi'.mp ds.hasFDerivAt j).fderiv (assemble e u y)
  have spatial : fderiv ℝ (fun z => S z j) y (assemble e u y) =
      ∑ a, u y a * determining d a (S y) j := by
    rw [assemble,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
    exact congrArg (u y a * ·) (h.follows_circuit y hy a j)
  change fderiv ℝ S y (assemble e u y) j + γ * euler (S y) j = _
  change fderiv ℝ (fun z => S z j) y (assemble e u y) = fderiv ℝ S y (assemble e u y) j at proj
  rw [← proj,spatial]
  simp only [motionColumns,Fin.snoc_castSucc,show (3 : Fin 4) = Fin.last 3 from rfl,
    Fin.snoc_last,euler,determining,mul_assoc,S]

/-- The coefficient transport equation in one direction gives the physical
commutator with its specified dilation rate. -/
theorem transport_bracket (e : Fin 3 → V → V) (u : V → Vec 3) (y : V) (γ : ℝ)
    (i : Fin 3) (b : Fin 3 → Fin 3 → ℝ)
    (he : ∀ a, DifferentiableAt ℝ (e a) y) (hu : ∀ a, DifferentiableAt ℝ (fun z => u z a) y)
    (hb : ∀ a, bracket (e a) (e i) y = ∑ k, b a k • e k y)
    (law : ∀ k, along (e i) (fun z => u z k) y = (if i=k then γ else 0) + ∑ a, u y a * b a k) :
    bracket (e i) (assemble e u) y = γ • e i y := by
  classical
  have dY := HasFDerivAt.sum (u := Finset.univ) fun a _ => (hu a).hasFDerivAt.smul (he a).hasFDerivAt
  have comm : bracket (e i) (assemble e u) y =
      (∑ k, along (e i) (fun z => u z k) y • e k y) - ∑ a, u y a • bracket (e a) (e i) y := by
    change fderiv ℝ (fun z => ∑ a, u z a • e a z) y (e i y) - _ = _
    rw [dY.fderiv]
    simp only [assemble,along,bracket,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,map_sum,map_smul,smul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  rw [comm]
  have total : (∑ a, u y a • bracket (e a) (e i) y) = ∑ k, (∑ a, u y a * b a k) • e k y := by
    simp only [hb,Finset.smul_sum,Finset.sum_smul,smul_smul]
    exact Finset.sum_comm
  simp [law,add_smul,Finset.sum_add_distrib,total,ite_smul]

/-- The symmetric derivative of the developed displacement, tested on the
developed basis. This is the Cartesian infinitesimal similarity equation. -/
def rulerRate (e : Fin 3 → V → V) (f : Fin 3 → V → ℝ) (Y : V → V)
    (γ : ℝ) (w : Vec 3) (z : V) := ∀ i j : Fin 3,
  ∑ a, (along (e i) (along Y (f a)) z * velocity e f j a z +
        velocity e f i a z * along (e j) (along Y (f a)) z) =
    2 * γ * (if i=j then w i else 0)

/-- Constant Euclidean Gram entries on a neighborhood and the transported
bracket law imply the symmetric-gradient equation in this development. -/
theorem development_rate (e : Fin 3 → V → V) (f : Fin 3 → V → ℝ) (Y : V → V)
    (γ : ℝ) (w : Vec 3) (z : V) (he : ∀ i, DifferentiableAt ℝ (e i) z)
    (hf : ∀ a, ContDiffAt ℝ 2 (f a) z) (dy : DifferentiableAt ℝ Y z)
    (metric : ∀ᶠ y in 𝓝 z, gram (fun i a => velocity e f i a y) w)
    (parallel : ∀ i, bracket (e i) Y z = γ • e i z) : rulerRate e f Y γ w z := by
  let b := velocity e f
  have db (i a) : DifferentiableAt ℝ (b i a) z :=
    (((hf a).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply (he i)
  have ex (i a) : along (e i) (along Y (f a)) z = along Y (b i a) z + γ * b i a z := by
    have h := commutes_on_scalar (e i) Y (f a) z (hf a) (he i) dy
    rw [parallel,map_smul] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  intro i j
  have loc : (fun y => ∑ a, b i a y * b j a y) =ᶠ[𝓝 z] fun _ => if i=j then w i else 0 :=
    metric.mono fun _ hy => hy i j
  have zero := dot_derivative (b i) (b j) Y z (db i) (db j)
  have dz : along Y (fun y => ∑ a, b i a y * b j a y) z = 0 := by simp [along,loc.fderiv_eq]
  rw [dz] at zero
  have id (a : Fin 3) :
      along (e i) (along Y (f a)) z * b j a z + b i a z * along (e j) (along Y (f a)) z =
      (along Y (b i a) z * b j a z + b i a z * along Y (b j a) z) +
      (2*γ) * (b i a z * b j a z) := by rw [ex,ex]; ring
  change (∑ a, (along (e i) (along Y (f a)) z * b j a z + b i a z * along (e j) (along Y (f a)) z)) = _
  simp_rw [id]
  rw [Finset.sum_add_distrib,← zero,zero_add,← Finset.mul_sum,(mem_of_mem_nhds metric) i j]

end
end Ericksen.Frame
