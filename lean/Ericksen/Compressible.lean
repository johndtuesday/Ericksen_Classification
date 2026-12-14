import Ericksen.Affine
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
private abbrev I := Fin 3

/-- Material Cartesian derivative in direction j. -/
def partialD (j : Fin 3) (f : V → ℝ) (x : V) : ℝ := fderiv ℝ f x (basisVector j)

/-- Scalar Cartesian coordinate of the prescribed placement. -/
def placementCoord (c : Chart) (i : Fin 3) (x : V) : ℝ := (c.place ⟨x⟩).coords i

private abbrev G (c : Chart) (i j : I) := partialD j (placementCoord c i)
private def lap (f : V → ℝ) (x : V) := ∑ j : I, partialD j (partialD j f) x
private def intensity (c : Chart) (x : V) := ∑ i : I, ∑ j : I, G c i j x * G c i j x
private abbrev Smooth (f : V → ℝ) (x : V) := ContDiffAt ℝ ∞ f x

private lemma pd_congr {f g : V → ℝ} {x : V} (h : f =ᶠ[𝓝 x] g) (j : I) :
    partialD j f x = partialD j g x := by simp only [partialD, h.fderiv_eq]

private lemma pd_zero (j : I) (x : V) : partialD j (fun _ => 0) x = 0 := by
  simp [partialD]

private lemma pd_smooth {x : V} {f : V → ℝ} (h : Smooth f x) (j : I) :
    Smooth (partialD j f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma pd_sum (f : I → V → ℝ) (j : I) (x : V)
    (h : ∀ i, Smooth (f i) x) :
    partialD j (fun y => ∑ i, f i y) x = ∑ i, partialD j (f i) x := by
  simp only [partialD, fderiv_sum (fun i _ => (h i).differentiableAt (by simp)),
    ContinuousLinearMap.sum_apply]

private lemma pd_mul {f g : V → ℝ} {x : V} (hf : Smooth f x) (hg : Smooth g x) (j : I) :
    partialD j (fun y => f y * g y) x =
      f x * partialD j g x + g x * partialD j f x := by
  simp [partialD, fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]

private lemma pd_comm {f : V → ℝ} {x : V} (hf : Smooth f x) (i j : I) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have dd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have entry (a b : I) : partialD a (partialD b f) x =
      fderiv ℝ (fderiv ℝ f) x (basisVector a) (basisVector b) := by
    change (fderiv ℝ (fun y => (fderiv ℝ f y) (basisVector b)) x) (basisVector a) = _
    rw [fderiv_clm_apply dd (differentiableAt_const (basisVector b))]
    simp
  rw [entry, entry]
  exact
    hf.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (basisVector i) (basisVector j)

private lemma coord_smooth (c : Chart) {x : V} (hx : x ∈ c.source) (i : I) :
    Smooth (placementCoord c i) x :=
  (ContinuousLinearMap.proj (R := ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    ((c.smooth x hx).contDiffAt (c.openSource.mem_nhds hx))

private lemma gradient_entry (c : Chart) {x : V} (hx : x ∈ c.source) (i j : I) :
    gradient c.place x i j = G c i j x := by
  have h := ((c.smooth x hx).contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have hcomp := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact (congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) hcomp).symm

/-- The two test energies expressed on the same invariant space as compressible. -/
def compressibleTrialOne (s : V) : ℝ := s 0 / 2
def compressibleTrialTwo (s : V) : ℝ := s 0 ^ 2 / 4

private def sqNorm (F : I → V) : ℝ := ∑ j : I, ∑ i : I, F i j * F i j
private lemma norm_invariant (F : I → V) : invariants F 0 = sqNorm F := rfl

private def entryMap (i j : I) : (I → V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
private def normLinear (F : I → V) : (I → V) →L[ℝ] ℝ :=
  ∑ j : I, ∑ i : I, (F i j + F i j) • entryMap i j

private lemma norm_deriv (F : I → V) : HasFDerivAt sqNorm (normLinear F) F := by
  apply HasFDerivAt.sum
  intro j _
  apply HasFDerivAt.sum
  intro i _
  have h := (entryMap i j).hasFDerivAt (x := F)
  simpa only [add_smul] using h.mul h

private lemma norm_entry (F : I → V) (i j : I) :
    normLinear F (fun k l => if k=i ∧ l=j then 1 else 0) = F i j + F i j := by
  classical
  simp [normLinear, ContinuousLinearMap.sum_apply, entryMap, apply_ite, ite_and]

theorem compressibleTrialStresses (c : Chart) (x : V) :
    nominal c compressibleTrialOne x = gradient c.place x ∧
    nominal c compressibleTrialTwo x =
      (invariants (gradient c.place x) 0) • gradient c.place x := by
  let F : I → V := gradient c.place x
  have h := norm_deriv F
  constructor
  · ext i j
    change fderiv ℝ (fun M => sqNorm M / 2) F _ = F i j
    simp only [div_eq_mul_inv, (h.mul_const (2 : ℝ)⁻¹).fderiv]
    simp [norm_entry, div_eq_mul_inv, ContinuousLinearMap.smul_apply]
    ring
  · ext i j
    change fderiv ℝ (fun M => sqNorm M ^ 2 / 4) F _ = sqNorm F * F i j
    simp only [pow_two]
    simp only [div_eq_mul_inv, ((h.mul h).mul_const (4 : ℝ)⁻¹).fderiv]
    simp [norm_entry, div_eq_mul_inv, ContinuousLinearMap.smul_apply]
    ring

private lemma intensity_eq (c : Chart) {x : V} (hx : x ∈ c.source) :
    invariants (gradient c.place x) 0 = intensity c x := by
  simp only [norm_invariant, sqNorm, intensity, gradient_entry c hx]
  exact Finset.sum_comm

private lemma intensity_smooth (c : Chart) {x : V} (hx : x ∈ c.source) :
    Smooth (intensity c) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (pd_smooth (coord_smooth c hx i) j).mul (pd_smooth (coord_smooth c hx i) j)

/-- The two polynomial laws each balance on a material neighborhood of the base. -/
def compressibleTrialBalances (c : Chart) : Prop :=
  (near c.source c.base.coords fun x => divergence (nominal c compressibleTrialOne) x = 0) ∧
  (near c.source c.base.coords fun x => divergence (nominal c compressibleTrialTwo) x = 0)

private lemma trialBalancesOfUniversal (c : Chart) (hc : compressible c) :
    compressibleTrialBalances c := by
  have test (W : V → ℝ) (hW : ContDiff ℝ ∞ W) :
      near c.source c.base.coords fun x => divergence (nominal c W) x = 0 := by
    obtain ⟨U,hU,hx,hsub,heq⟩ := hc univ W isOpen_univ (mem_univ _) hW.contDiffOn
    exact ⟨U,hU,hx,hsub,fun y hy => (heq y hy).2⟩
  have proj := (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).contDiff (n := ∞)
  exact ⟨test _ (proj.div_const 2), test _ ((proj.pow 2).div_const 4)⟩

/-- Work on the intersection of the two balance neighborhoods. The determinant
hypothesis in Chart.oriented makes the gradient multiplier injective there. -/
private lemma trial_equations (c : Chart) (hc : compressibleTrialBalances c) :
    near c.source c.base.coords fun x =>
      (∀ i, lap (placementCoord c i) x = 0) ∧
      (∀ j, partialD j (intensity c) x = 0) := by
  obtain ⟨⟨N,hN,hxN,hNU,h1⟩, ⟨M,hM,hxM,hMU,h2⟩⟩ := hc
  refine ⟨N ∩ M,hN.inter hM,⟨hxN,hxM⟩,fun y hy => hNU hy.1,?_⟩
  intro x hx
  have hu := hNU hx.1
  have eq1 (i : I) : lap (placementCoord c i) x = 0 := by
    have e := congrFun (h1 x hx.1) i
    change ∑ j, partialD j (fun y => nominal c compressibleTrialOne y i j) x = 0 at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro j _
    apply pd_congr
    filter_upwards [c.openSource.mem_nhds hu] with y hy
    rw [(compressibleTrialStresses c y).1, gradient_entry c hy]
  refine ⟨eq1, ?_⟩
  let t : V := fun j => partialD j (intensity c) x
  have hz : (gradient c.place x).mulVec t = 0 := by
    funext i
    have e := congrFun (h2 x hx.2) i
    change ∑ j, partialD j (fun y => nominal c compressibleTrialTwo y i j) x = 0 at e
    have prod (j : I) : partialD j (fun y => nominal c compressibleTrialTwo y i j) x =
        intensity c x * partialD j (G c i j) x + G c i j x * t j := by
      rw [← pd_mul (intensity_smooth c hu) (pd_smooth (coord_smooth c hu i) j)]
      apply pd_congr
      filter_upwards [c.openSource.mem_nhds hu] with y hy
      rw [(compressibleTrialStresses c y).2]
      simp [intensity_eq c hy, gradient_entry c hy]
    simp_rw [prod] at e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at e
    change intensity c x * lap (placementCoord c i) x + _ = 0 at e
    simpa [Matrix.mulVec, dotProduct, gradient_entry c hu, eq1 i] using e
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (c.oriented x hu).ne' hz)

private lemma lap_sum {U : Set V} (hU : IsOpen U) (f : I → V → ℝ)
    (h : ∀ x ∈ U, ∀ i, Smooth (f i) x) {x : V} (hx : x ∈ U) :
    lap (fun y => ∑ i, f i y) x = ∑ i, lap (f i) x := by
  unfold lap
  rw [Finset.sum_comm (f := fun i j => partialD j (partialD j (f i)) x)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pd_sum _ _ _ (fun i => pd_smooth (h x hx i) j)]
  apply pd_congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact pd_sum f j y (h y hy)

private lemma lap_square {U : Set V} (hU : IsOpen U) (f : V → ℝ)
    (h : ∀ x ∈ U, Smooth f x) {x : V} (hx : x ∈ U) :
    lap (fun y => f y * f y) x = 2 * (∑ j, (partialD j f x)^2) + 2 * f x * lap f x := by
  unfold lap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : partialD j (fun y => f y * f y) =ᶠ[𝓝 x]
      fun y => (f y * partialD j f y) + (f y * partialD j f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact pd_mul (h y hy) (h y hy) j
  rw [pd_congr he]
  have hf := h x hx
  have hd := pd_smooth hf j
  have hm := (hf.mul hd).differentiableAt (by simp)
  have add : partialD j (fun y => f y * partialD j f y + f y * partialD j f y) x =
      partialD j (fun y => f y * partialD j f y) x +
      partialD j (fun y => f y * partialD j f y) x := by
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisVector j)) (fderiv_add hm hm)
  rw [add, pd_mul hf hd]
  ring

private lemma partial_harmonic {U : Set V} (hU : IsOpen U) (f : V → ℝ)
    (hf : ∀ x ∈ U, Smooth f x) (hh : ∀ x ∈ U, lap f x = 0) {x : V} (hx : x ∈ U) (k : I) :
    lap (partialD k f) x = 0 := by
  have hzero : lap f =ᶠ[𝓝 x] fun _ => 0 := Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hh y hy)
  rw [← pd_zero k x, ← pd_congr hzero]
  unfold lap
  rw [pd_sum _ _ _ (fun i => pd_smooth (pd_smooth (hf x hx) i) i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pd_comm (pd_smooth (hf x hx) j) j k]
  apply pd_congr
  filter_upwards [hU.mem_nhds hx] with y hy
  exact pd_comm (hf y hy) j k

/-- Every Cartesian second partial of the placement vanishes on one open
neighborhood, obtained from the two equilibrium equations for the trial laws. -/
theorem twoTrialHessianZero (c : Chart) (hc : compressibleTrialBalances c) :
    near c.source c.base.coords fun x => ∀ i j k,
      partialD k (partialD j (placementCoord c i)) x = 0 := by
  obtain ⟨U,hU,hbase,hsub,he⟩ := trial_equations c hc
  refine ⟨U,hU,hbase,hsub,?_⟩
  intro x hx
  have sG (y) (hy : y ∈ U) (i j : I) := pd_smooth (coord_smooth c (hsub hy) i) j
  have harmonic (i j : I) : lap (G c i j) x = 0 :=
    partial_harmonic hU _ (fun y hy => coord_smooth c (hsub hy) i)
      (fun y hy => (he y hy).1 i) hx j
  have energyZero : lap (intensity c) x = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have heq : partialD k (intensity c) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => (he y hy).2 k)
    exact (pd_congr heq k).trans (pd_zero k x)
  have row (i : I) : lap (fun y => ∑ j, G c i j y * G c i j y) x =
      ∑ j : I, 2 * ∑ k : I, (partialD k (G c i j) x)^2 := by
    rw [lap_sum hU _ (fun y hy j => (sG y hy i j).mul (sG y hy i j)) hx]
    apply Finset.sum_congr rfl
    intro j _
    simp [lap_square hU _ (fun y hy => sG y hy i j) hx, harmonic]
  unfold intensity at energyZero
  rw [lap_sum hU _ (fun y hy i => ContDiffAt.sum fun j _ => (sG y hy i j).mul (sG y hy i j)) hx] at energyZero
  simp_rw [row] at energyZero
  intro i j k
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => sq_nonneg _))))).mp energyZero i (Finset.mem_univ _)
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => sq_nonneg _)))).mp a j (Finset.mem_univ _)
  have d : (∑ k : I, (partialD k (G c i j) x)^2) = 0 := by linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp d k (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp z


theorem compressibleHessianZero (c : Chart) (hc : compressible c) :
    near c.source c.base.coords fun x => ∀ i j k,
      partialD k (partialD j (placementCoord c i)) x = 0 :=
  twoTrialHessianZero c (trialBalancesOfUniversal c hc)

private lemma basis_expansion (v : V) : ∑ j : I, v j • basisVector j = v := by
  funext i
  simp [Finset.sum_apply, basisVector, smul_eq_mul]

private lemma clm_basis_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : V →L[ℝ] W} (h : ∀ j, A (basisVector j) = B (basisVector j)) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    A v = A (∑ j : I, v j • basisVector j) := by rw [basis_expansion]
    _ = B (∑ j : I, v j • basisVector j) := by simp only [map_sum, map_smul, h]
    _ = B v := by rw [basis_expansion]

/-- Integrate the zero Cartesian Hessian on a ball inside the given neighborhood. -/
theorem affineOfHessianZero (c : Chart)
    (hh : near c.source c.base.coords fun x => ∀ i j k,
      partialD k (partialD j (placementCoord c i)) x = 0) : affinePositive c := by
  obtain ⟨U,hU,hbase,hsub,hess⟩ := hh
  let p := c.base.coords
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hbase)
  let B := Metric.ball p r
  have hB : IsOpen B := Metric.isOpen_ball
  have hconn : IsPreconnected B := (convex_ball p r).isPreconnected
  have hp : p ∈ B := Metric.mem_ball_self hr
  have source : B ⊆ c.source := hball.trans hsub
  have fixed (i j : I) (x : V) (hx : x ∈ B) : G c i j x = G c i j p := by
    apply hB.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hconn _ _ hx hp
    · intro y hy
      exact ((pd_smooth (coord_smooth c (source hy) i) j).differentiableAt (by simp)).differentiableWithinAt
    · intro y hy
      apply clm_basis_ext
      exact hess y (hball hy) i j
  let F := gradient c.place p
  let χ := fun x : V => (c.place ⟨x⟩).coords
  let L := fderiv ℝ χ p
  have derivatives (x : V) (hx : x ∈ B) : fderiv ℝ χ x = L := by
    apply clm_basis_ext
    intro j
    funext i
    change gradient c.place x i j = gradient c.place p i j
    rw [gradient_entry c (source hx), gradient_entry c (source hp)]
    exact fixed i j x hx
  have rep (x : V) : L x = F.mulVec x := by
    conv_lhs => rw [← basis_expansion x]
    simp only [map_sum, map_smul]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  obtain ⟨b,hb⟩ := hB.exists_eq_add_of_fderiv_eq hconn
    (f := χ) (g := fun x => L x)
    (fun x hx => (((c.smooth x (source hx)).contDiffAt (c.openSource.mem_nhds (source hx))).differentiableAt
      (by simp)).differentiableWithinAt)
    L.differentiable.differentiableOn (fun x hx => (derivatives x hx).trans L.hasFDerivAt.fderiv.symm)
  exact ⟨F,b,c.oriented p c.hasBase,B,hB,hp,source,fun x hx => (hb hx).trans (congrArg (fun z : V => z + b) (rep x))⟩

theorem compressibleAffine (c : Chart) (hc : compressible c) : affinePositive c :=
  affineOfHessianZero c (compressibleHessianZero c hc)

/-- The same affine germ, hence equilibrium for every law, follows from
only the two body-force-free polynomial tests. -/
theorem compressible_iff_twoTrials (c : Chart) : compressible c ↔ compressibleTrialBalances c :=
  ⟨trialBalancesOfUniversal c, fun h => affineCompressible c (affineOfHessianZero c (twoTrialHessianZero c h))⟩

/-- Both directions of the original local compressible classification. -/
theorem compressibleClassification_proved : compressibleClassification :=
  fun c => ⟨compressibleAffine c, affineCompressible c⟩

/-- A smooth real germ with constant Poisson right hand side and squared gradient
length is affine on an open neighborhood of its marked point. -/
theorem affine_of_constant_poisson_gradient (f : V → ℝ) (o : V) (P K : ℝ)
    (reg : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ f y)
    (poisson : ∀ᶠ y in 𝓝 o, (∑ j : Fin 3, partialD j (partialD j f) y)=P)
    (energy : ∀ᶠ y in 𝓝 o, (∑ j : Fin 3, partialD j f y * partialD j f y)=K) :
    ∃ L : V →L[ℝ] ℝ, ∃ b : ℝ, f =ᶠ[𝓝 o] fun y => L y+b := by
  obtain ⟨r,pr,bd⟩ := Metric.mem_nhds_iff.mp (reg.and (poisson.and energy))
  let B := Metric.ball o r
  have op : IsOpen B := Metric.isOpen_ball
  have mark : o∈B := Metric.mem_ball_self pr
  have sm (y) (hy : y∈B) : Smooth f y := (bd hy).1
  have lc {x : V} (c : ℝ) (g : V → ℝ) (eq : g =ᶠ[𝓝 x] fun _ => c) : lap g x=0 := by
    apply Finset.sum_eq_zero; intro j _
    have e : partialD j g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr eq] with y h
      change g =ᶠ[𝓝 y] (fun _ => c) at h
      simp [partialD,h.fderiv_eq]
    exact (pd_congr e j).trans (pd_zero j x)
  have hess (x) (hx : x∈B) (i j : I) : partialD j (partialD i f) x=0 := by
    have harmonic (k : I) : lap (partialD k f) x=0 := by
      have eq : lap f =ᶠ[𝓝 x] fun _ => P := Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => (bd hy).2.1)
      have z : partialD k (lap f) x=0 := by simp [partialD,eq.fderiv_eq]
      rw [← z]; unfold lap
      rw [pd_sum _ _ _ (fun j => pd_smooth (pd_smooth (sm x hx) j) j)]
      apply Finset.sum_congr rfl; intro j _
      rw [← pd_comm (pd_smooth (sm x hx) j) j k]
      apply pd_congr; filter_upwards [op.mem_nhds hx] with y hy; exact pd_comm (sm y hy) j k
    have eq := lc K _ (Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => (bd hy).2.2))
    rw [lap_sum op _ (fun y hy k => (pd_smooth (sm y hy) k).mul (pd_smooth (sm y hy) k)) hx] at eq
    have row (k : I) : lap (fun y => partialD k f y * partialD k f y) x=2*∑ j, (partialD j (partialD k f) x)^2 := by
      simp [lap_square op _ (fun y hy => pd_smooth (sm y hy) k) hx,harmonic]
    simp_rw [row] at eq
    have r := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))).mp eq i (Finset.mem_univ _)
    have zz : (∑ j, (partialD j (partialD i f) x)^2)=0 := by linarith
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp zz j (Finset.mem_univ _))
  let L := fderiv ℝ f o
  have grad (y) (hy : y∈B) : fderiv ℝ f y=L := by
    apply clm_basis_ext; intro i
    exact op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := partialD i f) (convex_ball _ _).isPreconnected
      (fun z hz => ((pd_smooth (sm z hz) i).differentiableAt (by simp)).differentiableWithinAt)
      (fun {z} hz => clm_basis_ext (fun j => hess z hz i j)) hy mark
  refine ⟨L,f o-L o,?_⟩
  filter_upwards [op.mem_nhds mark] with y hy
  have h := op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun z => f z-L z) (convex_ball _ _).isPreconnected
    (fun z hz => ((sm z hz).differentiableAt (by simp) |>.sub L.differentiableAt).differentiableWithinAt)
    (fun {z} hz => by rw [fderiv_sub ((sm z hz).differentiableAt (by simp)) L.differentiableAt,
      grad z hz,L.hasFDerivAt.fderiv,sub_self]; rfl) hy mark
  change f y-L y=f o-L o at h; linarith


end
end Ericksen.Local
