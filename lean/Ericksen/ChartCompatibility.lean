import Ericksen.FramePatch
import Ericksen.FrameProjector
import Ericksen.FrameMeasurements

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility Matrix Cartesian
open scoped ContDiff

/-- Complex reduced compatibility at the fixed spectral coefficients. -/
def ideal (d : Vec 3) :=
  reducedIdeal (circuit d (geometricRhs d))
    (seeds d (geometricRhs d) ∪ {P | ∃ i j l, P = defect (circuit d (geometricRhs d)) bracketPoly i j l})

private lemma velocity_coords (e : Fin 3 → V → V) (i a : Fin 3) :
    velocity e (fun b (z : V) => z b) i a = fun z => e i z a := by
  funext z
  change fderiv ℝ (ContinuousLinearMap.proj a : V →L[ℝ] ℝ) z (e i z) = _
  rw [(ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.fderiv]
  rfl

private lemma tensor_eigen (d : Vec 3) (hd : ∀ i, 0 < d i) (U : V → Mat) (i : Fin 3) :
    tensor (eigenFrame d U) d i = fun z => BlockStress.conjugate (U z) (diagonal (basisVector i)) := by
  funext z; ext a b
  change U z a i * Real.sqrt (d i) * (U z b i * Real.sqrt (d i)) / d i = _
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (hd i).le,mul_div_cancel_right₀ _ (hd i).ne']
  simp [BlockStress.conjugate,Matrix.mul_apply,diagonal_apply,basisVector]

private def form (T : V → Mat) (z : V) : V →L[ℝ] ℝ :=
  ∑ i, divergence T z i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

private lemma form_apply (T : V → Mat) (z v : V) : form T z v = dot (divergence T z) v := by
  simp [form,dot,ContinuousLinearMap.sum_apply]

private lemma has_pressure (T : V → Mat) (p : V → ℝ) {z : V} (dp : DifferentiableAt ℝ p z)
    (bal : ∀ i, divergence T z i = fderiv ℝ p z (basisVector i)) : HasFDerivAt p (form T z) z := by
  apply dp.hasFDerivAt.congr_fderiv
  ext v
  rw [form_apply]
  conv_lhs => rw [← basis_sum v]
  simp only [map_sum,map_smul,smul_eq_mul,dot,bal]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private lemma pressure_two {O : Set V} (op : IsOpen O) (T : V → Mat) (p : V → ℝ)
    (hs : ∀ z ∈ O, ∀ i j, ContDiffAt ℝ ∞ (fun y => T y i j) z)
    (bal : ∀ z ∈ O, HasFDerivAt p (form T z) z) {z : V} (hz : z ∈ O) : ContDiffAt ℝ 2 p z := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨form T,⟨O,op.mem_nhds hz,bal⟩,?_⟩
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  apply ContDiffAt.sum
  intro j _
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact (((hs z hz i j).of_le le2).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := basisVector j))

/-- The smooth bracket and first-row data on a real open patch. -/
structure SmoothSystem (P : Set V) (e : Fin 3 → V → V) (x : V → Vec 9) (d : Vec 3) : Prop where
  op : IsOpen P
  spec : Spectrum d
  hx : ∀ z ∈ P, ∀ j, ContDiffAt ℝ ∞ (fun y => x y j) z
  he : ∀ z ∈ P, ∀ j, ContDiffAt ℝ ∞ (e j) z
  hb : ∀ z ∈ P, ∀ p, bracket (e (lo p)) (e (hi p)) z = ∑ k, x z (idx p k) • e k z
  raw : ∀ z ∈ P, principal d (jet e x z) = fun j => eval (x z) (geometricRhs d j)

/-- Equilibrium and a smooth eigenframe yield the initial real system on one patch. -/
theorem chart_smooth_system (c : Chart) (inc : incompressible c)
    (d : Vec 3) (positive : ∀ i, 0 < d i) (distinct : Function.Injective d) (U : V → Mat)
    (frame : ∀ᶠ z in 𝓝 (c.place c.base).coords, (U z).transpose * U z = 1 ∧
      spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) :
    ∃ P : Set V, (c.place c.base).coords ∈ P ∧ P ⊆ c.target ∧
      SmoothSystem P (eigenFrame d U) (measured (eigenFrame d U) d) d := by
  let e := eigenFrame d U
  let x := measured e d
  have units := fun i => (positive i).ne'
  have spec : Spectrum d := ⟨units 0,units 1,units 2,sub_ne_zero.mpr (distinct.ne (by decide)),
    sub_ne_zero.mpr (distinct.ne (by decide)),sub_ne_zero.mpr (distinct.ne (by decide))⟩
  obtain ⟨p,_,N,on,bn,tn,hp⟩ := Local.Spectrum.frame_pressures c inc d distinct U
    (frame.mono fun z hz => ⟨hz.1,hz.2.1⟩)
  obtain ⟨O,oo,bo,subO,hO⟩ := BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) frame
  let P := O ∩ N
  have op : IsOpen P := oo.inter on
  have he (z) (hz : z ∈ P) (i) : ContDiffAt ℝ ∞ (e i) z :=
    contDiffAt_pi.mpr fun j => ((hO z hz.1).2.2 j i).mul contDiffAt_const
  have gr (z) (hz : z ∈ P) := chart_grams c d positive U (subO hz.1) (hO z hz.1).1 (hO z hz.1).2.1
  have hb (z) (hz : z ∈ P) := measured_brackets e d units z (gr z hz).1
  let material := of_development op e x (fun b z => inverseCoord c z b) (fun _ => 1)
    (fun _ => one_ne_zero) he (fun z hz b =>
      (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt.comp z
        (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (subO hz.1)))) hb (fun z hz => (gr z hz).2)
  let current := of_development op e x (fun b z => z b) d units he
    (fun _ _ b => (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).contDiff.contDiffAt) hb
    (fun z hz => by simpa only [velocity_coords] using (gr z hz).1)
  have bal (z) (hz : z ∈ P) (i) : HasFDerivAt (p i) (form (tensor e d i) z) z := by
    apply has_pressure
    · exact (hp z hz.2 i).1
    · rw [show tensor e d i = _ from tensor_eigen d positive U i]
      exact (hp z hz.2 i).2
  have smoothP (z) (hz : z ∈ P) (i) : ContDiffAt ℝ 2 (p i) z := by
    apply pressure_two op (tensor e d i) (p i) _ (fun y hy => bal y hy i) hz
    intro y hy a b
    exact (((contDiffAt_pi.mp (he y hy i) a).mul (contDiffAt_pi.mp (he y hy i) b)).div_const _)
  have hx (y) (hy : y ∈ P) := measured_smooth e d y (he y hy)
  refine ⟨P,⟨bo,bn⟩,fun _ hz => subO hz.1,op,spec,hx,he,?_,?_⟩
  · intro y hy p
    fin_cases p <;> exact hb y hy _ _
  intro z hz
  apply initial_equations op e x d material current (fun a => p a.castSucc) _
    (fun y hy a => smoothP y hy a.castSucc) hz (fun j => (hx z hz j).differentiableAt (by simp))
    (fun j => (he z hz j).differentiableAt (by simp)) (hb z hz)
  intro y hy a j
  have rule := projector_work e d units (x y) y (gr y hy).1
    (fun i => (he y hy i).differentiableAt (by simp))
    (fun i m b => by simpa only [current,of_development,velocity_coords] using current.connection y hy i m b) a j
  rw [along,(bal y hy a.castSucc).fderiv,form_apply,rule]

/-- From the original chart and a smooth fixed simple-spectrum eigenframe on
a current germ, the actual 9+6+2 readings annihilate the complex radical on
one open neighborhood. No determining equation or pressure primitive is an input. -/
theorem chart_compatibility (c : Chart) (inc : incompressible c)
    (d : Vec 3) (positive : ∀ i, 0 < d i) (distinct : Function.Injective d) (U : V → Mat)
    (frame : ∀ᶠ z in 𝓝 (c.place c.base).coords, (U z).transpose * U z = 1 ∧
      spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      ∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) :
    near c.target (c.place c.base).coords fun z => ∀ Q ∈ ideal d,
      eval (fun j => (state17 (eigenFrame d U) (measured (eigenFrame d U) d) z j : ℂ)) Q = 0 := by
  obtain ⟨P,base,sub,h⟩ := chart_smooth_system c inc d positive distinct U frame
  exact ⟨P,h.op,base,sub,fun _ hz => geometric_compatibility h.op h.spec h.hx h.he h.hb h.raw hz⟩

end
end Ericksen.Frame
