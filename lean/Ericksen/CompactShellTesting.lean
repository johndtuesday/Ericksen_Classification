import Ericksen.ShellEnergyDivergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- The divergence of any C¹ angular current is continuous on its patch. -/
theorem shell_div_continuous (J : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (reg : ∀ z∈D,ContDiffAt ℝ 1 J z) : ContinuousOn (shellDiv J) D := by
  intro z hz
  have a:=((reg z hz).fst.fderiv_right (m:=0) (by decide)).clm_apply (contDiffAt_const (c:=((1,0) : ℝ × ℝ)))
  have b:=((reg z hz).snd.fderiv_right (m:=0) (by decide)).clm_apply (contDiffAt_const (c:=((0,1) : ℝ × ℝ)))
  exact (a.add b).continuousAt.continuousWithinAt

/-- The integral of a C¹ current's divergence is exactly its four
oriented edge fluxes on a finite angular band. -/
theorem shell_div_boundary (J : ℝ × ℝ → ℝ × ℝ) (δ L : ℝ) (hw : δ≤Real.pi-δ) (hl : 0≤L)
    (reg : ∀ z∈shellBand δ L,ContDiffAt ℝ 1 J z) :
    (∫ z in shellBand δ L,shellDiv J z)=shellBoundary J δ L := by
  let a : ℝ × ℝ:=(δ,-L);let b : ℝ × ℝ:=(Real.pi-δ,L)
  have incl (z : ℝ × ℝ) (h : z∈Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 \ (∅ : Set (ℝ × ℝ))) : z∈shellBand δ L:=
    ⟨⟨h.1.1.1.le,h.1.2.1.le⟩,⟨h.1.1.2.le,h.1.2.2.le⟩⟩
  exact integral_divergence_prod_Icc_of_hasFDerivWithinAt_off_countable_of_le (fun z=>(J z).1) (fun z=>(J z).2) _ _ a b
    ⟨hw,show -L≤L by linarith⟩ ∅ countable_empty
    (fun z h=>(reg z h).fst.continuousAt.continuousWithinAt) (fun z h=>(reg z h).snd.continuousAt.continuousWithinAt)
    (fun z h=>((reg z (incl z h)).fst.differentiableAt le_rfl).hasFDerivAt)
    (fun z h=>((reg z (incl z h)).snd.differentiableAt le_rfl).hasFDerivAt)
    ((shell_div_continuous J _ reg).integrableOn_compact isCompact_Icc)

/-- Vanishing normal currents on all four edges give a zero boundary
term for the compact test, including at the corners. -/
theorem shell_boundary_zero (J : ℝ × ℝ → ℝ × ℝ) (δ L : ℝ)
    (polar : ∀ t,(J (δ,t)).1=0 ∧ (J (Real.pi-δ,t)).1=0)
    (angular : ∀ s,(J (s,L)).2=0 ∧ (J (s,-L)).2=0) : shellBoundary J δ L=0 := by
  simp [shellBoundary,fun s=>(angular s).1,fun s=>(angular s).2,fun t=>(polar t).1,fun t=>(polar t).2]

/-- Completing three squares absorbs the two cutoff cross terms and
the signed drift into half of the principal energy. -/
theorem shell_energy_absorb (A ω e l m w T P : ℝ) (ha : ω^2≤A) :
    (1/2:ℝ)*e^2*(T^2+A*P^2)≤
      e^2*(T^2+A*P^2+5*ω*w*P-6*w^2)+2*e*w*(l*T+A*m*P)+31*e^2*w^2+4*w^2*(l^2+A*m^2) := by
  have a : 0≤A:=le_trans (sq_nonneg _) ha
  nlinarith only [sq_nonneg (e*T/2+2*l*w),mul_nonneg a (sq_nonneg (e*P/2+2*m*w)),
    sq_nonneg (e*ω*P/2+5*e*w),sq_nonneg (e*T),mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (e*P))]

/-- The pointwise Caccioppoli inequality under the homogeneous angular
equation; the zero-order cost is independent of the signed spin. -/
theorem shell_test_inequality (v η : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ)
    (vr : ContDiffAt ℝ 2 (Function.uncurry v) z) (er : ContDiffAt ℝ 1 (Function.uncurry η) z)
    (hs : 0<Real.sin z.1) (law : shellOperator ω v z.1 z.2=0) :
    (1/2:ℝ)*(η z.1 z.2)^2*shellGradientEnergy v ω z≤
    shellDiv (shellTestFlux v η ω) z+31*(η z.1 z.2)^2*(Real.sin z.1*v z.1 z.2^2)+
    4*(Real.sin z.1*v z.1 z.2^2)*((shellT η z.1 z.2)^2+shellA ω z.1*(shellP η z.1 z.2)^2) := by
  rw [shell_test_divergence v η ω z.1 z.2 vr er hs.ne' law]
  have a : ω^2≤shellA ω z.1:=le_add_of_nonneg_left (inv_nonneg.mpr (sq_nonneg _))
  have est:=shell_energy_absorb _ ω (η z.1 z.2) (shellT η z.1 z.2) (shellP η z.1 z.2) (v z.1 z.2)
    (shellT v z.1 z.2) (shellP v z.1 z.2) a
  unfold shellGradientEnergy
  linear_combination (norm:=ring_nf <;> exact le_rfl) Real.sin z.1*est
end
end Ericksen.Plane.Dilation
