import Ericksen.ShellCutoffCost

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- Continuity and positivity of the principal energy on the entire open
cover require only a C² scalar and an interior colatitude. -/
theorem shell_gradient_continuous (v : ℝ → ℝ → ℝ) (ω : ℝ)
    (reg : ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry v) z) :
    ContinuousOn (shellGradientEnergy v ω) shellStrip ∧ ∀ z∈shellStrip,0≤shellGradientEnergy v ω z := by
  have s : Continuous (fun z : ℝ × ℝ=>Real.sin z.1):=Real.continuous_sin.comp continuous_fst
  constructor
  · intro z hz
    have ns:=(Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
    obtain ⟨t,p⟩:=shell_partial_regular v 1 z (reg z hz)
    have a : ContinuousAt (fun z : ℝ × ℝ=>shellA ω z.1) z:=((s.continuousAt.pow 2).inv₀ (pow_ne_zero 2 ns)).add continuousAt_const
    exact (s.continuousAt.mul ((t.continuousAt.pow 2).add (a.mul (p.continuousAt.pow 2)))).continuousWithinAt
  · intro z hz
    exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).le
      (add_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))

/-- Uniform bound for cutoff-weighted principal energy. Only the spherical
mass of v is assumed finite; the polar error uses the pointwise O(sin θ) bound. -/
theorem shell_weighted_gradient_bound (v : ℝ → ℝ → ℝ) (ω C L : ℝ) (large : 1≤L)
    (reg : ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry v) z)
    (eq : ∀ z∈shellStrip,shellOperator ω v z.1 z.2=0)
    (pole : ∀ z∈shellStrip,|v z.1 z.2|≤C*Real.sin z.1)
    (mass : IntegrableOn (fun z : ℝ × ℝ=>Real.sin z.1*v z.1 z.2^2) shellStrip) :
    let E:=shellGradientEnergy v ω;let η:=shellCutoff (1/L) L
    (∫ z in shellBand (1/L) L,(η z.1 z.2)^2*E z)≤
      62*(∫ z in shellStrip,Real.sin z.1*v z.1 z.2^2)+16*Real.pi*C^2*(5+4*ω^2) := by
  intro E η
  let D:=shellBand (1/L) L;let J:=shellTestFlux v η ω
  let m:=fun z : ℝ × ℝ=>Real.sin z.1*v z.1 z.2^2
  let B:=4*C^2*(5+4*ω^2)/L
  have lp : 0<L:=by linarith
  have hd : 0<1/L:=by positivity
  have hw : 1/L≤Real.pi-1/L:=by have h:=(div_le_one lp).mpr large;linarith [Real.pi_gt_three]
  have inc : D⊆shellStrip:=shell_band_subset _ _ hd
  have hs (z) (hz : z∈D):=Real.sin_pos_of_pos_of_lt_pi (inc hz).1.1 (inc hz).1.2
  have er (z) (hz : z∈D):= (shell_cutoff_jets (1/L) L z.1 z.2 (hs z hz).ne').1
  have jr (z) (hz : z∈D):=shell_test_flux_regular v η ω z (reg z (inc hz)) (er z hz) (hs z hz).ne'
  have di : IntegrableOn (shellDiv J) D:=(shell_div_continuous J D jr).integrableOn_compact isCompact_Icc
  have ie : IntegrableOn (fun z : ℝ × ℝ=>(η z.1 z.2)^2*E z) D:=by
    have sm : ContinuousOn (Function.uncurry η) D:=fun z hz=>(er z hz).continuousAt.continuousWithinAt
    exact ((sm.pow 2).mul ((shell_gradient_continuous v ω reg).1.mono inc)).integrableOn_compact isCompact_Icc
  have mi : IntegrableOn m D:=mass.mono_set inc
  have bi : IntegrableOn (fun _ : ℝ × ℝ=>B) D:=integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have pos (z) (hz : z∈shellStrip) : 0≤m z:=mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).le (sq_nonneg _)
  have point (z) (hz : z∈D) : (1/2:ℝ)*((η z.1 z.2)^2*E z)≤shellDiv J z+31*m z+B:=by
    have est:=shell_test_inequality v η ω z (reg z (inc hz)) (er z hz) (hs z hz) (eq z (inc hz))
    have cost:=shell_cutoff_error ω C L large z hz (v z.1 z.2) (pole z (inc hz))
    obtain ⟨e0,e1,_,_⟩:=shell_cutoff_bounds (1/L) L hd lp z hz
    have sq : (η z.1 z.2)^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ e0 e1 2
    change _≤shellDiv J z+31*(η z.1 z.2)^2*m z+_ at est
    change _≤shellDiv J z+31*m z+4*C^2*(5+4*ω^2)/L
    have mass_le:=mul_le_mul_of_nonneg_right sq (pos z (inc hz))
    dsimp only [η,E,m,one_mul] at est mass_le ⊢
    dsimp only at cost
    linear_combination (norm:=ring_nf <;> exact le_rfl) est+4*cost+31*mass_le
  have mono:=setIntegral_mono_on (ie.const_mul (1/2:ℝ)) ((di.add (mi.const_mul 31)).add bi) measurableSet_Icc point
  have edge:=shell_cutoff_edges (1/L) L (Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])).ne' lp.ne'
  have zero : (∫ z in D,shellDiv J z)=0:=by
    rw [shell_div_boundary _ _ _ hw lp.le jr]
    exact shell_boundary_zero J _ _ (fun t=>by simp only [J,shellTestFlux,η,(edge.1 t).1,(edge.1 t).2,zero_pow (by decide : 2≠0),mul_zero,zero_mul,and_self])
      (fun s=>by simp only [J,shellTestFlux,η,(edge.2 s).1,(edge.2 s).2,zero_pow (by decide : 2≠0),mul_zero,zero_mul,and_self])
  simp only [Pi.add_apply] at mono
  rw [integral_add (f:=fun z=>shellDiv J z+31*m z) (di.add (mi.const_mul 31)) bi,integral_add di (mi.const_mul 31),integral_const_mul,integral_const_mul,setIntegral_const,zero,zero_add,smul_eq_mul] at mono
  have mp : (∫ z in D,m z)≤∫ z in shellStrip,m z:=
    setIntegral_mono_set (s:=D) (t:=shellStrip) mass ((ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet shellStrip)).mono pos) (Eventually.of_forall fun z hz=>inc hz)
  have area:=shell_band_volume (1/L) L hd.le hw lp.le
  have cost : volume.real D*B≤8*Real.pi*C^2*(5+4*ω^2):=by
    calc volume.real D*B ≤ (2*Real.pi*L)*B := mul_le_mul_of_nonneg_right area (by dsimp [B];positivity)
         _ = _ := by dsimp [B];field_simp;ring
  change (∫ z in D,(η z.1 z.2)^2*E z)≤62*(∫ z in shellStrip,m z)+16*Real.pi*C^2*(5+4*ω^2)
  linarith only [mono,mp,cost]

/-- A homogeneous C² solution with finite spherical squared mass and
|v|≤C sin θ has finite global principal energy, including the inverse-sine
longitude weight. The gradient at the poles is unrestricted. -/
theorem shell_global_gradient (v : ℝ → ℝ → ℝ) (ω C : ℝ)
    (reg : ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry v) z)
    (eq : ∀ z∈shellStrip,shellOperator ω v z.1 z.2=0)
    (pole : ∀ z∈shellStrip,|v z.1 z.2|≤C*Real.sin z.1)
    (mass : IntegrableOn (fun z : ℝ × ℝ=>Real.sin z.1*v z.1 z.2^2) shellStrip) :
    IntegrableOn (shellGradientEnergy v ω) shellStrip := by
  let E:=shellGradientEnergy v ω
  let B:=62*(∫ z in shellStrip,Real.sin z.1*v z.1 z.2^2)+16*Real.pi*C^2*(5+4*ω^2)
  obtain ⟨sm,pos⟩:=shell_gradient_continuous v ω reg
  apply shell_integrable_of_band_bound E (16*B) sm pos
  intro n
  let L:=(n:ℝ)+1;let W:=4*L;let η:=shellCutoff (1/W) W
  let D:=shellBand (1/L) L;let A:=shellBand (1/W) W
  have hl : 1≤L:=by dsimp [L];simp
  have hw : 1≤W:=by dsimp [W];linarith
  have inc : D⊆A:=fun z hz=>(shell_cutoff_inner L hl z hz).1
  have wpos : 0<W:=by linarith
  have sub : A⊆shellStrip:=shell_band_subset _ _ (by positivity)
  have test:=shell_weighted_gradient_bound v ω C W hw reg eq pole mass
  let g:=fun z : ℝ × ℝ=>η z.1 z.2^2*E z
  have wp (z) (hz : z∈A) : 0≤g z:=mul_nonneg (sq_nonneg _) (pos z (sub hz))
  have wi : IntegrableOn g A:=by
    have ec : ContinuousOn (Function.uncurry η) A:=fun z h=>((shell_cutoff_jets _ _ _ _ (Real.sin_pos_of_pos_of_lt_pi (sub h).1.1 (sub h).1.2).ne').1).continuousAt.continuousWithinAt
    exact ((ec.pow 2).mul (sm.mono sub)).integrableOn_compact isCompact_Icc
  have t1:=setIntegral_mono_set (s:=D) (t:=A) wi ((ae_restrict_mem (measurableSet_Icc : MeasurableSet A)).mono wp) (Eventually.of_forall fun z hz=>inc hz)
  have ei : IntegrableOn E D:=(sm.mono (inc.trans sub)).integrableOn_compact isCompact_Icc
  have t2:=setIntegral_mono_on (ei.const_mul (1/16:ℝ)) (wi.mono_set inc) measurableSet_Icc (fun z (hz : z∈D)=>by
    have c:= (shell_cutoff_inner L hl z hz).2
    change (1/16:ℝ)*E z≤η z.1 z.2^2*E z
    apply mul_le_mul_of_nonneg_right _ (pos z (sub (inc hz)))
    nlinarith [sq_nonneg (η z.1 z.2-1/4)])
  rw [integral_const_mul] at t2
  change (∫ z in A,g z)≤B at test
  change (∫ z in D,E z)≤16*B
  linarith only [t2,t1,test]
end
end Ericksen.Plane.Dilation
