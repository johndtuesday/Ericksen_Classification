import Ericksen.FiniteEnergyShellFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- Dominated convergence for varying densities on the expanding physical
bands. Only continuity on each compact band and a common integrable bound
on the strip are required. -/
theorem shell_band_dominated_limit (g : ℕ → ℝ × ℝ → ℝ) (f b : ℝ × ℝ → ℝ)
    (dom : IntegrableOn b shellStrip) (pos : ∀ z∈shellStrip,0≤b z)
    (reg : ∀ n : ℕ,ContinuousOn (g n) (shellBand (1/((n:ℝ)+1)) (n+1)))
    (bound : ∀ n : ℕ,∀ z∈shellBand (1/((n:ℝ)+1)) (n+1),|g n z|≤b z)
    (lim : ∀ z∈shellStrip,Tendsto (fun n=>g n z) atTop (𝓝 (f z))) :
    Tendsto (fun n : ℕ=>∫ z in shellBand (1/((n:ℝ)+1)) (n+1),g n z) atTop (𝓝 (∫ z in shellStrip,f z)) := by
  classical
  let D:=fun n : ℕ=>shellBand (1/((n:ℝ)+1)) (n+1)
  have sub (n) : D n⊆shellStrip:=shell_band_subset _ _ (by positivity)
  have meas (n) : MeasurableSet (D n):=measurableSet_Icc
  have mem:=ae_restrict_mem (μ:=volume) (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet shellStrip)
  let u:=fun n : ℕ=>(D n).indicator (g n)
  have h:=tendsto_integral_of_dominated_convergence (μ:=volume.restrict shellStrip) (F:=u) (f:=f) b (fun n=>by
    rw [show u n=(D n).indicator (g n) from rfl,aestronglyMeasurable_indicator_iff (meas n),Measure.restrict_restrict_of_subset (sub n)]
    exact (reg n).aestronglyMeasurable (meas n)) dom (fun n=>by
    filter_upwards [mem] with z hz
    by_cases e : z∈D n
    · simpa only [u,indicator_of_mem e,Real.norm_eq_abs] using bound n z e
    · simpa only [u,indicator_of_not_mem e,norm_zero] using pos z hz) (by
      filter_upwards [mem,shell_band_exhaustion.ae_eventually_mem] with z hz hseq
      exact (lim z hz).congr' (hseq.mono fun n hn=>(indicator_of_mem hn (g n)).symm))
  have eq (n) : (∫ z in shellStrip,u n z)=∫ z in D n,g n z:=by
    change (∫ z in shellStrip,(D n).indicator (g n) z)=_
    rw [integral_indicator (meas n),Measure.restrict_restrict_of_subset (sub n)]
  simpa only [eq] using h

/-- If mass and principal energy are integrable, the full weighted
divergence of the longitude multiplier has a common L¹ bound independent
of both cuts. The sine factor in the polar flux cancels the cutoff growth. -/
theorem shell_drift_domination (v : ℝ → ℝ → ℝ) (ω L : ℝ) (large : 1≤L) (z : ℝ × ℝ) (hz : z∈shellBand (1/L) L)
    (reg : ContDiffAt ℝ 2 (Function.uncurry v) z) (law : shellOperator ω v z.1 z.2=0) :
    let J:=shellCurrents v ω;let η:=shellCutoff (1/L) L;let E:=shellGradientEnergy v ω z
    |shellDiv (fun y=>η y.1 y.2 • J y) z|≤(|5*ω|+3)*E+6*(Real.sin z.1*v z.1 z.2^2) := by
  intro J η E
  have lp : 0<L:=by linarith
  have hd : 0<1/L:=by positivity
  have mem:=shell_band_subset _ _ hd hz
  let S:=Real.sin z.1;let M:=S*v z.1 z.2^2
  have hs : 0<S:=Real.sin_pos_of_pos_of_lt_pi mem.1.1 mem.1.2
  have a:=Real.sin_pos_of_pos_of_lt_pi hd (lt_of_le_of_lt hz.1.1 mem.1.2)
  obtain ⟨e0,e1,ltb,lgb⟩:=shell_cutoff_bounds (1/L) L hd lp z hz
  obtain ⟨ep,ee,jt,jp⟩:=shell_energy_flux_bounds v ω z mem (reg.differentiableAt (by decide))
  have mp : 0≤M:=mul_nonneg hs.le (sq_nonneg _)
  have en : 0≤E:=ep.trans ee
  have de : shellDiv J z=(5*ω)*shellSquare v z:=by
    simpa only [J,shellDiv,shellSquare,mul_assoc] using shell_current_divergence v ω z reg hs.ne' law
  rw [shell_weight_div η J z ((shell_cutoff_jets _ _ _ _ hs.ne').1.differentiableAt le_rfl)
    ((shell_first_flux_regular v ω z reg hs.ne').differentiableAt le_rfl),de]
  let a0:=η z.1 z.2*((5*ω)*shellSquare v z);let a1:=shellT η z.1 z.2*(J z).1;let a2:=shellP η z.1 z.2*(J z).2
  have h0 : |a0|≤|5*ω| * E:=by
    dsimp only [a0];rw [abs_mul,abs_mul,abs_of_nonneg e0,abs_of_nonneg ep]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) ep) e1).trans (mul_le_mul_of_nonneg_left ee (abs_nonneg _))
  have h1 : |a1|≤E:=by
    dsimp only [a1];rw [abs_mul]
    have c:=mul_le_mul ltb jt (abs_nonneg _) (div_nonneg a.le (sq_nonneg _))
    apply c.trans
    have d : Real.sin (1/L)/S≤1:=(div_le_one hs).mpr (shell_cut_sin_le _ _ hd.le hz.1.1 hz.2.1)
    calc Real.sin (1/L)/S^2*(S*E) = Real.sin (1/L)/S*E := by field_simp [hs.ne'];ring
         _ ≤ _ := mul_le_of_le_one_left en d
  have h2 : |a2|≤2*(3*M+E):=by
    dsimp only [a2];rw [abs_mul]
    exact (mul_le_mul lgb jp (abs_nonneg _) (by positivity)).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ lp).mpr (by linarith)) (by dsimp only [M] at mp ⊢;linarith))
  change |a0+a1+a2|≤(|5*ω|+3)*E+6*M
  linarith only [abs_add_le (a0+a1) a2,abs_add_le a0 a1,h0,h1,h2]

/-- For a homogeneous C² solution of finite spherical mass and finite
principal energy, the signed longitude-square integral over the entire
open cover vanishes. No boundary value or pole gradient estimate is assumed. -/
theorem shell_zero_drift_integral (v : ℝ → ℝ → ℝ) (ω : ℝ)
    (reg : ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry v) z)
    (law : ∀ z∈shellStrip,shellOperator ω v z.1 z.2=0)
    (mass : IntegrableOn (fun z : ℝ × ℝ=>Real.sin z.1*v z.1 z.2^2) shellStrip)
    (energy : IntegrableOn (shellGradientEnergy v ω) shellStrip) :
    (5*ω)*(∫ z in shellStrip,shellSquare v z)=0 := by
  let L:=fun n : ℕ=>(n:ℝ)+1;let η:=fun n=>shellCutoff (1/L n) (L n)
  let D:=fun n=>shellBand (1/L n) (L n);let J:=shellCurrents v ω
  let F:=fun n (z : ℝ × ℝ)=>η n z.1 z.2 • J z
  let G:=fun z=>(|5*ω|+3)*shellGradientEnergy v ω z+6*(Real.sin z.1*v z.1 z.2^2)
  have hl (n) : 1≤L n:=by dsimp [L];simp
  have lp (n) : 0<L n:=by linarith [hl n]
  have hd (n) : 0<1/L n:=one_div_pos.mpr (lp n)
  have sub (n) : D n⊆shellStrip:=shell_band_subset _ _ (hd n)
  have hs (z) (h : z∈shellStrip):=Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2
  have er n z (h : z∈shellStrip):=(shell_cutoff_jets (1/L n) (L n) z.1 z.2 (hs z h).ne').1
  have jr z (h : z∈shellStrip):=shell_first_flux_regular v ω z (reg z h) (hs z h).ne'
  have fr n z (h : z∈D n) : ContDiffAt ℝ 1 (F n) z:=(er n z (sub n h)).smul (jr z (sub n h))
  have zero (n) : (∫ z in D n,shellDiv (F n) z)=0:=by
    have hw : 1/L n≤Real.pi-1/L n:=by have hh:=(div_le_one (lp n)).mpr (hl n);linarith [Real.pi_gt_three]
    rw [shell_div_boundary (F n) _ _ hw (lp n).le (fr n)]
    have edge:=shell_cutoff_edges (1/L n) (L n) (Real.sin_pos_of_pos_of_lt_pi (hd n) (by linarith [Real.pi_pos])).ne' (lp n).ne'
    exact shell_boundary_zero _ _ _ (fun t=>by simp only [F,η,(edge.1 t).1,(edge.1 t).2,zero_smul,Prod.fst_zero,and_self])
      (fun s=>by simp only [F,η,(edge.2 s).1,(edge.2 s).2,zero_smul,Prod.snd_zero,and_self])
  have lim:=shell_band_dominated_limit (fun n=>shellDiv (F n)) (fun z=>(5*ω)*shellSquare v z) G
    ((energy.const_mul _).add (mass.const_mul _)) (fun z hz=>by
      have e:=(shell_gradient_continuous v ω reg).2 z hz
      dsimp only [G];exact add_nonneg (mul_nonneg (by positivity) e) (mul_nonneg (by norm_num) (mul_nonneg (hs z hz).le (sq_nonneg _))))
    (fun n=>shell_div_continuous _ _ (fr n)) (fun n z hz=>shell_drift_domination v ω _ (hl n) z hz (reg z (sub n hz)) (law z (sub n hz))) (by
      intro z hz
      have val : shellDiv J z=(5*ω)*shellSquare v z:=by simpa only [shellDiv,J,shellSquare,mul_assoc] using shell_current_divergence v ω z (reg z hz) (hs z hz).ne' (law z hz)
      obtain ⟨a,b,c⟩:=shell_cutoff_limits z hz
      have h:=((a.mul_const (shellDiv J z)).add (b.mul_const (J z).1)).add (c.mul_const (J z).2)
      have eq (n) : shellDiv (F n) z=η n z.1 z.2*shellDiv J z+shellT (η n) z.1 z.2*(J z).1+shellP (η n) z.1 z.2*(J z).2:=
        shell_weight_div _ _ z ((er n z hz).differentiableAt le_rfl) ((jr z hz).differentiableAt le_rfl)
      simp only [eq];simpa only [one_mul,zero_mul,add_zero,val] using h)
  change Tendsto (fun n=>∫ z in D n,shellDiv (F n) z) _ _ at lim
  simp only [zero] at lim
  rw [integral_const_mul] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds
end
end Ericksen.Plane.Dilation
