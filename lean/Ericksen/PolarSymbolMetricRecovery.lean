import Ericksen.PolarUniformAngleGradient
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Linear cofactor operation for a symmetric two-by-two matrix packed
in the order 00, 01, 11. Applying it twice is the identity. -/
def polePackedCof (G : Sym) : Sym := ![G 2,-G 1,G 0]

/-- The finite target symbol recovers the actual quotient metric, using
the signed density and the two speeds, at every nonsingular reading. -/
theorem pole_metric_from_symbol (s t : OrbitSection) (p : P) (ns : s.speed p≠0) (nt : t.speed p≠0)
    (nd : t.density p≠0) :
    t.metric p=(t.density p/(s.speed p*t.speed p)) • polePackedCof (fluxSymbol (t.density p) (s.speed p) (t.metric p)) := by
  have sq:=density_square t p nt
  have disc : discr (t.metric p)≠0 := by intro h;rw [h,mul_zero] at sq;exact pow_ne_zero 2 nd sq
  have factor (v : ℝ) : v=t.density p/(s.speed p*t.speed p)*(t.density p*s.speed p*(v/discr (t.metric p))) := by
    field_simp [ns,nt,disc];linear_combination -(s.speed p*v)*sq
  ext j;fin_cases j <;> simp [polePackedCof,fluxSymbol,inverseForm,neg_div,mul_neg] <;> exact factor _

/-- Both measured pressure-symbol limits determine the speed and the
normalized transverse metric. The recovered values depend only on the two
symbols and signed height, hence are common across the angular cover. -/
theorem pole_two_symbols_recover {s t : ℕ → OrbitSection} (p : P)
    {a H W α : ℝ} {C : Sym} (pa : 0<a) (nh : H≠0) (na : α≠0)
    (src : Tendsto (fun n => (s n).speed p) atTop (𝓝 (H^2)))
    (sden : Tendsto (fun n => (s n).density p) atTop (𝓝 (a*H)))
    (smet : Tendsto (fun n => (s n).metric p) atTop (𝓝 (a • (![1,0,1]:Sym))))
    (tgt : Tendsto (fun n => (t n).speed p) atTop (𝓝 W))
    (tden : Tendsto (fun n => (t n).density p) atTop (𝓝 (a*H)))
    (first : Tendsto (fun n => fluxSymbol ((s n).density p) ((t n).speed p) ((s n).metric p)) atTop (𝓝 (α • (![1,0,1]:Sym))))
    (second : Tendsto (fun n => fluxSymbol ((t n).density p) ((s n).speed p) ((t n).metric p)) atTop (𝓝 C)) :
    W=α/H ∧ 0<W ∧ Tendsto (fun n => (t n).metric p) atTop (𝓝 (a • ((H/(H^2*W)) • polePackedCof C))) := by
  have unique:=tendsto_nhds_unique first (flux_limit pa.ne' (by change (1:ℝ)*1-0^2≠0;norm_num : discr (![1,0,1]:Sym)≠0) sden tgt smet)
  have entry:=congrFun unique 0
  change α*1=H*W*(1/((1:ℝ)*1-0^2)) at entry
  norm_num at entry
  have eq : W=α/H := (eq_div_iff nh).mpr (by linarith)
  have nn : 0≤W := ge_of_tendsto' tgt fun n => (Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_self_nonneg ((t n).velocity p i))
  have pw : 0<W := lt_of_le_of_ne nn (eq ▸ (div_ne_zero na nh).symm)
  have cof : Continuous polePackedCof := continuous_pi fun i => by fin_cases i <;> first | exact continuous_apply _ | exact (continuous_apply _).neg
  have raw := (tden.div (src.mul tgt) (mul_ne_zero (pow_ne_zero 2 nh) pw.ne')).smul (cof.continuousAt.tendsto.comp second)
  have rd : a*H/(H^2*W)=a*(H/(H^2*W)) := by ring
  rw [rd,←smul_smul] at raw
  refine ⟨eq,pw,raw.congr' ?_⟩
  filter_upwards [src.eventually_ne (pow_ne_zero 2 nh),tgt.eventually_ne pw.ne',tden.eventually_ne (mul_ne_zero pa.ne' nh)] with n hn hm hd
  exact (pole_metric_from_symbol (s n) (t n) p hn hm hd).symm

/-- At every point of the interior log disk, the physical linear phase
estimate forces the unscaled Cartesian phase of a polar zoom to vanish in the limit. -/
theorem pole_zoom_cartesian_vanish {d c q U w S e} (g : DevelopedPolarFamily d c q U w S)
    (ctl : PoleLinearControl g e) (δ h : ℕ → ℝ) (k : ℕ → ℤ) (pd : ∀ n,0<δ n)
    (rate : Tendsto δ atTop (𝓝 0)) (sign : ∀ᶠ n in atTop,3/4≤|h n| ∧ 0<Real.cos e*h n)
    (p : P) (hp : p∈poleLogDisk (Real.log (3/2))) :
    Tendsto (fun n => poleDevelopedCartesian g (poleZoomLabel (δ n) (h n) (k n) (sliceMap p))) atTop (𝓝 0) := by
  obtain ⟨C,pC,_,bound⟩:=ctl
  let y n:=poleZoomLabel (δ n) (h n) (k n) (sliceMap p)
  have est : ∀ᶠ n in atTop,polePlaneAmplitude (poleDevelopedCartesian g (y n))≤(2*C*Real.exp (p 0))*δ n := by
    filter_upwards [sign] with n hn
    obtain ⟨lo,hem,_⟩:=pole_zoom_shell_radius (pd n) le_rfl hn.1 (k n) p ((Real.lt_log_iff_exp_lt (by norm_num)).mp hp) w
    have side : 0<Real.cos e*Real.cos (tubeShellLabel w (y n)).val.1 := by
      rcases mul_pos_iff.mp hn.2 with s|s <;> rcases mul_pos_iff.mp hem with t|t
      · exact mul_pos s.1 t.2
      · linarith [s.2,t.1]
      · linarith [s.2,t.1]
      · exact mul_pos_of_neg_of_neg s.1 t.2
    have raw:=bound (y n) side
    have rad : Real.exp (y n 0)=δ n*Real.exp (p 0) := by simp [y,poleZoomLabel,sliceMap,Real.exp_add,Real.exp_log (pd n)]
    rw [rad] at raw
    have sq : (1:ℝ)/2≤(Real.exp (tubeLogPolar (y n) 1))^2 := by nlinarith only [lo,sq_nonneg (Real.exp (tubeLogPolar (y n) 1)-3/4)]
    have mul:=mul_le_mul_of_nonneg_left sq (Real.sqrt_nonneg _ : 0≤polePlaneAmplitude (poleDevelopedCartesian g (y n)))
    change polePlaneAmplitude (poleDevelopedCartesian g (y n))*(1/2)≤polePlaneAmplitude (poleDevelopedCartesian g (y n))*_ at mul
    nlinarith only [raw,mul]
  apply tendsto_pi_nhds.mpr;intro i
  apply squeeze_zero_norm' _ (by simpa using rate.const_mul (2*C*Real.exp (p 0)))
  filter_upwards [est] with n hn
  apply le_trans _ hn
  let v:=poleDevelopedCartesian g (y n)
  change |v i|≤Real.sqrt ((v 0)^2+(v 1)^2)
  rw [←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt;fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

end
end Ericksen.Plane.Dilation
