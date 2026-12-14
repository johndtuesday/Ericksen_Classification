import Ericksen.SparseAngularNorm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Matrix Meridian

/-- Finite-trace and radius bounds along one set accumulating at both
poles calibrate an analytic norm and signed latitude from a physical
germ. Neither density in the interior nor pole values are inputs. -/
theorem sparse_angular_calibration {d : V} {G : P → P} {k u T : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    {N y : ℝ → ℝ} (ng : N =ᶠ[𝓝 u] meridianNormProfile G) (yg : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    {S : Set ℝ} (inside : S ⊆ Ioo (-1:ℝ) 1) (south : (-1:ℝ) ∈ closure S) (north : (1:ℝ) ∈ closure S)
    (samples : ∀ t ∈ S,1≤T^2*N t ∧ N t≤T ∧ 0≤1-(y t)^2 ∧
      k^2*N t*(1-(y t)^2)≤T*(1-t^2)) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ q in 𝓝 (unitMeridian u),G q=![Real.sqrt α*q 0,q 1/(k*α)] := by
  have pos := analytic_volume_norm_positive hu hk m ng yg an ay
  haveI := mem_closure_iff_nhdsWithin_neBot.mp north
  obtain ⟨z,hz⟩ := (show ∀ᶠ t in 𝓝[S] (1:ℝ),t∈S from self_mem_nhdsWithin).exists
  have pT := (pos z (inside hz)).trans_le (samples z hz).2.1
  obtain ⟨C,A,B,al,germ,unique⟩ := physical_norm_analytic_extension hu m
  have eq := unique N an ng
  obtain ⟨_,form⟩ := sparse_legendre_polynomial inside north (C:=C) (A:=A) (B:=B) (T:=T) (by
    intro t ht
    rw [←eq (inside ht),abs_of_pos (pos t (inside ht))]
    exact (samples t ht).2.1)
  let a := C/6-A
  let b := 3*A
  have nf (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : N t=a+b*t^2 := (eq ht).trans (form t)
  have z0 : (0:ℝ)∈Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have ha : 0<a := by simpa only [nf 0 z0,zero_pow (by decide : 2≠0),mul_zero,add_zero] using pos 0 z0
  obtain ⟨v,hv,floor⟩ := polynomial_arc_floor ha (one_div_pos.mpr (sq_pos_of_pos pT)) north (b:=b) (by
    intro t ht
    rw [←nf t (inside ht)]
    exact (div_le_iff₀ (sq_pos_of_pos pT)).mpr (by simpa only [mul_comm] using (samples t ht).1))
  have low (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : v≤legendreExtension C A B t :=
    (floor t (Ioo_subset_Icc_self ht)).trans_eq (form t).symm
  obtain ⟨α,γ,δ,_,_,loc,reg,ct⟩ := physical_latitude_extension_of_floor hu hk m germ ⟨v,hv,low⟩
  let Y := fun t : ℝ => δ+t/(k*α*Real.sqrt (α+γ*t^2))
  have same : EqOn y Y (Ioo (-1:ℝ) 1) := ay.eqOn_of_preconnected_of_eventuallyEq reg isPreconnected_Ioo hu (yg.trans loc.symm)
  have pole (t : ℝ) (ht : t∈closure S) (ep : t∈Icc (-1:ℝ) 1) (tsq : t^2=1) : |Y t|=1 := by
    have cY : ContinuousWithinAt Y S t := (ct t ep).mono (inside.trans Ioo_subset_Icc_self)
    have cw : ContinuousWithinAt (fun x : ℝ => 1-(Y x)^2) S t := continuousWithinAt_const.sub (cY.pow 2)
    have left := ContinuousWithinAt.closure_le ht continuousWithinAt_const cw (fun x hx => by
      rw [←same (inside hx)]; exact (samples x hx).2.2.1)
    have right := ContinuousWithinAt.closure_le ht (continuousWithinAt_const.mul cw)
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub (continuousWithinAt_id.pow 2)) : ContinuousWithinAt (fun x : ℝ => T*(1-x^2)) S t) (fun x hx => by
        change (k^2*v)*(1-(Y x)^2)≤_
        rw [←same (inside hx)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((low x (inside hx)).trans_eq (eq (inside hx)).symm) (sq_nonneg k)) (samples x hx).2.2.1).trans (samples x hx).2.2.2)
    change 0≤1-(Y t)^2 at left
    change k^2*v*(1-(Y t)^2)≤T*(1-t^2) at right
    rw [tsq,sub_self,mul_zero] at right
    have zero := le_antisymm (nonpos_of_mul_nonpos_right right (mul_pos (sq_pos_of_pos hk) hv)) left
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,one_pow]; linarith only [zero])
  obtain ⟨M,upper⟩ := nonnegative_legendre_bounded C A B (fun t ht => hv.le.trans (low t ht))
  apply scalar_arc_calibrates_meridian hu hk m _ Y germ loc al reg ⟨v,M,hv,fun t ht => ⟨low t ht,upper t ht⟩⟩ ct
  · exact pole (-1) south (by constructor <;> norm_num) (by norm_num)
  · exact pole 1 north (by constructor <;> norm_num) (by norm_num)

/-- Actual marks at selected labels provide the four sampled scalar
inequalities. The charts may vary; the two readings, spectrum and
angular rate must agree at each sampled label. -/
theorem sparse_physical_arc_calibration {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u))
    {N y : ℝ → ℝ} (ng : N =ᶠ[𝓝 u] meridianNormProfile G) (yg : y =ᶠ[𝓝 u] meridianLatitude G)
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    {S : Set ℝ} (inside : S ⊆ Ioo (-1:ℝ) 1) (south : (-1:ℝ) ∈ closure S) (north : (1:ℝ) ∈ closure S)
    (samples : ∀ t ∈ S,∃ H : P → P,Nonempty (RealizedMeridianMark d H k (unitMeridian t)) ∧
      N t=meridianNormProfile H t ∧ y t=meridianLatitude H t) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ q in 𝓝 (unitMeridian u),G q=![Real.sqrt α*q 0,q 1/(k*α)] := by
  apply sparse_angular_calibration hu hk m ng yg an ay inside south north (T:=(diagonal d).trace)
  intro t ht
  obtain ⟨H,⟨n⟩,norm,lat⟩ := samples t ht
  obtain ⟨pn,lo,hi,ang⟩ := physical_unit_arc_bounds (inside ht) n
  rw [norm,lat]
  refine ⟨lo,hi,?_,ang⟩
  unfold meridianLatitude
  rw [div_pow,Real.sq_sqrt pn.le]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ pn).mpr
  change _≤1*((H (unitMeridian t) 0)^2+(H (unitMeridian t) 1)^2)
  linarith only [sq_nonneg (H (unitMeridian t) 0)]

/-- At arbitrary positive source radius, paired analytic readings
with sparse physical returns at both poles exclude an original simple
positive-spectrum rank-one patch on its unscaled chart. -/
theorem sparse_returns_exclude_rank_one {d : V} (positive : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {p : P} {k s u : ℝ} (patch : PhysicalSimilarityPatch d G k p)
    (hs : 0<s) (hu : u∈Ioo (-1:ℝ) 1) (eq : s⁻¹ • p=unitMeridian u)
    {N y : ℝ → ℝ} (ng : N =ᶠ[𝓝 u] meridianNormProfile (dilationConjugate s G))
    (yg : y =ᶠ[𝓝 u] meridianLatitude (dilationConjugate s G))
    (an : AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1)) (ay : AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1))
    {S : Set ℝ} (inside : S ⊆ Ioo (-1:ℝ) 1) (south : (-1:ℝ) ∈ closure S) (north : (1:ℝ) ∈ closure S)
    (samples : ∀ t ∈ S,∃ H : P → P,Nonempty (RealizedMeridianMark d H k (unitMeridian t)) ∧
      N t=meridianNormProfile H t ∧ y t=meridianLatitude H t) : False := by
  obtain ⟨hk,⟨m⟩⟩ := physical_similarity_patch_realizes positive inj patch
  obtain ⟨n,_,_⟩ := simultaneous_meridian_rescaling m s hs
  rw [eq] at n
  obtain ⟨α,ha,h⟩ := sparse_physical_arc_calibration hu hk n ng yg an ay inside south north samples
  rw [←eq] at h
  exact no_calibrated_rank_one_patch positive inj patch (Real.sqrt_pos.mpr ha)
    (unscale_meridian_germ (a:=Real.sqrt α) (b:=1/(k*α)) hs.ne' G p (by simpa [div_eq_mul_inv,mul_comm] using h))

end
end Ericksen.Plane
