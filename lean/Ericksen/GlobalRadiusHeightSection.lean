import Ericksen.RadiusHeightPaths
namespace Ericksen.OneTwist
open Set Filter Topology
open scoped unitInterval ContDiff
noncomputable section

/-- The physical open orbit half-plane in the order (radius, height). -/
abbrev RadiusHeightPlane := {y : ℝ × ℝ // 0<y.1}

/-- Starting from one preimage, lift exponential radial changes and then
axial translations. Their endpoints give a continuous right inverse on the
entire positive-radius half-plane. -/
theorem radius_height_global_section (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) (e : ℝ × ℝ) :
    ∃ s : C(RadiusHeightPlane,ℝ × ℝ),∀ y,P (s y)=y.val := by
  let a:=P e
  have pa : 0<a.1:=pos e
  let rate:=fun y : RadiusHeightPlane=>Real.log (y.val.1/a.1)
  have logCont : Continuous rate:=(continuous_fst.comp continuous_subtype_val |>.div_const a.1).log
    (fun y=>(div_pos y.2 pa).ne')
  let rad:=fun (y : RadiusHeightPlane) (t : ℝ)=>(a.1*Real.exp (t*rate y),a.2)
  have contRad : Continuous (fun w : I × RadiusHeightPlane=>rad w.2 w.1):=
    (continuous_const.mul (Real.continuous_exp.comp ((continuous_subtype_val.comp continuous_fst).mul (logCont.comp continuous_snd)))).prodMk continuous_const
  have de (y : RadiusHeightPlane) (t : ℝ) : HasDerivAt (rad y) ((rad y t).1 • (rate y,(0:ℝ))) t:=by
    have d:=((((hasDerivAt_id t).mul_const (rate y)).exp).const_mul a.1).prodMk (hasDerivAt_const t a.2)
    convert d using 1 <;> simp [rad,smul_eq_mul] <;> ring
  obtain ⟨s,eq⟩:=radius_height_endpoint_family P an pos hc low (ContinuousMap.const _ e)
    (fun y=>(rate y,0)) rad contRad (fun _=>by simp [rad,a]) (fun y t _=>de y t)
  have first (y : RadiusHeightPlane) : P (s y)=(y.val.1,a.2):=by
    rw [eq];simp [rad,rate,Real.exp_log (div_pos y.2 pa),pa.ne'];field_simp
  let vert:=fun (y : RadiusHeightPlane) (t : ℝ)=>(y.val.1,a.2+t*(y.val.2-a.2))
  have contVert : Continuous (fun w : I × RadiusHeightPlane=>vert w.2 w.1):=by
    dsimp [vert];fun_prop
  have dv (y : RadiusHeightPlane) (t : ℝ) : HasDerivAt (vert y) ((vert y t).1 • ((0:ℝ),(y.val.2-a.2)/y.val.1)) t:=by
    have d:=(hasDerivAt_const t y.val.1).prodMk ((((hasDerivAt_id t).mul_const (y.val.2-a.2)).const_add a.2))
    convert d using 1 <;> simp [vert,smul_eq_mul,y.2.ne'] <;> field_simp [y.2.ne']
  obtain ⟨q,final⟩:=radius_height_endpoint_family P an pos hc low s (fun y=>(0,(y.val.2-a.2)/y.val.1))
    vert contVert (fun y=>by simp [vert,first]) (fun y t _=>dv y t)
  exact ⟨q,fun y=>by rw [final];simp [vert]⟩

/-- With only the lower differential estimate, a positive analytic
radius-height map is a homeomorphism onto the whole open orbit half-plane.
Separated local inverses give injectivity on the connected source. -/
theorem radius_height_global_homeomorphism (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) :
    ∃ H : (ℝ × ℝ) ≃ₜ RadiusHeightPlane,∀ p,(H p).val=P p := by
  let F:=fun p=>(⟨P p,pos p⟩ : RadiusHeightPlane)
  have loc:=(radius_height_local_inverse P an pos hc low).2
  have cont : Continuous F:=loc.continuous.subtype_mk _
  obtain ⟨s,right⟩:=radius_height_global_section P an pos hc low 0
  have left : s ∘ F=id:=(T2Space.isSeparatedMap P).eq_of_comp_eq loc.isLocallyInjective (s.continuous.comp cont)
    continuous_id (funext fun p=>right (F p)) (s (F 0)) (by
      change s (F (s (F 0)))=s (F 0)
      apply congrArg s;apply Subtype.ext;exact right (F 0))
  let H : (ℝ × ℝ) ≃ₜ RadiusHeightPlane :=
    { toFun := F
      invFun := s
      left_inv := congrFun left
      right_inv := fun y=>Subtype.ext (right y)
      continuous_toFun := cont
      continuous_invFun := s.continuous }
  exact ⟨H,fun _=>rfl⟩
end
end Ericksen.OneTwist
