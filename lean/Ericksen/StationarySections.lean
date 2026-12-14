import Ericksen.MovingCurveJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Matrix

private theorem planar_regular (M K : ℝ) (z : P) : ContDiffAt ℝ 2 (planar M K) z := by
  let π (i : Fin 2) : P →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  have ang : ContDiff ℝ 2 (fun x : P => M*x 1+K*x 0):=(contDiff_const.mul (π 1).contDiff).add (contDiff_const.mul (π 0).contDiff)
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact ((π 0).contDiff.exp.mul ang.cos).contDiffAt
  · exact ((π 0).contDiff.exp.mul ang.sin).contDiffAt

/-- Nonzero angular frequency makes the developed coordinate derivative
an isomorphism at every log-polar label. -/
theorem planar_derivative_equiv {M : ℝ} (nz : M≠0) (K : ℝ) (p : P) :
    ∃ L : P ≃L[ℝ] P,(L : P →L[ℝ] P)=fderiv ℝ (planar M K) p := by
  let J:=fderiv ℝ (planar M K) p
  let Q : Matrix (Fin 2) (Fin 2) ℝ:=fun i j => J (basisVector j) i
  have eq : Q.mulVec=J := by
    funext v
    have dec : v=v 0 • basisVector 0+v 1 • basisVector 1:=by funext i; fin_cases i <;> simp [basisVector]
    conv_rhs => rw [dec,map_add,map_smul,map_smul]
    funext i; simp [Q,mulVec,dotProduct,Fin.sum_univ_two]; ring
  have det : Q.det=Real.exp (2*p 0)*M:=by
    rw [det_fin_two]; convert (planar_area M K p).2 using 1; unfold Q J dir; ring
  have unit : IsUnit Q:=(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det ▸ mul_ne_zero (Real.exp_ne_zero _) nz))
  exact ⟨(LinearEquiv.ofBijective J.toLinearMap ⟨eq ▸ Matrix.mulVec_injective_iff_isUnit.mpr unit,
    eq ▸ Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩).toContinuousLinearEquiv,rfl⟩

private def radiusRead (k : ℝ) (x : P) := k*Real.sqrt ((x 0)^2+(x 1)^2)

private theorem radius_regular (k : ℝ) (x : P) (pos : 0<x 0^2+x 1^2) : ContDiffAt ℝ 2 (radiusRead k) x := by
  let π (i : Fin 2) : P →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  exact contDiffAt_const.mul (((((π 0).contDiff.pow 2).add ((π 1).contDiff.pow 2)).contDiffAt).sqrt pos.ne')

private theorem critical_radial_hessian (k : ℝ) (pk : 0<k) (p w : P) (r : ℝ) (pr : 0<r)
    (rad : r^2=p 0^2+p 1^2) (nw : w≠0) (critical : fderiv ℝ (radiusRead k) p w=0) :
    fderiv ℝ (fderiv ℝ (radiusRead k)) p w w=k*(w 0^2+w 1^2)/r ∧ 0<k*(w 0^2+w 1^2)/r := by
  let line (t : ℝ):=p+t • w
  let h (t : ℝ):=Real.sqrt ((p 0+t*w 0)^2+(p 1+t*w 1)^2)
  have dl (t : ℝ) : HasDerivAt line w t:=by simpa [line] using ((hasDerivAt_id t).smul_const w).const_add p
  have at0 : line 0=p:=by simp [line]
  have dline : deriv line=fun _ => w:=funext fun t => (dl t).deriv
  have positive : 0<p 0^2+p 1^2:=rad ▸ sq_pos_of_pos pr
  have rr:=radius_regular k p positive
  have reg : ContDiffAt ℝ 2 line 0 :=contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have jets:=curve_chain_jets (radiusRead k) line (at0.symm ▸ rr) reg
  simp only [at0,dline,deriv_const',map_zero,add_zero] at jets
  have each (i : Fin 2) : HasDerivAt (fun t : ℝ => p i+t*w i) (w i) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (w i)).const_add (p i)
  have dh:=((((each 0).pow 2).add ((each 1).pow 2)).sqrt (by simpa using positive.ne')).const_mul k
  have d0 : deriv (radiusRead k ∘ line) 0=0:=jets.1.trans critical
  change deriv (fun t => k*h t) 0=0 at d0
  rw [show deriv (fun t => k*h t) 0=_ from dh.deriv] at d0
  simp at d0
  have st : p 0*w 0+p 1*w 1=0:=by
    have h:=(d0.resolve_left pk.ne').resolve_right (Real.sqrt_pos.mpr positive).ne'
    linarith
  obtain ⟨_,dd,sp⟩:=radial_second p w r pr rad st nw
  have scale : deriv (fun t => k*h t)=fun t => k*deriv h t:=by
    funext t; exact deriv_const_mul_field k
  have scaled : deriv (deriv (radiusRead k ∘ line)) 0=k*((w 0^2+w 1^2)/r) := by
    change deriv (deriv (fun t => k*h t)) 0=_
    rw [scale]; exact (dd.const_mul k).deriv
  rw [jets.2] at scaled
  exact ⟨by linarith [mul_div_assoc k (w 0^2+w 1^2) r],by rw [mul_div_assoc]; exact mul_pos pk sp⟩

/-- At a stationary mark, a measured scalar converging in two label derivatives
to positive log-radius has a strict limiting minimum along any curves with
nonzero limiting developed velocity and vanishing developed acceleration. -/
theorem stationary_radial_sections (M K : ℝ) (nm : M≠0) (p : P) (k : ℝ) (pk : 0<k)
    (A : ℕ → P → ℝ) (γ : ℕ → ℝ → P) (based : ∀ n,γ n 0=p)
    (curves : ∀ n,ContDiffAt ℝ 2 (γ n) 0) (reg : ∀ᶠ n in atTop,ContDiffAt ℝ 2 (A n) p)
    (cv : ScalarC2Converges A (fun z => k*Real.exp (z 0)) {p}) (w : P) (nw : w≠0)
    (vel : Tendsto (fun n => deriv (planar M K ∘ γ n) 0) atTop (𝓝 w))
    (acc : Tendsto (fun n => deriv (deriv (planar M K ∘ γ n)) 0) atTop (𝓝 0))
    (crit : ∀ᶠ n in atTop,deriv (A n ∘ γ n) 0=0) :
    Tendsto (fun n => deriv (deriv (A n ∘ γ n)) 0) atTop (𝓝 (k*(w 0^2+w 1^2)/Real.exp (p 0))) ∧
    ∀ᶠ n in atTop,0<deriv (deriv (A n ∘ γ n)) 0 := by
  let T:=planar M K
  let R:=radiusRead k
  let G:=R ∘ T
  have profile : G=fun z => k*Real.exp (z 0):=funext fun z => congrArg (k*·) (planar_center_radius M K z)
  have st:=planar_regular M K p
  obtain ⟨L,eq⟩:=planar_derivative_equiv nm K p
  obtain ⟨u,a,v,b⟩:=recover_curve_jets T γ based st curves L eq vel acc
  have pos : 0<(T p 0)^2+(T p 1)^2 := Real.sqrt_pos.mp ((planar_center_radius M K p).symm ▸ Real.exp_pos _)
  have sr:=radius_regular k (T p) pos
  have mark : p∈({p}:Set P):=mem_singleton p
  rw [←profile] at cv
  have measured:=moving_curve_jets A γ based reg curves (cv.first.tendsto_at mark) (cv.second.tendsto_at mark) v b
  have fixed:=moving_curve_jets (fun _ => G) γ based (Eventually.of_forall fun _ => sr.comp p st)
    curves tendsto_const_nhds tendsto_const_nhds v b
  let path n:=T ∘ γ n
  have mark' n : path n 0=T p:=congrArg T (based n)
  have plane:=moving_curve_jets (fun _ => R) path mark' (Eventually.of_forall fun _ => sr)
    (fun n => ((based n).symm ▸ st).comp 0 (curves n)) tendsto_const_nhds tendsto_const_nhds vel acc
  have d0 : fderiv ℝ R (T p) w=0 := (tendsto_nhds_unique plane.1 fixed.1).trans
    (tendsto_nhds_unique measured.1 (tendsto_const_nhds.congr' (crit.mono fun _ h => h.symm)))
  have same:=tendsto_nhds_unique fixed.2 plane.2
  simp only [map_zero,add_zero] at same
  have rad : Real.exp (p 0)^2=(T p 0)^2+(T p 1)^2:=by
    rw [←planar_center_radius M K p]; exact Real.sq_sqrt pos.le
  obtain ⟨hh,pv⟩:=critical_radial_hessian k pk (T p) w _ (Real.exp_pos _) rad nw d0
  have lim:= (same.trans hh) ▸ measured.2
  exact ⟨lim,lim.eventually (lt_mem_nhds pv)⟩
end
end Ericksen.Plane
