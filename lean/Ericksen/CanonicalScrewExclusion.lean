import Ericksen.ScrewClockReturn
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase
noncomputable section

/-- Under uniform positive ratios a developed vertical generator cannot
be a canonical screw of nonzero spin and pitch. On a sufficiently wide
cylinder the inverse axial chord of one turn is shorter than its clock displacement. -/
theorem canonical_screw_impossible (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (g : Generator 0)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) {b τ : ℝ} (spin : b≠0) (pitch : τ≠0)
    (form : ∀ x,g.field x= ![-b*x 1,b*x 0,τ]) : False := by
  have sq (x : V) : dot (g.field x) (g.field x)=b^2*(x 0^2+x 1^2)+τ^2:=by
    rw [form];simp [dot,Fin.sum_univ_three];ring
  obtain ⟨c,pc,co⟩:=killing_development_coercive S w G g positive weights he ratio met vert
  obtain ⟨H,eq⟩:=positive_speed_development_inverse S w G g positive weights he ratio an met vert (sq_pos_of_ne_zero pitch)
    (fun z=>by rw [sq];nlinarith only [mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg ((G z) 0)) (sq_nonneg ((G z) 1)))])
  let R:=Real.sqrt (τ^2/(c*b^2)+1)
  let M:=c*(b^2*R^2+τ^2)
  have cb : 0<c*b^2:=mul_pos pc (sq_pos_of_ne_zero spin)
  have rad : R^2=τ^2/(c*b^2)+1:=Real.sq_sqrt (by positivity)
  have large : τ^2<M:=by dsimp [M];rw [rad];nlinarith only [div_mul_cancel₀ (τ^2) cb.ne',cb,mul_nonneg pc.le (sq_nonneg τ)]
  have hM:=(sq_nonneg τ).trans_lt large
  let T:=2*Real.pi/b
  have nt : T≠0:=div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) spin
  let x:V:=![R,0,0]
  let v:V:=![0,0,T*τ]
  let e:=H.symm x
  have start : G e=x:=by rw [←eq];exact H.apply_symm_apply _
  have ret : G (e+T • basisVector 2)=x+v:=by
    simpa [x,v,T] using screw_clock_return an g vert spin form start
  have rank:=fun z=>cover_development_derivative_bijective positive 0 weights G z (met z)
  have low (t : ℝ) (u : V) : M*dot u u≤dot (fderiv ℝ G (H.symm (x+t • v)) u) (fderiv ℝ G (H.symm (x+t • v)) u) := by
    have h:=co (H.symm (x+t • v)) u
    have atY : G (H.symm (x+t • v))=x+t • v:=by rw [←eq];exact H.apply_symm_apply _
    rw [atY,sq] at h
    simpa [M,x,v] using h
  have chord:=inverse_segment_displacement an H eq rank x v hM (fun t _=>low t)
  have endpoint : H.symm (x+v)=e+T • basisVector 2:=by rw [←ret,←eq,H.symm_apply_apply]
  rw [endpoint,show H.symm x=e from rfl,add_sub_cancel_left] at chord
  have normlower : |T|≤‖T • (basisVector 2 : V)‖ := by
    simpa [basisVector] using norm_le_pi_norm (T • (basisVector 2 : V)) (2:Fin 3)
  have small:=pow_le_pow_left₀ (abs_nonneg T) (normlower.trans chord) 2
  rw [sq_abs,Real.sq_sqrt (div_nonneg (cartesian_energy_nonneg _) hM.le)] at small
  have vdot : dot v v=T^2*τ^2:=by simp [dot,v,Fin.sum_univ_three];ring
  rw [vdot,le_div_iff₀ hM] at small
  exact (not_le_of_gt (mul_lt_mul_of_pos_left large (sq_pos_of_ne_zero nt))) small
end
end Ericksen.OneTwist
