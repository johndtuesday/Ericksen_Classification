import Ericksen.MeridianDistortion

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Matrix

/-- The squared Euclidean length in the meridian plane. -/
def meridianLengthSq (p : P) := (p 0)^2+(p 1)^2

/-- At a physical mark Euler's law identifies the differential applied
to the position vector with the actual centered image. -/
theorem realized_meridian_euler {d : V} {G : P → P} {k : ℝ} {p : P}
    (m : RealizedMeridianMark d G k p) : DifferentiableAt ℝ G p ∧ fderiv ℝ G p p=G p := by
  have df := (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase)).differentiableAt (by norm_num)
  have law := m.dilation.self_of_nhds
  rw [m.mark] at df law
  exact placed_meridian_euler k m.drift df m.offAxis law m.agreement

private theorem square_sum_bound (v : P) : meridianLengthSq v≤2*‖v‖^2 := by
  have h (i : Fin 2) := norm_le_pi_norm v i
  simp only [Real.norm_eq_abs,abs_le] at h
  exact (show _ from by unfold meridianLengthSq; linarith only [sq_le_sq' (h 0).1 (h 0).2,sq_le_sq' (h 1).1 (h 1).2])

private theorem coord_le_length (v : P) (i : Fin 2) : (v i)^2≤meridianLengthSq v := by
  fin_cases i <;> dsimp [meridianLengthSq] <;> linarith [sq_nonneg (v 0),sq_nonneg (v 1)]

/-- A fixed spatial trace bounds the operator norm in the product norm
used by Lean for Cartesian charts. -/
theorem realized_meridian_operator_bound {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (m : RealizedMeridianMark d G k p) :
    ‖fderiv ℝ G p‖≤Real.sqrt (2*(diagonal d).trace) := by
  let T := (diagonal d).trace
  obtain ⟨_,_,w,dist⟩ := realized_meridian_distortion hp m
  have nonneg : 0≤T := (sq_nonneg _).trans w
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have en := (dist v).1.trans (mul_le_mul_of_nonneg_left (square_sum_bound v) nonneg)
  have nh : 0≤Real.sqrt (2*T)*‖v‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg nh).mpr; intro i
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) nh).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  exact (coord_le_length _ i).trans (by simpa only [meridianLengthSq,T,mul_left_comm,mul_assoc] using en)

/-- Continuous real inequalities on the open meridian extend to every
boundary point by approaching in the source radial coordinate. -/
theorem meridian_closed_inequality {f g : P → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ p : P,0<p 0 → f p≤g p) (p : P) (hp : 0≤p 0) : f p≤g p := by
  let b := fun t : ℝ => (![p 0+t,p 1]:P)
  have c : Continuous b := by
    apply continuous_pi; intro i; fin_cases i
    exact continuous_const.add continuous_id
    exact continuous_const
  have mem : (0:ℝ)∈closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact (le_refl (0:ℝ))
  have le : ∀ t∈closure (Ioi (0:ℝ)),f (b t)≤g (b t) :=
    closure_minimal (t:={t : ℝ | f (b t)≤g (b t)}) (fun t ht => h _ (add_pos_of_nonneg_of_pos hp ht)) (isClosed_le (cf.comp c) (cg.comp c))
  have at0 : b 0=p := by ext i; fin_cases i <;> simp [b]
  simpa only [at0] using le 0 mem

/-- A common interior meridian with physical marks has a continuous
completion with center and axis bounds controlled by the fixed trace.
The values originally assigned to G outside the interior play no role. -/
theorem realized_meridian_completion {d : V} {G : P → P} {k : ℝ}
    (marks : ∀ p : P,0<p 0 → Nonempty (RealizedMeridianMark d G k p)) :
    let T := (diagonal d).trace
    ∃ H : P → P, LipschitzWith ⟨Real.sqrt (2*T),Real.sqrt_nonneg _⟩ H ∧
      EqOn G H {p | 0<p 0} ∧ ∀ p : P,0≤p 0 →
        meridianLengthSq (H p)≤T*meridianLengthSq p ∧ meridianLengthSq p≤T^2*meridianLengthSq (H p) ∧
          0≤H p 0 ∧ (H p 0*k)^2≤T*(p 0)^2 := by
  intro T
  let K : NNReal := ⟨Real.sqrt (2*T),Real.sqrt_nonneg _⟩
  let U := {p : P | 0<p 0}
  have lip : LipschitzOnWith K G U := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun p hp => (realized_meridian_euler (marks p hp).some).1)
    (fun p hp => (realized_meridian_operator_bound hp (marks p hp).some : ‖fderiv ℝ G p‖≤(K:ℝ)))
    (convex_halfSpace_gt (f:=fun y : P => y 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0)
  obtain ⟨H,L,eq⟩ := lip.extend_pi
  have inside (p : P) (hp : 0<p 0) :
      meridianLengthSq (H p)≤T*meridianLengthSq p ∧ meridianLengthSq p≤T^2*meridianLengthSq (H p) ∧
        0≤H p 0 ∧ (H p 0*k)^2≤T*(p 0)^2 := by
    let m := (marks p hp).some
    obtain ⟨pos,_,ang,dist⟩ := realized_meridian_distortion hp m
    have v := dist p
    dsimp only at v
    rw [(realized_meridian_euler m).2] at v
    rw [←eq hp]
    refine ⟨v.1,v.2,pos.le,?_⟩
    rw [div_pow] at ang
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mp ang
  have sq : Continuous meridianLengthSq := ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  have c := sq.comp L.continuous
  have r := (continuous_apply (0:Fin 2)).comp L.continuous
  refine ⟨H,L,eq,fun p hp => ⟨?_,?_,?_,?_⟩⟩
  · exact meridian_closed_inequality c (continuous_const.mul sq) (fun q h => (inside q h).1) _ hp
  · exact meridian_closed_inequality sq (continuous_const.mul c) (fun q h => (inside q h).2.1) _ hp
  · exact meridian_closed_inequality continuous_const r (fun q h => (inside q h).2.2.1) _ hp
  · exact meridian_closed_inequality ((r.mul continuous_const).pow 2) (continuous_const.mul ((continuous_apply 0).pow 2)) (fun q h => (inside q h).2.2.2) _ hp

end
end Ericksen.Plane
