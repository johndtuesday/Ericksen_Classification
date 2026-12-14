import Ericksen.MovingScrewTangent

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Cartesian Frame Compatibility Matrix

/-- For radii escaping to infinity the pushed generators form a moving
family with exactly their original angular part and vanishing translation. -/
def farMotion (s : Generator 0) (r : ℕ → ℝ) (far : Tendsto r atTop atTop) : MovingMotion where
  nominal:={s with translation:=0}
  offset n:=(r n)⁻¹ • s.translation
  vanishing:=by simpa using (tendsto_inv_atTop_zero.comp far).smul (tendsto_const_nhds (x:=s.translation))

theorem farMotion_at (s : Generator 0) {r : ℕ → ℝ} (far : Tendsto r atTop atTop) (n : ℕ) :
    (farMotion s r far).motion n=scaledScrew s (r n) := by simp [farMotion,MovingMotion.motion,scaledScrew]

/-- The squared centripetal speed for a Cartesian velocity expressed using
the spin and the axial contraction. -/
theorem rotation_square (s : Generator 0) (v : V) :
    dot (s.rotation v) (s.rotation v)=dot s.spin s.spin*dot v v-(dot s.spin v)^2 := by
  rw [s.rotation_eq_cross]
  simp [dot,Fin.sum_univ_three,crossProduct]; ring

/-- Simultaneous normalization preserves the spectral squared-speed
inequality, even when the two underlying marks and the radius vary. -/
theorem normalized_lower_speed {d : V} (pos : ∀ i,0<d i) {a b : ℝ} (bounds : ∀ i,d i∈Icc a b)
    (g : BasedFrame d) (s t : Generator 0) (p : forwardMatch g s t) (r : ℝ) :
    let u:=(radiusGenerator s g.chart.base.coords r).translation
    let v:=(radiusGenerator t g.point r).translation
    a*dot u u≤dot v v := by
  have scale (F : Generator 0) (x : V) : dot (radiusGenerator F x r).translation (radiusGenerator F x r).translation=
      r⁻¹^2*speedSq F x:=by
    change dotProduct (r⁻¹ • F.field x) (r⁻¹ • F.field x)=r⁻¹^2*dotProduct _ _
    rw [smul_dotProduct,dotProduct_smul]; simp only [smul_eq_mul]; ring
  dsimp only; rw [scale,scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (matched_square_bounds pos bounds g s t p).1 (sq_nonneg _)

/-- At divergent source radii both normalized screw velocities have finite,
nonzero subsequential limits. The source centripetal square is exactly
the fourth power of its angular speed. Both limiting axial contractions vanish. -/
theorem outer_velocity_limits {d : V} (pos : ∀ i,0<d i) (s t : Generator 0) (ss : s.spin≠0)
    (g : ℕ → BasedFrame d) (push : ∀ n,forwardMatch (g n) s t) {r : ℕ → ℝ} (pr : ∀ n,0<r n)
    (far : Tendsto r atTop atTop)
    (profile : ∀ n,speedSq s (g n).chart.base.coords=pitchSquare s+dot s.spin s.spin*(r n)^2) :
    ∃ (φ : ℕ → ℕ) (u v : V),StrictMono φ ∧
      Tendsto (fun n=>(radiusGenerator s (g (φ n)).chart.base.coords (r (φ n))).translation) atTop (𝓝 u) ∧
      Tendsto (fun n=>(radiusGenerator t (g (φ n)).point (r (φ n))).translation) atTop (𝓝 v) ∧
      u≠0 ∧ v≠0 ∧ dot s.spin u=0 ∧ dot t.spin v=0 ∧
      dot (s.rotation u) (s.rotation u)=(dot s.spin s.spin)^2 ∧ s.rotation u≠0 := by
  obtain ⟨φ,mono_s,mono_t,inc,uc,vc,sp⟩:=normalized_velocity_subsequence pos s t g push pr far profile
  let u:=mono_s
  let v:=mono_t
  have small:=far.comp inc.tendsto_atTop
  have pu : dot s.spin u=0:=normalized_pitch_limit s _ small uc
  have pv : dot t.spin v=0:=normalized_pitch_limit t _ small vc
  have spin : 0<dot s.spin s.spin:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
    (fun e=>ss (dotProduct_self_eq_zero.mp e.symm))
  have sq : dot u u=dot s.spin s.spin:=sp
  have un : u≠0:=by intro h; rw [h] at sq; simp [dot] at sq; exact spin.ne sq
  let a:=Finset.univ.inf' Finset.univ_nonempty d
  let b:=Finset.univ.sup' Finset.univ_nonempty d
  have pa : 0<a:=(Finset.lt_inf'_iff _).mpr (fun i _=>pos i)
  have bounds i : d i∈Icc a b:=⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  have ct : Continuous (fun x:V=>dot x x):=by unfold dot; fun_prop
  have le : a*dot u u≤dot v v:=le_of_tendsto_of_tendsto ((ct.continuousAt.tendsto.comp uc).const_mul a)
    (ct.continuousAt.tendsto.comp vc) (Eventually.of_forall (fun n=>normalized_lower_speed pos bounds _ _ _ (push (φ n)) _))
  have vn : v≠0:=by intro h; rw [h,sq] at le; simp [dot] at le; exact (not_le_of_gt (mul_pos pa spin)) le
  have ac : dot (s.rotation u) (s.rotation u)=(dot s.spin s.spin)^2:=by rw [rotation_square,pu,sq]; ring
  refine ⟨φ,u,v,inc,uc,vc,un,vn,pu,pv,ac,?_⟩
  intro h; rw [h] at ac; simpa only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using
    (show False from (sq_pos_of_pos spin).ne' (by simpa [h,dot] using ac.symm))

end
end Ericksen.Plane.ScrewExterior
