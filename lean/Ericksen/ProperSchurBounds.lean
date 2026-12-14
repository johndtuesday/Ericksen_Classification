import Ericksen.ProperAxialPencil

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- All spatial derivatives of the three entries of the relative
horizontal block are bounded in terms of the two metrics, speed and phase. -/
theorem proper_horizontal_jets {k U} (op : IsOpen U) (e : ℝ) {N K : ℕ → P → Sym} {v : ℕ → P → ℝ}
    {b : ℕ → P → P} (hn : ∀ i,UniformJets k U (fun n x=>N n x i))
    (hk : ∀ i,UniformJets k U (fun n x=>K n x i)) (hv : UniformJets k U v) (hb : UniformJets k U b) (i : Fin 3) :
    UniformJets k U (fun n x=>horizontal (N n x) (K n x) e (v n x) (b n x) i) := by
  have a (j):=(hn j).sub op ((UniformJets.const e).mul op (hk j))
  have p (j : Fin 2):=hb.map op (ContinuousLinearMap.proj (R:=ℝ) j)
  fin_cases i
  · simpa only [horizontal,cons_val_zero,pow_two] using (a 0).add op (hv.mul op ((p 0).mul op (p 0)))
  · exact (a 1).add op ((hv.mul op (p 0)).mul op (p 1))
  · simpa only [horizontal,cons_val_two,pow_two] using (a 2).add op (hv.mul op ((p 1).mul op (p 1)))

/-- When the connection difference vanishes in the limit, the horizontal
pencil converges to the conformally scaled transverse pencil. -/
theorem proper_horizontal_limit {N K : ℕ → Sym} {b : ℕ → P} {v : ℕ → ℝ} (e a : ℝ) {N₀ K₀ : Sym} {V₀ : ℝ}
    (hn : Tendsto N atTop (𝓝 (a • N₀))) (hk : Tendsto K atTop (𝓝 (a • K₀)))
    (hb : Tendsto b atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 V₀)) :
    Tendsto (fun n=>horizontal (N n) (K n) e (v n) (b n)) atTop (𝓝 (a • (N₀-e • K₀))) := by
  have p (i : Fin 2) : Tendsto (fun n=>b n i) atTop (𝓝 0):=tendsto_pi_nhds.mp hb i
  have h (i : Fin 3):=(tendsto_pi_nhds.mp hn i).sub ((tendsto_pi_nhds.mp hk i).const_mul e)
  have add (i : Fin 3) (j l : Fin 2):=(h i).add ((hv.mul (p j)).mul (p l))
  apply tendsto_pi_nhds.mpr;intro i;fin_cases i
  · convert add 0 0 0 using 2 <;> simp [horizontal] <;> ring
  · convert add 1 0 1 using 2 <;> simp [horizontal] <;> ring
  · convert add 2 1 1 using 2 <;> simp [horizontal] <;> ring

/-- A nonzero limiting transverse determinant and uniform first jets give
a common strictly positive absolute determinant margin on the label ball. -/
theorem proper_axial_margin {p : P} {r : ℝ} {A : ℕ → P → Sym} {G : Sym}
    (ha : ∀ i,UniformJets 1 (ball p r) (fun n x=>A n x i))
    (lim : ∀ x∈ball p r,Tendsto (fun n=>A n x) atTop (𝓝 (Real.exp (2*x 0) • G)))
    (ng : discr G≠0) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ x∈ball p r,δ≤|discr (A n x)| := by
  let d:=Real.exp (2*(p 0-r))^2*|discr G|
  have pd : 0<d:=mul_pos (pow_pos (Real.exp_pos _) _) (abs_pos.mpr ng)
  have l x (hx : x∈ball p r) : Tendsto (fun n=>discr (A n x)) atTop (𝓝 (discr (Real.exp (2*x 0) • G))):=by
    have c:=tendsto_pi_nhds.mp (lim x hx)
    exact ((c 0).mul (c 2)).sub ((c 1).pow 2)
  refine ⟨d/2,half_pos pd,uniform_margin_on_ball (discr_jets isOpen_ball ha) pd l ?_⟩
  intro x hx
  have dist : ‖x-p‖<r:=by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
  have co:=norm_le_pi_norm (x-p) 0
  change |x 0-p 0|≤_ at co
  have ex : Real.exp (2*(p 0-r))≤Real.exp (2*x 0):=Real.exp_le_exp.mpr (by linarith [(abs_le.mp (co.trans dist.le)).1])
  rw [discr_scale,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ex 2) (abs_nonneg _)

/-- The exact normalized speed quotient is a quadratic form in the
normalized phase, multiplied by the physical speed factor. -/
theorem proper_normalized_schur (A : Sym) (b : P) (u v e η : ℝ) (nu : u≠0) (na : discr A≠0)
    (sing : (relativeBlock A b u v e).det=0) :
    (v/u-e)/η^2=v^2/u*quad (inverseForm A) (η⁻¹ • b) := by
  have h:=schur_identity A b u v e sing na
  rw [show v/u-e=(v-e*u)/u by field_simp;ring, h]
  simp [quad,div_eq_mul_inv];ring

/-- Uniform jets of the normalized phase imply jets of the quadratic
axial quotient at the same order, given the actual root and divisor margins. -/
theorem proper_schur_jets {k U} (op : IsOpen U) {A : ℕ → P → Sym} {b : ℕ → P → P} {u v : ℕ → P → ℝ}
    (e : ℝ) (η : ℕ → ℝ) (ja : ∀ i,UniformJets k U (fun n x=>A n x i)) (ju : UniformJets k U u)
    (jv : UniformJets k U v) (jb : UniformJets k U (fun n x=>(η n)⁻¹ • b n x))
    (su : Separated U u) (sa : Separated U (fun n x=>discr (A n x)))
    (root : ∀ n x,x∈U → (relativeBlock (A n x) (b n x) (u n x) (v n x) e).det=0) :
    UniformJets k U (fun n x=>(v n x/u n x-e)/(η n)^2) := by
  have den:=(discr_jets op ja).inv op sa
  have invs (i : Fin 3) : UniformJets k U (fun n x=>inverseForm (A n x) i):=by
    fin_cases i
    · simpa only [inverseForm,cons_val_zero,div_eq_mul_inv] using (ja 2).mul op den
    · simpa only [inverseForm,cons_val_one,div_eq_mul_inv] using ((ja 1).neg op).mul op den
    · simpa only [inverseForm,cons_val_two,div_eq_mul_inv] using (ja 0).mul op den
  have p (i : Fin 2):=jb.map op (ContinuousLinearMap.proj (R:=ℝ) i)
  have qu:=(((invs 0).mul op ((p 0).mul op (p 0))).add op
    ((((UniformJets.const 2).mul op (invs 1)).mul op (p 0)).mul op (p 1))).add op ((invs 2).mul op ((p 1).mul op (p 1)))
  have coeff:=((jv.mul op jv).mul op (ju.inv op su)).mul op qu
  apply coeff.congrOn op;intro n x hx
  obtain ⟨a,pa,ua⟩:=su;obtain ⟨c,pc,ac⟩:=sa
  simpa only [quad,pow_two,div_eq_mul_inv,ContinuousLinearMap.proj_apply] using
    (proper_normalized_schur _ _ _ _ _ _ (abs_pos.mp (pa.trans_le (ua n x hx))) (abs_pos.mp (pc.trans_le (ac n x hx))) (root n x hx)).symm

end
end Ericksen.Plane.Dilation
