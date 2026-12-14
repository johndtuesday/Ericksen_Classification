import Ericksen.MeridianPhaseChart

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Matrix Cartesian

/-- The physical Jacobian and the spatial first invariant give signed
area and the full first-invariant reading for a local longitude lift. -/
theorem realized_meridian_invariants {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (m : RealizedMeridianMark d G k p) :
    let R := fun u => G u 0
    let Z := fun u => G u 1
    areaReading R Z k p=p 0 ∧ ∃ ψ : P → ℝ,ContDiffAt ℝ 2 ψ p ∧
      traceReading R Z ψ k 1 p=(diagonal d).trace := by
  intro R Z
  obtain ⟨sm,_,ψ,sψ,h⟩ := realized_cylindrical_phase m
  let q := meridianEmbedding p
  have mark : F3.source q=m.frame.chart.base.coords := (source_meridian_section p).trans m.mark.symm
  have sect : radiusHeight q=p := by ext i; fin_cases i <;> rfl
  have dv := (polar_volume_of_isochoric_germ m.frame.inc.1 mark h).self_of_nhds
  have tr : ∀ᶠ y in 𝓝 m.frame.point,(spatialB m.frame.chart y).trace=(diagonal d).trace := by
    filter_upwards [m.frame.frame] with y hy
    rw [hy.2.2.1]; exact OrbitPair.trace_orthogonal _ _ hy.2.1
  have dt := (polar_trace_of_spatial_germ (q:=q) hp mark h tr).self_of_nhds
  have co (i : Fin 2) : DifferentiableAt ℝ (fun u => G u i) (radiusHeight q) := by
    rw [sect]; exact (contDiffAt_pi.mp sm i).differentiableAt (by norm_num)
  have ds : DifferentiableAt ℝ ψ (radiusHeight q) := sect.symm ▸ sψ.differentiableAt (by norm_num)
  rw [quotient_volume_reading k 1 (co 0) (co 1) ds,sect] at dv
  rw [quotient_trace_reading k 1 (co 0) (co 1) ds,sect] at dt
  exact ⟨dv,ψ,sψ,dt⟩

/-- Signed incompressibility and a trace bound give two-sided Euclidean
squared-length estimates for every vector in a meridian tangent plane. -/
theorem meridian_matrix_distortion (a b c d w T : ℝ)
    (area : w*(a*d-b*c)=1) (energy : a^2+b^2+c^2+d^2+w^2≤T) (x y : ℝ) :
    let E := (a*x+b*y)^2+(c*x+d*y)^2
    E≤T*(x^2+y^2) ∧ x^2+y^2≤T^2*E := by
  intro E
  have frob (A B C D X Y : ℝ) :
      (A*X+B*Y)^2+(C*X+D*Y)^2≤(A^2+B^2+C^2+D^2)*(X^2+Y^2) := by
    nlinarith only [sq_nonneg (A*Y-B*X),sq_nonneg (C*Y-D*X)]
  have mass : 0≤E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have f : a^2+b^2+c^2+d^2≤T := by linarith only [energy,sq_nonneg w]
  have fw : w^2≤T := by linarith only [energy,sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have h := frob d (-b) (-c) a (a*x+b*y) (c*x+d*y)
  have adj : (a*d-b*c)^2*(x^2+y^2)≤(a^2+b^2+c^2+d^2)*E := by
    dsimp [E]; nlinarith only [h]
  refine ⟨(frob a b c d x y).trans (mul_le_mul_of_nonneg_right f (by positivity)),?_⟩
  calc
    x^2+y^2 = w^2*((a*d-b*c)^2*(x^2+y^2)) := by rw [←mul_assoc,←mul_pow,area]; ring
    _ ≤ w^2*(T*E) := mul_le_mul_of_nonneg_left (adj.trans (mul_le_mul_of_nonneg_right f mass)) (sq_nonneg _)
    _ ≤ T^2*E := by rw [←mul_assoc,show T^2=T*T by ring]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fw ((sq_nonneg w).trans fw)) mass

/-- With positive source radius, local meridian realizations have positive
target radius and a nonsingular meridian derivative. The angular stretch
and both planar distortion estimates use only the fixed spectrum. -/
theorem realized_meridian_distortion {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (m : RealizedMeridianMark d G k p) :
    let T := (diagonal d).trace
    let w := G p 0*k/p 0
    let J : Matrix (Fin 2) (Fin 2) ℝ := fun i j => partial₂ j (fun u => G u i) p
    0<G p 0 ∧ w*J.det=1 ∧ w^2≤T ∧
      ∀ v : P, let u := fderiv ℝ G p v
               (u 0)^2+(u 1)^2≤T*((v 0)^2+(v 1)^2) ∧
                 (v 0)^2+(v 1)^2≤T^2*((u 0)^2+(u 1)^2) := by
  intro T w J
  obtain ⟨sm,pos,_⟩ := realized_cylindrical_phase m
  obtain ⟨area,ψ,_,tr⟩ := realized_meridian_invariants hp m
  change k*G p 0*(J 0 0*J 1 1-J 0 1*J 1 0)=p 0 at area
  have signed : w*(J 0 0*J 1 1-J 0 1*J 1 0)=1 := by
    dsimp [w]; field_simp [hp.ne']; linarith only [area]
  change (J 0 0)^2+(J 0 1)^2+w^2+(G p 0*1)^2*((partial₂ 0 ψ p)^2+(partial₂ 1 ψ p)^2)+(J 1 0)^2+(J 1 1)^2=T at tr
  have cost : 0≤(G p 0*1)^2*((partial₂ 0 ψ p)^2+(partial₂ 1 ψ p)^2) := by positivity
  have en : (J 0 0)^2+(J 0 1)^2+(J 1 0)^2+(J 1 1)^2+w^2≤T := by linarith only [tr,cost]
  refine ⟨pos,by simpa only [det_fin_two] using signed,by linarith only [en,sq_nonneg (J 0 0),sq_nonneg (J 0 1),sq_nonneg (J 1 0),sq_nonneg (J 1 1)],?_⟩
  intro v
  have split : v=v 0 • basisVector 0+v 1 • basisVector 1 := by ext i; fin_cases i <;> simp [basisVector]
  have col (i : Fin 2) : fderiv ℝ G p v i=J i 0*v 0+J i 1*v 1 := by
    have eq := ((hasFDerivAt_pi'.mp (sm.differentiableAt (by norm_num)).hasFDerivAt i).fderiv)
    conv_lhs => rw [split,map_add,map_smul,map_smul]
    simp [J,partial₂,eq,mul_comm]
  dsimp only
  rw [col 0,col 1]
  exact meridian_matrix_distortion _ _ _ _ _ _ signed en _ _

end
end Ericksen.Plane
