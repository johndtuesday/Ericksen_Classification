import Ericksen.CylinderGramGerm
import Ericksen.PlaneFamily

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix RadialLift
open scoped ContDiff
noncomputable section

/-- Independent angular origins and axial heights are absorbed into
one target rigid motion in the archived F5 row. -/
theorem listed_log_profile {c : Chart} {a κ σ b θ₀ h₀ : ℝ} {q : V}
    (ha : 0 < a) (vol : κ*a^2*b = 1) (hq : 0 < q 0) (mark : F3.source q = c.base.coords)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b θ₀ (fun _ => h₀)) :
    listedFamily c (.logCylinder a κ σ b 1 ha one_pos (by linear_combination vol)) := by
  let g : Motion := ⟨1,by simp,0⟩
  let t : Motion := ⟨F3.rotation θ₀,F3.rotation_transpose_mul _,![0,0,h₀]⟩
  let m : MarkedCylinder c := {
    A := a, M := κ, K := σ, E := b, R := 1, positive := ha, radius := one_pos,
    volume := by linear_combination vol
    g := g, h := t, o := q, regular := hq
    mark := by simpa [Motion.act,g,F3.source] using mark
    row := by
      filter_upwards [agree] with z eq
      simp only [Motion.act,g,one_mulVec,add_zero,div_one]
      change placed c (F3.source z) = _
      rw [show placed c (F3.source z) = _ from eq]
      ext i
      fin_cases i <;> simp [t,Motion.act,cylinderProfile,F3.rotation,cyl,mulVec,dotProduct,
        Fin.sum_univ_three,Real.cos_add,Real.sin_add] <;> ring }
  exact m.listed

/-- The physical quotient placement in the chosen Cartesian developments.
The common phase is in orbit-time units, so its contribution to the
target angle is multiplied by the signed target angular speed rate. -/
def quotientPlacement (R Z ψ : P → ℝ) (κ rate : ℝ) (q : V) : V :=
  cyl (R ![q 0,q 2]) (κ*q 1+rate*ψ ![q 0,q 2]) (Z ![q 0,q 2])

/-- Open-patch dependence of speeds gives actual listed F5 agreement at
the marked unit point under the global quotient hypotheses and the
physical trace and closedness readings. The source and target axes have
already been put into regular Cartesian developments. -/
theorem listed_of_dependent_quotient {c : Chart} {R Z ψ : P → ℝ} {G T κ rate B C k τ : ℝ}
    (g : G ≠ 0) (t : 0 < T) (hC : 0 ≤ C)
    (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : ContDiffOn ℝ 2 Z {y | 0 < y 0})
    (pos : ∀ y : P, 0 < y 0 → 0 < R y)
    (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B)
    (area : ∀ y : P, 0 < y 0 →
      κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0)
    {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 →
      weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0)
    (trace : ∀ q : V, 0 < q 0 → (cylindricalGram (quotientPlacement R Z ψ κ rate) q).trace = τ)
    (mark : c.base.coords = ![1,0,0])
    (agree : placed c ∘ F3.source =ᶠ[𝓝 (![1,0,0] : V)] quotientPlacement R Z ψ κ rate)
    (closed : let force := divergence (fun y => (jac (placed c) y).transpose*jac (placed c) y)
      partialD 0 (fun y => force y 2) ![1,0,0] = partialD 2 (fun y => force y 0) ![1,0,0]) :
    ∃ (a b : ℝ) (ha : 0 < a) (v : a^2*κ*b = 1),
      listedFamily c (.logCylinder a κ (rate*(k/(2*(T*a^2)))) b 1 ha one_pos v) := by
  obtain ⟨a,b,ha,hb,vol,shape⟩ := dependent_speed_log_profile g t hC rr
    (rz.differentiableOn (by norm_num)) pos axis bound area hx patch reg grad source
  let h := fun r : ℝ => Z ![r,0]
  let σ := rate*(k/(2*(T*a^2)))
  let δ := rate*ψ ![1,0]
  have hreg : ContDiffOn ℝ 2 h (Ioi 0) := by
    have inc : ContDiff ℝ 2 (fun r : ℝ => (![r,0] : P)) := by
      apply contDiff_pi.mpr
      intro i
      fin_cases i <;> first | exact contDiff_id | exact contDiff_const
    exact rz.comp inc.contDiffOn (fun _ hr => hr)
  have eq (q : V) (hr : 0 < q 0) : quotientPlacement R Z ψ κ rate q = cylinderProfile a κ σ b δ h q := by
    obtain ⟨rad,height,phase⟩ := shape (q 0) (q 2) hr
    unfold quotientPlacement cylinderProfile
    rw [rad,height,phase]
    apply congrArg (fun θ => cyl (a*q 0) θ (b*q 2+h (q 0)))
    dsimp [σ,δ]
    ring
  have nearEq (q : V) (hr : 0 < q 0) : quotientPlacement R Z ψ κ rate =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h := by
    exact ((continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hr)).mono (fun p hp => eq p hp)
  have trc (q : V) (hr : 0 < q 0) :
      (cylindricalGram (cylinderProfile a κ σ b δ h) q).trace = τ := by
    have dj : jac (quotientPlacement R Z ψ κ rate) q = jac (cylinderProfile a κ σ b δ h) q := by
      ext i j
      exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) (nearEq q hr).fderiv_eq
    simpa only [cylindricalGram,dj] using trace q hr
  let o : V := ![1,0,0]
  have hp : 0 < o 0 := by norm_num [o]
  have phys := agree.trans (nearEq o hp)
  have diff : ∀ᶠ y in 𝓝 o, DifferentiableAt ℝ (placed c) y := by
    have mem : o ∈ c.source := by change (![1,0,0] : V) ∈ c.source; rw [← mark]; exact c.hasBase
    filter_upwards [c.openSource.mem_nhds mem] with y hy
    exact (c.smooth.contDiffAt (c.openSource.mem_nhds hy)).differentiableAt (by simp)
  have constant := closed_profile_constant_height hb hreg trc diff phys closed
  have model : placed c ∘ F3.source =ᶠ[𝓝 o] cylinderProfile a κ σ b δ (fun _ => h 1) := by
    apply phys.trans
    filter_upwards [(continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hp)] with q hq
    simp only [cylinderProfile,constant _ hq]
  refine ⟨a,b,ha,by linear_combination vol,?_⟩
  exact listed_log_profile ha vol hp (by simpa [F3.source,cyl,o] using mark.symm) model

end
end Ericksen.Plane.Meridian
