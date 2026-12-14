import Ericksen.LocalExtension
import Ericksen.BlockStress

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian

/-- One specified pressure balances the actual Cartesian divergence near the marked point. -/
def pressureBalances (T : V → Mat) (p : V → ℝ) (o : V) : Prop :=
  ∀ᶠ y in 𝓝 o, DifferentiableAt ℝ p y ∧ ∀ i, divergence T y i = fderiv ℝ p y (basisVector i)

/-- Pulling a balanced current force back by the actual placement gives the
material derivative of the composed potential on a source neighborhood. -/
theorem pressure_pullback (c : Chart) (T : V → Mat) (p : V → ℝ)
    (bal : pressureBalances T p (c.place c.base).coords) :
    near c.source c.base.coords fun x =>
      let χ := fun z : V => (c.place ⟨z⟩).coords
      DifferentiableAt ℝ (p ∘ χ) x ∧ ∀ v : V,
        fderiv ℝ (p ∘ χ) x v = dot ((gradient c.place x).mulVec v) (divergence T (χ x)) := by
  let χ := fun z : V => (c.place ⟨z⟩).coords
  have hd (x : V) (hx : x ∈ c.source) : DifferentiableAt ℝ χ x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  have hcomp : ∀ᶠ x in 𝓝 c.base.coords, DifferentiableAt ℝ p (χ x) ∧
      ∀ i, divergence T (χ x) i = fderiv ℝ p (χ x) (basisVector i) :=
    (hd _ c.hasBase).continuousAt.tendsto.eventually bal
  apply BlockStress.near_of_eventually c.openSource c.hasBase
  filter_upwards [c.openSource.mem_nhds c.hasBase,hcomp] with x hx h
  have comp := h.1.hasFDerivAt.comp x (hd x hx).hasFDerivAt
  refine ⟨comp.differentiableAt,fun v => ?_⟩
  change fderiv ℝ (p ∘ χ) x v = _
  rw [comp.fderiv,ContinuousLinearMap.comp_apply]
  have jac : fderiv ℝ χ x v = (gradient c.place x).mulVec v := (mat_action χ x v).symm
  rw [jac]
  generalize (gradient c.place x).mulVec v = u
  conv_lhs => rw [← basis_sum u]
  change _ = dot u (divergence T (χ x))
  simp only [map_sum,map_smul,smul_eq_mul,dot,h.2]

private lemma work_deriv (c : Chart) (W : Pair → ℝ) {p : V → ℝ} {y : V}
    (hd : DifferentiableAt ℝ p y)
    (eq : ∀ i, divergence (elastic c W) y i = fderiv ℝ p y (basisVector i)) :
    HasFDerivAt p (elasticWork c W y) y := by
  apply hd.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  conv_lhs => rw [← basis_sum u]
  conv_rhs => rw [← basis_sum u]
  simp only [map_sum,map_smul,elasticWork_basis]
  congr 1
  funext j
  exact congrArg (fun z : ℝ => u j • z) (eq j).symm

/-- Universal equilibrium in the original chart is precisely unit volume and
local closedness of the actual elastic work for every admissible law. -/
theorem incompressible_iff_closed_work (c : Chart) :
    incompressible c ↔ isochoric c ∧
      ∀ (Ω : Set Pair) (W : Pair → ℝ), IsOpen Ω →
        tracePair (spatialB c (c.place c.base).coords) ∈ Ω → ContDiffOn ℝ 3 W Ω →
        ∀ᶠ y in 𝓝 (c.place c.base).coords, ∀ v w : V,
          fderiv ℝ (elasticWork c W) y v w = fderiv ℝ (elasticWork c W) y w v := by
  have target := c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  constructor
  · rintro ⟨iso,all⟩
    refine ⟨iso,?_⟩
    intro Ω W hΩ hm hw
    obtain ⟨p,N,hN,hb,sub,eq⟩ := all Ω W hΩ hm hw
    filter_upwards [hN.mem_nhds hb] with y hy
    apply symmetric_of_pressure (elasticWork_smooth c W y (sub hy) (hw.contDiffAt (hΩ.mem_nhds (eq y hy).1))) (p := p)
    filter_upwards [hN.mem_nhds hy] with z hz
    exact work_deriv c W (eq z hz).2.1 (eq z hz).2.2
  · rintro ⟨iso,closed⟩
    refine ⟨iso,?_⟩
    intro Ω W hΩ hm hw
    have dom := (tracePair_smooth c _ (c.mapsTo _ c.hasBase)).continuousAt.eventually (hΩ.mem_nhds hm)
    obtain ⟨p,hp⟩ := pressure_of_closed_form (elasticWork c W) (c.place c.base).coords (by
      filter_upwards [closed Ω W hΩ hm hw,target,dom] with y hy ht hd
      exact ⟨elasticWork_smooth _ _ _ ht (hw.contDiffAt (hΩ.mem_nhds hd)),hy⟩)
    refine ⟨p,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
    filter_upwards [hp,dom] with y h hd
    exact ⟨hd,h.differentiableAt,fun i => h.fderiv ▸ (elasticWork_basis c W y i).symm⟩

namespace SixTests

private abbrev pr (i : Fin 2) := (ContinuousLinearMap.proj i : Pair →L[ℝ] ℝ)
/-- Real and imaginary parts of ζ, ζ²/2 and ζ³/6 in the paper's row order. -/
def energy (i : Fin 6) (x : Pair) : ℝ :=
  let s := x 0
  let t := x 1
  (![s,t,(s^2-t^2)/2,s*t,(s^3-3*s*t^2)/6,(3*s^2*t-t^3)/6] : Fin 6 → ℝ) i

def coeff (i : Fin 6) (x : Pair) : Pair :=
  let s := x 0
  let t := x 1
  let A := (s^2-t^2)/2
  let D := s*t
  (![![1,0],![0,1],![s,-t],![t,s],![A,-D],![D,A]] : Fin 6 → Pair) i

theorem energy_smooth (i : Fin 6) : ContDiff ℝ 3 (energy i) := by
  have s := (pr 0).contDiff (n := 3)
  have t := (pr 1).contDiff (n := 3)
  fin_cases i
  · exact s
  · exact t
  · exact ((s.pow 2).sub (t.pow 2)).div_const _
  · exact s.mul t
  · exact ((s.pow 3).sub ((contDiff_const.mul s).mul (t.pow 2))).div_const _
  · exact (((contDiff_const.mul (s.pow 2)).mul t).sub (t.pow 3)).div_const _

theorem energy_deriv (i : Fin 6) (x : Pair) :
    HasFDerivAt (energy i) ((coeff i x 0) • pr 0 + (coeff i x 1) • pr 1) x := by
  have s := (pr 0).hasFDerivAt (x := x)
  have t := (pr 1).hasFDerivAt (x := x)
  have s2 := s.mul s
  have t2 := t.mul t
  have s3 := s2.mul s
  have t3 := t2.mul t
  have a := (s2.sub t2).mul_const (2:ℝ)⁻¹
  have d := s.mul t
  have re := (s3.sub ((s.const_mul 3).mul t2)).mul_const (6:ℝ)⁻¹
  have im := (((s2.const_mul 3).mul t).sub t3).mul_const (6:ℝ)⁻¹
  fin_cases i
  · simpa [coeff] using s
  · simpa [coeff] using t
  · convert a using 1
    · funext z; simp [energy,pr,div_eq_mul_inv,pow_two]
    · ext z; simp [coeff,pr]; ring
  · convert d using 1
    ext z; simp [coeff,pr]; ring
  · convert re using 1
    · funext z; simp [energy,pr,div_eq_mul_inv]; ring
    · ext z; simp [coeff,pr]; ring
  · convert im using 1
    · funext z; simp [energy,pr,div_eq_mul_inv]; ring
    · ext z; simp [coeff,pr]; ring

/-- The six displayed stresses with the full factor of two, in adjugate convention. -/
def tensor (c : Chart) (i : Fin 6) (y : V) : Mat :=
  let B := spatialB c y
  let ab := coeff i (tracePair B)
  (2*ab 0) • B - (2*ab 1) • B.adjugate

theorem elastic_eq (c : Chart) (i : Fin 6) : elastic c (energy i) = tensor c i := by
  funext y
  simp [elastic,tensor,(energy_deriv i _).fderiv,pr,basisVector]

/-- The forward direction of Theorem 9.4. A single current neighborhood works
for all six separate pressures and all six closed-work equations. -/
theorem necessary (c : Chart) (h : incompressible c) :
    ∃ p : Fin 6 → V → ℝ, near c.target (c.place c.base).coords fun y =>
      ∀ i, (DifferentiableAt ℝ (p i) y ∧
        ∀ j, divergence (tensor c i) y j = fderiv ℝ (p i) y (basisVector j)) ∧
        ∀ v w : V, fderiv ℝ (elasticWork c (energy i)) y v w =
          fderiv ℝ (elasticWork c (energy i)) y w v := by
  classical
  have each (i : Fin 6) : ∃ p, pressureBalances (tensor c i) p (c.place c.base).coords := by
    obtain ⟨p,N,op,hb,_,eq⟩ := h.2 univ (energy i) isOpen_univ (mem_univ _) (energy_smooth i).contDiffOn
    refine ⟨p,?_⟩
    filter_upwards [op.mem_nhds hb] with y hy
    exact elastic_eq c i ▸ (eq _ hy).2
  choose p hp using each
  refine ⟨p,BlockStress.near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  apply Filter.eventually_all.mpr
  intro i
  exact (hp i).and (((incompressible_iff_closed_work c).mp h).2 univ (energy i)
    isOpen_univ (mem_univ _) (energy_smooth i).contDiffOn)

end SixTests
end
end Ericksen.Local
