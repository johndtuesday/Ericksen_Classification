import Ericksen.FrameRank
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility
open scoped ContDiff

def euler (s : Vec 17) (j : Fin 17) : ℝ := weight j * s j

def determining (d : Vec 3) (i : Fin 3) (s : Vec 17) (j : Fin 17) : ℝ :=
  eval s (circuit d (geometricRhs d) i j)

private theorem smooth_eval {n : ℕ} (p : Poly n) : ContDiff ℝ ∞ (fun s : Vec n => eval s p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec n => r))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (ContinuousLinearMap.proj i : Vec n →L[ℝ] ℝ).contDiff

theorem determining_smooth (d : Vec 3) (i : Fin 3) : ContDiff ℝ ∞ (determining d i) :=
  contDiff_pi.mpr fun j => smooth_eval (circuit d (geometricRhs d) i j)

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

/-- Weighted equivariance of the actual determining field is derived by remeasuring the
scaled frame and differentiating the local agreement in the physical variable. -/
theorem determining_scale (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (t : ℝ) (i : Fin 3) (j : Fin 17) :
    determining d i (dilation t (state17 e x y)) j =
      t^(weight j+1) * determining d i (state17 e x y) j := by
  let S := state17 e x
  let et := fun i z => t • e i z
  let St := state17 et (fun z => t • x z)
  have eq : (fun z => St z j) =ᶠ[𝓝 y] fun z => t^weight j * S z j :=
    Filter.mem_of_superset (h.op.mem_nhds hy) fun z hz => congrFun (state_scale h hz t) j
  have der := (h.scale t).follows_circuit y hy i j
  change fderiv ℝ (fun z => St z j) y (t • e i y) = determining d i (St y) j at der
  rw [eq.fderiv_eq,fderiv_const_mul ((contDiffAt_pi.mp (h.state_smooth hy) j).differentiableAt (by simp)),
    ContinuousLinearMap.smul_apply,map_smul] at der
  have hm : St y = dilation t (S y) := state_scale h hy t
  rw [hm] at der
  rw [← der,pow_succ]
  change t ^ weight j * (t * along (e i) (fun z => S z j) y) = _
  rw [h.follows_circuit y hy i j]
  simp only [determining,readout,mul_assoc]

/-- The Euler-column derivative, at every measured state including singular points. -/
theorem determining_euler (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (i : Fin 3) (j : Fin 17) :
    fderiv ℝ (fun s => determining d i s j) (state17 e x y) (euler (state17 e x y)) =
      (weight j + 1 : ℝ) * determining d i (state17 e x y) j := by
  let s := state17 e x y
  have one : dilation 1 s = s := by ext k; simp [dilation]
  have ds : HasDerivAt (fun t => dilation t s) (euler s) 1 := by
    apply hasDerivAt_pi.mpr
    intro k
    simpa [dilation,euler] using (hasDerivAt_pow (weight k) (1 : ℝ)).mul_const (s k)
  have df := ((contDiff_pi.mp (determining_smooth d i) j).differentiable (by simp)
    (dilation 1 s)).hasFDerivAt.comp_hasDerivAt 1 ds
  have rhs := (hasDerivAt_pow (weight j + 1) (1 : ℝ)).mul_const (determining d i s j)
  have agree : ((fun s => determining d i s j) ∘ (fun t => dilation t s)) =
      (fun t => t^(weight j+1) * determining d i s j) := funext fun t => determining_scale h hy t i j
  rw [agree] at df
  simpa [one,s] using df.unique rhs

/-- The Cartesian expression for the infinitesimal change of all measured entries
under Y together with a constant weighted dilation rate. -/
def variation (S : V → Vec 17) (Y : V → V) (γ : ℝ) (y : V) : Vec 17 :=
  fderiv ℝ S y (Y y) + γ • euler (S y)

private theorem coordinate_deriv (S : V → Vec 17) (y v : V) (j : Fin 17) (hs : DifferentiableAt ℝ S y) :
    fderiv ℝ S y v j = fderiv ℝ (fun z => S z j) y v :=
  DFunLike.congr_fun (hasFDerivAt_pi'.mp hs.hasFDerivAt j).fderiv.symm v

/-- Full inhomogeneous variation identity for an arbitrary differentiable field.
The source term is exactly the discrepancy in the physical bracket equation. -/
theorem variation_defect (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (Y : V → V) (dy : DifferentiableAt ℝ Y y) (γ : ℝ) (i : Fin 3)
    (j : Fin 17) :
    along (e i) (fun z => variation (state17 e x) Y γ z j) y =
      fderiv ℝ (fun s => determining d i s j) (state17 e x y)
        (variation (state17 e x) Y γ y) + fderiv ℝ (fun z => state17 e x z j) y
          (bracket (e i) Y y - γ • e i y) := by
  let S := state17 e x
  let F := fun s => determining d i s j
  have hs (z) (hz : z ∈ P) : ContDiffAt ℝ ∞ S z := h.state_smooth hz
  have sc (z) (hz : z ∈ P) := contDiffAt_pi.mp (hs z hz) j
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have he := (h.he y hy i).differentiableAt (by simp)
  have du := commutes_on_scalar (e i) Y (fun z => S z j) y ((sc y hy).of_le le2) he dy
  have fol (z) (hz : z ∈ P) : along (e i) (fun z => S z j) z = F (S z) := h.follows_circuit z hz i j
  have eqf : along (e i) (fun z => S z j) =ᶠ[𝓝 y] F ∘ S :=
    Filter.mem_of_superset (h.op.mem_nhds hy) fol
  have ff : DifferentiableAt ℝ F (S y) := (contDiff_pi.mp (determining_smooth d i) j).differentiable (by simp) _
  have chain : along Y (along (e i) (fun z => S z j)) y =
      fderiv ℝ F (S y) (fderiv ℝ S y (Y y)) := by
    change fderiv ℝ (along (e i) (fun z => S z j)) y (Y y) = _
    rw [eqf.fderiv_eq,fderiv_comp _ ff ((hs y hy).differentiableAt (by simp))]
    rfl
  rw [chain] at du
  have loc : (fun z => variation S Y γ z j) =ᶠ[𝓝 y] fun z =>
      along Y (fun q => S q j) z + (γ * weight j) * S z j := by
    filter_upwards [h.op.mem_nhds hy] with z hz
    simp [variation,euler,coordinate_deriv S z (Y z) j ((hs z hz).differentiableAt (by simp)),along,mul_assoc]
  have diff : DifferentiableAt ℝ (along Y (fun z => S z j)) y :=
    (((sc y hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply dy
  have der := (diff.hasFDerivAt.add (((sc y hy).differentiableAt (by simp)).hasFDerivAt.const_mul (γ * weight j))).fderiv
  change fderiv ℝ (fun z => variation S Y γ z j) y (e i y) = fderiv ℝ F (S y) _ + _
  rw [loc.fderiv_eq,der]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change along (e i) (along Y (fun z => S z j)) y + γ * weight j * along (e i) (fun z => S z j) y =
    fderiv ℝ F (S y) (fderiv ℝ S y (Y y) + γ • euler (S y)) + fderiv ℝ (fun z => S z j) y (bracket (e i) Y y - γ • e i y)
  rw [map_sub,map_smul,fol y hy,map_add,map_smul]
  have eu : fderiv ℝ F (S y) (euler (S y)) = _ := determining_euler h hy i j
  rw [eu]
  change _ = _ + γ * ((weight j + 1 : ℝ) * F (S y)) + (_ - γ * along (e i) (fun z => S z j) y)
  rw [fol y hy]
  linarith only [du,show γ * ((weight j + 1 : ℝ) * F (S y)) =
    γ * F (S y) + γ * weight j * F (S y) by ring]

/-- The homogeneous equation for the measured variation in one physical direction.
Only the transported bracket equation in that direction at the marked point is used. -/
theorem variation_transport (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (Y : V → V) (dy : DifferentiableAt ℝ Y y) (γ : ℝ) (i : Fin 3)
    (parallel : bracket (e i) Y y = γ • e i y) (j : Fin 17) :
    along (e i) (fun z => variation (state17 e x) Y γ z j) y =
      fderiv ℝ (fun s => determining d i s j) (state17 e x y)
        (variation (state17 e x) Y γ y) := by
  simpa only [parallel,sub_self,map_zero,add_zero] using variation_defect h hy Y dy γ i j

end
end Ericksen.Frame
