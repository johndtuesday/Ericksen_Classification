import Ericksen.FrameEvolution
import Ericksen.FrameGeometry

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility

private abbrev proj (k : Fin 9) := (ContinuousLinearMap.proj k : Vec 9 →L[ℝ] ℝ)

private theorem coeff_apply (i j k : Fin 3) (v : Vec 9) :
    coeff proj i j k v = coeff v i j k := by
  fin_cases i <;> fin_cases j <;> simp [coeff,proj]

private theorem gamma_apply (w : Vec 3) (i j k : Fin 3) (v : Vec 9) :
    gamma w proj i j k v = gamma w v i j k := by simp [gamma,coeff_apply]; ring

/-- The Koszul connection coefficients act by fixed real linear forms in the nine brackets. -/
def connectionForm (w : Vec 3) (i j k : Fin 3) : Vec 9 →L[ℝ] ℝ := gamma w proj i j k

theorem connectionForm_apply (w : Vec 3) (i j k : Fin 3) (v : Vec 9) :
    connectionForm w i j k v = gamma w v i j k := gamma_apply w i j k v

private theorem force_apply (a : Fin 2) (j : Fin 3) (v : Vec 9) :
    force proj a j v = force v a j := by fin_cases a <;> fin_cases j <;> simp [force,proj]

private theorem linear_read (L : Vec 9 →L[ℝ] ℝ) (x : V → Vec 9) (z : V) (u : V → V)
    (hx : ∀ k, DifferentiableAt ℝ (fun t => x t k) z) :
    DifferentiableAt ℝ (fun t => L (x t)) z ∧
      along u (fun t => L (x t)) z = L (fun k => along u (fun t => x t k) z) := by
  have hd : DifferentiableAt ℝ x z := differentiableAt_pi.mpr hx
  have eq := L.hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨eq.differentiableAt,?_⟩
  unfold along
  change fderiv ℝ (L ∘ x) z (u z) = _
  rw [eq.fderiv,ContinuousLinearMap.comp_apply]
  apply congrArg
  exact congrArg (fun D : V →L[ℝ] Vec 9 => D (u z)) (fderiv_pi hx)

private theorem gamma_read (w : Vec 3) (e : Fin 3 → V → V) (x : V → Vec 9) (z : V)
    (hx : ∀ k, DifferentiableAt ℝ (fun t => x t k) z) (a i j k : Fin 3) :
    DifferentiableAt ℝ (fun t => gamma w (x t) i j k) z ∧
    along (e a) (fun t => gamma w (x t) i j k) z = gamma w (fun l => jet e x z (idx a l)) i j k := by
  simpa only [gamma_apply,jet_idx] using linear_read (gamma w proj i j k) x z (e a) hx

/-- The force primitive gives each moving-frame curl row, including the
bracket term. Exactness is required on an open patch. -/
theorem curl_of_potential {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V) (x : V → Vec 9)
    {z : V} (hz : z ∈ U) (a : Fin 2) (p : V → ℝ) (hp : ContDiffAt ℝ 2 p z)
    (work : ∀ y ∈ U, ∀ j, along (e j) p y = force (x y) a j)
    (hx : ∀ k, DifferentiableAt ℝ (fun y => x y k) z) (i j : Fin 3)
    (he : ∀ l, DifferentiableAt ℝ (e l) z)
    (hb : bracket (e i) (e j) z = ∑ k, coeff (x z) i j k • e k z) :
    force (fun k => jet e x z (idx i k)) a j - force (fun k => jet e x z (idx j k)) a i =
      ∑ k, coeff (x z) i j k * force (x z) a k := by
  have two (l b : Fin 3) : along (e l) (along (e b) p) z = force (fun k => jet e x z (idx l k)) a b := by
    have eq : along (e b) p =ᶠ[𝓝 z] fun y => force (x y) a b :=
      Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => work y hy b)
    change fderiv ℝ (along (e b) p) z (e l z) = _
    rw [eq.fderiv_eq]
    simpa only [force_apply,jet_idx] using (linear_read (force proj a b) x z (e l) hx).2
  have h := frame_comm e p z i j _ hb hp (he i) (he j)
  simpa only [two,work z hz] using h

/-- Curvature coefficients of the Appendix G connection in the paper's
sign convention, evaluated on the actual directional first derivatives. -/
def curvature (w : Vec 3) (x : Vec 9) (v : Vec 27) (i j k l : Fin 3) :=
  gamma w (fun m => v (idx i m)) j k l - gamma w (fun m => v (idx j m)) i k l +
  ∑ m, (gamma w x j k m * gamma w x i m l - gamma w x i k m * gamma w x j m l -
    coeff x i j m * gamma w x m k l)

structure Realization (U : Set V) (e : Fin 3 → V → V) (x : V → Vec 9) (w : Vec 3) where
  columns : Fin 3 → Fin 3 → V → ℝ
  regular : ∀ z ∈ U, ∀ j b, ContDiffAt ℝ 2 (columns j b) z
  independent : ∀ z ∈ U, ∀ v : Vec 3, (∀ b, ∑ m, v m * columns m b z = 0) → v = 0
  connection : ∀ z ∈ U, ∀ i j b, along (e i) (columns j b) z =
    ∑ m, gamma w (x z) i j m * columns m b z

/-- A realized moving frame has zero curvature. Commuting two actual
Cartesian derivatives gives all 81 components, including the six selected
for each ruler. -/
theorem curvature_zero {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V)
    (x : V → Vec 9) (w : Vec 3) (real : Realization U e x w) {z : V} (hz : z ∈ U)
    (hx : ∀ l, DifferentiableAt ℝ (fun y => x y l) z) (he : ∀ l, DifferentiableAt ℝ (e l) z)
    (i j k l : Fin 3) (hb : bracket (e i) (e j) z = ∑ m, coeff (x z) i j m • e m z) :
    curvature w (x z) (jet e x z) i j k l = 0 := by
  let g := fun i j k (y : V) => gamma w (x y) i j k
  let u := real.columns
  have two (a t b : Fin 3) :
      along (e a) (along (e t) (u k b)) z =
      ∑ m, (gamma w (fun l => jet e x z (idx a l)) t k m * u m b z +
        g t k m z * ∑ n, g a m n z * u n b z) := by
    have eq : along (e t) (u k b) =ᶠ[𝓝 z] fun y => ∑ m, g t k m y * u m b y :=
      Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => real.connection y hy t k b)
    have pro (m) := ((gamma_read w e x z hx a t k m).1.hasFDerivAt.mul
      ((real.regular z hz m b).differentiableAt (by norm_num)).hasFDerivAt)
    have hd := HasFDerivAt.sum (u := Finset.univ) (fun m _ => pro m)
    change fderiv ℝ (along (e t) (u k b)) z (e a z) = _
    rw [eq.fderiv_eq]
    change fderiv ℝ (fun y => ∑ m, gamma w (x y) t k m * real.columns m b y) z (e a z) = _
    rw [hd.fderiv,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change g t k m z * along (e a) (u m b) z + u m b z * along (e a) (g t k m) z = _
    rw [show along (e a) (g t k m) z = _ from (gamma_read w e x z hx a t k m).2,
      show along (e a) (u m b) z = _ from real.connection z hz a m b]
    dsimp [g,u]
    ring
  have hzv : (fun l => curvature w (x z) (jet e x z) i j k l) = 0 := by
    apply real.independent z hz
    intro b
    have h := frame_comm e (u k b) z i j _ hb (real.regular z hz k b) (he i) (he j)
    rw [two,two] at h
    simp only [show ∀ t, along (e t) (u k b) z = ∑ m, g t k m z * u m b z from
      fun t => real.connection z hz t k b] at h
    simp only [curvature,Fin.sum_univ_three,g,u] at h ⊢
    linear_combination h
  exact congrFun hzv l

end
end Ericksen.Frame
