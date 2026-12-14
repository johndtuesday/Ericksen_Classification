import Ericksen.FrameMeasurements
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Compatibility Ericksen.Frame
noncomputable section
/-- Finite-order Koszul realization for a C² moving frame and a C³ Euclidean
development. Only finite-order neighborhoods are needed at the physical mark. -/
def finiteDevelopment {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V) (x : V → Vec 9)
    (f : Fin 3 → V → ℝ) (w : Vec 3) (hw : ∀ i, w i ≠ 0)
    (he : ∀ z ∈ U, ∀ i, ContDiffAt ℝ 2 (e i) z)
    (hf : ∀ z ∈ U, ∀ b, ContDiffAt ℝ 3 (f b) z)
    (hb : ∀ z ∈ U, ∀ i j, bracket (e i) (e j) z = ∑ m, coeff (x z) i j m • e m z)
    (metric : ∀ z ∈ U, gram (fun i a => velocity e f i a z) w) :
    Realization U e x w := by
  let u := velocity e f
  have le2 : (2 : WithTop ℕ∞) ≤ 3 := by decide
  have du (z) (hz : z ∈ U) (i b) : ContDiffAt ℝ 2 (u i b) z :=
    ((hf z hz b).fderiv_right (m := 2) (by norm_num)).clm_apply (he z hz i)
  refine ⟨u,fun z hz i b => du z hz i b,fun z hz => (basis_tests (metric z hz) hw).1,?_⟩
  intro z hz i j a
  let D := fun i j a => along (e i) (u j a) z
  let C := fun i j k => ∑ a, D i j a * u k a z
  have skew (i j k) : C i j k + C i k j = 0 := by
    have eq : (fun y => ∑ a, u j a y * u k a y) =ᶠ[𝓝 z] fun _ => if j=k then w j else 0 :=
      Filter.mem_of_superset (op.mem_nhds hz) (fun y hy => metric y hy j k)
    have zero : along (e i) (fun y => ∑ a, u j a y*u k a y) z = 0 := by simp [along,eq.fderiv_eq]
    rw [dot_derivative (u j) (u k) (e i) z (fun a => (du z hz j a).differentiableAt (by norm_num))
      (fun a => (du z hz k a).differentiableAt (by norm_num)),Finset.sum_add_distrib] at zero
    simpa only [C,D,mul_comm] using zero
  have tors (i j k) : C i j k-C j i k = coeff (x z) i j k * w k := by
    have comm (a) : D i j a - D j i a = ∑ m, coeff (x z) i j m * u m a z :=
      frame_comm e (f a) z i j _ (hb z hz i j) ((hf z hz a).of_le le2)
        ((he z hz i).differentiableAt (by norm_num)) ((he z hz j).differentiableAt (by norm_num))
    calc
      _ = ∑ a, (D i j a - D j i a)*u k a z := by simp [C,sub_mul,Finset.sum_sub_distrib]
      _ = _ := by simp only [comm]; exact dot_combination (metric z hz) _ k
  have kos (i j k) : C i j k = gamma w (x z) i j k * w k := by
    unfold gamma
    simp only [smul_eq_mul]
    field_simp [hw k]
    linear_combination (w k) * (tors i j k - tors j k i + tors k i j +
      skew i j k + skew j i k - skew k i j)
  let residual := fun b => D i j b - ∑ m, gamma w (x z) i j m * u m b z
  have zero : residual = 0 := (basis_tests (metric z hz) hw).2 residual (fun k => by
    simp only [residual,sub_mul,Finset.sum_sub_distrib]
    rw [dot_combination (metric z hz) _ k]
    exact sub_eq_zero.mpr (kos i j k))
  exact sub_eq_zero.mp (congrFun zero a)

end
end Ericksen.Repeated
