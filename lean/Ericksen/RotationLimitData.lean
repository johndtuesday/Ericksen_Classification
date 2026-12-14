import Ericksen.RadiusPressureLimits
import Ericksen.RulerStateRecovery

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Matrix Compatibility

/-- Measured constraints on the limit ball, including the free derivative
slots used to recover the physical seventeen-coordinate frame state. -/
def rotationRulerConstraints (d : V) (X : RulerData) : Prop :=
  (inverseMatrix d X).det=1 ∧ (stateAxes d X).det=1 ∧
    (stateAxes d X).transpose*stateAxes d X=1 ∧
    stateStrain d X=BlockStress.conjugate (stateAxes d X) (diagonal d) ∧
    gram X.2.1 d ∧ selectedRotationJets d X.1

private theorem poly_analytic (p : Poly 17) (X : RulerData) :
    AnalyticAt ℝ (fun z : RulerData => MvPolynomial.eval z.1 p) X := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : RulerData => r) X)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (((ContinuousLinearMap.proj i : Vec 17 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst)

/-- The signed Gram, volume, spectrum and both levels of selected derivatives
hold along the analytic limit, including at zero brackets. -/
theorem radius_constraints_at_limit {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) {δ : ℕ → ℝ} (scale : ∀ n,0<δ n) {T : V → RulerData} {r : ℝ}
    (pass : ∀ (p : RulerData → ℝ) (k : ℝ), AnalyticOnNhd ℝ p univ →
      (∀ n, ∀ᶠ x in 𝓝 (0:V), p (radiusRulers (g n) (δ n) x)=k) → ∀ x∈ball 0 r,p (T x)=k) :
    ∀ x∈ball 0 r,rotationRulerConstraints d (T x) := by
  let U := stateAxes d
  have finite (n) := radius_ruler_strain (g n) (scale n) pos inj
  have ax (x i j) := state_axes_analytic d i j x trivial
  have vol := pass _ 1 (inverse_matrix_det_analytic d) (fun n => (finite n).mono fun _ h => h.1)
  have det := pass _ 1 (fun x _ => det_analytic_of_entries (ax x)) (fun n => (finite n).mono fun _ h => h.2.2.1)
  have orth (i j : Fin 3) := pass (fun X => ((U X).transpose*U X) i j) ((1:Mat) i j)
    (fun x _ => Finset.univ.analyticAt_sum fun k _ => (ax x k i).mul (ax x k j))
    (fun n => (finite n).mono fun _ h => congrFun (congrFun h.2.2.2.1 i) j)
  have str (i j : Fin 3) := pass (fun X => stateStrain d X i j-BlockStress.conjugate (U X) (diagonal d) i j) 0
    (fun x _ => ((strain_entries_analytic d i j).1 x trivial).sub
      (Finset.univ.analyticAt_sum fun k _ => (Finset.univ.analyticAt_sum fun l _ =>
        (ax x i l).mul (analyticAt_const (v:=diagonal d l k))).mul (ax x j k)))
    (fun n => (finite n).mono fun _ h => sub_eq_zero.mpr (congrFun (congrFun h.2.2.2.2 i) j))
  have physical (n) : ∀ᶠ x in 𝓝 (0:V), let X := radiusRulers (g n) (δ n) x
      gram X.2.1 d ∧ selectedRotationJets d X.1 := by
    obtain ⟨P,b,sub,sp,h⟩ := (g n).system pos inj
    have pull : Tendsto (undilate (g n).point (δ n)) (𝓝 0) (𝓝 (g n).point) := by
      simpa [undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
        Continuous (fun z : V => (g n).point+δ n • z)).continuousAt (x:=0)).tendsto
    filter_upwards [pull.eventually (h.op.mem_nhds b)] with x hx
    exact ⟨(chart_grams _ d pos _ (sub hx) (sp _ hx).1 (sp _ hx).2).1,actual_selected_rotation_jets h hx _⟩
  have col (i j : Fin 3) (x : RulerData) : AnalyticAt ℝ (fun z : RulerData => z.2.1 i j) x :=
    ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))
  have gr (i j : Fin 3) := pass (fun X => ∑ k,X.2.1 i k*X.2.1 j k) (if i=j then d i else 0)
    (fun x _ => Finset.univ.analyticAt_sum fun k _ => (col i k x).mul (col j k x))
    (fun n => (physical n).mono fun _ h => h.1 i j)
  have row (a : Fin 3) (i j : Fin 17) : AnalyticOnNhd ℝ
      (fun X : RulerData => determining d a X.1 i-X.1 j) univ := fun x _ =>
    (poly_analytic _ x).sub (((ContinuousLinearMap.proj j : Vec 17 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst)
  intro x hx
  refine ⟨vol x hx,det x hx,Matrix.ext (fun i j => orth i j x hx),
    Matrix.ext (fun i j => sub_eq_zero.mp (str i j x hx)),fun i j => gr i j x hx,?_,?_⟩
  · intro j
    let p := unpack (m:=3) (n:=9) (qSlot j)
    exact sub_eq_zero.mp (pass _ 0 (row p.1 (into17 (into15 p.2)) (into17 (qIndex j)))
      (fun n => (physical n).mono fun _ h => sub_eq_zero.mpr (h.2.1 j)) x hx)
  · intro j
    let p := unpack (m:=3) (n:=6) (tSlot j)
    exact sub_eq_zero.mp (pass _ 0 (row p.1 (into17 (qIndex p.2)) (tIndex j))
      (fun n => (physical n).mono fun _ h => sub_eq_zero.mpr (h.2.2 j)) x hx)

end
end Ericksen.Plane
