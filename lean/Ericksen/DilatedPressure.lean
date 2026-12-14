import Ericksen.MetricPressure

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local
noncomputable section

def undilate (o : V) (δ : ℝ) (x : V) := o+δ • x

private lemma dil_deriv (o : V) (δ : ℝ) (x : V) :
    HasFDerivAt (undilate o δ) (δ • ContinuousLinearMap.id ℝ V) x :=
  ((hasFDerivAt_id x).const_smul δ).const_add o

/-- Equal dilations of the source and target cancel in the placement
Jacobian. All inputs and the resulting equality hold on physical germs. -/
theorem dilated_jac {f F : V → V} {o u x : V} {δ : ℝ} (pos : δ≠0)
    (eq : undilate u δ ∘ f =ᶠ[𝓝 x] F ∘ undilate o δ)
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hF : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ F (undilate o δ z)) :
    chartJac f =ᶠ[𝓝 x] chartJac F ∘ undilate o δ := by
  filter_upwards [eventually_eventually_nhds.mpr eq,hf,hF] with y h a b
  have d := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (show undilate u δ ∘ f =ᶠ[𝓝 y] F ∘ undilate o δ from h)
  rw [fderiv_comp y (dil_deriv u δ _).differentiableAt a,fderiv_comp y b (dil_deriv o δ _).differentiableAt,
    (dil_deriv u δ _).fderiv,(dil_deriv o δ _).fderiv] at d
  ext i j
  rw [chartJac_eq a]
  change Cartesian.jac f y i j=chartJac F (undilate o δ y) i j
  rw [chartJac_eq b]
  have ev := congrFun (DFunLike.congr_fun d (basisVector j)) i
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    map_smul,Pi.smul_apply,smul_eq_mul] at ev
  exact mul_left_cancel₀ pos ev

/-- Pulling a stress and pressure through a common Euclidean dilation
multiplies both Cartesian derivatives and every fixed directional slope by δ. -/
theorem dilated_pressure_at {T t : V → Mat} {p : V → ℝ} {o x v : V} {δ k : ℝ}
    (eq : t =ᶠ[𝓝 x] T ∘ undilate o δ)
    (reg : ∀ i j, DifferentiableAt ℝ (fun z => T z i j) (undilate o δ x))
    (dp : DifferentiableAt ℝ p (undilate o δ x))
    (bal : ∀ i, divergence T (undilate o δ x) i=partialD i p (undilate o δ x))
    (slope : fderiv ℝ p (undilate o δ x) v=k) :
    DifferentiableAt ℝ (p ∘ undilate o δ) x ∧
    (∀ i, divergence t x i=partialD i (p ∘ undilate o δ) x) ∧
    fderiv ℝ (p ∘ undilate o δ) x v=δ*k := by
  let D := undilate o δ
  have d := dil_deriv o δ x
  have comp (g : V → ℝ) (dg : DifferentiableAt ℝ g (D x)) (w : V) :
      fderiv ℝ (g ∘ D) x w=δ*fderiv ℝ g (D x) w := by
    rw [fderiv_comp x dg d.differentiableAt,d.fderiv]; simp
  refine ⟨dp.comp x d.differentiableAt,fun i => ?_,(comp p dp v).trans (congrArg (δ*·) slope)⟩
  have e (j : Fin 3) : partialD j (fun z => t z i j) x=δ*partialD j (fun z => T z i j) (D x) := by
    have row : (fun z => t z i j) =ᶠ[𝓝 x] (fun z => T z i j) ∘ D := eq.mono fun z h => congrFun (congrFun h i) j
    exact (DFunLike.congr_fun (row.fderiv_eq (𝕜 := ℝ)) _).trans (comp _ (reg i j) _)
  change (∑ j,partialD j (fun z => t z i j) x)=_
  rw [Finset.sum_congr rfl (fun j _ => e j),← Finset.mul_sum]
  change δ*divergence T (D x) i=fderiv ℝ (p ∘ D) x (basisVector i)
  rw [bal,comp p dp]; rfl

/-- Actual unscaled placement and pressure measurements in one direction
on the chosen section. Slopes and balances are evaluated before zooming. -/
structure PressureDevelopment {S s t} (m : SectionPlacement S s t) (k : ℝ) where
  map : V → V
  pressure : V → ℝ
  matched : ∀ x∈S, undilate t.origin s.scale ∘ m.map =ᶠ[𝓝 (s.position x)] map ∘ undilate s.origin s.scale
  smooth : ∀ x∈S, ContDiffAt ℝ 2 map (undilate s.origin s.scale (s.position x))
  regular : ∀ x∈S, DifferentiableAt ℝ pressure (undilate s.origin s.scale (s.position x))
  balance : ∀ x∈S, ∀ i, divergence (pullMetric map) (undilate s.origin s.scale (s.position x)) i=
    partialD i pressure (undilate s.origin s.scale (s.position x))
  along : ∀ x∈S, fderiv ℝ pressure (undilate s.origin s.scale (s.position x)) (s.velocity x)=k

def PressureDevelopment.sectionPressure {S s t} {m : SectionPlacement S s t} {k : ℝ}
    (d : PressureDevelopment m k) (nz : s.scale≠0) : SectionPressure m (s.scale*k) := by
  let D := undilate s.origin s.scale
  have data (x) (hx : x∈S) := by
    have a : ∀ᶠ y in 𝓝 (s.position x), DifferentiableAt ℝ m.map y :=
      (m.regular x hx).eventually (by norm_num) |>.mono fun _ h => h.differentiableAt (by norm_num)
    have b : ∀ᶠ y in 𝓝 (s.position x), DifferentiableAt ℝ d.map (D y) :=
      (dil_deriv s.origin s.scale _).continuousAt.tendsto.eventually
        (((d.smooth x hx).eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
    have J := dilated_jac nz (d.matched x hx) a b
    have M : pullMetric m.map =ᶠ[𝓝 (s.position x)] pullMetric d.map ∘ D :=
      J.mono fun _ h => congrArg (fun A : Mat => A.transpose*A) h
    exact dilated_pressure_at M (pullMetric_diff _ (d.smooth x hx)) (d.regular x hx) (d.balance x hx) (d.along x hx)
  exact ⟨d.pressure ∘ D,fun x hx => (data x hx).1,fun x hx => (data x hx).2.1,fun x hx => (data x hx).2.2⟩

theorem phase_of_pressure_developments (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular) (z : NormalZoom c q)
    (plus minus : ℝ) (p : ∀ n, PressureDevelopment (z.placement n).forward plus)
    (r : ∀ n, PressureDevelopment (z.placement n).backward minus) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch :=
  phase_of_normal_zoom c q shape z plus minus (fun n => (p n).sectionPressure (z.positive n).ne')
    (fun n => (r n).sectionPressure (z.positive n).ne')

end
end Ericksen.Phase
