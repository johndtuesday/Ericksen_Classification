import Ericksen.InverseRotationEquation
import Ericksen.AngularPitchFloor
import Mathlib.LinearAlgebra.Matrix.Spectrum

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- Orthogonal factors reconstruct the Cartesian placement gradient from the
unit-direction meridional gradient at any regular parameter of agreement. -/
theorem unit_gradient_of_placement {f : V → V} {R Z ψ : P → ℝ} {p : V} (κ v : ℝ)
    (hr : 0<p 0) (df : DifferentiableAt ℝ f (F3.source p))
    (rr : DifferentiableAt ℝ R (radiusHeight p)) (rz : DifferentiableAt ℝ Z (radiusHeight p))
    (rp : DifferentiableAt ℝ ψ (radiusHeight p))
    (agree : f ∘ F3.source =ᶠ[𝓝 p] quotientPlacement R Z ψ κ v) :
    jac f (F3.source p)=F3.rotation (κ*p 1+v*ψ (radiusHeight p))*
      unitMeridianGradient R Z ψ κ v (radiusHeight p)*(F3.rotation (p 1)).transpose := by
  have chain : jac f (F3.source p)*jac F3.source p=jac (quotientPlacement R Z ψ κ v) p := by
    rw [←jac_comp _ _ _ df ((F3.source_smooth p).differentiableAt le_rfl)]
    ext i j; exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.fderiv_eq
  have cancel : F3.scaleColumns (p 0)*F3.scaleColumns (p 0)⁻¹=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,hr.ne']
  have prod := congrArg (fun M : Mat => M*F3.scaleColumns (p 0)⁻¹) chain
  dsimp only at prod
  rw [F3.source_jac,Matrix.mul_assoc,Matrix.mul_assoc,cancel,mul_one,quotient_unit_gradient κ v rr rz rp] at prod
  rw [←prod,Matrix.mul_assoc,mul_eq_one_comm.mp (F3.rotation_transpose_mul _),mul_one]

/-- The characteristic determinant, for every real spectral parameter, agrees
on the entire analytic development with the polynomial read at the physical mark. -/
theorem global_rotation_pencil {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {κ v : ℝ}
    (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords)
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ κ v) :
    ∀ y : P,0<y 0 → ∀ μ : ℝ, let L:=unitMeridianGradient R Z ψ κ v y
      (L*L.transpose-μ • (1:Mat)).det=∏ i,(d i-μ) := by
  let L := unitMeridianGradient R Z ψ κ v
  have xreg : ∀ᶠ p in 𝓝 q,0<p 0 := (continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds hr)
  have ct : Tendsto F3.source (𝓝 q) (𝓝 s.chart.base.coords) := mark ▸ (F3.source_smooth q).continuousAt.tendsto
  have src := ct.eventually (s.chart.openSource.mem_nhds s.chart.hasBase)
  have fct : Tendsto (placed s.chart ∘ F3.source) (𝓝 q) (𝓝 s.point) :=
    (s.chart.smooth.continuousOn.continuousAt (s.chart.openSource.mem_nhds s.chart.hasBase)).tendsto.comp ct
  intro y hy μ
  have germ : ∀ᶠ z in 𝓝 (radiusHeight q), (L z*(L z).transpose-μ • (1:Mat)).det=∏ i,(d i-μ) := by
    apply radius_height_germ (q:=q)
    filter_upwards [src,xreg,fct.eventually s.frame,agree.eventuallyEq_nhds] with p hs hp frame ag
    let t := radiusHeight p
    have grad := unit_gradient_of_placement κ v hp
      ((s.chart.smooth.contDiffAt (s.chart.openSource.mem_nhds hs)).differentiableAt (by simp))
      (rr t hp).differentiableAt (rz t hp).differentiableAt (rp t hp).differentiableAt ag
    let J := jac (placed s.chart) (F3.source p)
    have spat : spatialB s.chart ((placed s.chart ∘ F3.source) p)=J*J.transpose := by
      change (let F := gradient s.chart.place (s.chart.inverse (s.chart.place ⟨F3.source p⟩)).coords; F*F.transpose)=_
      rw [s.chart.leftInv _ hs]; rfl
    have root := frame_pencil_det _ d frame.2.1 μ
    rw [←frame.2.2.1,spat,show J=_ from grad,BlockStress.gram_right _ _ (F3.rotation_transpose_mul _),
      BlockStress.gram_left,conjugate_pencil_det _ _ (F3.rotation_transpose_mul _)] at root
    exact root
  have reg : AnalyticOnNhd ℝ (fun z => (L z*(L z).transpose-μ • (1:Mat)).det) {z | 0<z 0} := by
    intro z hz
    have part {f : P → ℝ} (a : AnalyticAt ℝ f z) (i : Fin 2) : AnalyticAt ℝ (partial₂ i f) z :=
      ((ContinuousLinearMap.apply ℝ ℝ (basisVector i : P)).analyticAt _).comp a.fderiv
    have entry (i j : Fin 3) : AnalyticAt ℝ (fun t => L t i j) z := by
      fin_cases i <;> fin_cases j <;>
        first | exact part (rr z hz) _ | exact part (rz z hz) _ | exact analyticAt_const
              | exact (((rr z hz).mul analyticAt_const).mul (part (rp z hz) _))
              | exact (((rr z hz).mul analyticAt_const).div ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt _) (ne_of_gt hz))
    have A (i j : Fin 3) : AnalyticAt ℝ (fun t => (L t*(L t).transpose-μ • (1:Mat)) i j) z :=
      (Finset.univ.analyticAt_sum (fun k _ => (entry i k).mul (entry j k))).sub analyticAt_const
    simp only [det_fin_three]
    repeat' first | exact A _ _ | apply AnalyticAt.add | apply AnalyticAt.sub | apply AnalyticAt.neg | apply AnalyticAt.mul
  have con : IsPreconnected {z : P | 0<z 0} :=
    (convex_halfSpace_gt (f:=fun z : P => z 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).isPreconnected
  exact reg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const con (show 0<radiusHeight q 0 from hr) germ hy

/-- A real gradient with the prescribed positive characteristic roots has
the sharp squared-length bounds, including when spectral values coincide. -/
theorem square_bounds_of_pencil (L : Mat) (d : V) {l h : ℝ} (pos : ∀ i,0<d i) (bounds : ∀ i,d i∈Icc l h)
    (pencil : ∀ μ : ℝ,(L*L.transpose-μ • (1:Mat)).det=∏ i,(d i-μ)) (x : V) :
    l*dot x x≤dot (L.mulVec x) (L.mulVec x) ∧ dot (L.mulVec x) (L.mulVec x)≤h*dot x x := by
  let B := L*L.transpose
  have herm : B.IsHermitian := by
    change B.conjTranspose=B
    simp [B,Matrix.conjTranspose_eq_transpose_of_trivial,transpose_mul]
  let U : Mat := herm.eigenvectorUnitary
  have orth : U.transpose*U=1 := by
    have unit := (unitary.star_mul_self_of_mem herm.eigenvectorUnitary.2)
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,U] using unit
  have split : B=BlockStress.conjugate U (diagonal herm.eigenvalues) := by
    simpa [BlockStress.conjugate,U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using herm.spectral_theorem
  have val (i : Fin 3) : ∃ j,d j=herm.eigenvalues i := by
    have a := frame_pencil_det U herm.eigenvalues orth (herm.eigenvalues i)
    rw [←split] at a
    have z : (∏ j, (herm.eigenvalues j-herm.eigenvalues i))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    obtain ⟨j,_,eq⟩ := Finset.prod_eq_zero_iff.mp ((pencil (herm.eigenvalues i)).symm.trans (a.trans z))
    exact ⟨j,sub_eq_zero.mp eq⟩
  apply spectral_square_bounds herm.eigenvalues _ _ L U orth split x
  · intro i; obtain ⟨j,eq⟩ := val i; rw [←eq]; exact pos j
  · intro i; obtain ⟨j,eq⟩ := val i; rw [←eq]; exact bounds j

end
end Ericksen.Plane.Meridian
