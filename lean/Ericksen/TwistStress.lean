import Ericksen.ParametricEquilibrium
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace Ericksen.Local.F5
noncomputable section
open Filter Topology Matrix BlockStress

private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
private def rad (y : V) : V →L[ℝ] ℝ :=
  (y 0 • pr 0 + y 0 • pr 0) + (y 1 • pr 1 + y 1 • pr 1)
private lemma radD (y : V) : HasFDerivAt radiusSq (rad y) y :=
  (((pr 0).hasFDerivAt.mul (pr 0).hasFDerivAt).add ((pr 1).hasFDerivAt.mul (pr 1).hasFDerivAt))

private lemma quotientD {f g : V → ℝ} {y : V} {df dg : V →L[ℝ] ℝ}
    (hf : HasFDerivAt f df y) (hg : HasFDerivAt g dg y) (hn : g y ≠ 0) :
    HasFDerivAt (fun t => f t/g t) (f y • (-((g y)^2)⁻¹ • dg) + (g y)⁻¹ • df) y := by
  simpa only [div_eq_mul_inv,Function.comp_def] using hf.mul ((hasDerivAt_inv hn).comp_hasFDerivAt y hg)

private def cc (y : V) := (y 0*y 0-y 1*y 1)/radiusSq y
private def ss (y : V) := 2*(y 0*y 1)/radiusSq y

/-- Coordinates of a constant cylindrical block in the ordered frame
(axial, radial, circumferential), written as a Cartesian tensor. -/
def tensor (v : Block) (y : V) : Mat :=
  let m := (v.tt+v.zz)/2
  let n := (v.tt-v.zz)/2
  !![m+n*cc y-v.tz*ss y, n*ss y+v.tz*cc y, 0;
     n*ss y+v.tz*cc y, m-n*cc y+v.tz*ss y, 0; 0,0,v.rr]

def perm : Mat := !![0,1,0;0,0,1;1,0,0]
def axes (θ : ℝ) := F3.rotation θ * perm

theorem axes_orth (θ : ℝ) : (axes θ).transpose*axes θ=1 := by
  rw [axes,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (F3.rotation θ).transpose,
    F3.rotation_transpose_mul,one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perm,mul_apply,Fin.sum_univ_three,one_apply]

theorem tensor_at_cyl (v : Block) (r θ z : ℝ) (hr : 0<r) :
    conjugate (axes θ) v.mat = tensor v (cyl r θ z) := by
  have he : Real.cos θ ^ 2 = 1-Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have ax : axes θ = !![0,Real.cos θ,-Real.sin θ;0,Real.sin θ,Real.cos θ;1,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axes,perm,F3.rotation,mul_apply,Fin.sum_univ_three]
  ext i j
  simp only [tensor,cc,ss,radius_cyl,conjugate,ax]
  fin_cases i <;> fin_cases j <;> simp [Block.mat,mul_apply,Fin.sum_univ_three,cyl] <;>
    field_simp [hr.ne'] <;> ring_nf <;> rw [he] <;> ring

def force (a b : ℝ) (y : V) : V :=
  ![(a*y 0-b*y 1)/radiusSq y,(a*y 1+b*y 0)/radiusSq y,0]

/-- The turning radial–circumferential stress gives both a radial and
a circumferential term in the actual Cartesian divergence. -/
theorem tensor_div (v : Block) (y : V) (hp : 0<radiusSq y) :
    divergence (tensor v) y = force (v.tt-v.zz) (2*v.tz) y := by
  let m := (v.tt+v.zz)/2
  let n := (v.tt-v.zz)/2
  have x := (pr 0).hasFDerivAt (x := y)
  have z := (pr 1).hasFDerivAt (x := y)
  have C := quotientD ((x.mul x).sub (z.mul z)) (radD _) hp.ne'
  have S := quotientD ((x.mul z).const_mul (2:ℝ)) (radD _) hp.ne'
  have e00 := (((C.const_mul n).const_add m).sub (S.const_mul v.tz)).fderiv
  have e01 := ((S.const_mul n).add (C.const_mul v.tz)).fderiv
  have e11 := (((C.const_mul n).const_sub m).add (S.const_mul v.tz)).fderiv
  change fderiv ℝ (fun q => m+n*cc q-v.tz*ss q) y = _ at e00
  change fderiv ℝ (fun q => n*ss q+v.tz*cc q) y = _ at e01
  change fderiv ℝ (fun q => m-n*cc q+v.tz*ss q) y = _ at e11
  funext i
  fin_cases i <;>
    simp [divergence,tensor,force,Fin.sum_univ_three,show (v.tt+v.zz)/2=m from rfl,
      show (v.tt-v.zz)/2=n from rfl,e00,e01,e11,pr,rad,basisVector,m,n] <;>
    field_simp [hp.ne'] <;> simp [radiusSq] <;> ring

private lemma rows (v : Block) (y : V) (hp : 0<radiusSq y) (i : Fin 3) :
    DifferentiableAt ℝ (fun q => tensor v q i) y := by
  have x := (pr 0).hasFDerivAt (x := y)
  have z := (pr 1).hasFDerivAt (x := y)
  have C : DifferentiableAt ℝ cc y :=
    (quotientD ((x.mul x).sub (z.mul z)) (radD _) hp.ne').differentiableAt
  have S : DifferentiableAt ℝ ss y :=
    (quotientD ((x.mul z).const_mul (2:ℝ)) (radD _) hp.ne').differentiableAt
  apply differentiableAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact (((C.const_mul _).const_add _).sub (S.const_mul _)) |
      exact (S.const_mul _).add (C.const_mul _) | exact (((C.const_mul _).const_sub _).add (S.const_mul _)) |
      exact differentiableAt_const _

private def angleForm (y : V) : V →L[ℝ] ℝ :=
  (-(y 1)/radiusSq y) • pr 0 + (y 0/radiusSq y) • pr 1

private lemma angular_primitive (x : V) (hp : 0<radiusSq x) :
    ∃ θ : V → ℝ, ∀ᶠ y in 𝓝 x, HasFDerivAt θ (angleForm y) y := by
  by_cases hx : x 0 ≠ 0
  · refine ⟨fun y => Real.arctan (y 1/y 0),?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hx] with y hy
    have H := (Real.hasDerivAt_arctan _).comp_hasFDerivAt y
      (quotientD ((pr 1).hasFDerivAt (x := y)) (pr 0).hasFDerivAt hy)
    have nz : radiusSq y ≠ 0 := by
      unfold radiusSq
      nlinarith [sq_pos_of_ne_zero hy,sq_nonneg (y 1)]
    have den : 1+(y 1/y 0)^2 = radiusSq y/(y 0)^2 := by
      field_simp [radiusSq,hy]
      ring
    convert H using 1
    ext z
    simp [angleForm,pr,den,div_div_eq_mul_div]
    field_simp [hy,nz]
    ring
  · have h1 : x 1 ≠ 0 := by
      intro hz
      simp [radiusSq,not_ne_iff.mp hx,hz] at hp
    refine ⟨fun y => -Real.arctan (y 0/y 1),?_⟩
    filter_upwards [(continuous_apply 1).continuousAt.eventually_ne h1] with y hy
    have H := ((Real.hasDerivAt_arctan _).comp_hasFDerivAt y
      (quotientD ((pr 0).hasFDerivAt (x := y)) (pr 1).hasFDerivAt hy)).neg
    have nz : radiusSq y ≠ 0 := by
      unfold radiusSq
      nlinarith [sq_pos_of_ne_zero hy,sq_nonneg (y 0)]
    have den : 1+(y 0/y 1)^2 = radiusSq y/(y 1)^2 := by
      field_simp [radiusSq,hy]
      ring
    convert H using 1
    ext z
    simp [angleForm,pr,den,div_div_eq_mul_div]
    field_simp [hy,nz]
    ring

/-- Each nonaxial point admits a Cartesian pressure, with a local angular
primitive even when the full angular period is nonzero. -/
theorem tensor_pressure (v : Block) (x : V) (hp : 0<radiusSq x) : HasPressure (tensor v) x := by
  have pos := (radD x).continuousAt.eventually (lt_mem_nhds hp)
  refine ⟨pos.mono (fun y hy => rows v y hy),?_⟩
  obtain ⟨θ,hθ⟩ := angular_primitive x hp
  let a := v.tt-v.zz
  let b := 2*v.tz
  refine ⟨fun y => a/2*Real.log (radiusSq y)+b*θ y,?_⟩
  filter_upwards [pos,hθ] with y hy ht
  have hd := ((((Real.hasDerivAt_log hy.ne').comp_hasFDerivAt y (radD y)).const_mul (a/2)).add (ht.const_mul b))
  refine ⟨hd.differentiableAt,fun i => ?_⟩
  rw [tensor_div v y hy,show fderiv ℝ (fun y => a/2*Real.log (radiusSq y)+b*θ y) y = _ from hd.fderiv]
  fin_cases i <;> simp [force,rad,angleForm,pr,basisVector,a,b] <;>
    field_simp [hy.ne'] <;> ring

end
end Ericksen.Local.F5
