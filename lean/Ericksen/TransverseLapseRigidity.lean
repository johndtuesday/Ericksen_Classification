import Ericksen.AdaptedLapseComparison

namespace Ericksen.OneTwist
open Filter Set Topology Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The three mixed Ricci identities and the paired diagonal equation E.2,
written only in the measured logarithmic metric and shift coordinates. -/
def adaptedNormalEquations (u v Q : V → ℝ) (k c h : ℝ) (y : V) : Prop :=
  let B := fun x => Real.exp (v x)
  let E := fun x => Real.exp (2*u x)
  let Z := fun x => Real.exp (2*u x-v x)
  let q := pd 1 Q
  let a := pd 1 v
  let b := pd 0 v
  let s := pd 2 u
  let D := fun (f : V → ℝ) (x : V) => pd 0 f x-Q x*pd 2 f x
  pd 1 s y=(-2*pd 1 u y+a y)*s y ∧ D s y=(2*D u y+3*b y)*s y ∧
    q y*s y-a y*D u y+b y*pd 1 u y-pd 0 a y-2*a y*b y=0 ∧
    k*(pd 2 (pd 2 Z) y/(2*Z y)-(pd 2 Z y)^2/(4*Z y^2))+
      c*B y^3*pd 1 B y*pd 1 E y=h*B y^2*(B y^2*q y)^2

/-- The adapted shear data, three mixed Ricci identities, and diagonal normal
comparison in the original coordinate functions. k, c, and h are their constant
coefficients. No transverse condition is imposed on u or on Z. -/
def lapseCurvatureData (u v Q : V → ℝ) (G k c h : ℝ) (y : V) : Prop :=
  pd 2 Q y=0 ∧ pd 2 v y=0 ∧ Real.exp (v y)^4*pd 1 Q y=G ∧ adaptedNormalEquations u v Q k c h y

/-- Local lapse rigidity for arbitrary real comparison coefficients k,c ≠ 0.
The functions need only be smooth at the original mark. The diagonal identity,
transported nonzero shear, and mixed Ricci equations hold on a neighborhood. -/
theorem transverse_lapse_rigidity {u v Q : V → ℝ} {z : V} {G k c h : ℝ}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (hQ : ContDiffAt ℝ ∞ Q z)
    (nz : G≠0) (hk : k≠0) (hc : c≠0)
    (data : ∀ᶠ y in 𝓝 z,lapseCurvatureData u v Q G k c h y) : ∀ᶠ y in 𝓝 z,pd 2 u y=0 := by
  let U := interior {y | pd 2 u y ≠ 0}
  have op : IsOpen U := isOpen_interior
  let ug := chartReading U u hu
  let vg := chartReading U v hv
  let Qg := chartReading U Q hQ
  have localData := data.filter_mono (nhdsWithin_le_nhds : 𝓝[U] z ≤ 𝓝 z)
  have hreg : IsLeftRegular (chartDerivative op 2 ug) := by
    apply chart_reading_regular (f:=pd 2 u) (h:=pd_smooth hu 2)
    exact mem_of_superset (self_mem_nhdsWithin : U ∈ 𝓝[U] z) interior_subset
  have qreg : IsLeftRegular (chartDerivative op 1 Qg) := by
    apply chart_reading_regular (f:=pd 1 Q) (h:=pd_smooth hQ 1)
    filter_upwards [localData] with y hy
    intro bad
    exact nz (by simpa [bad] using hy.2.2.1.symm)
  have van : chartDerivative op 2 ug=0 := by
    apply adapted_lapse_comparison op ug vg Qg k c h hk hc
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      exact localData.mono fun _ hy => hy.2.1
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      exact localData.mono fun _ hy => hy.1
    · exact hreg
    · exact qreg
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      exact localData.mono fun _ hy => hy.2.2.2.1
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      exact localData.mono fun _ hy => hy.2.2.2.2.1
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      exact localData.mono fun _ hy => hy.2.2.2.2.2.1
    · apply Subtype.ext;apply Germ.coe_eq.mpr
      filter_upwards [localData] with y hy
      let Z := fun x => Real.exp (2*u x-v x)
      let B := fun x => Real.exp (v x)
      let E := fun x => Real.exp (2*u x)
      have norm := hy.2.2.2.2.2.2
      change k*(pd 2 (pd 2 Z) y/(2*Z y)-(pd 2 Z y)^2/(4*Z y^2))+
        c*B y^3*pd 1 B y*pd 1 E y=h*B y^2*(B y^2*pd 1 Q y)^2 at norm
      change k*(2*Z y*pd 2 (pd 2 Z) y-(pd 2 Z y)^2)+4*Z y^2*c*B y^3*pd 1 B y*pd 1 E y =
        4*Z y^2*h*B y^2*(B y^2*pd 1 Q y)^2
      have zpos : Z y≠0 := Real.exp_ne_zero _
      field_simp [zpos] at norm
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) zpos)
      linear_combination norm
  have inside : ∀ᶠ y in 𝓝[U] z,pd 2 u y=0 := Germ.coe_eq.mp (congrArg Subtype.val van)
  have sm := ((pd_smooth hu 2).of_le (by simp : (1:WithTop ℕ∞)≤∞)).eventually (by norm_num)
  filter_upwards [eventually_nhdsWithin_iff.mp inside,sm] with y rules ys
  by_cases zero : pd 2 u y=0
  · exact zero
  · exact rules (mem_interior_iff_mem_nhds.mpr (ys.continuousAt.eventually_ne zero))

/-- Appendix E.1.1 for the manuscript's spectral coefficients in E.2. The real
curvature coefficient multiplying B³B_x E_x stays nonzero for distinct d₁,d₃.
All stretch orderings and the marks on exceptional derivative sets are included. -/
theorem spectral_lapse_independence {u v Q : V → ℝ} {z : V} {G d₁ d₂ d₃ : ℝ}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (hQ : ContDiffAt ℝ ∞ Q z)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁) (nz : G≠0)
    (data : ∀ᶠ y in 𝓝 z,lapseCurvatureData u v Q G (d₂-d₃) (d₂*(1-d₃/d₁)/2)
      ((d₁-d₂)*d₂/(4*d₁)) y) : ∀ᶠ y in 𝓝 z,pd 2 u y=0 := by
  apply transverse_lapse_rigidity hu hv hQ nz (sub_ne_zero.mpr d₂₃) _ data
  apply div_ne_zero (mul_ne_zero p₂.ne' (sub_ne_zero.mpr ?_)) (by norm_num)
  intro eq;apply d₃₁
  simpa using (eq_div_iff p₁.ne').mp eq |>.symm

end
end Ericksen.OneTwist
