import AppendixJ.PolarDirections

namespace Ericksen.AppendixJ.Polar
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 1400000
local notation "Q" => Poly 7

/-- Coefficients of the homogeneous binary cubic in descending
order of the power of x. -/
structure Binary where
  xxx : ℂ
  xxt : ℂ
  xtt : ℂ
  ttt : ℂ

def Binary.value (g : Binary) (x t : ℂ) :=
  g.xxx*x^3 + g.xxt*x^2*t + g.xtt*x*t^2 + g.ttt*t^3

/-- Interpolation on the two axes, their sum, and their difference. -/
def interpolate (f : ℂ → ℂ → ℂ) : Binary :=
  ⟨f 1 0, (f 1 1 - f 1 (-1))/2 - f 0 1,
    (f 1 1 + f 1 (-1))/2 - f 1 0, f 0 1⟩

theorem recover (g : Binary) : interpolate g.value = g := by
  cases g
  simp [interpolate,Binary.value]
  constructor <;> ring

theorem unique (g h : Binary) (e : ∀ x t, g.value x t = h.value x t) : g = h := by
  rw [← recover g,← recover h,show g.value = h.value from funext fun x => funext (e x)]

theorem plane_linear (a x t : ℂ) (i : Fin 7) :
    collisionPlane a x t i =
      x * collisionPlane a 1 0 i + t * collisionPlane a 0 1 i := by
  fin_cases i <;> simp [collisionPlane] <;> ring

variable (a : ℂ) {p : Q}

theorem restrict_one (h : p ∈ vars 7 ^ 1) :
    ∃ b c : ℂ, ∀ x t, sample 1 (collisionPlane a x t) p = b*x+c*t := by
  refine peel (d:=0) (fun q => ∃ b c : ℂ, ∀ x t,
    sample 1 (collisionPlane a x t) q = b*x+c*t) ?_ ?_ ?_ h
  · rintro f g ⟨b,c,hf⟩ ⟨d,e,hg⟩
    refine ⟨b+d,c+e,fun x t => ?_⟩
    rw [sample_add,hf,hg]; ring
  · intro f _ i
    refine ⟨collisionPlane a 1 0 i * eval 0 f,collisionPlane a 0 1 i * eval 0 f,fun x t => ?_⟩
    rw [sample_X 0,degree_zero,plane_linear]; ring
  · exact ⟨0,0,by simp [sample]⟩

theorem restrict_two (h : p ∈ vars 7 ^ 2) :
    ∃ b c d : ℂ, ∀ x t, sample 2 (collisionPlane a x t) p = b*x^2+c*x*t+d*t^2 := by
  refine peel (d:=1) (fun q => ∃ b c d : ℂ, ∀ x t,
    sample 2 (collisionPlane a x t) q = b*x^2+c*x*t+d*t^2) ?_ ?_ ?_ h
  · rintro f g ⟨b,c,d,hf⟩ ⟨u,v,w,hg⟩
    refine ⟨b+u,c+v,d+w,fun x t => ?_⟩
    rw [sample_add,hf,hg]; ring
  · intro f hf i
    obtain ⟨b,c,e⟩ := restrict_one a hf
    let u := collisionPlane a 1 0 i
    let v := collisionPlane a 0 1 i
    refine ⟨u*b,u*c+v*b,v*c,fun x t => ?_⟩
    rw [sample_X 1,e,plane_linear]; unfold u v; ring
  · exact ⟨0,0,0,by simp [sample]⟩

theorem restrict_three (h : p ∈ vars 7 ^ 3) :
    ∃ g : Binary, ∀ x t, sample 3 (collisionPlane a x t) p = g.value x t := by
  refine peel (d:=2) (fun q => ∃ g : Binary, ∀ x t,
    sample 3 (collisionPlane a x t) q = g.value x t) ?_ ?_ ?_ h
  · rintro f g ⟨b,hf⟩ ⟨c,hg⟩
    refine ⟨⟨b.xxx+c.xxx,b.xxt+c.xxt,b.xtt+c.xtt,b.ttt+c.ttt⟩,fun x t => ?_⟩
    rw [sample_add,hf,hg]; simp only [Binary.value]; ring
  · intro f hf i
    obtain ⟨b,c,d,e⟩ := restrict_two a hf
    let u := collisionPlane a 1 0 i
    let v := collisionPlane a 0 1 i
    refine ⟨⟨u*b,u*c+v*b,u*d+v*c,v*d⟩,fun x t => ?_⟩
    rw [sample_X 2,e,plane_linear]; simp only [Binary.value,u,v]; ring
  · exact ⟨⟨0,0,0,0⟩,by simp [sample,Binary.value]⟩

def readPlane (a : ℂ) (p : Q) : Binary :=
  interpolate fun x t => sample 3 (collisionPlane a x t) p

theorem readPlane_spec (h : p ∈ vars 7 ^ 3) (x t : ℂ) :
    sample 3 (collisionPlane a x t) p = (readPlane a p).value x t := by
  obtain ⟨g,hg⟩ := restrict_three a h
  have e : (fun x t => sample 3 (collisionPlane a x t) p) = g.value := funext fun x => funext (hg x)
  rw [readPlane,e,recover,hg]

end
end Ericksen.AppendixJ.Polar
