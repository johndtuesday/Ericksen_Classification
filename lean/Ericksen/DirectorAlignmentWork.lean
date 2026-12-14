import Ericksen.TiltKilling
import Ericksen.SimilarityReadingWeights

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- The Cartesian scalar e · curl e in the standard oriented ruler. -/
def directorHelicity (e : V → V) (x : V) : ℝ :=
  dot (e x) ![partialD 1 (fun z => e z 2) x - partialD 2 (fun z => e z 1) x,
    partialD 2 (fun z => e z 0) x - partialD 0 (fun z => e z 2) x,
    partialD 0 (fun z => e z 1) x - partialD 1 (fun z => e z 0) x]

/-- The actual projector force gives the derivative of the similarity component
along a director of unit length at the mark. -/
theorem director_similarity_component (Y : Generator 1) (e : V → V) (x : V)
    (de : DifferentiableAt ℝ e x) (unit : dot (e x) (e x)=1) :
    along e (fun y => dot (e y) (Y.field y)) x =
      1 + dot (divergence (Tilt.tensor e e) x) (Y.field x) -
        vectorDiv e x * dot (e x) (Y.field x) := by
  have sk := Y.skew (e x) (e x)
  rw [show dot (Y.rotation (e x)) (e x)=dot (e x) (Y.rotation (e x)) from dotProduct_comm ..] at sk
  have orth : dot (e x) (Y.rotation (e x))=0 := by linarith only [sk]
  rw [Tilt.dot_derivative e e Y.field de (similarity_field_derivative Y x).differentiableAt,
    Tilt.tensor_force e e de de]
  have vel : Tilt.dir e Y.field x=e x+Y.rotation (e x) := by
    simp [Tilt.dir,(similarity_field_derivative Y x).fderiv]
  rw [vel]
  change _ + dotProduct _ (_+_) = 1 + dotProduct (_+_ • _) _ - _
  rw [dotProduct_add,add_dotProduct,smul_dotProduct]
  change _ + (dot (e x) (e x) + dot (e x) (Y.rotation (e x))) = _
  rw [unit,orth]; change dotProduct _ _ + (1+0) = 1+(dotProduct _ _+_ * dotProduct _ _)-_ * dotProduct _ _; ring

/-- At alignment, unit length on a neighborhood gives the actual force
reading k = K div e. No pressure or twist transport is needed for this identity. -/
theorem director_aligned_force (e : V → V) (x v : V) (K : ℝ)
    (de : DifferentiableAt ℝ e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (aligned : v=K • e x) :
    dot (divergence (Tilt.tensor e e) x) v=K * vectorDiv e x := by
  have der:=Tilt.dot_derivative e e e de de
  have zero : along e (fun z=>dot (e z) (e z)) x=0 := by simp [along,unit.fderiv_eq]
  rw [zero,show dot (e x) (Tilt.dir e e x)=dot (Tilt.dir e e x) (e x) from dotProduct_comm ..] at der
  have perp : dot (Tilt.dir e e x) (e x)=0 := by linarith only [der]
  rw [Tilt.tensor_force e e de de,aligned]
  change dotProduct (_+_ • _) (_ • _)=_
  rw [dotProduct_smul,add_dotProduct,smul_dotProduct]
  change K*(dot (Tilt.dir e e x) (e x)+vectorDiv e x*dot (e x) (e x))=_
  have ux : dot (e x) (e x)=1 := unit.self_of_nhds
  rw [perp,ux,zero_add,mul_one]

/-- Given the own-line and similarity differential identities for Cartesian helicity,
an aligned director of nonzero helicity has projector force slope one half. -/
theorem director_aligned_half_slope (Y : Generator 1) (e : V → V) (x : V) (K : ℝ)
    (de : DifferentiableAt ℝ e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (aligned : Y.field x=K • e x)
    (own : along e (directorHelicity e) x= -2*vectorDiv e x*directorHelicity e x)
    (weight : along Y.field (directorHelicity e) x= -directorHelicity e x)
    (nz : directorHelicity e x≠0) :
    dot (divergence (Tilt.tensor e e) x) (Y.field x)=1/2 := by
  have scale : along Y.field (directorHelicity e) x=K*along e (directorHelicity e) x := by
    simp [along,aligned]
  rw [own,weight] at scale
  rw [director_aligned_force e x _ K de unit aligned]
  have eq : (2*(K*vectorDiv e x)-1)*directorHelicity e x=0 := by linear_combination scale
  linarith only [(mul_eq_zero.mp eq).resolve_right nz]

end
end Ericksen.Plane.Dilation
