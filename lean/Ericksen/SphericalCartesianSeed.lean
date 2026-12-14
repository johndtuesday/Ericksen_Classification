import Ericksen.ArbitraryRulerDivergence
import Ericksen.RigidSphericalCenter
import Ericksen.CylinderRadiusContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Express the physical placement in the two fixed frames and undo the
orthogonal matrix in the spherical row. This is a Cartesian map even at
a center or pole. -/
def sphericalAligned (c:Chart) (g h:Motion) (Q:Mat) (x:V) : V :=
  Q.transpose.mulVec (h.undo (placed c (g.act x)))

/-- The Euclidean radius of a positive scalar multiple and the analytic
Cartesian length away from zero. -/
theorem spherical_length_reading (x:V) :
    (∀ s:ℝ,0≤s → normRadius (s • x)=s*normRadius x) ∧
    (x≠0 → AnalyticAt ℝ normRadius x) := by
  constructor
  · intro s hs
    have eq : dot (s • x) (s • x)=s^2*dot x x:=by
      change dotProduct (s • x) (s • x)=s^2*dotProduct x x;rw [smul_dotProduct,dotProduct_smul];simp only [smul_eq_mul];ring
    change Real.sqrt (dot (s • x) (s • x))=s*Real.sqrt (dot x x)
    rw [eq,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]
  · intro nx
    exact (Ericksen.Plane.Dilation.director_radius_regular ((radial_length_square x).2.2 nx) ω).analyticAt

/-- A regular seed of the posed Family 4 formula gives the signed cubic
volume law and a positive radial multiplier on a Cartesian neighborhood.
The inverse function theorem in regular spherical parameters supplies that
neighborhood in all three material directions. -/
theorem spherical_cartesian_seed {c:Chart} (g h:Motion) {Q:Mat} (orth:Q.transpose*Q=1)
    {C:ℝ} {v:V} (reg:(Family.sphereSphere Q C orth).regular v)
    (seed:let f:=Family.sphereSphere Q C orth
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    let F:=sphericalAligned c g h Q
    ∀ᶠ x in 𝓝 (F4.source v),let R:=normRadius x;let r:=normRadius (F x)
      0<R ∧ 0<r ∧ F x=(r/R) • x ∧ r^3=Q.det*R^3+C := by
  intro F
  rcases reg with ⟨pr,pc,ang⟩
  rw [←F4.source_map_nhds v pr ang,Filter.eventually_map]
  filter_upwards [seed,(continuous_apply 0).continuousAt (lt_mem_nhds pr),
    ((continuous_const.mul ((continuous_apply 0).pow 3)).add continuous_const).continuousAt (lt_mem_nhds pc)] with t eq pt pos
  let R:=t 0;let r:=F4.radius Q.det C R;let u:=spherical 1 (t 1) (t 2)
  have rn:0<r:=Real.rpow_pos_of_pos pos _
  have ru:normRadius u=1:=by
    have sq:= (spherical_parameters_measure.2 1 (t 1) (t 2)).2
    change Real.sqrt (dot u u)=1;rw [show dot u u=1 from by simpa [u] using sq];norm_num
  have src:F4.source t=R • u:=(spherical_parameters_measure.2 ..).1
  have rr : F (F4.source t)=r • u:=by
    change Q.transpose.mulVec (h.undo (placed c (g.act (F4.source t))))=_
    change placed c (g.act (F4.source t))=h.act (Q.mulVec (spherical r (t 1) (t 2))) at eq
    rw [eq,h.undo_act,mulVec_mulVec,orth,one_mulVec];exact (spherical_parameters_measure.2 ..).1
  have len:normRadius (F4.source t)=R:=by rw [src,(spherical_length_reading u).1 R pt.le,ru,mul_one]
  have img:normRadius (F (F4.source t))=r:=by rw [rr,(spherical_length_reading u).1 r rn.le,ru,mul_one]
  dsimp only
  rw [len,img];refine ⟨pt,rn,?_,F4.root3_cube pos.le⟩
  rw [rr,src,smul_smul,div_mul_cancel₀ _ pt.ne']
end
end Ericksen.Variable
