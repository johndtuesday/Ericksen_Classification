import Ericksen.NullPotentialJets
namespace Ericksen.OneTwist
noncomputable section
open Set Filter
open scoped Topology

/-- The two scalar rows of (N4) in the developing rectangle. C stands for
the height derivative of chi, S for the height derivative of w. Both coordinate
derivatives of U are measured against the same two fields. -/
def nullCurvatureRows (a b u v : ℝ) (U C S : ℝ → ℝ → ℝ) : Prop :=
  ∀ x∈Ioo a b, ∀ z∈Ioo u v, ∃ cx sx cz sz : ℝ,
    HasDerivAt (fun y => C y z) cx x ∧ HasDerivAt (fun y => S y z) sx x ∧
    HasDerivAt (fun y => U y z) (2*(cx+S x z*sx)) x ∧
    HasDerivAt (C x) cz z ∧ HasDerivAt (S x) sz z ∧ HasDerivAt (U x) (2*(cz+S x z*sz)) z

/-- At a marked time, differentiate the actual time-dependent (N2) germ
at each spatial point. Its time derivative has the same three spatial
factors with the time derivatives of the three coefficients. -/
theorem null_time_slice {τ x z : ℝ} {w d F G : ℝ → ℝ} {e T H : ℝ}
    (shape : w =ᶠ[𝓝 τ] fun t => d t*z/x+F t/Real.sqrt x+G t)
    (dd : HasDerivAt d e τ) (df : HasDerivAt F T τ) (dg : HasDerivAt G H τ) :
    deriv w τ=e*z/x+T/Real.sqrt x+H :=
  (((dd.mul_const z).div_const x |>.add (df.div_const (Real.sqrt x)) |>.add dg).congr_of_eventuallyEq shape).deriv

/-- On a positive developing rectangle a curved (N2) potential cannot
satisfy the measured (N3) and the two (N4) rows at a single time. Time
derivatives are taken on the original time-dependent fields; distinct spatial
points need only a germ of (N2) in time. No (N5), separation, or sign of U
is assumed. The null chart, potential, and curvature rows are inputs. -/
theorem null_developing_potential_impossible {a b u v τ ν : ℝ}
    (pa : 0≤a) (ab : a<b) (uv : u<v) (nu : ν≠0)
    (w : ℝ → ℝ → ℝ → ℝ) (d : ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (shape : ∀ x∈Ioo a b,∀ z∈Ioo u v,
      (fun t => w t x z) =ᶠ[𝓝 τ] fun t => d t*z/x+F t z/Real.sqrt x+G t x)
    (dd : DifferentiableAt ℝ d τ)
    (df : ∀ z∈Ioo u v,DifferentiableAt ℝ (fun t => F t z) τ)
    (dg : ∀ x∈Ioo a b,DifferentiableAt ℝ (fun t => G t x) τ)
    (regF : ∀ z∈Ioo u v,DifferentiableAt ℝ (F τ) z ∧ DifferentiableAt ℝ (deriv (F τ)) z ∧
      DifferentiableAt ℝ (fun s => deriv (fun t => F t s) τ) z)
    (regG : ∀ x∈Ioo a b,DifferentiableAt ℝ (G τ) x ∧ DifferentiableAt ℝ (deriv (G τ)) x)
    (cg : ContinuousOn (deriv (deriv (G τ))) (Ioo a b))
    (cu : ∀ x∈Ioo a b,ContinuousOn (U x) (Ioo u v))
    (curv : ∀ z∈Ioo u v, deriv (deriv (F τ)) z≠0)
    (n3 : ∀ x∈Ioo a b,∀ z∈Ioo u v,
      (U x z)^2*nullDx (nullDx (w τ)) x z=ν*nullDz (nullDz (w τ)) x z)
    (n4 : nullCurvatureRows a b u v U
      (nullDz (nullTimeSource (w τ) (fun x z => deriv (fun t => w t x z) τ) (d τ))) (nullDz (w τ))) :
    False := by
  let wt := fun x z => deriv (fun t => w t x z) τ
  let Ft := fun z => deriv (fun t => F t z) τ
  let Gt := fun x => deriv (fun t => G t x) τ
  have atMark := fun x hx z hz => (shape x hx z hz).self_of_nhds
  have rate (x) (hx : x∈Ioo a b) (z) (hz : z∈Ioo u v) :
      wt x z=deriv d τ*z/x+Ft z/Real.sqrt x+Gt x :=
    null_time_slice (shape x hx z hz) dd.hasDerivAt (df z hz).hasDerivAt (dg x hx).hasDerivAt
  have space {x z : ℝ} (hx : x∈Ioo a b) (hz : z∈Ioo u v) := null_spatial_potential_jets pa (w τ) (F τ) (deriv (F τ))
    (G τ) (deriv (G τ)) (deriv (deriv (G τ))) atMark
    (fun x hx => (regG x hx).1.hasDerivAt) (fun x hx => (regG x hx).2.hasDerivAt)
    (fun z hz => (regF z hz).1.hasDerivAt) (fun z hz => (regF z hz).2.1.hasDerivAt) hx hz
  obtain ⟨Λ,primitive⟩ := null_curvature_primitive ab uv U
    (nullDz (nullTimeSource (w τ) wt (d τ))) (nullDz (w τ)) n4
  apply null_curvature_data_impossible (d:=d τ) (e:=deriv d τ) (Λ:=Λ) pa ab uv nu
    (F τ) (deriv (F τ)) (deriv Ft) (G τ) (deriv (G τ)) (deriv (deriv (G τ))) U
    curv cg cu (fun x hx => (regG x hx).1.hasDerivAt) (fun x hx => (regG x hx).2.hasDerivAt)
  · intro x hx z hz
    obtain ⟨_,_,xx,_,zz⟩ := space hx hz
    simpa only [xx,show nullDz (nullDz (w τ)) x z=_ from zz.deriv] using n3 x hx z hz
  · intro x hx z hz
    obtain ⟨dx,dz,_,xz,zz⟩ := space hx hz
    have hd := (((((hasDerivAt_id' z).const_mul (deriv d τ)).div_const x).add
      ((regF z hz).2.2.hasDerivAt.div_const (Real.sqrt x))).add_const (Gt x))
    have dt : HasDerivAt (wt x) (deriv d τ/x + deriv Ft z/Real.sqrt x) z := by
      apply (hd.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz)
        (fun s hs => rate x hx s hs))).congr_deriv
      simp [Ft]
    have eq := (primitive x hx z hz).trans (null_time_source_derivative (Λ:=Λ) dz xz zz dt)
    simpa only [atMark x hx z hz,dx] using eq

end
end Ericksen.OneTwist
