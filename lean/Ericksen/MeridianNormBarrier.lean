import Ericksen.PairedNormAlternatives
import Ericksen.LocalMeridianRigidity

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

/-- Differentiate the reciprocal radius as a function of the same
source cosine that parametrizes the signed volume equation. -/
theorem reciprocal_radius_rate {N : ℝ→ℝ} {t : ℝ} (h : DifferentiableAt ℝ N t) (pos : 0<N t) :
    HasDerivAt (fun z=>(Real.sqrt (N z))⁻¹)
      (-deriv N t/(2*(Real.sqrt (N t))^3)) t := by
  convert (h.hasDerivAt.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne' using 1
  field_simp [(Real.sqrt_pos.mpr pos).ne']
  left;rw [pow_succ,Real.sq_sqrt pos.le];ring

/-- A bounded signed latitude controls reciprocal radius on any interval
where the derivative of the forward norm is bounded. The estimate uses
both signs of a monotonicity comparison and allows either rotation rate. -/
theorem bounded_latitude_radius {N Y : ℝ→ℝ} {U : Set ℝ} (conv : Convex ℝ U)
    {K κ : ℝ} (k : κ≠0) (pos : ∀ t∈U,0<N t)
    (reg : ∀ t∈U,DifferentiableAt ℝ N t) (bound : ∀ t∈U,|deriv N t|≤K)
    (vol : ∀ t∈U,HasDerivAt Y (κ/(Real.sqrt (N t))^3) t) (lat : ∀ t∈U,|Y t|≤1)
    {a : ℝ} (ha : a∈U) :
    ∀ t∈U,(Real.sqrt (N t))⁻¹≤(Real.sqrt (N a))⁻¹+2*|K/κ| := by
  let R:=fun t=>(Real.sqrt (N t))⁻¹
  let c:=K/κ
  have dR (t) (ht : t∈U):=reciprocal_radius_rate (reg t ht) (pos t ht)
  have dc (t) (ht : t∈U) : HasDerivAt (fun z=>c*Y z) (K/(Real.sqrt (N t))^3) t := by
    apply ((vol t ht).const_mul c).congr_deriv;dsimp [c];field_simp [k]
  have mono (s : ℝ) (sgn : s=1 ∨ s= -1) : MonotoneOn (fun t=>c*Y t+s*R t) U := by
    have der (t) (ht : t∈U):= (dc t ht).add ((dR t ht).const_mul s)
    apply monotoneOn_of_deriv_nonneg conv (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht;have mem:=interior_subset ht
    rw [(der t mem).deriv]
    have h:=abs_le.mp (bound t mem)
    have pr:=Real.sqrt_pos.mpr (pos t mem)
    have kk : 0≤K := (abs_nonneg _).trans (bound t mem)
    have eq : K/(Real.sqrt (N t))^3+s*(-deriv N t/(2*(Real.sqrt (N t))^3)) =
        (2*K-s*deriv N t)/(2*(Real.sqrt (N t))^3) := by ring
    rw [eq];apply div_nonneg _ (by positivity)
    rcases sgn with rfl|rfl <;> linarith
  have small (u) (hu : u∈U) : |c*Y u|≤|c| := by
    rw [abs_mul];simpa using mul_le_mul_of_nonneg_left (lat u hu) (abs_nonneg c)
  intro t ht;change R t≤R a+2*|c|
  have sa:=abs_le.mp (small a ha);have st:=abs_le.mp (small t ht)
  rcases le_total t a with order|order
  · have h:=mono 1 (Or.inl rfl) ht ha order
    dsimp only at h;linarith
  · have h:=mono (-1) (Or.inr rfl) ha ht order
    dsimp only at h;linarith

end
end Ericksen.Variable
