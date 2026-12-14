import Ericksen.InwardDifferentialReading
import Ericksen.InwardFieldComposition

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- The two analytic equations give the full mixed coefficient identities at every
positive radial order and every axial order, including the lower triangle. -/
theorem inward_all_taylor_equations {X : ℝ×ℝ → D} {R Z : D → D}
    {p : FormalMultilinearSeries ℝ (ℝ×ℝ) D} {a b : FormalMultilinearSeries ℝ D D}
    (hp : HasFPowerSeriesAt X p 0) (ha : HasFPowerSeriesAt R a 0) (hb : HasFPowerSeriesAt Z b 0)
    (edge : ∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=R (X q) ∧ fderiv ℝ X q (0,1)=Z (X q)) :
    let u := inwardCoefficient p
    ∀ n : ℕ,0<n → ∀ k : ℕ,
      ((n:ℝ)-(k:ℝ)) • u n k=fderiv ℝ R 0 (u n k)+inwardNonlinearCoeff a u n k ∧
      ((k+1:ℕ):ℝ) • u n (k+1)=fderiv ℝ Z 0 (u n k)+inwardNonlinearCoeff b u n k := by
  have zero : X 0=0 := edge.self_of_nhds
  have hr := (show HasFPowerSeriesAt R a (X 0) from zero ▸ ha).comp hp
  have hz := (show HasFPowerSeriesAt Z b (X 0) from zero ▸ hb).comp hp
  have weights := inward_differential_weights hp hr hz eq
  have sx := (inward_bidirectional_slices hp).1
  intro u n hn k
  exact ⟨(weights n k).1.symm.trans (inward_field_composition sx (inward_bidirectional_slices hr).1 ha edge
    (Eventually.of_forall fun _ => rfl) hn k), (weights n k).2.symm.trans (inward_field_composition sx
    (inward_bidirectional_slices hz).1 hb edge (Eventually.of_forall fun _ => rfl) hn k)⟩

/-- The coefficient-calculus assumption in the previous physical fixed-width theorem
holds on every complete real normed space of the indicated universe. -/
theorem inward_coefficient_comparison : InwardCoefficientComparison D := by
  intro X R Z p a b hp ha hb _ _ edge eq
  have law := inward_all_taylor_equations hp ha hb edge eq
  constructor
  · intro n hn
    simpa only [sub_self,zero_smul] using (law n hn n).1.symm
  · intro n hn k _
    exact (law n hn k).2

/-- For analytic fields with injective radial linearization, the analytic scaled
equations themselves force strict support below the radial-axial diagonal. -/
theorem inward_actual_degree_loss {X : ℝ×ℝ → D} {R Z : D → D}
    {p : FormalMultilinearSeries ℝ (ℝ×ℝ) D} (hp : HasFPowerSeriesAt X p 0)
    (ar : AnalyticAt ℝ R 0) (az : AnalyticAt ℝ Z 0)
    (inj : Function.Injective (fderiv ℝ R 0)) (edge : ∀ᶠ s in 𝓝 (0:ℝ),X (0,s)=0)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=R (X q) ∧ fderiv ℝ X q (0,1)=Z (X q)) :
    ∀ n k,n≤k → inwardCoefficient p n k=0 := by
  obtain ⟨a,ha⟩ := ar
  obtain ⟨b,hb⟩ := az
  have law := inward_all_taylor_equations hp ha hb edge eq
  apply inward_strict_support (A:=fderiv ℝ R 0) (B:=fderiv ℝ Z 0) (R:=a) (Z:=b) inj
  exact ⟨inward_edge_coefficients hp edge,fun n hn => by simpa only [sub_self,zero_smul] using (law n hn n).1.symm,
    fun n hn k _ => (law n hn k).2⟩

end
end Ericksen.Plane.CylinderModes
