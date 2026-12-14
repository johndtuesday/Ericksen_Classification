import Ericksen.MixedPhysicalJetBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame

/-- With a common meridional Lipschitz constant and an angular Lipschitz
constant proportional to sine, all real longitudes share each endpoint.
The linear error holds simultaneously at every interior colatitude and label. -/
theorem angular_strip_pole_traces (F : ℝ → ℝ → V) (K : NNReal)
    (mer : ∀ φ,LipschitzOnWith K (fun s=>F s φ) (Ioo 0 Real.pi))
    (ang : ∀ s∈Ioo 0 Real.pi,∀ φ ψ,dist (F s φ) (F s ψ)≤K.val*Real.sin s*|φ-ψ|) :
    ∃ N S : V,∀ s∈Ioo 0 Real.pi,∀ φ,dist (F s φ) N≤K.val*s ∧ dist (F s φ) S≤K.val*(Real.pi-s) := by
  choose H lip agree using fun φ=>(mer φ).extend_pi
  have ends (φ : ℝ) (t : ℝ) (ht : t∈Icc 0 Real.pi) (sin : Real.sin t=0) : H φ t=H 0 t := by
    have closed : IsClosed {x : ℝ | dist (H φ x) (H 0 x)≤K.val*Real.sin x*|φ-0|} :=
      isClosed_le ((lip φ).continuous.dist (lip 0).continuous) (by fun_prop)
    have sub : Ioo 0 Real.pi ⊆ {x : ℝ | dist (H φ x) (H 0 x)≤K.val*Real.sin x*|φ-0|} := fun x hx=>by
      change dist (H φ x) (H 0 x)≤_
      rw [←agree φ hx,←agree 0 hx];exact ang x hx φ 0
    have incl:=closure_minimal sub closed
    rw [closure_Ioo Real.pi_ne_zero.symm] at incl
    have b:=incl ht
    change dist (H φ t) (H 0 t)≤_ at b
    simpa [sin] using b
  refine ⟨H 0 0,H 0 Real.pi,?_⟩
  intro s hs φ
  have north:=ends φ 0 ⟨le_rfl,Real.pi_pos.le⟩ Real.sin_zero
  have south:=ends φ Real.pi ⟨Real.pi_pos.le,le_rfl⟩ Real.sin_pi
  rw [show F s φ=H φ s from agree φ hs,←north,←south]
  exact ⟨by simpa [Real.dist_eq,abs_of_pos hs.1] using (lip φ).dist_le_mul s 0,
    by simpa [Real.dist_eq,abs_of_neg (sub_neg.mpr hs.2)] using (lip φ).dist_le_mul s Real.pi⟩

end
end Ericksen.Plane.Dilation
