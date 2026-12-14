import Ericksen.KillingDevelopmentInverse
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- The two horizontal Cartesian coordinates, in either the clock space
or Euclidean target, depending on the argument. -/
def clockPair (x : V) : ℝ × ℝ := (x 0,x 1)

/-- Section in clock space where the developed axial height is zero. -/
def screwClockSection (G : V → V) (τ : ℝ) (p : ℝ × ℝ) : V :=
  coverPlaneSlice p+(-(G (coverPlaneSlice p) 2)/τ) • basisVector 2

/-- The developed axial coordinate is exactly affine on every complete
vertical orbit with constant axial velocity. -/
theorem developed_axial_height (G : V → V) (τ : ℝ) (an : ∀ z,AnalyticAt ℝ G z)
    (ax : ∀ z,fderiv ℝ G z (basisVector 2) 2=τ) (p : ℝ × ℝ) (t : ℝ) :
    G (coverPlaneSlice p+t • basisVector 2) 2=G (coverPlaneSlice p) 2+t*τ := by
  let f:=fun s : ℝ=>G (coverPlaneSlice p+s • basisVector 2) 2
  let h:=fun s : ℝ=>G (coverPlaneSlice p) 2+s*τ
  have df (s : ℝ) : HasDerivAt f τ s := by
    rw [←ax (coverPlaneSlice p+s • basisVector 2)]
    simpa only [one_smul] using ((hasFDerivAt_pi'.mp (an _).differentiableAt.hasFDerivAt 2).comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const (basisVector 2)).const_add (coverPlaneSlice p)))
  have dh (s : ℝ) : HasDerivAt h τ s :=by simpa [h] using (((hasDerivAt_id s).mul_const τ).const_add (G (coverPlaneSlice p) 2))
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun s _=>(df s).differentiableAt.differentiableWithinAt) (fun s _=>(dh s).differentiableAt.differentiableWithinAt)
    (fun s _=>(df s).deriv.trans (dh s).deriv.symm) (mem_univ (0:ℝ)) (by simp [f,h]) (mem_univ t)

/-- Global plane homeomorphism between orbit labels and the physical
zero-height slice. Its inverse is obtained by applying the full inverse
development at height zero and reading the two horizontal clocks. -/
theorem screw_plane_homeomorphism {G : V → V} (H : V ≃ₜ V) (matchG : (H : V → V)=G)
    {τ : ℝ} (nt : τ≠0) (an : ∀ z,AnalyticAt ℝ G z) (ax : ∀ z,fderiv ℝ G z (basisVector 2) 2=τ) :
    ∃ P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),(∀ p,P p=clockPair (G (screwClockSection G τ p))) ∧
      ∀ q,P.symm q=clockPair (H.symm (coverPlaneSlice q)) := by
  have hG (u : V) : H u=G u:=congrFun matchG u
  have pair : Continuous clockPair:=(continuous_apply (0:Fin 3)).prodMk (continuous_apply (1:Fin 3))
  have ct : Continuous G:=matchG ▸ H.continuous
  have split (x : V) : coverPlaneSlice (clockPair x)+x 2 • basisVector 2=x := by
    ext i;fin_cases i <;> simp [coverPlaneSlice,clockPair,basisVector]
  have zero (p) : G (screwClockSection G τ p) 2=0 := by
    rw [screwClockSection,developed_axial_height G τ an ax];field_simp [nt]
  have onSection (u : V) (atZero : G u 2=0) : screwClockSection G τ (clockPair u)=u := by
    have height:=developed_axial_height G τ an ax (clockPair u) (u 2)
    rw [split,atZero] at height
    rw [screwClockSection,show -(G (coverPlaneSlice (clockPair u)) 2)/τ=u 2 by apply (div_eq_iff nt).2;linarith,split]
  have strip (u : V) (uz : u 2=0) : coverPlaneSlice (clockPair u)=u:=by simpa [uz] using split u
  refine ⟨{toFun:=fun p=>clockPair (G (screwClockSection G τ p)),invFun:=fun q=>clockPair (H.symm (coverPlaneSlice q)),
           left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=pair.comp (H.symm.continuous.comp coverPlaneSlice.continuous)},fun _=>rfl,fun _=>rfl⟩
  · intro p
    dsimp only
    rw [strip _ (zero p),←hG,H.symm_apply_apply]
    simp [clockPair,screwClockSection,coverPlaneSlice,basisVector]
  · intro q
    have eq : G (H.symm (coverPlaneSlice q))=coverPlaneSlice q:=by rw [←hG,H.apply_symm_apply]
    dsimp only
    rw [onSection _ (by rw [eq];rfl),eq]
    rfl
  · apply pair.comp (ct.comp _)
    exact coverPlaneSlice.continuous.add ((((continuous_apply 2).comp (ct.comp coverPlaneSlice.continuous)).neg.div_const τ).smul continuous_const)
end
end Ericksen.OneTwist
