import Ericksen.MeridianNormBarrier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

/-- A local analytic scalar coordinate with nonzero derivative sends the full
neighborhood filter onto the full target filter. Any specified germ left inverse
of that coordinate is analytic. -/
theorem latitude_inverse_germ {Y g : ℝ→ℝ} {s d : ℝ} (an : AnalyticAt ℝ Y s)
    (hd : HasDerivAt Y d s) (nd : d≠0) (left : ∀ᶠ t in 𝓝 s,g (Y t)=t) :
    Filter.map Y (𝓝 s)=𝓝 (Y s) ∧ AnalyticAt ℝ g (Y s) := by
  have ds : HasStrictDerivAt Y d s := by
    rw [←hd.deriv];exact an.hasStrictFDerivAt.hasStrictDerivAt
  have df:=ds.hasStrictFDerivAt_equiv nd
  let e:=df.toPartialHomeomorph Y
  have hs : s∈e.source:=df.mem_toPartialHomeomorph_source
  have ae : AnalyticAt ℝ e.symm (Y s):=e.analyticAt_symm' hs an df.hasFDerivAt.fderiv
  refine ⟨ds.map_nhds_eq nd,ae.congr ?_⟩
  rw [←ds.map_nhds_eq nd]
  change ∀ᶠ t in 𝓝 s,e.symm (Y t)=g (Y t)
  filter_upwards [e.open_source.mem_nhds hs,left] with t ht hl
  exact (e.left_inv ht).trans hl.symm

/-- On any connected open interval of positive forward norm, signed volume gives
an injective analytic latitude for either sign of the nonzero rate. Its image is
open, and the inverse of the marked branch is analytic throughout the image. -/
theorem signed_latitude_inverse {Y N : ℝ→ℝ} {U : Set ℝ} {κ : ℝ} (op : IsOpen U)
    (conn : IsPreconnected U) (k : κ≠0) (pos : ∀ t∈U,0<N t) (ay : AnalyticOnNhd ℝ Y U)
    (vol : ∀ t∈U,HasDerivAt Y (κ/(Real.sqrt (N t))^3) t) :
    ∃ g : ℝ→ℝ,LeftInvOn g Y U ∧ IsOpen (Y '' U) ∧ AnalyticOnNhd ℝ g (Y '' U) ∧
      ∀ t∈U,Filter.map Y (𝓝 t)=𝓝 (Y t) := by
  have conv : Convex ℝ U:=conn.ordConnected.convex
  have inj : InjOn Y U := by
    rcases lt_or_gt_of_ne k with neg|positive
    · apply StrictAntiOn.injOn (strictAntiOn_of_deriv_neg conv ay.continuousOn ?_)
      intro t ht;have mem:=interior_subset ht
      rw [(vol t mem).deriv];exact div_neg_of_neg_of_pos neg (pow_pos (Real.sqrt_pos.mpr (pos t mem)) 3)
    · apply StrictMonoOn.injOn (strictMonoOn_of_deriv_pos conv ay.continuousOn ?_)
      intro t ht;have mem:=interior_subset ht
      rw [(vol t mem).deriv];exact div_pos positive (pow_pos (Real.sqrt_pos.mpr (pos t mem)) 3)
  let g:=Function.invFunOn Y U
  have left : LeftInvOn g Y U:=inj.leftInvOn_invFunOn
  have localInv (t) (ht : t∈U):=latitude_inverse_germ (ay t ht) (vol t ht)
    (div_ne_zero k (pow_ne_zero _ (Real.sqrt_pos.mpr (pos t ht)).ne'))
    (Filter.mem_of_superset (op.mem_nhds ht) left)
  refine ⟨g,left,isOpen_iff_mem_nhds.mpr ?_,?_,fun t ht=>(localInv t ht).1⟩
  · rintro _ ⟨t,ht,rfl⟩;rw [←(localInv t ht).1]
    change ∀ᶠ s in 𝓝 t,Y s∈Y '' U
    exact Filter.mem_of_superset (op.mem_nhds ht) (fun s hs=>mem_image_of_mem Y hs)
  · rintro _ ⟨t,ht,rfl⟩;exact (localInv t ht).2

end
end Ericksen.Variable
