import Ericksen.PoleProfileEquations
import Ericksen.PolePrincipalVariation
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The remaining local comparison at the mark: on its actual fixed-time
slope section, the shift derivative of the principal lowered Gauss numerator
agrees with that of the linear second-derivative expression in the Cartesian
entries of the same pencil. Both derivatives are at zero shift. -/
def poleGaussComparison (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (K : PartialHomeomorph V V) (p : V) : Prop :=
  let q:=K p
  let G:=poleShiftEntry L t i j K
  ∀ᶠ ξ in 𝓝 (q 2/q 1),let z:=poleSlopePoint q ξ
    deriv (polePrincipalNumerator L t n i j K z) 0 =
      deriv (fun ε=>poleCartesianCurvature (fun y=>G 0 0 y ε) (fun y=>G 0 1 y ε) (fun y=>G 1 1 y ε) z) 0

/-- Either side of the missing geometric comparison is evaluable in Lean.
The comparison on the marked slope germ is equivalent to the measured
Cartesian curvature identity there. -/
theorem pole_gauss_comparison_iff {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) :
    let t:=fun k=>d k-d n
    let B:=poleShapeEntry L t n i j K
    let M:=poleVariationEntry L t i j K
    let q:=K p
    poleGaussComparison L t n i j K p ↔ ∀ᶠ ξ in 𝓝 (q 2/q 1),let z:=poleSlopePoint q ξ
      poleCartesianCurvature (M 0 0) (M 0 1) (M 1 1) z=B 0 0 z*B 1 1 z-(B 0 1 z)^2 := by
  intro t B M q
  have nr : q 1≠0:=chart.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds.1.ne'
  have s:=pole_slope_mark q nr
  have lim : Tendsto (poleSlopePoint q) (𝓝 (q 2/q 1)) (𝓝 q) := by simpa only [s.2] using (s.1 (q 2/q 1)).continuousAt.tendsto
  have back:=chart.2.2.2.1
  have inverse : Tendsto K.symm (𝓝 q) (𝓝 p) := by simpa only [K.left_inv chart.2.1] using back.continuousAt.tendsto
  have principal:=pole_principal_gauss_derivative ni nj inj phys chart
  have jets:=lim.eventually (principal.and (back.eventually_analyticAt.and
    (inverse.eventually ((phys.1 i).eventually_analyticAt.and (phys.1 j).eventually_analyticAt))))
  apply Filter.eventually_congr
  filter_upwards [jets] with ξ obs
  have cart:=pole_shift_curvature_derivative (t:=t) obs.2.2.1 obs.2.2.2 obs.2.1 (sub_ne_zero.mpr (inj.ne ni.symm)) (sub_ne_zero.mpr (inj.ne nj.symm))
  exact ⟨fun h=>cart.deriv.symm.trans (h.symm.trans obs.1.deriv),fun h=>obs.1.deriv.trans (h.symm.trans cart.deriv.symm)⟩

/-- A single comparison of physical curvature variations suffices to
construct the archived homogeneous leaf on an open interval containing the
physical marked slope. All eight profiles are the actual normalized slices. -/
theorem pole_leaf_chart_of_gauss_comparison {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (transport : properDevelopedTransport d L X n i j p e f g h T K)
    (gauss : poleGaussComparison L (fun k=>d k-d n) n i j K p) :
    let t:=fun m=>d m-d n
    let q:=K p
    let D:=properMaterialVelocity n h K
    let B:=poleShapeEntry L t n i j K
    let M:=poleVariationEntry L t i j K
    let v:=poleSlopeProfile q (q 1)⁻¹
    let sh:=poleSlopeProfile q (q 1)
    let pr:=poleSlopeProfile q 1
    ∃ a b k,q 2/q 1∈Ioo a b ∧ properLeafChart a b e f k (-(t i)⁻¹ + -(t j)⁻¹) ((-(t i)⁻¹)*(-(t j)⁻¹))
      (v (D 1)) (v (D 2)) (sh (B 0 0)) (sh (B 0 1)) (sh (B 1 1)) (pr (M 0 0)) (pr (M 0 1)) (pr (M 1 1)) := by
  intro t q D B M v sh pr
  obtain ⟨k,rows⟩:=pole_physical_profile_rows ij ni nj inj transport
  have chart:=transport.2.1
  have c:=(pole_gauss_comparison_iff ni nj inj transport.1 chart).mp gauss
  obtain ⟨a,b,mark,sub⟩:=(rows.and c).exists_Ioo_subset
  have r ξ (hξ : ξ∈Ioo a b) := (sub hξ).1
  have distinct : t i≠t j:=by intro eq;apply ij;apply inj;change d i-d n=d j-d n at eq;linarith
  have reg ξ (hξ : ξ∈Ioo a b) :
      ∀ H∈({v (D 1),v (D 2),sh (B 0 0),sh (B 0 1),sh (B 1 1)} : Set (ℝ → ℝ)),DifferentiableAt ℝ H ξ := by
    intro H mem
    apply ((r ξ hξ).1 H ?_).differentiableAt
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false];tauto
  refine ⟨a,b,k,mark,chart.2.2.2.2.1,chart.2.2.2.2.2.1,pole_reciprocal_discriminant distinct,
    ⟨_,mark,(r _ mark).2.2.2.2.2.1⟩,reg,fun ξ hξ=>((r ξ hξ).1 _ (by exact List.Mem.head _)).deriv.differentiableAt,?_,
    fun ξ hξ=>(proper_leaf_cartesian_strain_iff (reg ξ hξ)).mpr (r ξ hξ).2.1,fun ξ hξ=>(r ξ hξ).2.2.1,
    fun ξ hξ=>(r ξ hξ).2.2.2.1,fun ξ hξ=>(r ξ hξ).2.2.2.2.1,?_⟩
  · intro ξ hξ H mem
    have an:= (r ξ hξ).1 H (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false];tauto)
    exact ⟨an.differentiableAt,an.deriv.differentiableAt⟩
  · intro ξ hξ
    rw [(r ξ hξ).2.2.2.2.2.2,(sub hξ).2]
    dsimp only [sh,poleSlopeProfile,B,t,q];ring

/-- Under the physical proper-tangency hypotheses the measured profiles
exist at nonnull points arbitrarily close to the mark for every normal
label. If the two curvature derivatives agree on any such slope germ, the
checked homogeneous leaf contradiction applies. -/
theorem physical_proper_profile_obstruction {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ k,0<d k) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) :
    ∃ᶠ p in 𝓝 F.base.coords,∃ e f g h T K,properDevelopedTransport d L X n i j p e f g h T K ∧
      ¬poleGaussComparison L (fun k=>d k-d n) n i j K p := by
  apply (physical_proper_tangency_transport pos inj lo hi net law coupled ij ni nj tangent).mono
  rintro p ⟨e,f,g,h,T,K,transport⟩
  refine ⟨e,f,g,h,T,K,transport,fun eq=>?_⟩
  obtain ⟨a,b,k,_,leaf⟩:=pole_leaf_chart_of_gauss_comparison ij ni nj inj transport eq
  exact proper_homogeneous_leaf_impossible leaf
end
end Ericksen.OneTwist
