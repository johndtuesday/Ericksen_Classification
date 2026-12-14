import Ericksen.PrincipalShapeSeeds
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Repeated Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The two traces determine smooth distinct tangent-root profiles near a
nonumbilic value. The first root is chosen nonzero throughout the germ. -/
theorem distinct_curvature_profiles {H S : ℝ → ℝ} {o : ℝ} (sh : ContDiffAt ℝ ∞ H o)
    (ss : ContDiffAt ℝ ∞ S o) (positive : 0 < 2*S o - (H o)^2) :
    ∃ k l : ℝ → ℝ, ContDiffAt ℝ ∞ k o ∧ ContDiffAt ℝ ∞ l o ∧ ∀ᶠ t in 𝓝 o,
      k t ≠ 0 ∧ k t ≠ l t ∧ k t + l t = H t ∧ (k t)^2 + (l t)^2 = S t := by
  let D := fun t => 2*S t - (H t)^2
  let a := fun t => (H t + Real.sqrt (D t))/2
  let b := fun t => (H t - Real.sqrt (D t))/2
  have sd : ContDiffAt ℝ ∞ D o := ((contDiffAt_const (c := (2:ℝ))).mul ss).sub (sh.pow 2)
  have sa : ContDiffAt ℝ ∞ a o := (sh.add (sd.sqrt positive.ne')).div_const 2
  have sb : ContDiffAt ℝ ∞ b o := (sh.sub (sd.sqrt positive.ne')).div_const 2
  have eq : ∀ᶠ t in 𝓝 o, a t ≠ b t ∧ a t + b t = H t ∧ (a t)^2 + (b t)^2 = S t := by
    filter_upwards [sd.continuousAt.eventually (Ioi_mem_nhds positive)] with t ht
    have pos : 0 < D t := ht
    have root := Real.sqrt_pos.mpr pos
    have square := Real.sq_sqrt pos.le
    change (Real.sqrt (D t))^2 = 2*S t - (H t)^2 at square
    dsimp only [a,b]
    refine ⟨by linarith,by ring,?_⟩
    linear_combination square/2
  by_cases az : a o = 0
  · have bz : b o ≠ 0 := fun h => eq.self_of_nhds.1 (az.trans h.symm)
    refine ⟨b,a,sb,sa,?_⟩
    filter_upwards [eq,sb.continuousAt.eventually_ne bz] with t val nz
    exact ⟨nz,val.1.symm,(add_comm ..).trans val.2.1,(add_comm ..).trans val.2.2⟩
  · exact ⟨a,b,sa,sb,(eq.and (sa.continuousAt.eventually_ne az)).mono fun _ h => ⟨h.2,h.1⟩⟩

/-- Complete a nonzero unit tangent eigenvector of a symmetric normal derivative
by the oriented cross product. The second eigenvalue is the remaining trace. -/
theorem complete_shape_principal_pair {n : V → V} {x M : V} {k l : ℝ}
    (dn : DifferentiableAt ℝ n x) (mm : dot M M = 1) (nn : dot (n x) (n x) = 1)
    (nz : k ≠ 0) (selfadj : ∀ v w : V, dot (fderiv ℝ n x v) w = dot (fderiv ℝ n x w) v)
    (ker : fderiv ℝ n x (n x) = 0) (eig : fderiv ℝ n x M = k • M)
    (tr : (jac n x).trace = k+l) :
    let B := crossProduct (n x) M
    gram ![M,B,n x] (fun _ => 1) ∧ fderiv ℝ n x B = l • B := by
  intro B
  let N := n x
  let J := fderiv ℝ n x
  have mn : dot M N = 0 := by
    have h := selfadj M N
    rw [eig,ker] at h
    change dotProduct (k • M) N = dotProduct 0 M at h
    rw [smul_dotProduct,zero_dotProduct] at h
    exact (mul_eq_zero.mp h).resolve_left nz
  obtain ⟨mb,nb,bb,_⟩ := director_frame_metric (m := M) (g := N) mm mn
  let E : Mat := ![M,B,N]
  have ort : gram E (fun _ => 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact mm | exact mn | exact mb | exact bb.trans nn | exact nn | exact nb |
        exact (dotProduct_comm ..).trans mb | exact (dotProduct_comm ..).trans nb | exact (dotProduct_comm ..).trans mn
  have diag := CylinderModes.pressure_divergence_in_ruler dn E (mul_eq_one_comm.mp ((CylinderModes.gram_unit_matrix E).mp ort))
  change (chartJac n x).trace = _ at diag
  rw [chartJac_eq dn,tr,Fin.sum_univ_three] at diag
  change k+l = dot M (J M) + dot B (J B) + dot N (J N) at diag
  have am : J M = k • M := eig
  have an : J N = 0 := ker
  rw [am,an] at diag
  change k+l = dotProduct M (k • M) + dot B (J B) + dotProduct N 0 at diag
  rw [dotProduct_smul,dotProduct_zero,add_zero] at diag
  change k+l = k * dot M M + dot B (J B) at diag
  rw [mm,mul_one] at diag
  have jb : dot (J B) B = l := (dotProduct_comm ..).trans (add_left_cancel diag).symm
  have jm : dot (J B) M = 0 := by
    rw [show dot (J B) M = dot (J M) B from selfadj B M,am]
    change dotProduct (k • M) B = 0
    rw [smul_dotProduct]; change k*dot M B = 0; rw [mb,mul_zero]
  have jn : dot (J B) N = 0 := by
    rw [show dot (J B) N = dot (J N) B from selfadj B N,an]; exact zero_dotProduct _
  refine ⟨ort,?_⟩
  simpa only [jm,jb,jn,zero_smul,zero_add,add_zero] using surface_frame_resolve ort (J B)

/-- Smooth actual principal fields for any regular nonumbilic normal germ with
signed-distance trace profiles. Neither principal field is supplied as input. -/
theorem nonumbilic_principal_fields {s : V → ℝ} {n : V → V} {H S : ℝ → ℝ} {z : V}
    (ds : ContDiffAt ℝ ∞ s z) (dn : ContDiffAt ℝ ∞ n z)
    (sh : ContDiffAt ℝ ∞ H (s z)) (ss : ContDiffAt ℝ ∞ S (s z))
    (distinct : 2*S (s z) ≠ (H (s z))^2)
    (law : ∀ᶠ x in 𝓝 z, invariantGradient s x = n x ∧ dot (n x) (n x) = 1 ∧
      fderiv ℝ n x (n x) = 0 ∧ (jac n x).trace = H (s x) ∧
      ((jac n x)*(jac n x)).trace = S (s x)) :
    ∃ (A B : V → V) (k l : ℝ → ℝ), ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ B z ∧
      ContDiffAt ℝ ∞ k (s z) ∧ ContDiffAt ℝ ∞ l (s z) ∧ ∀ᶠ x in 𝓝 z,
      gram ![A x,B x,n x] (fun _ => 1) ∧ k (s x) ≠ 0 ∧ k (s x) ≠ l (s x) ∧
      fderiv ℝ n x (A x) = k (s x) • A x ∧ fderiv ℝ n x (B x) = l (s x) • B x := by
  let J := jac n
  have normal : invariantGradient s =ᶠ[𝓝 z] n := law.mono fun _ h => h.1
  have symmetry : ∀ᶠ x in 𝓝 z, ∀ v w : V, dot (fderiv ℝ n x v) w = dot (fderiv ℝ n x w) v := by
    filter_upwards [normal.eventuallyEq_nhds,(ds.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)]
      with x eq sx
    intro v w
    rw [←eq.fderiv_eq]
    exact invariant_gradient_symmetric sx v w
  have singular : ∀ᶠ x in 𝓝 z, (J x).det = 0 := by
    filter_upwards [law] with x h
    by_contra det
    have zero := Matrix.eq_zero_of_mulVec_eq_zero det ((mat_action ..).trans h.2.2.1)
    have unit := h.2.1
    rw [zero] at unit
    simp [dot] at unit
  have atz := law.self_of_nhds
  have sym : (J z).transpose = J z := by
    ext i j
    simpa [J,jac,dot,basisVector,dotProduct] using symmetry.self_of_nhds (basisVector i) (basisVector j)
  have nonneg := tangential_discriminant_nonneg sym atz.2.1 ((mat_action ..).trans atz.2.2.1)
  change 0 ≤ 2*((jac n z)*(jac n z)).trace - (jac n z).trace^2 at nonneg
  rw [atz.2.2.2.1,atz.2.2.2.2] at nonneg
  obtain ⟨k,l,sk,sl,roots⟩ := distinct_curvature_profiles sh ss (lt_of_le_of_ne nonneg (Ne.symm (sub_ne_zero.mpr distinct)))
  let E := fun x => J x * J x - l (s x) • J x
  have spec : ∀ᶠ x in 𝓝 z, J x * E x = k (s x) • E x ∧ ∃ i : Fin 3, (E x).mulVec (basisVector i) ≠ 0 := by
    filter_upwards [law,ds.continuousAt.tendsto.eventually roots,singular] with x h rt det
    exact simple_shape_seed det (h.2.2.2.1.trans rt.2.2.1.symm) (h.2.2.2.2.trans rt.2.2.2.symm) rt.1 rt.2.1
  obtain ⟨i, live⟩ := spec.self_of_nhds.2
  let F := fun x => (E x).mulVec (basisVector i)
  have express (x : V) : F x = fderiv ℝ n x (pd i n x) - l (s x) • pd i n x := by
    dsimp only [F,E]
    rw [sub_mulVec,smul_mulVec_assoc,←mulVec_mulVec]
    change _ = fderiv ℝ n x (fderiv ℝ n x (basisVector i)) - l (s x) • fderiv ℝ n x (basisVector i)
    simp only [J, mat_action]
  have sf : ContDiffAt ℝ ∞ F z := by
    rw [funext express]
    exact ((dn.fderiv_right (m := ∞) (by simp)).clm_apply (pd_smooth dn i)).sub ((sl.comp z ds).smul (pd_smooth dn i))
  obtain ⟨A,sa,amp⟩ := smooth_unit_reading sf live
  let B := fun x => crossProduct (n x) (A x)
  have sb : ContDiffAt ℝ ∞ B z := by
    apply contDiffAt_pi.mpr
    intro j
    have gn := contDiffAt_pi.mp dn
    have ga := contDiffAt_pi.mp sa
    fin_cases j <;> exact ((gn _).mul (ga _)).sub ((gn _).mul (ga _))
  refine ⟨A,B,k,l,sa,sb,sk,sl,?_⟩
  filter_upwards [law,symmetry,ds.continuousAt.tendsto.eventually roots,spec,amp,
    (dn.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)] with x hx sy rt ex ag nx
  obtain ⟨unit,a,_,eq⟩ := ag
  have eig : (J x).mulVec (F x) = k (s x) • F x := by
    change (J x).mulVec ((E x).mulVec (basisVector i)) = _
    rw [mulVec_mulVec,ex.1,smul_mulVec_assoc]
  have ja : fderiv ℝ n x (A x) = k (s x) • A x := by
    rw [eq,map_smul,←mat_action,eig,smul_comm]
  obtain ⟨gr,jb⟩ := complete_shape_principal_pair (nx.differentiableAt (by decide)) unit hx.2.1 rt.1 sy
    hx.2.2.1 ja (hx.2.2.2.1.trans rt.2.2.1.symm)
  exact ⟨gr,rt.1,rt.2.1,ja,jb⟩
end
end Ericksen.Variable
