import Ericksen.NetConeDilation
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Lie differentiation of a complex net polynomial along a normalized frame direction. -/
abbrev netLie (i : Fin 3) := mkDerivation ℂ (netComplexField i)

/-- Residual of the frame bracket [Eᵢ,Eⱼ]=xₗ Eᵢ+xₘ Eⱼ on coordinate k. -/
def netBracketResidual (i j : Fin 3) (l m k : Fin 9) : MvPolynomial (Fin 9) ℂ :=
  netLie i (netComplexField j k) - netLie j (netComplexField i k) -
    X l * netComplexField i k - X m * netComplexField j k

/-- The real Lie bracket acts on a complex scalar by the commutator of
the two directional derivatives. Its Cartesian Hessian is symmetric. -/
theorem net_complex_commutator (u v : V → V) (f : V → ℂ) (y : V) (hf : ContDiffAt ℝ 2 f y)
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    fderiv ℝ (fun t => fderiv ℝ f t (v t)) y (u y) -
    fderiv ℝ (fun t => fderiv ℝ f t (u t)) y (v y) = fderiv ℝ f y (bracket u v y) := by
  have df := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have sym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (u y) (v y)
  unfold bracket
  simp only [fderiv_clm_apply df hv,fderiv_clm_apply df hu,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [sym]
  abel

/-- A bracket identity on an open real patch puts its coordinate residual
in the complex cone ideal. Both bracket coefficients must have weight one. -/
theorem net_bracket_mem_ideal {U : Set V} (op : IsOpen U) {S : V → Vec 9} {e : Fin 3 → V → V}
    (h : follows U S e netEvolutionFields) (reg : ∀ y ∈ U, ∀ k, ContDiffAt ℝ 2 (fun t => S t k) y)
    (de : ∀ y ∈ U, ∀ i, DifferentiableAt ℝ (e i) y)
    (i j : Fin 3) (l m : Fin 9) (wl : netStateWeight l=1) (wm : netStateWeight m=1)
    (br : ∀ y ∈ U, bracket (e i) (e j) y = S y l • e i y + S y m • e j y) (k : Fin 9) :
    netBracketResidual i j l m k ∈ vanishingIdeal (netPatchCone U S) := by
  rw [net_patch_ideal]
  rintro _ ⟨y,hy,r,_,rfl⟩
  let s := fun t n => ((r^netStateWeight n * S t n : ℝ) : ℂ)
  let E := fun n t => r • e n t
  have rates (t) (ht : t ∈ U) := net_scaled_coordinate_rate h ht
    (fun n => (reg t ht n).differentiableAt (by decide)) r
  have eq (a : Fin 3) : (fun t => fderiv ℝ (fun z => s z k) t (E a t)) =ᶠ[𝓝 y]
      fun t => eval (s t) (netComplexField a k) :=
    Filter.mem_of_superset (op.mem_nhds hy) fun t ht => (rates t ht a k).2
  have mixed (a b : Fin 3) :
      fderiv ℝ (fun t => fderiv ℝ (fun z => s z k) t (E b t)) y (E a y) =
      eval (s y) (netLie a (netComplexField b k)) :=
    (DFunLike.congr_fun ((eq b).fderiv_eq (𝕜:=ℝ)) _).trans
      (net_complex_polynomial_chain s (E a y) y _ (fun n => (rates y hy a n).1)
        (fun n => (rates y hy a n).2) _).2
  have sm : ContDiffAt ℝ 2 (fun t => s t k) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.mul (reg y hy k))
  have dE (a : Fin 3) : DifferentiableAt ℝ (E a) y := (de y hy a).const_smul r
  have comm := net_complex_commutator (E i) (E j) _ y sm (dE i) (dE j)
  have rb : bracket (E i) (E j) y = (r*S y l) • E i y + (r*S y m) • E j y := by
    rw [net_constant_bracket (de y hy i) (de y hy j) r r,br y hy,smul_add]
    simp only [E,smul_smul]; ring_nf
  have term (c : ℝ) (n : Fin 3) :
      fderiv ℝ (fun t => s t k) y (c • E n y) = (c : ℂ) * eval (s y) (netComplexField n k) := by
    rw [map_smul,Complex.real_smul]
    exact congrArg (fun z : ℂ => (c : ℂ) * z) (eq n).self_of_nhds
  rw [mixed,mixed,rb,map_add,term,term] at comm
  change eval (s y) (netBracketResidual i j l m k)=0
  simp only [netBracketResidual,map_sub,map_mul,eval_X,comm,s,wl,wm,pow_one]
  ring
end
end Ericksen.OneTwist
