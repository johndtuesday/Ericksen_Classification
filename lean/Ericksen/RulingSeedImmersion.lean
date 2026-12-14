import Ericksen.InverseRulingDirection
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- The differential of a surface parametrization from its two marked
coordinate curves, including their original parameter speeds. -/
theorem ruling_seed_linearization {σ : ℝ×ℝ→V} {b h : V}
    (reg : DifferentiableAt ℝ σ (0,0)) (dr : HasDerivAt (fun r=>σ (r,0)) b 0)
    (ds : HasDerivAt (fun s=>σ (0,s)) h 0) (r s : ℝ) :
    fderiv ℝ σ (0,0) (r,s)=r • b+s • h := by
  have a : fderiv ℝ σ (0,0) (1,0)=b :=
    by
    have d:=reg.hasFDerivAt.comp_hasDerivAt (f:=fun r : ℝ=>(r,(0:ℝ))) 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))
    exact d.unique dr
  have c : fderiv ℝ σ (0,0) (0,1)=h :=
    by
    have d:=reg.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))
    exact d.unique ds
  rw [show (r,s)=r • ((1:ℝ),(0:ℝ))+s • ((0:ℝ),(1:ℝ)) by simp,map_add,map_smul,map_smul,a,c]

/-- The normal extension of the seed chart is immersed when its initial
tangent and transverse axis complement the original clock direction. -/
theorem ruling_extended_immersion {X : V→V} {σ : ℝ×ℝ→V} {b : V} {j : Fin 3}
    (mark : σ (0,0)=0) (sx : DifferentiableAt ℝ X 0) (rank : Function.Injective (fderiv ℝ X 0))
    (reg : DifferentiableAt ℝ σ (0,0)) (dr : HasDerivAt (fun r=>σ (r,0)) b 0)
    (ds : HasDerivAt (fun s=>σ (0,s)) (basisVector j) 0)
    (pivot : ∀ w : V,w 0 • basisVector 0+w 1 • b+w 2 • basisVector j=0 → w=0) :
    Function.Injective (fderiv ℝ (fun y : V=>X (normalStep (y 0) (σ (y 1,y 2)))) 0) := by
  let pr (i : Fin 3) : V→L[ℝ]ℝ:=ContinuousLinearMap.proj i
  let M (y : V):=normalStep (y 0) (σ (y 1,y 2))
  have m0 : M 0=0 := by change σ (0,0)+0 • basisVector 0=0; rw [mark,zero_smul,add_zero]
  have dσ:=reg.hasFDerivAt.comp (0:V) (((pr 1).hasFDerivAt).prodMk (pr 2).hasFDerivAt)
  have dm:=dσ.add ((pr 0).smulRight (basisVector 0)).hasFDerivAt
  have dx : DifferentiableAt ℝ X (M 0) := by rw [m0]; exact sx
  have df:=dx.hasFDerivAt.comp (0:V) dm
  rw [show fderiv ℝ (fun y : V=>X (normalStep (y 0) (σ (y 1,y 2)))) 0=_ from df.fderiv]
  intro a c eq
  apply sub_eq_zero.mp
  apply pivot
  have zero:=sub_eq_zero.mpr eq
  rw [←map_sub] at zero
  change fderiv ℝ X (M 0) (fderiv ℝ σ (0,0) ((a-c) 1,(a-c) 2)+(a-c) 0 • basisVector 0)=0 at zero
  rw [m0,ruling_seed_linearization reg dr ds] at zero
  have h:=rank (zero.trans (map_zero _).symm)
  simpa only [add_assoc,add_left_comm,add_comm] using h

/-- An immersed C² coordinate map with invertible derivative at the base
point supplies a local open chart with a C² inverse at its image. -/
theorem ruling_chart_inverse {Y : V→V} {z : V} (s : ContDiffAt ℝ 2 Y z)
    (rank : Function.Injective (fderiv ℝ Y z)) :
    ∃ e : PartialHomeomorph V V,(e : V→V)=Y ∧ z∈e.source ∧ Y z∈e.target ∧
      ContDiffAt ℝ 2 e.symm (Y z) := by
  obtain ⟨a,ha⟩:=normal_immersion_invertible rank
  have d : HasFDerivAt Y (a : V→L[ℝ]V) z:=ha ▸ (s.differentiableAt (by decide)).hasFDerivAt
  let e:=s.toPartialHomeomorph Y d (by decide)
  have hz : z∈e.source:=s.mem_toPartialHomeomorph_source d (by decide)
  exact ⟨e,rfl,hz,e.map_source hz,s.to_localInverse d (by decide)⟩

end
end Ericksen.Repeated
