import Ericksen.RegularPhysicalAffinity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- A nonzero two-by-two differential minor makes the two Cartesian
observations jointly open at every sufficiently nearby point. The same
two test directions are kept fixed on this neighborhood. -/
theorem stable_rank_minor (F : V → ℝ × ℝ) (x a b : V) (sm : ContDiffAt ℝ 2 F x)
    (minor : (fderiv ℝ F x a).1*(fderiv ℝ F x b).2-(fderiv ℝ F x b).1*(fderiv ℝ F x a).2≠0) :
    ∀ᶠ y in 𝓝 x,map F (𝓝 y)=𝓝 (F y) := by
  let A:=fderiv ℝ F
  let det:=fun y=>(A y a).1*(A y b).2-(A y b).1*(A y a).2
  have smooth (v : V) : ContinuousAt (fun y=>A y v) x :=
    ((sm.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).continuousAt
  have cont : ContinuousAt det x:=((smooth a).fst.mul (smooth b).snd).sub ((smooth b).fst.mul (smooth a).snd)
  filter_upwards [cont.eventually_ne minor,sm.eventually (by norm_num)] with y nz valid
  apply (valid.hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  intro w
  let col:=A y a;let row:=A y b
  let k:= (w.1*row.2-w.2*row.1)/det y
  let l:= (col.1*w.2-col.2*w.1)/det y
  refine ⟨k • a+l • b,?_⟩
  change A y (_+_)=w
  rw [map_add,map_smul,map_smul]
  apply Prod.ext <;> dsimp [k,l,col,row,det] at * <;> field_simp [nz] <;> ring

/-- Every neighborhood of a locally open rank observation meets the regular
locus, even when the marked shear square or Cramer determinant vanishes. -/
theorem frequently_regular_rank (F : V → ℝ × ℝ) (x : V) (L K : ℝ)
    (op : map F (𝓝 x)=𝓝 (F x)) (nu : (F x).1≠0) (ps : 0<(F x).2) :
    ∃ᶠ y in 𝓝 x,F y∈regularRankValues L K := by
  by_contra bad
  have outside : ∀ᶠ y in 𝓝 x,F y∉regularRankValues L K:=by simpa only [not_frequently] using bad
  let N:={y | F y∉regularRankValues L K}
  have inside : F x∈interior (F '' N):=by
    apply mem_interior_iff_mem_nhds.mpr;rw [←op];exact image_mem_map outside
  obtain ⟨W,_,inIm,regular,t,mem⟩:=regular_open_subimage F N L K (F x).1 (F x).2 nu ps inside
  obtain ⟨y,hy,eq⟩:=inIm mem
  exact hy (eq ▸ regular mem)

end
end Ericksen.Plane.Dilation
