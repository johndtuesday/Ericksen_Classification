import Ericksen.SurfacePrincipalLine
import Ericksen.UmbilicSurfaceImage

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Two tangent readings and the prescribed normal on the original surface. -/
def measuredSurfaceFrame (D : P→L[ℝ]V) (n : V) (w : Fin 2→P) : Fin 3→V := ![D (w 0),D (w 1),n]

private theorem frame_tan (D : P→L[ℝ]V) (n : V) (w : Fin 2→P) (i) :
    measuredSurfaceFrame D n w i.castSucc=D (w i) := by fin_cases i <;> rfl

/-- Pointwise principal curvature measurements. The tangent parameters
are existentially quantified independently at each point. The normal is
the third member of the measured orthonormal frame. -/
def SurfaceCurvatureReading (X N : P→V) (k : Fin 2→ℝ) (y : P) : Prop :=
  ∃ w : Fin 2→P,gram (measuredSurfaceFrame (fderiv ℝ X y) (N y) w) (fun _=>1) ∧
    ∀ i,fderiv ℝ N y (w i)=(-k i) • fderiv ℝ X y (w i)

private theorem gram_rescale {u e : Fin 3→V} (a : Fin 3→ℝ) (old : gram u (fun _=>1))
    (scale : ∀ i,e i=a i • u i) (unit : ∀ i,dot (e i) (e i)=1) : gram e (fun _=>1) := by
  intro i j
  by_cases h : i=j
  · subst j;simpa using unit i
  · rw [if_neg h]
    change dotProduct (e i) (e j)=0
    rw [scale i,scale j,smul_dotProduct,dotProduct_smul,show dotProduct (u i) (u j)=0 by simpa [h] using old i j,smul_zero,smul_zero]

/-- For two distinct fixed principal curvatures, pointwise orthonormal
curvature measurements of a smooth immersion and its smooth unit normal
produce a smooth principal frame. No regularity of the chosen pointwise
eigenvectors is needed. -/
theorem principal_frame_of_readings {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (sx : ContDiffAt ℝ ∞ X z) (sn : ContDiffAt ℝ ∞ N z) (ne : k 0≠k 1)
    (data : ∀ᶠ y in 𝓝 z,SurfaceCurvatureReading X N k y) :
    ∃ (e : Fin 3→P→V) (v : Fin 2→P→P),e 2=N ∧ PrincipalDirectionGerm X e v k z := by
  classical
  let w (y : P) := if h : SurfaceCurvatureReading X N k y then h.choose else 0
  let D (y : P) := fderiv ℝ X y
  let old (y : P) := measuredSurfaceFrame (D y) (N y) (w y)
  have spec : ∀ᶠ y in 𝓝 z,gram (old y) (fun _=>1) ∧ ∀ i,
      fderiv ℝ N y (w y i)=(-k i) • D y (w y i) :=
    data.mono fun y hy=>by simpa only [old,D,w,dif_pos hy] using hy.choose_spec
  have nn (y : P) (hy : gram (old y) (fun _=>1)) (i : Fin 2) : dot (D y (w y i)) (D y (w y i))=1 := by
    simpa only [old,frame_tan,if_pos rfl] using hy i.castSucc i.castSucc
  have live (i j : Fin 2) (gap : k i≠k j) : ∃ t : P,(fderiv ℝ N z+k i • fderiv ℝ X z) t≠0 := by
    refine ⟨w z j,?_⟩
    change fderiv ℝ N z (w z j)+k i • D z (w z j)≠0
    rw [spec.self_of_nhds.2 j,←add_smul]
    have nz : D z (w z j)≠0 := by intro hh;have f:=nn _ spec.self_of_nhds.1 j;rw [hh] at f;simp [dot] at f
    exact smul_ne_zero (by intro h;apply gap;linarith) nz
  have lines (i : Fin 2) : ∃ u : P→P,ContDiffAt ℝ ∞ u z ∧ ∀ᶠ y in 𝓝 z,
      dot (D y (u y)) (D y (u y))=1 ∧ ∃ c : ℝ,u y=c • w y i := by
    apply smooth_surface_principal_line (k:=k i) (fun y=>w y i) sx sn
    · fin_cases i;exact live 0 1 ne;exact live 1 0 ne.symm
    · exact spec.mono fun y hy=>⟨nn _ hy.1 i,hy.2 i⟩
  choose v sv unit using lines
  let e (j : Fin 3) (y : P) := measuredSurfaceFrame (D y) (N y) (fun i=>v i y) j
  have frame (i : Fin 2) (y : P) : e i.castSucc y=D y (v i y) := frame_tan .. 
  have sf (i : Fin 2) : ContDiffAt ℝ ∞ (fun y=>D y (v i y)) z := (sx.fderiv_right (by simp)).clm_apply (sv i)
  have sr (j : Fin 3) : ContDiffAt ℝ ∞ (e j) z := by fin_cases j;exact sf 0;exact sf 1;exact sn
  have su:=Filter.eventually_all.mpr unit
  refine ⟨e,v,rfl,⟨sx,sr,sv,?_,?_⟩⟩
  · filter_upwards [su,spec] with y hs hy
    choose c hc using fun i=>(hs i).2
    apply gram_rescale ![c 0,c 1,1] hy.1
    · intro j;fin_cases j
      · exact (congrArg (D y) (hc 0)).trans (map_smul ..)
      · exact (congrArg (D y) (hc 1)).trans (map_smul ..)
      · exact (one_smul ℝ (N y)).symm
    · intro j;fin_cases j;exact (hs 0).1;exact (hs 1).1;simpa using hy.1 2 2
  · filter_upwards [su,spec] with y hs hy
    intro i
    refine ⟨(frame i y).symm,?_⟩
    obtain ⟨c,hc⟩:=(hs i).2
    change fderiv ℝ N y (v i y)=(-k i) • e i.castSucc y
    rw [frame,hc,map_smul,map_smul,hy.2 i,smul_comm]

/-- In the distinct case, smooth position and normal and the pointwise
curvature measurements suffice for the full local open-cylinder result. -/
theorem pointwise_curvatures_open_cylinder {X N : P→V} {k : Fin 2→ℝ} {z : P}
    (sx : ContDiffAt ℝ ∞ X z) (sn : ContDiffAt ℝ ∞ N z) (ne : k 0≠k 1)
    (data : ∀ᶠ y in 𝓝 z,SurfaceCurvatureReading X N k y) :
    ∃ i j : Fin 2,k i≠0 ∧ k j=0 ∧ ∃ C T : V,dot T T=1 ∧
      (∀ᶠ u in 𝓝 z,surfaceRadiusSquared C T (X u)=(k i)⁻¹^2) ∧
      ∀ U∈𝓝 z,∀ᶠ y in 𝓝 (X z),surfaceRadiusSquared C T y=(k i)⁻¹^2 → ∃ u∈U,X u=y := by
  obtain ⟨_,_,_,p⟩:=principal_frame_of_readings sx sn ne data
  exact principal_immersion_open_cylinder p ne

end
end Ericksen.Variable
