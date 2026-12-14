import Ericksen.RankOneLeafCodazzi
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Resolution in an orthonormal Cartesian triple, in the manuscript's dot convention. -/
theorem ruling_frame_expansion {e : Fin 3→V} (g : gram e (fun _=>1)) (v : V) :
    v=dot v (e 0) • e 0+dot v (e 1) • e 1+dot v (e 2) • e 2 := by
  apply sub_eq_zero.mp
  apply (basis_tests g (fun _=>one_ne_zero)).2
  intro j
  change dotProduct (v-(_+_+_)) (e j)=0
  have h (i j : Fin 3) : dotProduct (e i) (e j)=if i=j then 1 else 0:=g i j
  rw [sub_dotProduct,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,h,h,h]
  fin_cases j <;> simp +decide [dot,dotProduct,smul_eq_mul]

/-- A symmetric tangential derivative with a unit null vector and one nonzero
image determines both principal lines. Axis one is a nonzero multiple of that
image. Its principal curvature is nonzero even if its sign is negative. -/
theorem ruling_principal_lines {e : Fin 3→V} (g : gram e (fun _=>1)) (A : V→L[ℝ]V)
    (normal : ∀ v,dot (A v) (e 2)=0)
    (symm : ∀ v w,dot v (e 2)=0 → dot w (e 2)=0 → dot (A v) w=dot v (A w))
    (nul : ∃ v : V,dot v v=1 ∧ dot v (e 2)=0 ∧ A v=0)
    {w : V} (hw : dot w (e 2)=0) (nz : A w≠0) {s : ℝ} (image : e 1=s • A w) :
    A (e 0)=0 ∧ A (e 1)=dot (A (e 1)) (e 1) • e 1 ∧ dot (A (e 1)) (e 1)≠0 := by
  obtain ⟨v,vv,vn,av⟩:=nul
  have vt : dot v (e 1)=0 := by
    change dotProduct v (e 1)=0
    rw [image,dotProduct_smul,←show dotProduct (A v) w=dotProduct v (A w) from symm _ _ vn hw,av,zero_dotProduct,smul_zero]
  have expand (z : V) (zn : dot z (e 2)=0) :
      z=dot z (e 0) • e 0+dot z (e 1) • e 1 := by simpa only [zn,zero_smul,add_zero] using ruling_frame_expansion g z
  have vD : v=dot v (e 0) • e 0 := by simpa only [vt,zero_smul,add_zero] using expand v vn
  have vd : dot v (e 0)≠0 := by intro h;rw [h,zero_smul] at vD;simp [vD,dot] at vv
  have aD : A (e 0)=0 := by
    have h:=congrArg A vD
    rw [av,map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left vd
  have h0 : dot (e 0) (e 2)=0:=g 0 2
  have h1 : dot (e 1) (e 2)=0:=g 1 2
  have td : dot (A (e 1)) (e 0)=0 := by rw [symm _ _ h1 h0,aD];exact dotProduct_zero _
  have aT := expand (A (e 1)) (normal _)
  rw [td,zero_smul,zero_add] at aT
  refine ⟨aD,aT,?_⟩
  intro h
  rw [h,zero_smul] at aT
  apply nz
  calc
    A w=A (dot w (e 0) • e 0+dot w (e 1) • e 1) := congrArg A (expand w hw)
    _=0 := by rw [map_add,map_smul,map_smul,aD,aT,smul_zero,smul_zero,add_zero]

end
end Ericksen.Repeated
