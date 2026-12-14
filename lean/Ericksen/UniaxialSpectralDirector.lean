import Ericksen.RepeatedSpectralDyad
import Ericksen.RepeatedPlaneNormal
import Ericksen.ReciprocalEquilibrium
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Application of a Euclidean line dyad to a fixed vector. -/
theorem line_dyad_action (v a : V) : (vecMulVec v v).mulVec a=dot v a • v := by
  funext i;change (∑ j,v i*v j*a j)=(∑ j,v j*a j)*v i
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring

/-- Normalizing any nonzero scalar multiple of a unit vector preserves its
line dyad, including when the chosen eigenvector has reversed sign. -/
theorem normalized_line_dyad {v : V} {k : ℝ} (unit : dot v v=1) (nz : k≠0) :
    dot (unitDirection (k • v)) (unitDirection (k • v))=1 ∧
    vecMulVec (unitDirection (k • v)) (unitDirection (k • v))=vecMulVec v v := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · have nu : dot (-v) (-v)=1 := by simpa [dot] using unit
    have eq : k • v=(-k) • (-v) := by simp
    rw [eq,(unit_radial_multiple nu (neg_pos.mpr neg)).1]
    exact ⟨nu,by ext i j;simp [vecMulVec]⟩
  · rw [(unit_radial_multiple unit pos).1];exact ⟨unit,rfl⟩

/-- A C³ field of unit line dyads has a local C³ choice of director, from
pointwise witnesses alone. Normalization uses one fixed vector at the mark. -/
theorem local_line_director {P : V → Mat} {z : V} (sm : ∀ i j,ContDiffAt ℝ 3 (fun y=>P y i j) z)
    (line : ∀ᶠ y in 𝓝 z,∃ v : V,dot v v=1 ∧ P y=vecMulVec v v) :
    ∃ n : V → V,ContDiffAt ℝ 3 n z ∧ ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ P y=vecMulVec (n y) (n y) := by
  obtain ⟨a,aa,base⟩:=line.self_of_nhds
  let X:=fun y=>(P y).mulVec a
  have sx : ContDiffAt ℝ 3 X z := by
    apply contDiffAt_pi.mpr;intro i
    change ContDiffAt ℝ 3 (fun y=>∑ j,P y i j*a j) z
    exact ContDiffAt.sum fun j _=>(sm i j).mul contDiffAt_const
  have xa : X z=a := by change (P z).mulVec a=a;rw [base,line_dyad_action,aa,one_smul]
  let S:=fun y=>dot (X y) (X y)
  have ss : ContDiffAt ℝ 3 S z:=ContDiffAt.sum fun i _=>(contDiffAt_pi.mp sx i).mul (contDiffAt_pi.mp sx i)
  have positive : 0<S z := by change 0<dot (X z) (X z);rw [xa,aa];norm_num
  refine ⟨fun y=>unitDirection (X y),((ss.sqrt positive.ne').inv (Real.sqrt_pos.mpr positive).ne').smul sx,?_⟩
  filter_upwards [line,ss.continuousAt.eventually (lt_mem_nhds positive)] with y h hy
  obtain ⟨v,vv,eq⟩:=h
  have vx : X y=dot v a • v := by change (P y).mulVec a=_;rw [eq,line_dyad_action]
  have nz : dot v a≠0 := by
    intro hn;change 0<dot (X y) (X y) at hy;rw [vx,hn,zero_smul] at hy;simpa [dot] using hy
  rw [vx,eq]
  obtain ⟨un,dy⟩:=normalized_line_dyad vv nz
  exact ⟨un,dy.symm⟩

/-- Pointwise diagonalization at a fixed double spectrum suffices to obtain
a local smooth simple director of the actual strain polynomial. -/
theorem double_spectrum_director {A : V → Mat} {m s : ℝ} {z : V} (distinct : m≠s)
    (sm : ∀ i j,ContDiffAt ℝ 3 (fun y=>A y i j) z)
    (spec : ∀ᶠ y in 𝓝 z,∃ U : Mat,U.transpose*U=1 ∧ A y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    ∃ n : V → V,ContDiffAt ℝ 3 n z ∧ ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧
      simpleLineProjector m s (A y)=vecMulVec (n y) (n y) := by
  apply local_line_director
  · intro i j
    change ContDiffAt ℝ 3 (fun y=>(s-m)⁻¹*A y i j+(-(s-m)⁻¹*m)*(1:Mat) i j) z
    exact (contDiffAt_const.mul (sm i j)).add contDiffAt_const
  filter_upwards [spec] with y h
  obtain ⟨U,orth,eq⟩:=h
  rw [eq]
  refine ⟨fun i=>U i 2,?_,simple_projector_dyad distinct orth⟩
  simpa [dot,Matrix.mul_apply] using congrArg (fun M : Mat=>M 2 2) orth

/-- A matrix and its simple line projector reconstruct one another at a
fixed double spectrum. The affine identity holds for every input matrix. -/
theorem reconstruct_line_strain (m s : ℝ) (different : m≠s) (A : Mat) :
    A=m • (1 : Mat)+(s-m) • simpleLineProjector m s A := by
  ext i j;change A i j=m*(1:Mat) i j+(s-m)*((s-m)⁻¹*A i j+(-(s-m)⁻¹*m)*(1:Mat) i j)
  field_simp [sub_ne_zero.mpr different.symm] <;> ring
end
end Ericksen.Repeated
