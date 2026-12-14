import Ericksen.PhysicalInvariantDifferentials
import Ericksen.CenteredEnergyNormal

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Recover a Cartesian covector from its readings on the rows of an
orthogonal matrix. This uses one frame at one point. -/
theorem covector_principal_expansion (D:V→L[ℝ]ℝ) (Q:Mat) (orth:Q.transpose*Q=1) (v:V) :
    D v=∑ i,(Q.mulVec v i)*D (Q i) := by
  have exp:v=∑ i,(Q.mulVec v i) • Q i:=by
    have id : Q.transpose.mulVec (Q.mulVec v)=v:=by rw [mulVec_mulVec,orth,one_mulVec]
    conv_lhs=>rw [←id]
    ext j;simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  conv_lhs=>rw [exp,map_sum]
  exact Finset.sum_congr rfl fun i _=>D.map_smul _ _

/-- The centered cubic equation at a simple spectrum makes the two
Cartesian invariant covectors proportional whenever the first is nonzero.
If the first is zero, all their two-by-two minors still vanish. -/
theorem simple_cubic_invariant_rank (S T:V→L[ℝ]ℝ) (Q:Mat) (orth:Q.transpose*Q=1)
    (d:V) (simple:Function.Injective d)
    (test:∀ i j:Fin 3,((d j:ℂ)-d i)*(1+Complex.I/((d i:ℂ)*d j))*
      complexReading (fun i=>S (Q i)) (fun i=>T (Q i)) i*complexReading (fun i=>S (Q i)) (fun i=>T (Q i)) j=0) :
    (S≠0 → ∃ a:ℝ,T=a • S) ∧ ∀ v w:V,S v*T w=S w*T v := by
  obtain ⟨k,zero⟩:=cubic_test_common_eigenspace _ _ _ test
  have read (D:V→L[ℝ]ℝ) (h:∀ i,i≠k → D (Q i)=0) (v:V) :
      D v=Q.mulVec v k*D (Q k):=by
    rw [covector_principal_expansion D Q orth]
    exact Finset.sum_eq_single k (fun i _ ne=>by rw [h i ne,mul_zero]) (by simp)
  have s:=read S (fun i hi=>(zero i (fun e=>hi (simple e))).1)
  have t:=read T (fun i hi=>(zero i (fun e=>hi (simple e))).2)
  constructor
  · intro live;have sk:S (Q k)≠0:=by intro z;apply live;ext v;rw [s,z,mul_zero];rfl
    refine ⟨T (Q k)/S (Q k),?_⟩;ext v
    change T v=T (Q k)/S (Q k)*S v
    rw [t v,s v];field_simp;ring
  · intro v w;rw [s v,s w,t v,t w];ring
end
end Ericksen.Variable
