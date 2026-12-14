import Ericksen.CylinderShearSpectrum
import Ericksen.ProperPhysicalFreeJet

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Cancelling the common axial factor in the full cylinder characteristic
identity gives the transverse determinant even at the axial spectral value. -/
theorem proper_transverse_factor {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (ax : d i=m.E^2) (μ : ℝ) :
    discr (planeMetric ((m.A*m.R)^2) m.M m.K-μ • planeMetric (m.R^2) 1 0) =
      m.R^4*((d j-μ)*(d k-μ)) := by
  have prod (t : ℝ) : (∏ l,(d l-t))=(m.E^2-t)*((d j-t)*(d k-t)) := by
    have all : ({i,j,k} : Finset (Fin 3))=Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (by simp [ij,ik,jk])
    rw [←all];simp [ij,ik,jk,ax]
  have eqn (t : ℝ) (nt : m.E^2-t≠0) := mul_left_cancel₀ nt ((prod t).symm.trans (marked_cylinder_characteristic d f m t))
  have p:=eqn (m.E^2+1) (by ring_nf;norm_num)
  have q:=eqn (m.E^2+2) (by ring_nf;norm_num)
  simp [discr,planeMetric]
  linear_combination -m.R^4*((m.E^2+2-μ)*p+(μ-m.E^2-1)*q)

/-- Simple principal spectrum forces the limiting axial horizontal block
to be invertible, regardless of the order of the axial eigenvalue. -/
theorem proper_axial_pencil_regular {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (inj : Function.Injective d) :
    discr (planeMetric ((m.A*m.R)^2) m.M m.K-m.E^2 • planeMetric (m.R^2) 1 0)≠0 := by
  obtain ⟨i,ax⟩:=marked_cylinder_axial_stretch f m
  have h (j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) := by
    have fac:=proper_transverse_factor f m ij ik jk ax (m.E^2)
    exact fac.trans_ne (mul_ne_zero (pow_ne_zero _ m.radius.ne')
      (mul_ne_zero (sub_ne_zero.mpr (ax ▸ inj.ne ij.symm)) (sub_ne_zero.mpr (ax ▸ inj.ne ik.symm))))
  fin_cases i
  · exact h 1 2 (by decide) (by decide) (by decide)
  · exact h 0 2 (by decide) (by decide) (by decide)
  · exact h 0 1 (by decide) (by decide) (by decide)

end
end Ericksen.Plane.Dilation
