/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem fqZ (x : E2) (z : Real) :
    Saddle.toE2 (Saddle.toE3 x z) = x := by
  ext i
  fin_cases i <;> rfl
private theorem de2 {y : E3} {z : Real} (hy : y 2 = z) :
    Saddle.toE3 (Saddle.toE2 y) z = y := by
  ext i
  fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hy]
private theorem c8A : ContDiff Real ∞ Saddle.toE2 := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
private theorem ezK :
    ContDiff Real ∞ (fun q : Real × E2 => Saddle.toE3 q.2 q.1) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp contDiff_snd
  · exact contDiff_fst
private def zAP
    (G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hG : ∀ y, G y 2 = y 2) (z : Real) :
    Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := Saddle.toE2 (G (Saddle.toE3 x z))
  invFun x := Saddle.toE2 (G.symm (Saddle.toE3 x z))
  left_inv x := by
    change Saddle.toE2 (G.symm (Saddle.toE3 (Saddle.toE2 (G (Saddle.toE3 x z))) z)) = x
    have hg : G (Saddle.toE3 x z) 2 = z := hG _
    rw [de2 hg, G.symm_apply_apply, fqZ]
  right_inv x := by
    change Saddle.toE2 (G (Saddle.toE3 (Saddle.toE2 (G.symm (Saddle.toE3 x z))) z)) = x
    have hGi : G.symm (Saddle.toE3 x z) 2 = z := by
      have hh := (hG (G.symm (Saddle.toE3 x z))).symm
      rw [G.apply_symm_apply] at hh
      exact hh
    rw [de2 hGi, G.apply_symm_apply, fqZ]
  contMDiff_toFun := (c8A.comp
    (G.contDiff.comp (ezK.comp (contDiff_const.prodMk contDiff_id)))).contMDiff
  contMDiff_invFun := (c8A.comp
    (G.symm.contDiff.comp (ezK.comp (contDiff_const.prodMk contDiff_id)))).contMDiff
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private def j6d (d : alJ M P p e) :
    Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := (d.frame.symm.trans d.D).trans d.frame
private theorem qqz (d : alJ M P p e) (y : E3) :
    j6d d y 2 = y 2 := by
  change d.frame (d.D (d.frame.symm y)) 2 = y 2
  rw [d.bjF, d.brz, ← d.bjF, d.frame.apply_symm_apply]
def ezP (d : alJ M P p e) (z : Real) :
    Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ :=
  zAP (j6d d) (qqz d) z
theorem zAQ (d : alJ M P p e) (z : Real) (x : E2) :
    ezP d z x =
      Saddle.toE2 (d.frame (d.D (d.frame.symm (Saddle.toE3 x z)))) := rfl
theorem zAR (d : alJ M P p e) :
    ContDiff Real ∞ (fun q : Real × E2 => ezP d q.1 q.2) :=
  c8A.comp ((j6d d).contDiff.comp ezK)
theorem zAS (d : alJ M P p e) :
    ContDiff Real ∞ (fun q : Real × E2 => (ezP d q.1).symm q.2) :=
  c8A.comp ((j6d d).symm.contDiff.comp ezK)
theorem zAT (d : alJ M P p e) (z : Real) (x : E2) :
    Saddle.toE3 (ezP d z x) z =
      d.frame (d.D (d.frame.symm (Saddle.toE3 x z))) :=
  de2 (qqz d (Saddle.toE3 x z))
end Poincare.Manifold.kG.akl.Terminal
end
end
