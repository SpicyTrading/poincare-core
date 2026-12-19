/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part255
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem qzl
    {f g : S2 → E3} (D F H B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range g)
    (hmatch : F '' range (fun p => D (f p)) = H '' range g) :
    ∃ B' : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B' '' sphere (0 : E3) 1 = range f := by
  refine ⟨((B.trans H).trans F.symm).trans D.symm, ?_⟩
  calc
    _ = D.symm '' (F.symm '' (H '' (B '' sphere (0 : E3) 1))) := by
      rw [image_image, image_image, image_image]
      rfl
    _ = D.symm '' (F.symm '' (F '' range (fun p => D (f p)))) := by
      rw [hB, ← hmatch]
    _ = range f := by
      simp only [Diffeomorph.symm_apply_apply, ← range_comp, Function.comp_def]
theorem aAp.zTV
    {f : sphere (0 : Qa Real (Fin 3)) 1 →
      Qa Real (Fin 3)}
    {v : Qa Real (Fin 3)} {c R : Real}
    (S : aAp f v c R)
    (aG6 a8B : Diffeomorph (𝓡 3) (𝓡 3)
      (Qa Real (Fin 3)) (Qa Real (Fin 3)) ∞)
    (aec : aG6 '' sphere (0 : Qa Real (Fin 3)) 1 =
      range S.ayM)
    (aeB : a8B '' sphere (0 : Qa Real (Fin 3)) 1 =
      range S.ay8) :
    ∃ B : Diffeomorph (𝓡 3) (𝓡 3)
        (Qa Real (Fin 3)) (Qa Real (Fin 3)) ∞,
      B '' sphere (0 : Qa Real (Fin 3)) 1 = range f := by
  rcases S.zT2 aG6 a8B aec aeB with hm | hp
  · obtain ⟨u, hu, hus, F, hF⟩ := S.zT3 aG6 aec hm
    obtain ⟨_, _, _, H, _, _, hH⟩ := S.zT4 hu hus.le
    exact qzl S.D F H a8B aeB (hF.trans hH.symm)
  · obtain ⟨u, hu, hus, F, hF⟩ := S.zT5 a8B aeB hp
    obtain ⟨_, _, _, H, _, _, hH⟩ := S.zT6 hu hus.le
    apply qzl S.D F H aG6 aec
    rw [hF, hH]
    ac_rfl
end Poincare.Manifold.kG
end
end
