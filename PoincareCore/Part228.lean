/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part223
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem qzb
    (f f' : S2 → E3) (g : E2 → E3) (d : OpenPartialHomeomorph E2 S2)
    (K : Set S2) (hfi : Injective f')
    (hopen : d '' ball (0 : E2) 1 = Kᶜ)
    (amm : ∀ x ∈ closedBall (0 : E2) 1, f' (d x) = g x)
    (ana : ∀ p ∈ K, f' p = f p) :
    range f' \ (g '' ball (0 : E2) 1) = f '' K := by
  have hcap : g '' ball (0 : E2) 1 = f' '' Kᶜ := by
    rw [← hopen, ← image_comp]
    exact image_congr fun x hx => (amm x (ball_subset_closedBall hx)).symm
  rw [hcap, ← image_univ, ← image_sdiff hfi,
    show univ \ Kᶜ = K by ext; simp]
  exact image_congr ana
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem qzc :
    range S.ayM \ (S.aKt '' ball (0 : E2) 1) =
      (fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1) :=
  qzb _ _ _ _ _ S.fqX.isEmbedding.injective S.f3s
    S.dsd S.cKX
theorem qzd :
    range S.ay8 \ (S.aKs '' ball (0 : E2) 1) =
      (fun p => S.D (f p)) '' (S.apw '' closedBall 0 1) :=
  qzb _ _ _ _ _ S.fqY.isEmbedding.injective S.f3t
    S.dsf S.cKY
theorem qze :
    range (fun p => S.D (f p)) =
      (range S.ayM \ (S.aKt '' ball (0 : E2) 1)) ∪
        {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
          (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
      (range S.ay8 \ (S.aKs '' ball (0 : E2) 1)) := by
  rw [S.qzc, S.qzd]
  have agG := S.mwN
    (show -S.ε < -S.a by linarith [S.bgd, S.a_pos])
    (show S.a < S.ε by linarith [S.bgd, S.a_pos])
  rw [← sub_eq_add_neg] at agG
  rw [agG, ← image_union, ← image_union, S.iHX, image_univ]
theorem zTT
    (ec0 eVK : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (dfd : ec0 '' sphere (0 : E3) 1 = range S.ayM)
    (bMx : eVK '' sphere (0 : E3) 1 = range S.ay8) :
    Disjoint (ec0 '' closedBall (0 : E3) 1) (eVK '' closedBall (0 : E3) 1) ∨
      ec0 '' closedBall (0 : E3) 1 ⊆ eVK '' ball (0 : E3) 1 ∨
      eVK '' closedBall (0 : E3) 1 ⊆ ec0 '' ball (0 : E3) 1 := by
  apply ec0.toHomeomorph.f26 eVK.toHomeomorph
  · rw [← Module.finrank_eq_rank]
    norm_num [E3, finrank_euclideanSpace]
  · change Disjoint (ec0 '' sphere (0 : E3) 1) (eVK '' sphere (0 : E3) 1)
    rw [dfd, bMx]
    exact S.gOf
end aAp
end Poincare.Manifold.kG
end
end
