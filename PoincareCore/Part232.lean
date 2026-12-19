/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part228
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace Reverse
theorem iI1
    (F B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1) :
    F '' (B '' sphere (0 : E3) 1) = L '' sphere (0 : E3) 1 := by
  have hh := congrArg frontier hball
  change frontier (F.toHomeomorph '' (B.toHomeomorph '' closedBall (0 : E3) 1)) =
    frontier (L.toHomeomorph '' closedBall (0 : E3) 1) at hh
  rwa [← F.toHomeomorph.image_frontier, ← B.toHomeomorph.image_frontier,
    ← L.toHomeomorph.image_frontier, frontier_closedBall (0 : E3) one_ne_zero] at hh
end Reverse
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem qzw :
    IsCompact ((fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a))) := by
  have hs : univ ×ˢ Icc (-S.a) S.a ⊆ S.T.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    rw [S.iG_source]
    exact ⟨mem_univ _, by linarith [ht.1, S.bgd, S.a_pos],
      by linarith [ht.2, S.bgd, S.a_pos]⟩
  exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (S.T.continuousOn.mono hs)).image S.ezZ.contMDiff.continuous
theorem zUp
    (F L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aGe : F '' range S.ayM = L '' sphere (0 : E3) 1)
    (hcap : ∀ y ∈ S.aKt '' closedBall (0 : E2) 1, F y = y)
    (aYz : ∀ y ∈ (fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a)), F y = y)
    (abZ : ∀ y ∈ range S.ay8, F y = y) :
    F '' range (fun p => S.D (f p)) =
      ((L '' sphere (0 : E3) 1) \ (S.aKt '' ball (0 : E2) 1)) ∪
        {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
          (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
      ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)) := by
  have iJu : F '' (S.aKt '' ball (0 : E2) 1) = S.aKt '' ball (0 : E2) 1 := by
    calc
      _ = id '' (S.aKt '' ball (0 : E2) 1) :=
        image_congr (fun y hy => hcap y (image_mono ball_subset_closedBall hy))
      _ = _ := image_id _
  have mwS : F '' (range S.ay8 \ (S.aKs '' ball (0 : E2) 1)) =
      range S.ay8 \ (S.aKs '' ball (0 : E2) 1) := by
    calc
      _ = id '' (range S.ay8 \ (S.aKs '' ball (0 : E2) 1)) :=
        image_congr (fun y hy => abZ y hy.1)
      _ = _ := image_id _
  have a6w := S.mwN
    (show -S.ε < -S.a by linarith [S.bgd, S.a_pos])
    (show S.a < S.ε by linarith [S.bgd, S.a_pos])
  rw [← sub_eq_add_neg] at a6w
  have mwT : F ''
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} =
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} := by
    rw [a6w]
    exact (image_congr aYz).trans (image_id _)
  rw [S.qze, image_union, image_union,
    image_sdiff (f := (F : E3 → E3)) F.injective, aGe, iJu, mwT, mwS,
    S.qzd]
theorem zUq
    (F L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aGe : F '' range S.ay8 = L '' sphere (0 : E3) 1)
    (hcap : ∀ y ∈ S.aKs '' closedBall (0 : E2) 1, F y = y)
    (aYz : ∀ y ∈ (fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a)), F y = y)
    (abZ : ∀ y ∈ range S.ayM, F y = y) :
    F '' range (fun p => S.D (f p)) =
      ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)) ∪
        {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
          (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
      ((L '' sphere (0 : E3) 1) \ (S.aKs '' ball (0 : E2) 1)) := by
  have iJu : F '' (S.aKs '' ball (0 : E2) 1) = S.aKs '' ball (0 : E2) 1 := by
    calc
      _ = id '' (S.aKs '' ball (0 : E2) 1) :=
        image_congr (fun y hy => hcap y (image_mono ball_subset_closedBall hy))
      _ = _ := image_id _
  have mwS : F '' (range S.ayM \ (S.aKt '' ball (0 : E2) 1)) =
      range S.ayM \ (S.aKt '' ball (0 : E2) 1) := by
    calc
      _ = id '' (range S.ayM \ (S.aKt '' ball (0 : E2) 1)) :=
        image_congr (fun y hy => abZ y hy.1)
      _ = _ := image_id _
  have a6w := S.mwN
    (show -S.ε < -S.a by linarith [S.bgd, S.a_pos])
    (show S.a < S.ε by linarith [S.bgd, S.a_pos])
  rw [← sub_eq_add_neg] at a6w
  have mwT : F ''
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} =
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} := by
    rw [a6w]
    exact (image_congr aYz).trans (image_id _)
  rw [S.qze, image_union, image_union,
    mwS, image_sdiff (f := (F : E3 → E3)) F.injective, aGe, iJu, mwT,
    S.qzc]
end aAp
end Poincare.Manifold.kG
end
end
