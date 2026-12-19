/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part219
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
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem mwN
    {l u : Real} (hl : -S.ε < l) (hu : u < S.ε) :
    {y : E3 | inner Real v y ∈ Icc (c + l) (c + u) ∧
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} =
      (fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc l u)) := by
  ext y
  constructor
  · rintro ⟨bL5, gqq⟩
    rw [S.dGY] at gqq
    obtain ⟨q, hqy⟩ := gqq
    let t := inner Real v y - c
    have ht : t ∈ Icc l u := ⟨by dsimp [t]; linarith [bL5.1],
      by dsimp [t]; linarith [bL5.2]⟩
    refine ⟨S.T (q, t), ⟨(q, t), ⟨mem_univ q, ht⟩, rfl⟩, ?_⟩
    dsimp only
    rw [S.cylinder q t ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩]
    have heq := (Poincare.Geometry.Euclidean.aDg S.avY).apply_symm_apply y
    change inner Real v y • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at heq
    rw [← hqy] at heq
    rw [show c + t = inner Real v y by dsimp [t]; ring]
    exact heq
  · rintro ⟨_, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩
    dsimp only
    rw [S.cylinder q t ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩]
    have ju : inner Real v ((c + t) • v + (S.γ q : E3)) = c + t := by
      simp [inner_add_right, inner_smul_right, S.avY,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (S.γ q).property]
    refine ⟨?_, ?_⟩
    · rw [ju]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [S.dGY]
      simp [Hemisphere.Plane,
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
end aAp
end Poincare.Manifold.kG
end
end
