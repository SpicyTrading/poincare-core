/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part065
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
variable {X : Type*} [TopologicalSpace X]
theorem zLV
    {h : X → Real} {c : Real}
    (e : OpenPartialHomeomorph E2 X)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    {r w η : Real} (hw : 0 < w) (hηw : η < w)
    (hrs : agC r ⊆ e.source)
    {a b : Fin 2 → Real}
    {F : Fin 2 → OpenPartialHomeomorph (Real × Real) X}
    (hFs : ∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w)
    (bph : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (sW : h ⁻¹' Icc (c - η) (c + η) ⊆
      e '' aiU r ∪ ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η))
    {t : Real} (ht : t ∈ Icc (-η) η) :
    h ⁻¹' {c + t} =
      e '' (agC r ∩ {x : E2 | -(x 0) ^ 2 + x 1 ^ 2 = t}) ∪
        ⋃ i, F i '' (Icc (a i) (b i) ×ˢ ({t} : Set Real)) := by
  have hsource (i : Fin 2) : Icc (a i) (b i) ×ˢ Icc (-η) η ⊆ (F i).source := by
    intro z hz
    rw [hFs i]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  apply Subset.antisymm
  · intro q hq
    change h q = c + t at hq
    have bGH : q ∈ h ⁻¹' Icc (c - η) (c + η) := by
      change h q ∈ Icc (c - η) (c + η)
      rw [hq]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases sW bGH with amm | bpj
    · left
      obtain ⟨x, hx, rfl⟩ := amm
      have hxe : x ∈ e.source := hrs (bJP r hx)
      refine ⟨x, ⟨bJP r hx, ?_⟩, rfl⟩
      rw [zF x hxe] at hq
      change -(x 0) ^ 2 + x 1 ^ 2 = t
      linarith
    · right
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp bpj
      have aB0 : z.2 = t := by
        linarith [bph i z (hsource i hz)]
      exact mem_iUnion_of_mem i ⟨z, ⟨hz.1, aB0⟩, rfl⟩
  · rintro q (hq | hq)
    · obtain ⟨x, ⟨hx, oW⟩, rfl⟩ := hq
      change h (e x) = c + t
      rw [zF x (hrs hx)]
      change -(x 0) ^ 2 + x 1 ^ 2 = t at oW
      linarith
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hq
      have hzt : z.2 = t := hz.2
      change h (F i z) = c + t
      rw [bph i z (hsource i ⟨hz.1, hzt ▸ ht⟩), hzt]
end Poincare.Manifold.kG.ahp
end
end
