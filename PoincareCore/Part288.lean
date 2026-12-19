/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part281
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw.axt
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem qAv
    {X I : Type*} [TopologicalSpace X] [Fintype I]
    (R : I → Set X) {L : Set X} (hR : (⋃ i, R i) = L)
    (xO : ∀ i p, p ∈ R i → R i = connectedComponentIn L p)
    (hcard : Nat.card I = 2)
    (C : Fin 2 → Set X) (hC : ∀ i p, p ∈ C i → connectedComponentIn L p = C i)
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (p : Fin 2 → X) (hp : ∀ i, p i ∈ C i) (hpL : ∀ i, p i ∈ L) :
    ∃ E : Fin 2 ≃ I, ∀ i, R (E i) = C i := by
  classical
  choose k hk using fun i => mem_iUnion.mp (hR.superset (hpL i))
  have heq (i : Fin 2) : R (k i) = C i :=
    (xO (k i) (p i) (hk i)).trans (hC i (p i) (hp i))
  have hinj : Injective k := by
    intro i j hij
    by_contra hne
    have hm : p i ∈ C j := (heq j).subset (hij ▸ (heq i).superset (hp i))
    exact disjoint_left.mp (hdisjoint hne) (hp i) hm
  have hcards : Fintype.card (Fin 2) = Fintype.card I := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard.symm
  exact ⟨Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr
    ⟨hinj, hcards⟩), heq⟩
variable {v : E3} {g : S2 → E3} {B : Set Real} {K : Set S2}
theorem zWQ
    (A : axt v g B K)
    (hcard : Nat.card (ConnectedComponents {q | inner Real v (g q) = A.adT}) = 2)
    (C : Fin 2 → Set S2)
    (hC : ∀ i q, q ∈ C i →
      connectedComponentIn {q | inner Real v (g q) = A.adT} q = C i)
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (p : Fin 2 → S2) (hp : ∀ i, p i ∈ C i) :
    ∃ E : Fin 2 ≃ A.aE1, ∀ i, range (A.bhT (E i)) = C i := by
  have hpL (i : Fin 2) : inner Real v (g (p i)) = A.adT := by
    have hm : p i ∈ connectedComponentIn {q | inner Real v (g q) = A.adT} (p i) :=
      (hC i (p i) (hp i)).symm ▸ hp i
    exact connectedComponentIn_subset {q | inner Real v (g q) = A.adT} (p i) hm
  exact qAv (fun i => range (A.bhT i))
    A.ezM
    (fun i q hq => A.zWR i hq)
    (A.qAs hcard)
    C hC hdisjoint p hp hpL
theorem zWS
    (A : axt v g B K)
    (hcard : Nat.card (ConnectedComponents {q | inner Real v (g q) = A.adM}) = 2)
    (C : Fin 2 → Set S2)
    (hC : ∀ i q, q ∈ C i →
      connectedComponentIn {q | inner Real v (g q) = A.adM} q = C i)
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (p : Fin 2 → S2) (hp : ∀ i, p i ∈ C i) :
    ∃ E : Fin 2 ≃ A.aLu, ∀ i, range (A.bt5 (E i)) = C i := by
  have hpL (i : Fin 2) : inner Real v (g (p i)) = A.adM := by
    have hm : p i ∈ connectedComponentIn {q | inner Real v (g q) = A.adM} (p i) :=
      (hC i (p i) (hp i)).symm ▸ hp i
    exact connectedComponentIn_subset {q | inner Real v (g q) = A.adM} (p i) hm
  exact qAv (fun i => range (A.bt5 i))
    A.gNX
    (fun i q hq => A.zWT i hq)
    (A.qAt hcard)
    C hC hdisjoint p hp hpL
end Poincare.Manifold.kG.adw.axt
end
end
