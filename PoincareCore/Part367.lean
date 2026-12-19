/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part360
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "L0" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L0
local notation "R" => p7 (Fin 2) (Fin 1) L0
local notation "H" => abh (Fin 2) (Fin 1) L0
local notation "B" => agD (Fin 2) (Fin 1) L0
private instance : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
open Classical in
theorem acGs
    {α β : Type*} {e : α → OpenPartialHomeomorph X V3}
    {d : β → OpenPartialHomeomorph X V3}
    (hI : alo e R) (hd : aex (Fin 2) (Fin 1) L0 d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L0 phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L0 z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v)))) ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      Nonempty (oG e (frontier P.vY)) ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty ∧
      ∃ (s : Finset P.vY) (L : SimplicialComplex ℝ (s → ℝ × V3))
        (HB : L.space ≃ₜ frontier P.vY) (c : (s → ℝ × V3) × ℝ → X),
        L.faces.Finite ∧ e5 e c (L.space ×ˢ J) ∧
        Topology.IsEmbedding (fun z : (L.space ×ˢ J : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
        MapsTo c (L.space ×ˢ J) P.vY ∧
        (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
        (∀ z : (L.space ×ˢ J : Set ((s → ℝ × V3) × ℝ)),
          c z ∈ frontier P.vY ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ δ →
            IsOpen ((Subtype.val : P.vY → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)))) ∧
          Nonempty (oG e (c '' (L.space ×ˢ {δ / 2}))) ∧
          c '' (L.space ×ˢ {δ / 2}) ⊆ interior P.vY ∧
          ∃ Db : Set X, Db ⊆ R ∧
            Nonempty (adW e Db (c '' (L.space ×ˢ {δ / 2}))) ∧
            Db = P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) ∧
            Nonempty (adW e (P.vY \ (c '' (L.space ×ˢ Ico 0 (δ / 2))))
              (c '' (L.space ×ˢ {δ / 2}))) := by
  classical
  let : T2Space T := a4X.isEmbedding.t2Space
  let : ConnectedSpace X := ab9M
  obtain ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, ⟨sph⟩,
    hint, cW, adq, hcover, hne, s, L, HB, c, hL, hc, hi, lU,
    hbase, e1I, δ, hδ, aqC, erD, oW, cxk, Db, ejI, ⟨b⟩⟩ :=
    acaw hI hd phi jw F j hj hemb hDR kZ lW hU hDU
  obtain ⟨heq, jTq⟩ := P.rn5 hK cW sph L hL HB c hc hi
    lU hbase e1I hδ aqC erD b ejI cxk
  exact ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, ⟨sph⟩,
    hint, cW, adq, hcover, hne, s, L, HB, c, hL, hc, hi, lU,
    hbase, e1I, δ, hδ, aqC, erD, oW, cxk, Db, ejI, ⟨b⟩, heq, jTq⟩
end PoincareMT.aY
end
