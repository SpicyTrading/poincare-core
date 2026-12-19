/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part253
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m8O
    {X Y ι : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (q b79 : C(R, Y)) {A : Set Y} (hA : IsClosed A)
    (he : j3 e (Subtype.val '' (q ⁻¹' A)))
    (cW : frontier (Subtype.val '' (q ⁻¹' A)) =
      (Subtype.val '' (q ⁻¹' A) ∩ frontier R) ∪ Subtype.val '' (q ⁻¹' frontier A))
    (hD : IsClosed D) (hDR : D ⊆ interior R)
    (heq : ∀ x : R, (x : X) ∉ D → b79 x = q x)
    (kO : ∀ x : R, (x : X) ∈ D → b79 x ∉ frontier A) :
    j3 e (Subtype.val '' (b79 ⁻¹' A)) ∧
      frontier (Subtype.val '' (b79 ⁻¹' A)) =
        (Subtype.val '' (b79 ⁻¹' A) ∩ frontier R) ∪
          Subtype.val '' (b79 ⁻¹' frontier A) := by
  let N : Set X := Subtype.val '' (q ⁻¹' A)
  let cWU : Set X := Subtype.val '' (b79 ⁻¹' A)
  let M : Set X := (cWU ∩ frontier R) ∪ Subtype.val '' (b79 ⁻¹' frontier A)
  have hmark : M ⊆ Dᶜ := by
    rintro x (hx | ⟨y, hy, rfl⟩) hxD
    · exact disjoint_left.mp disjoint_interior_frontier (hDR hxD) hx.2
    · exact kO y hxD hy
  have hagree : ∀ x ∈ Dᶜ, x ∈ cWU ↔ x ∈ N := by
    intro x hx
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simpa only [mem_preimage, heq y hx] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simpa only [mem_preimage, heq y hx] using hy, rfl⟩
  have hsubset : frontier cWU ⊆ M := rnB hR b79 hA
  have bjJ : frontier cWU = M := by
    apply Subset.antisymm hsubset
    intro x hx
    have hxD := hmark hx
    apply (kpo hD.isOpen_compl hagree hxD).mpr
    rw [cW]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨(hagree x hxD).mp hx.1, hx.2⟩
    · exact Or.inr ⟨y, by simpa only [mem_preimage, heq y hxD] using hy, rfl⟩
  have hclosed : IsClosed cWU := by
    let : CompactSpace R := isCompact_iff_compactSpace.mp hR
    exact ((hA.preimage b79.continuous).isCompact.image continuous_subtype_val).isClosed
  refine ⟨⟨he.cover, he.compatible, hclosed, ?_⟩, bjJ⟩
  intro x hx
  exact m8P he hD.isOpen_compl hagree (hmark (hsubset hx)) hx
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem roQ
    {ι : Type*} {e : ι → OpenPartialHomeomorph X V3}
    (phi psi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a ≤ b) (hb : b < c + p)
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    {D : Set X} (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x : H,
      ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ D → psi x = phi x)
    (kO : ∀ x : R, (x : X) ∈ D →
      aZi psi (aoO (Fin 1) (Fin 2) L x) ≠ (a : C) ∧
      aZi psi (aoO (Fin 1) (Fin 2) L x) ≠ (b : C)) :
    j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (L).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let q (f : C(H, H)) : C(R, C) := (aZi f).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have aQt (f : C(H, H)) :
      Subtype.val '' ((q f) ⁻¹' frontier (AddCircle.nV p a b)) =
        v7 f (a : C) ∪ v7 f (b : C) := by
    rw [AddCircle.d0i p ha hab hb]
    rw [show ({(a : C), (b : C)} : Set C) = {(a : C)} ∪ {(b : C)} by
      ext; simp [or_comm], preimage_union, image_union]
    rfl
  have arA : frontier (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b)) =
      (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        Subtype.val '' ((q phi) ⁻¹' frontier (AddCircle.nV p a b)) := by
    rw [aQt]
    exact cW
  obtain ⟨hPL, hf⟩ := m8O
    (bDR (Fin 1) (Fin 2) L) (q phi) (q psi)
    (AddCircle.br5 p a b).isClosed he arA hD hDR
    (by
      intro x hx
      have h := nT (aoO (Fin 1) (Fin 2) L x)
        (by simpa only [Homeomorph.symm_apply_apply] using hx)
      exact congrArg (fun y : H => (aKy y).2) h)
    (by
      intro x hx
      rw [AddCircle.d0i p ha hab hb]
      exact fun h => h.elim (kO x hx).1 (kO x hx).2)
  rw [aQt] at hf
  exact ⟨hPL, hf⟩
theorem abXH
    {ι : Type*} {e : ι → OpenPartialHomeomorph X V3}
    (phi psi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (he : j3 e (wQ phi a b))
    (he' : j3 e (wQ phi b (a + p)))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (arA : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    {D : Set X} (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x : H,
      ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ D → psi x = phi x)
    (kO : ∀ x : R, (x : X) ∈ D →
      aZi psi (aoO (Fin 1) (Fin 2) L x) ≠ (a : C) ∧
      aZi psi (aoO (Fin 1) (Fin 2) L x) ≠ (b : C)) :
    j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
    j3 e (wQ psi b (a + p)) ∧
      frontier (wQ psi b (a + p)) =
        (wQ psi b (a + p) ∩ frontier R) ∪
          (v7 psi (a : C) ∪ v7 psi (b : C)) := by
  obtain ⟨hPL, hf⟩ := roQ
    phi psi ha hab.le hb he cW hD hDR nT kO
  have hf' : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (b : C) ∪ v7 phi ((a + p : ℝ) : C)) := by
    rw [AddCircle.coe_add_period, union_comm (v7 phi (b : C))]
    exact arA
  obtain ⟨c4s, fya⟩ := roQ
    phi psi (c := (a + b) / 2) (by linarith : (a + b) / 2 < b)
    (by linarith : b ≤ a + p) (by linarith : a + p < (a + b) / 2 + p)
    he' hf' hD hDR nT (by
      intro x hx
      rw [AddCircle.coe_add_period]
      exact ⟨(kO x hx).2, (kO x hx).1⟩)
  rw [AddCircle.coe_add_period, union_comm (v7 psi (b : C))] at fya
  exact ⟨hPL, hf, c4s, fya⟩
end PoincareMT.aY.acr
end
