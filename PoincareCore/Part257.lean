/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Sum
import PoincareCore.Part254
import PoincareCore.Part253
import PoincareCore.Part252
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => AffineIndependent
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
local notation:max "Qg" => StrictMono
local notation:max "Qh" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abVa
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (arA : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C))) :
    ∃ G : ↥(frontier (wQ phi a b)) ≃ₜ
        ↥(frontier (wQ phi b (a + p))),
      (∀ x : frontier (wQ phi a b),
        (x : X) ∈ v7 phi (a : C) ∪ v7 phi (b : C) →
          (G x : X) = x) ∧
      ∀ x : ↥(wQ phi a b ∩ frontier R),
        (G ⟨x, cW.symm ▸ Or.inl x.property⟩ : X) =
          fx1 phi a b F hab (by linarith) x := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let q : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have hR := bDR (Fin 1) (Fin 2) L
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let S := v7 phi (a : C) ∪ v7 phi (b : C)
  let A := wQ phi a b ∩ frontier R
  let A' := wQ phi b (a + p) ∩ frontier R
  have hSc (theta : C) : Qe (v7 phi theta) :=
    ((isClosed_singleton.preimage q.continuous).isCompact).image continuous_subtype_val
  have hAc : Qe A :=
    (((AddCircle.br5 p a b).isClosed.preimage q.continuous).isCompact.image
      continuous_subtype_val).inter_right isClosed_frontier
  have hS : Qe S := (hSc (a : C)).union (hSc (b : C))
  have hSN : S ⊆ wQ phi a b := by
    intro x hx
    have hxR : x ∈ R := hx.elim (fun h => bw0 phi (a : C) h)
      (fun h => bw0 phi (b : C) h)
    let x' : R := ⟨x, hxR⟩
    apply (bw1 phi a b x').mpr
    rcases hx with hx | hx
    · rw [(beJ phi (a : C) x').mp hx]
      exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    · rw [(beJ phi (b : C) x').mp hx]
      exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  let E : A ≃ₜ A' := fx1 phi a b F hab (by linarith)
  have hfix (x : A) (hx : (x : X) ∈ S) : (E x : X) = x :=
    abU4 phi a b F hab (by linarith) x hx
  have adq (x : A) : (x : X) ∈ S ↔ (E x : X) ∈ S := by
    constructor
    · intro hx
      rwa [hfix x hx]
    · intro hx
      let y : A := ⟨E x, hSN hx, (E x).property.2⟩
      have hy : (E y : X) = E x := hfix y hx
      have hyx : y = x := E.injective (Subtype.ext hy)
      have cye : (E x : X) = x := congrArg Subtype.val hyx
      rwa [cye] at hx
  obtain ⟨G, hGA, hGS⟩ := Homeomorph.ftN hAc hS E (Homeomorph.refl S)
    adq (fun x hA hS => hfix ⟨x, hA⟩ hS)
  let G' := (Homeomorph.setCongr cW).trans
    (G.trans (Homeomorph.setCongr arA.symm))
  refine ⟨G', ?_, ?_⟩
  · intro x hx
    exact hGS ⟨x, hx⟩
  · intro x
    exact hGA x
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abYs
    {E : Type*} [Qc E] [Qh ℝ E]
    (phi : C(H, H)) (theta theta' : C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aHC : K.space ≃ₜ v7 phi theta)
    {N S : Set X} (hN : IsClosed N)
    (cW : frontier N = (N ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (hS : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (lW : Disjoint S (frontier R)) :
    ∀ x ∈ S, connectedComponentIn (frontier N) x = S := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : LocallyPathConnectedSpace (v7 phi theta) :=
    aHC.isQuotientMap.locallyPathConnectedSpace
  let G := (N ∩ frontier R) ∪ v7 phi theta'
  have hG : IsClosed G :=
    (hN.inter isClosed_frontier).union (b3K phi theta').isClosed
  have hsplit : frontier N = v7 phi theta ∪ G := by
    rw [cW]
    ext y
    simp only [G, mem_union]
    tauto
  intro x hx
  rw [hsplit]
  have hdis : Disjoint (connectedComponentIn (v7 phi theta) x) G := by
    rw [xO x hx]
    apply disjoint_left.mpr
    intro y hy hyG
    rcases hyG with aZ5 | b7s
    · exact disjoint_left.mp lW hy aZ5.2
    · exact disjoint_left.mp hAB (hS hy) b7s
  rw [abYe
    (b3K phi theta).isClosed hG (hS hx) hdis, xO x hx]
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abZy
    {α : Type*} (e : α → Qa X V3)
    (phi : C(H, H)) {a b : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi a b ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi a b ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∀ x ∈ v7 phi theta,
      ∃ (T : Qa X V3) (V : Set X)
        (cuts marks : Finset (V3 →ᵃ[ℝ] ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ T.source ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ V, y ∈ v7 phi theta ↔ ∀ c ∈ cuts, c (T y) ≤ 0) ∧
        ∀ y ∈ V, y ∈ v7 phi theta ∩ frontier R ↔
          ∀ c ∈ marks, c (T y) ≤ 0 := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hSF : v7 phi theta ⊆ frontier (wQ phi a b) :=
    fun _ hx => cW.symm.subset (Or.inr (Or.inl hx))
  have hSN := hSF.trans he.closed.frontier_subset
  intro x hxS
  by_cases hxR : x ∈ frontier R
  · obtain ⟨psi, lambda, w, v, T, _, _, _, hxT, _, hT, _, hold, zW⟩ :=
      aij x ⟨hxS, hxR⟩
    let P := psi.toAffineMap
    let A := lambda.toAffineMap
    let cuts : Finset (V3 →ᵃ[ℝ] ℝ) := {P, -P, A}
    let marks : Finset (V3 →ᵃ[ℝ] ℝ) := {P, -P, A, -A}
    have ahw (z : V3) : (∀ c ∈ cuts, c z ≤ 0) ↔
        psi z = 0 ∧ lambda z ≤ 0 := by
      simp only [cuts, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      change (psi z ≤ 0 ∧ -psi z ≤ 0 ∧ lambda z ≤ 0) ↔ _
      rw [neg_nonpos]
      exact ⟨fun h => ⟨le_antisymm h.1 h.2.1, h.2.2⟩,
        fun h => ⟨h.1.le, h.1.ge, h.2⟩⟩
    have hmarks (z : V3) : (∀ c ∈ marks, c z ≤ 0) ↔
        psi z = 0 ∧ lambda z = 0 := by
      simp only [marks, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      change (psi z ≤ 0 ∧ -psi z ≤ 0 ∧ lambda z ≤ 0 ∧ -lambda z ≤ 0) ↔ _
      simp only [neg_nonpos]
      exact ⟨fun h => ⟨le_antisymm h.1 h.2.1, le_antisymm h.2.2.1 h.2.2.2⟩,
        fun h => ⟨h.1.le, h.1.ge, h.2.le, h.2.ge⟩⟩
    refine ⟨T, T.source, cuts, marks, T.open_source, hxT, Subset.rfl, hT, ?_, ?_⟩
    · intro y hy
      exact (zW y hy).trans (ahw (T y)).symm
    · intro y hy
      rw [hmarks]
      constructor
      · intro hyS
        have hp := (zW y hy).mp hyS.1
        have ho := (hold y hy).mp ⟨hSN hyS.1, hyS.2⟩
        exact ⟨hp.1, le_antisymm hp.2 ho.2⟩
      · intro h
        exact ⟨(zW y hy).mpr ⟨h.1, h.2.le⟩,
          ((hold y hy).mpr ⟨h.1, h.2.ge⟩).2⟩
  · obtain ⟨ell, v, T, hv, hxT, _, hT, kF⟩ := he.halfspace x (hSF hxS)
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hv'
      norm_num at hv'
    have himage := T.aN7 ell hell kF
    let V := (T.source ∩ (frontier R)ᶜ) ∩ (v7 phi theta')ᶜ
    let A := ell.toAffineMap
    let cuts : Finset (V3 →ᵃ[ℝ] ℝ) := {A, -A}
    let marks : Finset (V3 →ᵃ[ℝ] ℝ) := {AffineMap.const ℝ V3 (1 : ℝ)}
    have ahw (z : V3) : (∀ c ∈ cuts, c z ≤ 0) ↔ ell z = 0 := by
      simp only [cuts, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      change (ell z ≤ 0 ∧ -ell z ≤ 0) ↔ _
      rw [neg_nonpos]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    have iL5 : x ∉ v7 phi theta' :=
      fun h => Set.disjoint_left.mp hAB hxS h
    refine ⟨T, V, cuts, marks,
      (T.open_source.inter isClosed_frontier.isOpen_compl).inter
        (b3K phi theta').isClosed.isOpen_compl,
      ⟨⟨hxT, hxR⟩, iL5⟩, fun _ h => h.1.1, hT, ?_, ?_⟩
    · intro y hy
      rw [ahw]
      have hlocal : y ∈ v7 phi theta ↔ y ∈ frontier (wQ phi a b) := by
        refine ⟨fun h => hSF h, ?_⟩
        intro h
        rcases cW.subset h with h | h
        · exact False.elim (hy.1.2 h.2)
        · exact h.resolve_right hy.2
      exact hlocal.trans (himage.apply_mem_iff hy.1.1).symm
    · intro y hy
      have hnot : y ∉ v7 phi theta ∩ frontier R := fun h => hy.1.2 h.2
      simp [marks, hnot]
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abZl
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) {S : Set X}
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (hbase : (aU9 phi theta F b hb 0 : X) ∈ S) (c : C) :
    (aU9 phi theta F b hb c : X) ∈ S := by
  let f : C → X := fun z => (aU9 phi theta F b hb z : X)
  have hf : Qf f := continuous_subtype_val.comp
    (aU9 phi theta F b hb).continuous
  have hsub : range f ⊆ v7 phi theta := by
    rintro _ ⟨z, rfl⟩
    exact (aU9 phi theta F b hb z).property
  have hrange := (isPreconnected_range hf).subset_connectedComponentIn
    (mem_range_self (f := f) 0) hsub
  rw [xO _ hbase] at hrange
  exact hrange (mem_range_self c)
noncomputable def m8f
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) {S : Set X}
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (hbase : (aU9 phi theta F b hb 0 : X) ∈ S) : C(C, S) where
  toFun c := ⟨aU9 phi theta F b hb c,
    abZl phi theta F b hb xO hbase c⟩
  continuous_toFun := (continuous_subtype_val.comp
    (aU9 phi theta F b hb).continuous).subtype_mk _
theorem abZm
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) {S : Set X}
    (hSF : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (hbase : (aU9 phi theta F b hb 0 : X) ∈ S)
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x))
    (c : C) :
    Function.Bijective (FundamentalGroup.map
      (m8f phi theta F b hb xO hbase) c) := by
  apply FundamentalGroup.abYd hSF xO
    (aU9 phi theta F b hb) _ rfl c
  exact abUL phi theta F b hb c (hinj _)
end PoincareMT.aY.acr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem m8K
    (phi : C(H, H)) (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {x : X} (hx : x ∈ v7 phi theta ∩ frontier R) :
    ∃ side c, (aU9 phi theta F0 (aQb side)
      (beK side) c : X) = x := by
  let z : ↥(v7 phi theta ∩ frontier R) := ⟨x, hx⟩
  have hz : z ∈ ⋃ side, cp4 phi theta F0 (aQb side) := by
    rw [rpw]
    trivial
  obtain ⟨side, kH⟩ := mem_iUnion.mp hz
  obtain ⟨c, hc⟩ := (eEl phi theta F0
    (aQb side) (beK side)).surjective ⟨z, kH⟩
  exact ⟨side, c, congrArg (fun y => (y.val : X)) hc⟩
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : V1) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Q2" => sphere (0 : V2) 1
theorem rpC
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : V1)‖ = 1) :
    e5 e
      (fun t : ℝ => (aU9 phi theta F b hb ((512 * t : ℝ) : C) : X))
      (Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨r, rfl⟩ := Quotient.exists_rep theta
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (a := (0 : ℝ)) (b := 1) zero_lt_one
  let w : (Fin 1 ⊕ Fin 2) → ℝ := Sum.elim (fun _ => 0) ![512, 0]
  let a : ℝ →ᴬ[ℝ] ((Fin 1 ⊕ Fin 2) → ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ℝ (Sum.elim (b : V1) ![0, r])
  let q : ℝ → R := fun t => ⟨((b : V1), QuotientAddGroup.mk ![512 * t, r]),
    b.property, mem_univ _⟩
  have abR (t : ℝ) : (q t : X) =
      (aU9 phi (r : C) F b hb ((512 * t : ℝ) : C) : X) := by
    rw [abZn, ror]
    rfl
  have r8 : aU8 (Fin 1) (Fin 2) L ∘ a =
      fun t => (q t : X) := by
    funext t
    apply Prod.ext
    · funext i
      simp [aU8, a, w, q]
    · apply congrArg QuotientAddGroup.mk
      funext i
      fin_cases i <;> simp [a, w, mul_comm]
  have akv : e5 d (fun t => (q t : X)) K.space := by
    rw [← r8]
    exact hd.cxg ((K.wY a).afb hK)
  have hq : Qf q := by
    apply Continuous.subtype_mk
    apply continuous_const.prodMk
    apply QuotientAddGroup.continuous_mk.comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  have hqB : MapsTo q K.space ((Subtype.val : R → X) ⁻¹' frontier R) := by
    intro t ht
    rw [mem_preimage, abR]
    exact abZo phi (r : C) F b hb _
  have hfix (x : R) (hx : (x : X) ∈ frontier R) :
      acD (Fin 1) (Fin 2) L phi x = x :=
    ((iZA (Fin 1) (Fin 2) L phi F).fst_eq_snd hx).symm
  have h := jw.iZB hfix K hK q hq.continuousOn hqB akv
  rw [hKs] at h
  exact h.congr (fun t _ => abR t)
theorem abZQ
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : V1)‖ = 1) :
    ∃ (j : Q2 ≃ₜ cp4 phi theta F b) (q : V2 → X),
      e5 e q Q2 ∧ ∀ x : Q2, ((j x).val : X) = q x := by
  let scale : C32 ≃ₜ C := AddCircle.homeomorphAddCircle
    (4 * (8 : ℝ)) (4 * (128 : ℝ)) (by norm_num) (by norm_num)
  have jg (t : ℝ) : scale ((32 * t : ℝ) : C32) = ((512 * t : ℝ) : C) := by
    rw [AddCircle.homeomorphAddCircle_apply_mk]
    congr 1
    norm_num
    ring
  let f : C32 → X := fun c => aU9 phi theta F b hb (scale c)
  have p8 : e5 e
      (fun t : ℝ => f ((32 * t : ℝ) : C32)) (Icc (0 : ℝ) 1) := by
    exact (rpC hd phi jw theta F b hb).congr
      (fun t _ => by simp only [f, jg])
  obtain ⟨j, q, hq, hjq⟩ := abZR e
    jw.bh2.compatible f p8
  refine ⟨j.symm.trans (scale.trans (eEl phi theta F b hb)),
    q, hq, ?_⟩
  intro x
  have h := hjq (j.symm x)
  rw [j.apply_symm_apply] at h
  exact h.symm
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abYi
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (x : v7 phi theta)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x)) :
    IsCyclic (FundamentalGroup (v7 phi theta) x) := by
  let q : C(D × C, C) := ⟨Prod.snd, continuous_snd⟩
  let y := dhR phi theta x
  let : IsCyclic (FundamentalGroup C y.2) :=
    iZV (4 * (128 : ℝ)) (by norm_num) y.2
  exact isCyclic_of_injective
    ((FundamentalGroup.map q y).comp (FundamentalGroup.map (dhR phi theta) x))
    ((abYf y).1.comp
      (rnx phi theta F x hinj))
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.efY (P : uY e R j)
    (hR : Qe R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    j3 e P.vY := by
  obtain ⟨hK, _, cW, adq, _, _⟩ := P.a9y hR hopen
  have hC : IsClosed P.wR :=
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  refine ⟨he.cover, he.compatible, hK.isClosed, ?_⟩
  intro x hx
  by_cases hxC : x ∈ P.wR
  · have hxE : x ∈ P.agy := adq.subset ⟨hxC, hK.isClosed.frontier_subset hx⟩
    obtain ⟨w, hw, rfl⟩ := hxE
    obtain ⟨ell, v, B, hv, hwB, hzero, lV, kF, _⟩ :=
      P.ab9f hR he hopen hw.2 ⟨w.1, hw.1⟩
    exact ⟨ell, v, B, hv, hwB, hzero, lV, kF⟩
  · have hxR : x ∈ frontier R := by
      rw [cW] at hx
      rcases hx with hx | hx
      · exact hx.1
      · exact False.elim (hxC (adq.symm.subset hx).1)
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := he.halfspace x hxR
    let B := H.restrOpen P.wRᶜ hC.isOpen_compl
    refine ⟨ell, v, B, hv, ⟨hxH, hxC⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG H (lV i) hC.isOpen_compl
    · intro y hy
      change y ∈ R \ P.acw ↔ 0 ≤ ell (H y)
      constructor
      · intro h
        exact (kF y hy.1).mp h.1
      · intro h
        exact ⟨(kF y hy.1).mpr h, fun hyU => hy.2 (hUC hyU)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem aa8.rpL {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (w : C(X0, V3))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    (hnormal : ∀ x, w x 2 = 0)
    {U : Set X0} (hzero : ∀ x, x ∉ U → w x = 0) :
    ∃ G : C(unitInterval × X0, X0),
      (∀ (t : unitInterval) (x : X0), G (t, x) =
        aOP ((t : ℝ) • w x, q5 phi x)) ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ U → G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ x, (Q0 (G (1, x))).1 =
        ((Q0 (q5 phi x)).1.1 + (w x 0 : C0),
          (Q0 (q5 phi x)).1.2 + (w x 1 : C0))) ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) ∧
        rG (bda g) = rG phi := by
  let G : C(unitInterval × X0, X0) :=
    ⟨fun z => aOP
      ((z.1 : ℝ) • w z.2, q5 phi z.2),
      aOP.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).smul
          (w.continuous.comp continuous_snd)).prodMk
            ((q5 phi).continuous.comp continuous_snd))⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change aOP ((0 : ℝ) • w x, _) = _
    rw [zero_smul, d0m]
  have dKa (x : X0) : G (1, x) =
      aOP (w x, q5 phi x) := by
    change aOP ((1 : ℝ) • w x, _) = _
    rw [one_smul]
  have agL (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).2 = rG phi x := by
    change (Q0 (aOP
      ((t : ℝ) • w x, q5 phi x))).2 = _
    rw [c5Y]
    simp only [Pi.smul_apply, smul_eq_mul, hnormal, mul_zero, AddCircle.coe_zero, add_zero]
    exact bw3 phi x
  refine ⟨G, fun _ _ => rfl, aoQ, ?_, agL, ?_, ?_⟩
  · intro t x hx
    change aOP ((t : ℝ) • w x, _) = _
    rw [hzero x hx, smul_zero, d0m]
  · intro x
    rw [dKa, c5Y]
  · refine ⟨?_, ⟨cdv phi G aoQ⟩,
      ⟨F.trans (cdv phi G aoQ)⟩, ?_⟩
    · rw [dKb]
      let g : C(X0, X0) :=
        ⟨fun x => aOP (w x, q5 phi x),
          aOP.continuous.comp
            (w.continuous.prodMk (q5 phi).continuous)⟩
      have hgeq : (⟨fun x => G (1, x),
          G.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X0, X0)) = g :=
        ContinuousMap.ext dKa
      rw [hgeq]
      exact m9i hd jw w hw
    · apply ContinuousMap.ext
      intro x
      rw [← bw3, bRj]
      exact agL 1 x
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem rt7 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  change (T.ambient.m6 s).space ∩ (T.marked 1).space = ∅
  rw [T.ambient.aQO
    (T.marked 1) (T.arG 1) s]
  exact (T.marked 1).bh1
    ((T.marked 2).nonempty_of_mem_faces hs) (T.ei5 hs hcard)
theorem iWw {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.ad3 s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (T.rt7 hs hcard).subset ⟨hx.1.1, hx.2⟩
theorem iWu [T2Space X]
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 3) :
    ∃ F : ℝ → (T.index → ℝ × V3), fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∧ F 0 = s.centroid ℝ id ∧
      (∀ r ∈ I, F r ∈ T.ak6 s ↔ r ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  let N := T.ambient.m6 s
  have hNR : N.space ⊆ (T.marked 0).space := T.rt8 hs hcard
  have hN : T.ad3 s = N.space := inter_eq_left.mpr hNR
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, _, hpair, _, ace⟩ :=
    T.iWx hs hcard
  have hNF : N.space ∩ (T.marked 1).space = ∅ :=
    T.rt7 hs hcard
  have hQR : (N.link (s.centroid ℝ id)).space ⊆ (T.marked 0).space := by
    rw [ace]
    exact hpair.1.trans hNR
  have hQ : T.ak6 s = {t.centroid ℝ id, u.centroid ℝ id} := by
    change ((N.link (s.centroid ℝ id)).space ∩ (T.marked 0).space) ∪
      (N.space ∩ (T.marked 1).space) = _
    rw [inter_eq_left.mpr hQR, hNF, union_empty]
    exact ace
  have hzero : T.ad3 s ∩ {x | T.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.duR hs hcard]
    ext x
    exact and_congr_right (fun hx => T.cpQ p hps hx)
  let ell : C3 →ₗ[ℝ] ℝ :=
    T.weight (T.aS5 p) • LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    apply T.fyh (T.aS5 p)
    change T.weight (T.aS5 p) * 1 = 0 at hz
    simpa only [mul_one] using hz
  have ab8 {v : Finset (T.index → ℝ × V3)} (hv : v ∈ T.ambient.faces)
      (hsv : s ⊆ v) : v ∈ (T.ambient.jZ p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have eiQ : ∀ x ∈ s, ell (T.chart (T.aS5 p) (T.inverse x)) = 0 := by
    intro x hx
    change T.height p x = 0
    have hxD := (T.marked 2).subset_space hs hx
    exact (T.height_eq_zero_iff p
      ((T.ambient.jZ p).subset_space (ab8 (T.arG 2 hs) Subset.rfl) hx)
      (T.fyk hxD)).mpr hxD
  have hsign := (T.bBx p).cWc
    (T.star_injective p) (ab8 (T.arG 2 hs) Subset.rfl)
    (ab8 ht hst) (ab8 hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell eiQ
  obtain ⟨F, hF, hi, him, h0, lW, hpos, hneg⟩ :=
    kmd (hN.symm ▸ hpair) (T.height p)
      (T.dZP p hps) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_, ?_⟩
  · simpa only [hQ] using lW
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    have heq := (T.eiR p q hs hps hqs).1
    have he : 0 ≤ T.height q (F r) ↔ 0 ≤ T.height p (F r) :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    have heq := (T.eiR p q hs hps hqs).2
    have he : T.height q (F r) ≤ 0 ↔ T.height p (F r) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBs {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∃ r : ℝ, 0 < r ∧ 2 * r < delta ∧ r < eta / 4 ∧
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0))) ∧
                      (∀ t : unitInterval,
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)}) ∧
                      e5 d (fun z => G (1, c z))
                        (L.space ×ˢ Icc (-delta) delta) ∧
                      ∃ rho : ℝ, 0 < rho ∧ rho < r ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                          (AddCircle.nV (4 * 16) (a - rho) (a + rho) ∪
                            AddCircle.nV (4 * 16) (b - rho) (b + rho)) ⊆
                          c '' (L.space ×ˢ Ioo (-r) r) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (a - rho) (a + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (a : C0)} ×ˢ
                            Icc (-rho) rho) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (b - rho) (b + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (b : C0)} ×ˢ
                            Icc (-rho) rho) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, acg⟩ :=
    acBt e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2,
    rho, jD, bQk, hpre, duL, cWr⟩ := acg U0 hU0 dJF
  have oA := ab9Z hd jw L hL hc
    hdelta (show delta ≤ 1 by linarith) hr.le (a : C0) (b : C0) ae0
  have apA : e5 d (fun z => G (1, c z))
      (L.space ×ˢ Icc (-delta) delta) := by
    apply oA.congr
    intro z hz
    dsimp only
    have hDz : D (1, c z) = c (z.1, aH4.height r z.2) := by
      simpa only [show ((1 : unitInterval) : ℝ) = 1 from rfl,
        aH4.nbE] using cFk 1 z hz
    have hwz : w (1, c z) =
        (if rG phi (c (z.1, 0)) = (a : C0) then 1 else -1) *
          aH4.displacement r z.2 := by
      have h := cM9 1 z hz
      by_cases hp : rG phi (c (z.1, 0)) = (a : C0)
      · simpa [hp] using h
      · simpa [hp] using h
    rw [bsS 1 (c z), hDz, hwz]
  exact ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA,
    rho, jD, bQk, hpre, duL, cWr⟩
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.SimplicialComplex
theorem rBC
    {V X Y : Type*} [Qc V] [Qh ℝ V]
    [Qb X] [T2Space X] [Qb Y]
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → X} (hji : IsEmbedding (fun x : K.space ↦ j x))
    {p : X → Y} (branch : Qa X Y)
    (ajQ : (branch : X → Y) = p)
    {a : Finset V} (ha : a ∈ K.faces)
    (hmax : ∀ b ∈ K.faces, a ⊆ b → b = a)
    {v : V} (hv : v ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V)))
    (kkd : j v ∈ branch.source) :
    ∃ W : Set Y, IsOpen W ∧ p (j v) ∈ W ∧ W ⊆ branch.target ∧
      ∀ z ∈ W, ∀ q ∈ K.space, j q ∈ branch.source → p (j q) = z →
        q ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V)) := by
  exact K.mWJ hK hji branch ajQ ha hmax hv kkd
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open dO dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
def a8s {X : Type*} [Qb X]
    (f : C(source, X)) (b : Bool) : C(Q2, X) :=
  f.comp ⟨fun u => ⟨(endpoint b, u),
    sphere_subset_closedBall (aOb b), u.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
noncomputable def aciE {X : Type*} [Qb X]
    (f : C(source, X)) : (a8s f false).Homotopy (a8s f true) where
  toContinuousMap := f.comp ⟨cylinder, cylinder.continuous⟩
  map_zero_left := by intro u; change f (cylinder (0, u)) = _; rw [cylinder_zero]; rfl
  map_one_left := by intro u; change f (cylinder (1, u)) = _; rw [q4L]; rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciu
    {E X : Type*} [Qc E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {a : V2 → E} (ha : fF a Q2)
    (gamma : C(Q2, X)) (kN : ¬ gamma.Nullhomotopic)
    (j : C(a '' Q2, X))
    (hj : ∀ x : Q2, j ⟨a x, mem_image_of_mem a x.property⟩ = gamma x) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)) (hsub : P.boundary ℝ ⊆ a '' Q2),
      Function.Injective P ∧ P.vH ∧
      ¬ (j.comp (ContinuousMap.inclusion hsub)).Nullhomotopic := by
  classical
  let p := Path.refl (gamma ajf)
  let J : Subgroup (FundamentalGroup X (gamma ajf)) := ⊥
  have abY : p.auX (acZ.map gamma.continuous) ∉ J := by
    intro h
    have alR := (p.f8I _).mp (Subgroup.mem_bot.mp h)
    exact kN (dYg gamma (Path.Homotopic.Quotient.eq.mp alR))
  obtain ⟨K, himage, G, _, hG, _, _, v, c, q, hc, hout⟩ :=
    q93 ha gamma j hj p J abY
  obtain ⟨n, P, hlen, aeu, hbase, hinj, hP, _, hPK⟩ :=
    K.kfv c hc
  let inc : C(P.boundary ℝ, K.space) := ContinuousMap.inclusion hPK
  have hcomp : G.comp inc = j.comp (ContinuousMap.inclusion (hPK.trans himage)) := by
    ext x
    exact hG (inc x)
  refine ⟨n, P, hPK.trans himage, hinj, hP, ?_⟩
  intro hn
  have aag : (G.comp inc).Nullhomotopic := hcomp.symm ▸ hn
  have aciA := Path.Homotopic.gR3 aag P.e1F
  have aM0 := (K.iPq
    c P hlen aeu hbase hPK).map G
  have g6z : (⟨v, K.vertices_subset_space v.property⟩ : K.space) =
      inc ⟨P 0, P.aWK 0⟩ := Subtype.ext hbase.symm
  have hcast := aciA.pathCast (congrArg G g6z) (congrArg G g6z)
  have aeG : ((K.bBq c).map G.continuous).Homotopic
      (Path.refl (G ⟨v, K.vertices_subset_space v.property⟩)) := by
    apply aM0.symm.trans
    convert hcast using 1
    · ext t
      rfl
    · ext t
      exact congrArg G g6z
  apply hout
  exact Subgroup.mem_bot.mpr ((q.f8I _).mpr
    (Path.Homotopic.Quotient.eq.mpr aeG))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem ach0 (P : uY e R j)
    (he : j3 e R) (hR : Qe R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a : ℝ} (ha : 0 < a) (a8q : a ≤ 1 / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (hC : e5 e aFE
      (Q ×ˢ Icc (a / 2) (p - a / 2)))
    (b : adW e P.vY (frontier P.vY)) :
    ∃ (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
      (u : E → X),
      e5 e u (D ×ˢ Icc (a / 2) (p - a / 2)) ∧
      (∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X)) ∧
      EqOn u (P.cju a) (aWM (a / 2) (p - a / 2)) ∧
      (∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E),
        u z ∈ frontier P.vY ↔ (z : E) ∈ aWM (a / 2) (p - a / 2)) ∧
      (∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2)) ∧
      (∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2))) ∧
      ∀ z ∈ Q, ∀ t ∈ Icc (a / 2) (p - a / 2),
        u (z, t) = aFE (z, t) := by
  have o8 : a / 2 < p - a / 2 := by norm_num at a8q ⊢; linarith
  obtain ⟨Hb, iZE⟩ := P.rt1 he hR hopen
    ha a8q hmark hC
  obtain ⟨K, hK, hKB⟩ := fuG o8
  obtain ⟨H, u, hu, hvalue, fq, hmem⟩ :=
    b.m8i he.compatible
      (iXO o8) K hK hKB Hb
      (P.cju a) (P.nbI he o8 hmark hC)
      iZE
  refine ⟨H, u, hu, hvalue, fq, hmem, ?_, ?_, ?_⟩
  · intro z hz
    have hb : (z, a / 2) ∈ aWM (a / 2) (p - a / 2) :=
      Or.inr ⟨hz, by simp⟩
    exact (fq hb).trans (P.eEI a z)
  · intro z hz
    have hb : (z, p - a / 2) ∈ aWM (a / 2) (p - a / 2) :=
      Or.inr ⟨hz, by simp⟩
    exact (fq hb).trans (P.eEJ o8 z)
  · intro z hz t ht
    have hb : (z, t) ∈ aWM (a / 2) (p - a / 2) := Or.inl ⟨hz, ht⟩
    exact (fq hb).trans (P.gdS o8 hmark (z, t) hz)
end PoincareMT.aY.uY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
private theorem acaU {a b r t theta : ℝ}
    (hr : 0 < r) (o8 : r < b - a) (hcomp : r < p - (b - a))
    (ht : t = r ∨ t = -r) (lX : theta = a ∨ theta = b) :
    (a : C0) ≠ ((theta + t : ℝ) : C0) ∧
      (b : C0) ≠ ((theta + t : ℝ) : C0) := by
  rcases lX with lX | lX
  · subst theta
    have haI : a ∈ Ico (a - r) (a - r + p) := by constructor <;> linarith
    have hbI : b ∈ Ico (a - r) (a - r + p) := by constructor <;> linarith
    have htI : a + t ∈ Ico (a - r) (a - r + p) := by
      rcases ht with rfl | rfl <;> constructor <;> linarith
    constructor
    · intro h
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico haI htI).mp h
      rcases ht with rfl | rfl <;> linarith
    · intro h
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hbI htI).mp h
      rcases ht with rfl | rfl <;> linarith
  · subst theta
    have haI : a ∈ Ico a (a + p) := ⟨le_rfl, by norm_num⟩
    have hbI : b ∈ Ico a (a + p) := by constructor <;> linarith
    have htI : b + t ∈ Ico a (a + p) := by
      rcases ht with rfl | rfl <;> constructor <;> linarith
    constructor
    · intro h
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico haI htI).mp h
      rcases ht with rfl | rfl <;> linarith
    · intro h
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hbI htI).mp h
      rcases ht with rfl | rfl <;> linarith
theorem aa8.acaT
    {E ι κ : Type*} [Qc E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3} {d : κ → Qa X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (theta : ℝ) (lX : theta = a ∨ theta = b)
    {S : Set X0} (sph : oG e S)
    (nbM : S ⊆ rG phi ⁻¹' {(theta : C0)})
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (HB : L.space ≃ₜ S)
    (c : E × ℝ → X0) {r : ℝ} (hr : 0 < r)
    (o8 : r < b - a) (hcomp : r < p - (b - a))
    (hc : e5 e c (L.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (hopen : IsOpen (c '' (L.space ×ˢ Ioo (-r) r)))
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (zW : ∀ z ∈ L.space ×ˢ Icc (-r) r,
      rG phi (c z) = ((theta + sign * z.2 : ℝ) : C0)) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      j3 e (rG psi ⁻¹' AddCircle.nV p a b) ∧
      frontier (rG psi ⁻¹' AddCircle.nV p a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)} ∧
      ∃ (bRl : arQ e a7o (rG psi ⁻¹' {(a : C0)}))
        (bRm : arQ e a7p (rG psi ⁻¹' {(b : C0)})),
        bRl.complexity + bRm.complexity ≤ lower.complexity + upper.complexity ∧
        bRl.count + bRm.count < lower.count + upper.count := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨D, _, ⟨ball⟩⟩ := hI.2 S (by
    rw [br7, interior_univ]
    exact subset_univ _) ⟨sph⟩
  obtain ⟨t, ht, _, Dnew, ⟨cjs⟩, cAD, _⟩ :=
    ball.iPh sph hI.1.cover hI.1.compatible
      L hL HB c hr hc hi hbase hopen
  have htI : t ∈ Icc (-r) r := by rcases ht with rfl | rfl <;> constructor <;> linarith
  have i0s : ∀ x ∈ c '' (L.space ×ˢ {t}),
      (Q0 (q5 phi x)).2 = ((theta + sign * t : ℝ) : C0) := by
    rintro x ⟨z, hz, rfl⟩
    have hzt : z.2 = t := hz.2
    change rG phi (c z) = _
    rw [zW z ⟨hz.1, hzt.symm ▸ htI⟩, hzt]
  have hshift : sign * t = r ∨ sign * t = -r := by
    rcases ht with rfl | rfl <;> rcases hsign with rfl | rfl <;> simp
  obtain ⟨flg, gYt⟩ := acaU hr o8 hcomp hshift lX
  obtain ⟨psi, aad, hhom, hid, ejt, eju, bRl, bRm,
    hlc, huc, hln, hun, acaW, acaX⟩ :=
    jw.acaC hd F ha hab hb he cW lower upper
      cjs (theta + sign * t) flg gYt i0s
  refine ⟨psi, aad, hhom, hid, ejt, eju, bRl, bRm, add_le_add hlc huc, ?_⟩
  obtain ⟨x, hx⟩ := sph.isConnected.nonempty
  have hxD : x ∈ Dnew := interior_subset (cAD (ball.aoY hx))
  have bzu := nbM hx
  rcases lX with rfl | rfl
  · exact Nat.add_lt_add_of_lt_of_le (acaW ⟨x, bzu, hxD⟩) hun
  · exact Nat.add_lt_add_of_le_of_lt hln (acaX ⟨x, bzu, hxD⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Q3" => sphere (0 : V3) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem acaA (P : uY e R j)
    (he : j3 e R) (hR : Qe R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a : ℝ} (ha : 0 < a) (a8q : a ≤ 1 / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (hC : e5 e aFE
      (Q ×ˢ Icc (a / 2) (p - a / 2))) :
    Nonempty (oG e (frontier P.vY)) := by
  have o8 : a / 2 < p - a / 2 := by norm_num at a8q ⊢; linarith
  obtain ⟨H, anh⟩ := P.rt1
    he hR hopen ha a8q hmark hC
  obtain ⟨c, g, hg, azf⟩ := kg8 o8
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have hgK : fF g K.space := hKQ.symm ▸ hg
  have hmap : MapsTo g K.space (aWM (a / 2) (p - a / 2)) := by
    intro z hz
    rw [← azf ⟨z, hKQ.subset hz⟩]
    exact (c ⟨z, hKQ.subset hz⟩).property
  have hPL := (P.nbI he o8 hmark hC).afH
    K hK hgK hmap
  refine ⟨{
    parametrization := c.trans H
    map := P.cju a ∘ g
    map_eq := ?_
    afd := hKQ ▸ hPL
  }⟩
  intro z
  change P.cju a (g z) = (H (c z) : X)
  rw [← azf z, anh]
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.ash
def axS (v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun w := v.1 * w.2 - v.2 * w.1
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by
    change v.1 * (r * x.2) - v.2 * (r * x.1) = r * (v.1 * x.2 - v.2 * x.1)
    ring
theorem nhx (v w : ℝ × ℝ) : axS v w = -axS w v := by
  change v.1 * w.2 - v.2 * w.1 = -(w.1 * v.2 - w.2 * v.1)
  ring
theorem i3h (v : ℝ × ℝ) : axS v v = 0 := by
  change v.1 * v.2 - v.2 * v.1 = 0
  ring
theorem acDb {v : ℝ × ℝ} (hv : v ≠ 0) : axS v ≠ 0 := by
  intro h
  have h₁ := LinearMap.congr_fun h (0, 1)
  have h₂ := LinearMap.congr_fun h (1, 0)
  simp only [axS, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h₁ h₂
  exact hv (Prod.ext h₁ h₂)
theorem fyX (p : Fin 3 → ℝ × ℝ)
    (hp : Qd ℝ p) : axS (p 1 - p 0) (p 2 - p 0) ≠ 0 := by
  have hpair : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0] := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp
    have hc := h.comp
      (fun i : Fin 2 ↦ (⟨i.succ, Fin.succ_ne_zero i⟩ : {j : Fin 3 // j ≠ 0}))
      (by intro i j he; exact Fin.succ_injective _ (congrArg Subtype.val he))
    convert! hc using 1
    funext i
    fin_cases i <;> rfl
  let u := p 1 - p 0
  let v := p 2 - p 0
  obtain ⟨hv, hmul⟩ := linearIndependent_fin2.mp hpair
  change v ≠ 0 at hv
  change ∀ r : ℝ, r • v ≠ u at hmul
  intro hd
  change u.1 * v.2 - u.2 * v.1 = 0 at hd
  by_cases hv₁ : v.1 = 0
  · have hv₂ : v.2 ≠ 0 := by intro h; exact hv (Prod.ext hv₁ h)
    apply hmul (u.2 / v.2)
    apply Prod.ext
    · change u.2 / v.2 * v.1 = u.1
      rw [hv₁, mul_zero]
      have : u.1 * v.2 = 0 := by simpa only [hv₁, mul_zero, sub_zero] using hd
      exact ((mul_eq_zero.mp this).resolve_right hv₂).symm
    · change u.2 / v.2 * v.2 = u.2
      exact div_mul_cancel₀ _ hv₂
  · apply hmul (u.1 / v.1)
    apply Prod.ext
    · change u.1 / v.1 * v.1 = u.1
      exact div_mul_cancel₀ _ hv₁
    · change u.1 / v.1 * v.2 = u.2
      field_simp
      nlinarith
theorem acDc
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (a b c : ℝ × ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ht : {0, a, b} ∈ K.faces) (hu : {0, b, c} ∈ K.faces) :
    0 < axS a b * axS b c := by
  classical
  have hs : {0, b} ∈ K.faces :=
    K.down_closed ht (by intro x hx; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢; tauto) (by simp)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hsc : ({0, b} : Finset (ℝ × ℝ)).card = Module.finrank ℝ (ℝ × ℝ) := by
    simp [hdim, hb.symm]
  have htc : ({0, a, b} : Finset (ℝ × ℝ)).card = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simp [hdim, ha.symm, hb.symm, hab]
  have huc : ({0, b, c} : Finset (ℝ × ℝ)).card = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simp [hdim, hb.symm, hc.symm, hbc]
  have htu : ({0, a, b} : Finset (ℝ × ℝ)) ≠ {0, b, c} := by
    intro he
    have hm : a ∈ ({0, b, c} : Finset (ℝ × ℝ)) := he ▸ (by simp)
    simp [ha, hab, hac] at hm
  obtain h | h := K.m1U hs ht hu hsc htc huc
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    htu (axS b).toAffineMap (acDb hb)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (axS b).map_zero
        · rw [hx]; exact i3h b)
  all_goals
    have hid : K.n9 (id : (ℝ × ℝ) → (ℝ × ℝ)) := by
      intro s hs
      exact ⟨ContinuousAffineMap.id ℝ _, fun _ _ ↦ rfl⟩
    have hta := SimplicialComplex.n9.iX0
      K id hid _ ht a (axS b) 0 (by
      intro x hx hxa
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; simp
      · exact (hxa hx).elim
      · rw [hx]; simpa using i3h b)
    have b3F := SimplicialComplex.n9.iX0
      K id hid _ hu c (axS b) 0 (by
      intro x hx hxc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; simp
      · rw [hx]; simpa using i3h b
      · exact (hxc hx).elim)
    simp only [id_eq, sub_zero] at hta b3F
  · have ha' := hta.1 h.1
    have hc' := b3F.2 h.2
    rw [nhx a b]
    exact mul_pos (neg_pos.mpr ha') hc'
  · have ha' := hta.2 h.1
    have hc' := b3F.1 h.2
    rw [nhx a b]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha') hc'
private theorem acDd
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b x : ℝ × ℝ) (c : ℝ)
    (ha : L a = c) (hb : L b = c) :
    c * axS (b - a) (x - a) = axS a b * (c - L x) := by
  have heval (v : ℝ × ℝ) : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    calc
      L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  rw [heval] at ha hb ⊢
  change c * ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) =
    (a.1 * b.2 - a.2 * b.1) * (c - (x.1 * L (1, 0) + x.2 * L (0, 1)))
  linear_combination (b.2 * x.1 - b.1 * x.2) * ha +
    (a.1 * x.2 - a.2 * x.1) * hb
private theorem acDe
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hcv : Convex ℝ K.space)
    (z : ℝ × ℝ) (hz : z ∈ interior K.space) (a b : ℝ × ℝ)
    (he : {a, b} ∈ (K.aVZ K.space).faces) :
    ∃ (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      0 < c - L z ∧ L a = c ∧ L b = c ∧ ∀ x ∈ interior K.space, L x < c := by
  let t := convexHull ℝ ({a, b} : Set (ℝ × ℝ))
  have ht : Convex ℝ t := convex_convexHull ℝ _
  have hts : t ⊆ frontier K.space := by simpa only [Finset.coe_pair] using he.2
  have hdisj : Disjoint (interior K.space) t :=
    disjoint_left.mpr fun x hx hxt ↦ (hts hxt).2 hx
  obtain ⟨L, c, hLi, hLt⟩ :=
    geometric_hahn_banach_open hcv.interior isOpen_interior ht hdisj
  have hcl : ∀ x ∈ closure (interior K.space), L x ≤ c :=
    fun x hx ↦ le_on_closure (fun y hy ↦ (hLi y hy).le)
      L.continuous.continuousOn continuousOn_const hx
  have heq : closure (interior K.space) = closure K.space :=
    hcv.closure_interior_eq_closure_of_nonempty_interior ⟨z, hz⟩
  have oW (x : ℝ × ℝ) (hx : x ∈ t) : L x = c :=
    le_antisymm (hcl x (heq.symm ▸ (hts hx).1)) (hLt x hx)
  exact ⟨L.toLinearMap, c, sub_pos.mpr (hLi z hz),
    oW a (subset_convexHull ℝ _ (by simp)),
    oW b (subset_convexHull ℝ _ (by simp)), hLi⟩
theorem ktc (p : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    axS (p (i.succAbove 1) - p (i.succAbove 0)) (p i - p (i.succAbove 0)) =
      (-1 : ℝ) ^ i.val * axS (p 1 - p 0) (p 2 - p 0) := by
  fin_cases i
  · change axS (p 2 - p 1) (p 0 - p 1) =
      1 * axS (p 1 - p 0) (p 2 - p 0)
    dsimp [axS]
    ring
  · change axS (p 2 - p 0) (p 1 - p 0) =
      ((-1 : ℝ) ^ 1) * axS (p 1 - p 0) (p 2 - p 0)
    dsimp [axS]
    ring
  · change axS (p 1 - p 0) (p 2 - p 0) =
      ((-1 : ℝ) ^ 2) * axS (p 1 - p 0) (p 2 - p 0)
    ring
private theorem rDr (d : ℝ) (hd : d ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign ((-1 : ℝ) ^ i.val * d)) =
      aS3 (SignType.sign d) + (i.val : ZMod 2) := by
  rcases lt_or_gt_of_ne hd with h | h
  · have hn := sign_neg h
    have hp := sign_pos (neg_pos.mpr h)
    fin_cases i <;> norm_num [aS3, hn, hp]
    decide
  · have hp := sign_pos h
    have hn := sign_neg (neg_neg_of_pos h)
    fin_cases i <;> norm_num [aS3, hn, hp]
theorem kto
    (number : (ℝ × ℝ) → ℕ) (p : Fin 3 → ℝ × ℝ)
    (hp : Function.Injective p) (aBt : Qg (number ∘ p))
    (hd : axS (p 1 - p 0) (p 2 - p 0) ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign
      (axS (p (i.succAbove 1) - p (i.succAbove 0)) (p i - p (i.succAbove 0)))) =
      aS3 (SignType.sign (axS (p 1 - p 0) (p 2 - p 0))) +
        dO.aSr number (Finset.univ.image p)
          (p (i.succAbove 0)) (p (i.succAbove 1)) := by
  classical
  have he : (Finset.univ.erase i).image p = {p (i.succAbove 0), p (i.succAbove 1)} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      fin_cases k <;> simp
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨i.succAbove 0,
          Finset.mem_erase.mpr ⟨Fin.succAbove_ne i 0, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨i.succAbove 1,
          Finset.mem_erase.mpr ⟨Fin.succAbove_ne i 1, Finset.mem_univ _⟩, rfl⟩
  have hpar := AbstractSimplicialComplex.gWM
    number p hp aBt i
  rw [he] at hpar
  have hord : number (p (i.succAbove 0)) < number (p (i.succAbove 1)) :=
    aBt ((Fin.strictMono_succAbove i) (by decide : (0 : Fin 2) < 1))
  rw [ktc, rDr _ hd i]
  simp only [dO.aSr, hpar, if_neg (not_lt_of_gt hord), add_zero]
theorem nhy
    (number : (ℝ × ℝ) → ℕ) (p : Fin 3 → ℝ × ℝ)
    (hp : Function.Injective p) (aBt : Qg (number ∘ p))
    (hd : axS (p 1 - p 0) (p 2 - p 0) ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign
      (axS (p (i.succAbove 0) - p (i.succAbove 1)) (p i - p (i.succAbove 1)))) =
      aS3 (SignType.sign (axS (p 1 - p 0) (p 2 - p 0))) +
        dO.aSr number (Finset.univ.image p)
          (p (i.succAbove 1)) (p (i.succAbove 0)) := by
  classical
  have hbase := kto number p hp aBt hd i
  have mD : axS (p (i.succAbove 0) - p (i.succAbove 1))
      (p i - p (i.succAbove 1)) =
      -axS (p (i.succAbove 1) - p (i.succAbove 0)) (p i - p (i.succAbove 0)) := by
    dsimp [axS]
    ring
  have hnonzero : axS (p (i.succAbove 1) - p (i.succAbove 0))
      (p i - p (i.succAbove 0)) ≠ 0 := by
    rw [ktc]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  have hneg := rDr _ hnonzero (1 : Fin 3)
  norm_num only [Fin.val_one, pow_one, neg_one_mul, Nat.cast_one] at hneg
  have hord : number (p (i.succAbove 0)) < number (p (i.succAbove 1)) :=
    aBt ((Fin.strictMono_succAbove i) (by decide : (0 : Fin 2) < 1))
  have hrev := dO.mSZ number (Finset.univ.image p)
    hord.ne
  rw [mD, hneg, hbase]
  linear_combination (norm := ring_nf) hrev
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, sub_zero]
theorem nhz
    (number : (ℝ × ℝ) → ℕ) (p : Fin 3 → ℝ × ℝ)
    (hp : Function.Injective p) (aBt : Qg (number ∘ p))
    (hd : axS (p 1 - p 0) (p 2 - p 0) ≠ 0)
    (a b x : ℝ × ℝ) (ha : a ∈ Finset.univ.image p)
    (hb : b ∈ Finset.univ.image p) (hx : x ∈ Finset.univ.image p)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    aS3 (SignType.sign (axS (b - a) (x - a))) =
      aS3 (SignType.sign (axS (p 1 - p 0) (p 2 - p 0))) +
        dO.aSr number (Finset.univ.image p) a b := by
  classical
  obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
  have dsC : ia ≠ ib := fun h ↦ hab (congrArg p h)
  have kte : ia ≠ ix := fun h ↦ hax (congrArg p h)
  have ktf : ib ≠ ix := fun h ↦ hbx (congrArg p h)
  fin_cases ia <;> fin_cases ib <;> fin_cases ix
  all_goals first | exact (dsC rfl).elim | exact (kte rfl).elim | exact (ktf rfl).elim | skip
  all_goals first
    | exact kto number p hp aBt hd 0
    | exact kto number p hp aBt hd 1
    | exact kto number p hp aBt hd 2
    | exact nhy number p hp aBt hd 0
    | exact nhy number p hp aBt hd 1
    | exact nhy number p hp aBt hd 2
theorem rDe
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (a b x y : ℝ × ℝ)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (ht : {a, x, b} ∈ K.faces) (hu : {a, b, y} ∈ K.faces) :
    axS (b - a) (x - a) * axS (b - a) (y - a) < 0 := by
  classical
  let f : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ a
  have hf : K.n9 f := fun s hs ↦ ⟨f, fun _ _ ↦ rfl⟩
  have hfi : InjOn f K.space := by
    intro z hz w hw hzw
    exact sub_left_injective hzw
  let C := hf.afc hfi
  have hft : {0, x - a, b - a} ∈ C.faces := by
    rw [hf.aq0 hfi]
    refine ⟨{a, x, b}, ht, ?_⟩
    simp [f]
  have hfu : {0, b - a, y - a} ∈ C.faces := by
    rw [hf.aq0 hfi]
    refine ⟨{a, b, y}, hu, ?_⟩
    simp [f]
  have h := acDc C (x - a) (b - a) (y - a)
    (sub_ne_zero.mpr hax.symm) (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hay.symm)
    (fun h ↦ hbx (sub_left_injective h).symm)
    (fun h ↦ hby (sub_left_injective h)) (fun h ↦ hxy (sub_left_injective h)) hft hfu
  rw [nhx (x - a) (b - a), neg_mul, neg_pos] at h
  exact h
theorem acDf
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (number : (ℝ × ℝ) → ℕ)
    {t u s : Finset (ℝ × ℝ)} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u)
    (hsc : s.card = 2) (hst : s ⊆ t) (hsu : s ⊆ u)
    (p q : Fin 3 → ℝ × ℝ) (hpi : Function.Injective p) (hqi : Function.Injective q)
    (hpt : Finset.univ.image p = t) (hqu : Finset.univ.image q = u)
    (hpn : Qg (number ∘ p)) (hqn : Qg (number ∘ q)) :
    (aS3 (SignType.sign (axS (p 1 - p 0) (p 2 - p 0))) +
      AbstractSimplicialComplex.aqM number t s) +
      (aS3 (SignType.sign (axS (q 1 - q 0) (q 2 - q 0))) +
        AbstractSimplicialComplex.aqM number u s) = 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsc
  obtain ⟨x, hx, hxt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hst, by simp [hab, htc]⟩
  obtain ⟨y, hy, hyu⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hsu, by simp [hab, huc]⟩
  have aF3 : x ≠ a ∧ x ≠ b := by simpa using hx
  have hyne : y ≠ a ∧ y ≠ b := by simpa using hy
  have hxy : x ≠ y := by intro h; exact htu (hxt.symm.trans (h ▸ hyu))
  have htx : {a, x, b} ∈ K.faces := by
    convert ht using 1
    rw [← hxt]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have huy : {a, b, y} ∈ K.faces := by
    convert hu using 1
    rw [← hyu]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have geN : Qd ℝ p := by
    let e : Fin 3 ↪ t := ⟨fun i ↦ ⟨p i, hpt ▸ Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩⟩, fun i j h ↦ hpi (congrArg Subtype.val h)⟩
    exact (K.indep ht).comp_embedding e
  have fKY : Qd ℝ q := by
    let e : Fin 3 ↪ u := ⟨fun i ↦ ⟨q i, hqu ▸ Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩⟩, fun i j h ↦ hqi (congrArg Subtype.val h)⟩
    exact (K.indep hu).comp_embedding e
  have hpa := nhz number p hpi hpn
    (fyX p geN) a b x
    (hpt.symm ▸ hst (by simp)) (hpt.symm ▸ hst (by simp))
    (hpt.symm ▸ hxt ▸ Finset.mem_insert_self _ _) hab aF3.1.symm aF3.2.symm
  have hqa := nhz number q hqi hqn
    (fyX q fKY) a b y
    (hqu.symm ▸ hsu (by simp)) (hqu.symm ▸ hsu (by simp))
    (hqu.symm ▸ hyu ▸ Finset.mem_insert_self _ _) hab hyne.1.symm hyne.2.symm
  have hprod := rDe K a b x y hab aF3.1.symm hyne.1.symm
    aF3.2.symm hyne.2.symm hxy htx huy
  have hsign : aS3 (SignType.sign (axS (b - a) (x - a))) +
      aS3 (SignType.sign (axS (b - a) (y - a))) = 1 := by
    rcases mul_neg_iff.mp hprod with h | h
    · rw [sign_pos h.1, sign_neg h.2]
      norm_num [aS3]
    · rw [sign_neg h.1, sign_pos h.2]
      norm_num [aS3]
  rw [hpa, hqa, hpt, hqu] at hsign
  unfold dO.aSr at hsign
  linear_combination (norm := ring_nf) hsign
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, neg_zero]
theorem rDs
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (number : (ℝ × ℝ) → ℕ)
    (aBt : InjOn number K.vertices) :
    ∃ (p : {t : Finset (ℝ × ℝ) // t ∈ K.faces ∧ t.card = 3} → Fin 3 → ℝ × ℝ)
      (sigma : {t : Finset (ℝ × ℝ) // t ∈ K.faces ∧ t.card = 3} → ZMod 2),
      (∀ t, Function.Injective (p t) ∧ Finset.univ.image (p t) = t.val ∧
        Qg (number ∘ p t) ∧ Qd ℝ (p t)) ∧
      (∀ t, sigma t = aS3
        (SignType.sign (axS (p t 1 - p t 0) (p t 2 - p t 0)))) ∧
      ∀ t u, t ≠ u → ∀ s : Finset (ℝ × ℝ), s.card = 2 → s ⊆ t.val → s ⊆ u.val →
        (sigma t + AbstractSimplicialComplex.aqM number t.val s) +
          (sigma u + AbstractSimplicialComplex.aqM number u.val s) = 1 := by
  classical
  have eET (t : {t : Finset (ℝ × ℝ) // t ∈ K.faces ∧ t.card = 3}) :
      ∃ p : Fin 3 → ℝ × ℝ, Function.Injective p ∧ Finset.univ.image p = t.val ∧
        Qg (number ∘ p) ∧ Qd ℝ p := by
    have hv (x : t.val) : (x : ℝ × ℝ) ∈ K.vertices :=
      K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr x.property) (by simp)
    let nt : t.val ↪ ℕ := ⟨fun x ↦ number x, fun x y h ↦
      Subtype.ext (aBt (hv x) (hv y) h)⟩
    obtain ⟨q, hqi, bg8, hqn⟩ := AbstractSimplicialComplex.km1
      nt Finset.univ (by simpa using t.property.2)
    let p : Fin 3 → ℝ × ℝ := fun i ↦ q i
    have hpi : Function.Injective p := fun i j h ↦ hqi (Subtype.ext h)
    have hpt : Finset.univ.image p = t.val := by
      change Finset.univ.image (Subtype.val ∘ q) = t.val
      rw [Finset.image_comp, bg8]
      ext x
      simp
    have hpn : Qg (number ∘ p) := hqn
    let e : Fin 3 ↪ t.val := ⟨q, hqi⟩
    exact ⟨p, hpi, hpt, hpn, (K.indep t.property.1).comp_embedding e⟩
  choose p hpi hpt hpn geN using eET
  let sigma : {t : Finset (ℝ × ℝ) // t ∈ K.faces ∧ t.card = 3} → ZMod 2 :=
    fun t ↦ aS3 (SignType.sign (axS (p t 1 - p t 0) (p t 2 - p t 0)))
  refine ⟨p, sigma, fun t ↦ ⟨hpi t, hpt t, hpn t, geN t⟩, fun _ ↦ rfl, ?_⟩
  intro t u htu s hsc hst hsu
  exact acDf K number t.property.1 u.property.1
    t.property.2 u.property.2 (fun h ↦ htu (Subtype.ext h)) hsc hst hsu
    (p t) (p u) (hpi t) (hpi u) (hpt t) (hpt u) (hpn t) (hpn u)
theorem acDg
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hcv : Convex ℝ K.space)
    (z : ℝ × ℝ) (hz : z ∈ interior K.space) (a b x : ℝ × ℝ)
    (he : {a, b} ∈ (K.aVZ K.space).faces)
    {t : Finset (ℝ × ℝ)} (ht : t ∈ K.faces) (htc : t.card = 3)
    (het : {a, b} ⊆ t) (hx : x ∈ t) (hxa : x ≠ a) (hxb : x ≠ b)
    (hd : axS (b - a) (z - a) ≠ 0) :
    0 < axS (b - a) (x - a) * axS (b - a) (z - a) := by
  classical
  obtain ⟨L, c, hc, hLa, hLb, hLi⟩ := acDe K hcv z hz a b he
  have aWL : t.centroid ℝ id ∈ interior K.space :=
    interior_mono (K.convexHull_subset_space ht)
      (K.gbE (by simp) ht htc)
  have o8 : 0 < c - L (t.centroid ℝ id) := sub_pos.mpr (hLi _ aWL)
  have hident : (c - L z) * axS (b - a) (t.centroid ℝ id - a) =
      axS (b - a) (z - a) * (c - L (t.centroid ℝ id)) := by
    have h := acDd L (a - z) (b - z) (t.centroid ℝ id - z)
      (c - L z) (by rw [map_sub, hLa]) (by rw [map_sub, hLb])
    have hab : (b - z) - (a - z) = b - a := by abel
    have aWL : (t.centroid ℝ id - z) - (a - z) = t.centroid ℝ id - a := by abel
    have mD : axS (a - z) (b - z) = axS (b - a) (z - a) := by
      dsimp [axS]
      ring
    rw [hab, aWL, mD] at h
    simp only [map_sub] at h ⊢
    linear_combination h
  have hid : K.n9 (id : (ℝ × ℝ) → (ℝ × ℝ)) := by
    intro s hs
    exact ⟨ContinuousAffineMap.id ℝ _, fun _ _ ↦ rfl⟩
  have hab : a ≠ b := by intro h; subst b; exact hd (by simp [axS])
  have c4D : t = {x, a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact het (by simp)
      · exact het (by simp)
    · simp [htc, hxa, hxb, hab]
  have agu := SimplicialComplex.n9.iX0
    K id hid t ht x (axS (b - a)) a (by
      intro y hy hyx
      rw [c4D] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy | hy
      · exact (hyx hy).elim
      · rw [hy]; simp
      · rw [hy]; exact i3h (b - a))
  simp only [id_eq] at agu
  rcases lt_or_gt_of_ne hd with cmm | akF
  · have hneg : axS (b - a) (t.centroid ℝ id - a) < 0 := by
      have hm := mul_neg_of_neg_of_pos cmm o8
      rw [← hident] at hm
      exact neg_of_mul_neg_right hm hc.le
    exact mul_pos_of_neg_of_neg (agu.1 hneg) cmm
  · have hpos : 0 < axS (b - a) (t.centroid ℝ id - a) := by
      have hm := mul_pos akF o8
      rw [← hident] at hm
      exact (mul_pos_iff_of_pos_left hc).mp hm
    exact mul_pos (agu.2 hpos) akF
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qc F] [Qh ℝ F]
  [FiniteDimensional ℝ F] {d q : Set E} {marks : Fin 4 → E}
  (C : cjz d q marks)
  (g : Fin 4 → E → F) (k : Fin 4 → (E × F) → ℝ)
theorem cjz.acFW
    {b R : Set (E × F)}
    (hz : ∀ i x, x ∈ C.ab0 i →
      (k i (aBN (g i) x) = 0 ↔ x ∈ C.rim i))
    (hdis : Pairwise (fun i j ↦ Disjoint (aBN (g i) '' C.rim i)
      (aBN (g j) '' C.rim j)))
    (hcover : b = R ∪ ⋃ i, aBN (g i) '' C.rim i)
    (kS : ∀ i, R ∩ aBN (g i) '' C.rim i =
      {aBN (g i) (marks (C.order i)),
        aBN (g i) (marks (C.order (i + 1)))}) :
    fyY g k b (fun i ↦ C.rim i ∪ (C.aHE i ∪ C.aHE (i + 1)))
      C.rim (fun i ↦ marks (C.order i)) (fun i ↦ marks (C.order (i + 1))) =
      aWP '' R ∪ ⋃ i,
        cjA g k i '' (C.aHE i ∪ C.aHE (i + 1)) := by
  classical
  have hzero (i : Fin 4) {x : E} (hx : x ∈ C.rim i) :
      cjA g k i x = aWP (ι := Fin 4) (aBN (g i) x) := by
    apply (dKw k i _ _).mpr
    exact ⟨rfl, (hz i x ((C.ab0_ball i).1 (Or.inl hx))).mpr hx⟩
  apply Subset.antisymm
  · intro z brL
    have cIb := brL.2
    have c4O (i : Fin 4) {x : E} (hx : x ∈ C.rim i)
        (heq : z = aWP (ι := Fin 4) (aBN (g i) x)) :
        z ∈ ⋃ j, cjA g k j '' (C.aHE j ∪ C.aHE (j + 1)) := by
      have rP : x = marks (C.order i) ∨ x = marks (C.order (i + 1)) := by
        by_contra hn
        apply cIb
        refine mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [heq]
        refine ⟨⟨aBN (g i) x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        rintro (he | he)
        · exact hn (Or.inl (congrArg (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) he))
        · exact hn (Or.inr (congrArg (fun p : (E × F) × (Fin 4 → ℝ) ↦ p.1.1) he))
      refine mem_iUnion.mpr ⟨i, x, ?_, (hzero i hx).trans heq.symm⟩
      rcases rP with he | he
      · exact Or.inl (he ▸ (C.geL i).1 (Or.inr rfl))
      · exact Or.inr (he ▸ (C.geL (i + 1)).1 (Or.inr rfl))
    rcases brL.1 with hbase | aer
    · obtain ⟨y, hy, rfl⟩ := hbase
      rw [hcover] at hy
      rcases hy with hy | hy
      · exact Or.inl ⟨y, hy, rfl⟩
      · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
        exact Or.inr (c4O i hx rfl)
    · obtain ⟨i, _, y, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion₂.mp aer
      rcases hx with hx | hx
      · exact Or.inr (c4O i hx (hzero i hx))
      · exact Or.inr (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
  · rintro z (hbase | aus)
    · obtain ⟨x, hxR, rfl⟩ := hbase
      refine ⟨Or.inl ⟨x, hcover.symm.subset (Or.inl hxR), rfl⟩, ?_⟩
      intro a3i
      obtain ⟨i, _, hx, hn⟩ := mem_iUnion₂.mp a3i
      obtain ⟨y, hy, heq⟩ := hx
      have hxy : x = y := (congrArg Prod.fst heq).symm
      have hc := (kS i).subset ⟨hxR, hxy ▸ hy⟩
      apply hn
      rcases hc with hc | hc
      · exact Or.inl (congrArg (aWP (ι := Fin 4)) hc)
      · exact Or.inr (congrArg (aWP (ι := Fin 4)) hc)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp aus
      exact C.rDF g k hz hdis b i hi
section nhW
open PreAbstractSimplicialComplex.afK
variable [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
theorem aLA.ktl
    (A : aLA K P D hD k9 hP labels) :
    A.rim = aWP '' c6d K P D k9 A.bands A.bjW ∪
      ⋃ i : Fin 4, A.a6c i '' (A.ape.aHE i ∪ A.ape.aHE (i + 1)) := by
  apply A.ape.acFW A.bzx A.cjB
    (fun i x hx ↦ (A.e5C i x hx).2) A.nh9
  · rw [acFB K P D hD k9
      A.bands A.bjW labels A.gaps]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨A.matching i, ?_⟩
      rw [A.e5B, A.matching.symm_apply_apply]
      exact hi
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [A.e5B] at hi
      exact mem_iUnion.mpr ⟨A.matching.symm i, hi⟩
  · exact A.rEv K P D hD k9 labels hP
end nhW
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ unitInterval
namespace PoincareMT.aY.br8
open PoincareMT.aY.dO
local notation "Ann" => m9 8 1
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => Metric.sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem aceg
    {Q : Type*} [Qb Q] (D : Ann ≃ₜ Ann) (n : ℤ)
    (gamma : Q → Ann) (q : Q ≃ₜ Circle)
    (hq : ∀ x, D (gamma x) = aU1 (q x)) :
    ∃ q' : Q ≃ₜ Circle, ∀ x,
      (D.trans (b3P n)) (gamma x) = aU1 (q' x) := by
  refine ⟨q.trans (Homeomorph.addRight ((16 * (n : ℝ) : ℝ) : Circle)), ?_⟩
  intro x
  change b3P n (D (gamma x)) = _
  rw [hq, ncA]
  rfl
theorem aceh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U B : Set X}
    (he : j3 e R) (hR : Qe R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U)
    (A : Ann ≃ₜ B) (hBS : B ⊆ frontier R) (hB : IsClosed B)
    (j : (ℝ × ℝ) → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A))
    (D : Ann ≃ₜ Ann) (hD : bHk D) :
    ∃ G : I → R ≃ₜ R,
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ (t : I) (x : R), (G t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R) ∧
      (∀ z : Ann,
        (G 1 ⟨A z, he.closed.frontier_subset (hBS (A z).property)⟩ : X) = A (D z)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ U → G t x = x) ∧
      (∀ t : I, ∀ x : R, (x : X) ∈ frontier R →
        (x : X) ∉ a6b A → G t x = x) := by
  obtain ⟨H, F, _, h0, h1, hF, _, hv, _, hc, hci, apy⟩ := hD
  have hfix (t : I) (x : Ann)
      (hx : depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1) : H t x = x := by
    rcases hx with hx | hx
    · obtain ⟨z, rfl⟩ := (beC false).symm.subset hx
      exact apy t false z
    · obtain ⟨z, rfl⟩ := (beC true).symm.subset hx
      exact apy t true z
  obtain ⟨G, hGc, ejS, hG0, anu, hGA, hout, hmark⟩ :=
    acd0 he hR hne hU hBU A hBS hB j hj aOM hopen
      H hc hci (fun x => by rw [h0]; rfl) hfix F hF hv
  have yI (t : I) (x : R) (hx : (x : X) ∈ frontier R) :
      (G t x : X) ∈ frontier R := by
    by_cases hb : (x : X) ∈ B
    · let z := A.symm ⟨x, hb⟩
      have hz : (⟨A z, he.closed.frontier_subset (hBS (A z).property)⟩ : R) = x :=
        Subtype.ext (congrArg (fun y : B => (y : X)) (A.apply_symm_apply ⟨x, hb⟩))
      rw [← hz, hGA]
      exact hBS (A (H t z)).property
    · rw [hmark t x hx (fun hm => hb (cM3 A hm))]
      exact hx
  have edR (t : I) (x : R) (hx : (x : X) ∈ frontier R) :
      ∃ y : R, (y : X) ∈ frontier R ∧ G t y = x := by
    by_cases hb : (x : X) ∈ B
    · let z := (H t).symm (A.symm ⟨x, hb⟩)
      refine ⟨⟨A z, he.closed.frontier_subset (hBS (A z).property)⟩,
        hBS (A z).property, Subtype.ext ?_⟩
      rw [hGA]
      change (A (H t ((H t).symm (A.symm ⟨x, hb⟩))) : X) = x
      rw [(H t).apply_symm_apply, A.apply_symm_apply]
    · exact ⟨x, hx, hmark t x hx (fun hm => hb (cM3 A hm))⟩
  refine ⟨G, hGc, ejS, hG0, anu, ?_, ?_, hout, hmark⟩
  · intro t x
    refine ⟨fun hx => ?_, yI t x⟩
    obtain ⟨y, hy, heq⟩ := edR t (G t x) hx
    exact (G t).injective heq ▸ hy
  · intro z
    rw [hGA, h1]
theorem acei
    {X Q ι : Type*} [Qb X] [T2Space X] [Qb Q]
    {e : ι → Qa X V3} {R U B : Set X}
    (he : j3 e R) (hR : Qe R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U)
    (A : Ann ≃ₜ B) (hBS : B ⊆ frontier R) (hB : IsClosed B)
    (j : (ℝ × ℝ) → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A))
    (D : Ann ≃ₜ Ann) (hD : bHk D)
    (gamma : Q → B) (q : Q ≃ₜ Circle)
    (hq : ∀ x, D (A.symm (gamma x)) = aU1 (q x)) :
    ∃ G : I → R ≃ₜ R,
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ (t : I) (x : R), (G t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R) ∧
      (∀ x : Q, (G 1 ⟨gamma x,
        he.closed.frontier_subset (hBS (gamma x).property)⟩ : X) =
          A (aU1 (q x))) ∧
      G 1 '' range (fun x : Q => (⟨gamma x,
        he.closed.frontier_subset (hBS (gamma x).property)⟩ : R)) =
        range (fun z : Circle => (⟨A (aU1 z),
          he.closed.frontier_subset (hBS (A (aU1 z)).property)⟩ : R)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ U → G t x = x) ∧
      (∀ t : I, ∀ x : R, (x : X) ∈ frontier R →
        (x : X) ∉ a6b A → G t x = x) := by
  obtain ⟨G, hGc, ejS, hG0, anu, cW, hGA, hout, hmark⟩ :=
    aceh he hR hne hU hBU A hBS hB j hj aOM
      hopen D hD
  have hpoint (x : Q) : (G 1 ⟨gamma x,
      he.closed.frontier_subset (hBS (gamma x).property)⟩ : X) =
        A (aU1 (q x)) := by
    simpa only [A.apply_symm_apply, hq x] using hGA (A.symm (gamma x))
  refine ⟨G, hGc, ejS, hG0, anu, cW, hpoint, ?_, hout, hmark⟩
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨q x, (Subtype.ext (hpoint x)).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := q.surjective z
    exact ⟨_, mem_range_self x, Subtype.ext (hpoint x)⟩
theorem acef
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U B : Set X}
    (he : j3 e R) (hR : Qe R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U)
    (A : Ann ≃ₜ B) (hBS : B ⊆ frontier R) (hB : IsClosed B)
    (j : (ℝ × ℝ) → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A))
    (gamma : C(Q2, B)) (hinj : Function.Injective gamma)
    (g : V2 → X) (hg : e5 e g Q2)
    (ag6 : ∀ x : Q2, g x = (gamma x : X))
    (ahb : ∀ x : Q2, -1 < depth 8 (A.symm (gamma x) : ℝ × ℝ) ∧
      depth 8 (A.symm (gamma x) : ℝ × ℝ) < 1)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map
        (((ContinuousMap.inclusion (hBS.trans he.closed.frontier_subset)).comp gamma).continuous)))
          ≠ 1) :
    ∃ (G : I → R ≃ₜ R) (q : Q2 ≃ₜ Circle),
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ (t : I) (x : R), (G t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R) ∧
      (∀ x : Q2, (G 1 ⟨gamma x,
        he.closed.frontier_subset (hBS (gamma x).property)⟩ : X) =
          A (aU1 (q x))) ∧
      G 1 '' range (fun x : Q2 => (⟨gamma x,
        he.closed.frontier_subset (hBS (gamma x).property)⟩ : R)) =
        range (fun z : Circle => (⟨A (aU1 z),
          he.closed.frontier_subset (hBS (A (aU1 z)).property)⟩ : R)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ U → G t x = x) ∧
      (∀ t : I, ∀ x : R, (x : X) ∈ frontier R →
        (x : X) ∉ a6b A → G t x = x) := by
  have acej : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
    intro hn
    have h := congrArg
      (FundamentalGroup.map (ContinuousMap.inclusion (hBS.trans he.closed.frontier_subset))
        (gamma ajf)) hn
    rw [map_one] at h
    exact anv h
  obtain ⟨D, hD, _, hfix, _, q, hq⟩ := acek
    e he.compatible A j hj aOM gamma hinj g hg ag6 ahb acej
  obtain ⟨n, hD', _, cYt, _, _, f, r, _, _, hinj', _, _, _,
      hr, _, hr0, hr1, _, ju, kZ, r8, _⟩ :=
    acel D hD hfix
  let D' := D.trans (b3P (-n))
  have aQu : eEH (cdy D') :=
    acem
      (cdy D') hinj' r hr hr0 hr1 r8
      (fun t => ju t t.property) kZ
  have aR1 : bHk D' :=
    acen D' hD'
      (fun side z => cYt _ (by rw [bcZ]; cases side <;> simp)) aQu
  obtain ⟨q', hq'⟩ := aceg D (-n)
    (fun x => A.symm (gamma x)) q hq
  obtain ⟨G, hG⟩ := acei
    he hR hne hU hBU A hBS hB j hj aOM hopen D' aR1 gamma q' hq'
  exact ⟨G, q', hG⟩
end PoincareMT.aY.br8
end
section
open Set Metric Geometry
namespace PoincareMT.aY.a57
local notation "W" => ((Fin 2 ⊕ Fin 1) → ℝ)
local notation "V" => (Fin 3 → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 1)
private def abSE : W ≃ₗ[ℝ] V where
  toFun x := ![x (Sum.inl 0), x (Sum.inl 1), x (Sum.inr 0)]
  invFun y := Sum.elim (fun i => y (Fin.castAdd 1 i)) (fun _ => y 2)
  left_inv x := by
    funext i
    rcases i with i | i <;> fin_cases i <;> rfl
  right_inv y := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> rfl
noncomputable def ahR : W ≃ᴬ[ℝ] V :=
  abSE.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem e4z (x : W) : ‖ahR x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    fin_cases i
    · exact norm_le_pi_norm x (Sum.inl 0)
    · exact norm_le_pi_norm x (Sum.inl 1)
    · exact norm_le_pi_norm x (Sum.inr 0)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (ahR x))).mpr
    intro i
    rcases i with i | i
    · fin_cases i
      · exact norm_le_pi_norm (ahR x) 0
      · exact norm_le_pi_norm (ahR x) 1
    · fin_cases i
      exact norm_le_pi_norm (ahR x) 2
theorem m7n (x : W) :
    x ∈ ap1 J ↔
      ahR x ∈ ap1 ({0, 1} : Finset (Fin 3)) := by
  constructor
  · intro hx i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hx (Sum.inl 0) (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    · exact hx (Sum.inl 1) (Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩)
  · intro hx i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    fin_cases j
    · exact hx 0 (by simp)
    · exact hx 1 (by simp)
theorem abSF (r : ℝ) :
    ahR '' closedBall (0 : W) r = closedBall (0 : V) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_closedBall_zero_iff, e4z] using hx
  · intro hy
    refine ⟨ahR.symm y, ?_, ahR.apply_symm_apply y⟩
    have hn := e4z (ahR.symm y)
    rw [ahR.apply_symm_apply] at hn
    exact mem_closedBall_zero_iff.mpr (hn.symm ▸ mem_closedBall_zero_iff.mp hy)
end PoincareMT.aY.a57
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
  {α β γ : Type*}
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "R" => p7 ι κ L
local notation "X" => lY ι κ L
theorem m5Z
    (e : α → Qa X (Fin 3 → ℝ))
    (e' : γ → Qa X (Fin 3 → ℝ))
    (d : β → Qa X (Fin 3 → ℝ))
    (hd : aex ι κ L d)
    (N : Set X)
    (aro : aIT e e' (ContinuousMap.id R)
      ((Subtype.val : R → X) ⁻¹' N))
    (g : abh ι κ L ≃ₜ abh ι κ L)
    (hg : bbz e' d (bjS ι κ L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs ι κ (G y)).1,
        QuotientAddGroup.mk (bgs ι κ (G y)).2) =
      g ((bgs ι κ y).1,
        QuotientAddGroup.mk (bgs ι κ y).2))
    (p : Qa V V) (hps : p.source = univ)
    (hp : k7 p p.source)
    (A : V ≃ₜ V) (hA : ∀ y : D, A (p y) = p (G y))
    (P : Set V) (hPD : P ⊆ D) (ba3 : EqOn p id P)
    (hPN : ∀ y ∈ P, aU8 ι κ L y ∈ N)
    {n : ℕ} (u : closedBall (0 : Fin n → ℝ) 1 ≃ₜ P)
    (f : (Fin n → ℝ) → X)
    (hf : e5 e f (closedBall (0 : Fin n → ℝ) 1))
    (hfu : ∀ x : closedBall (0 : Fin n → ℝ) 1,
      f x = aU8 ι κ L (u x)) :
    (u.trans (A.image P)).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    arl (ι := Fin n)
  let uK : K.space ≃ₜ P := (Homeomorph.setCongr hKC).trans u
  have hfK : e5 e f K.space := by rw [hKC]; exact hf
  have m53 (x : K.space) : f x = aU8 ι κ L (uK x) :=
    hfu (Homeomorph.setCongr hKC x)
  obtain ⟨fA, hfA, hval⟩ := rk0
    e e' d hd N aro g hg G hG p hps hp A hA P hPD ba3 hPN K hK uK f hfK m53
  refine ⟨fA, ?_, ?_⟩
  · rwa [hKC] at hfA
  · intro x
    exact hval ⟨x, hKC.symm ▸ x.property⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "Y" => ((Set.singleton c4n)ᶜ : Set W)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "R" => p7 (Fin 0) (Fin 3) afV
private noncomputable def knZ : V ≃ᴬ[ℝ] V3 :=
  (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin 0 ⊕ Fin 3 => ℝ)
    (Equiv.emptySum (Fin 0) (Fin 3))).toAffineEquiv.toContinuousAffineEquiv
private theorem rkE (x : V) : ‖knZ x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    exact fun j => norm_le_pi_norm x (Sum.inr j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (knZ x))).mpr
    intro j
    cases j with
    | inl j => exact isEmptyElim j
    | inr j => exact norm_le_pi_norm (knZ x) j
private def abLx : ayp.Ambient ≃ₗ[ℝ] V3 where
  toFun x := fun j => ayp.coordinate j x
  invFun := ayp.vector
  left_inv := ayp.mNo
  right_inv x := funext (ayp.f7Z x)
  map_add' x y := by ext j; exact map_add (ayp.coordinate j) x y
  map_smul' r x := by ext j; exact map_smul (ayp.coordinate j) r x
private noncomputable def m5C : ayp.Ambient ≃ᴬ[ℝ] V3 :=
  abLx.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem abLy
    {E : Type*} [Qc E] [Qh ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (wall : ∀ e : Y → Qa Y V3, b2X e)
    (brown : dhy)
    (prime : ∀ charts : Set (Qa W V3),
      ccO (Fin 0) (Fin 3) afV
        (fun c : charts => (c : Qa W V3)))
    (approximation : ∀ (charts : Set (Qa W V3))
      (d : ((Fin 0 → ℝ) × V3) → Qa W V3),
      dhz
        (fun c : charts => (c : Qa W V3)) d R)
    (rigidity : ∀ (charts : Set (Qa W V3))
      (d : ((Fin 0 → ℝ) × V3) → Qa W V3),
      cMU (Fin 0) (Fin 3) afV
        (fun c : charts => (c : Qa W V3)) d) :
    bwH E ∅ := by
  intro e hsource N _ _ _
  have aAA : ap1 (∅ : Finset (Fin 3)) = univ := by
    ext x
    simp [ap1]
  have aMX : e.source = univ := by
    apply eq_univ_of_forall
    intro x
    exact hsource (aAA.symm ▸ mem_univ x)
  let a := knZ
  let b : E ≃ᴬ[ℝ] V3 :=
    (ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)).toContinuousAffineEquiv
  let h := (m5C.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph
    b.toHomeomorph
  have hhs : h.source = univ := by
    ext x
    change m5C x ∈ e.source ↔ x ∈ (univ : Set ayp.Ambient)
    rw [aMX]
    simp only [mem_univ]
  obtain ⟨B, aXD, ⟨HB⟩⟩ :=
    abIw h hhs wall brown prime approximation rigidity
  have adD (x : V) :
      h (ayp.vector (fun j => x (Sum.inr j))) = b (e (a x)) := by
    change b (e (m5C (ayp.vector (fun j => x (Sum.inr j))))) = _
    congr 2
    ext j
    exact ayp.f7Z _ j
  have htarget : fF (fun x => e (a (B x))) (closedBall (0 : V) 1) := by
    apply (aXD.postcomp b.symm.toContinuousAffineMap).congr
    intro x _
    change b.symm (h (ayp.vector (fun j => (B x) (Sum.inr j)))) = e (a (B x))
    rw [adD, b.symm_apply_apply]
  let C : V3 ≃ₜ V3 := a.symm.toHomeomorph.trans (B.trans a.toHomeomorph)
  have hnorm (x : V3) : ‖a.symm x‖ = ‖x‖ := by
    have hh : ‖a (a.symm x)‖ = ‖a.symm x‖ := rkE (a.symm x)
    rw [a.apply_symm_apply] at hh
    exact hh.symm
  have hball : a '' closedBall (0 : V) 1 = closedBall (0 : V3) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply mem_closedBall_zero_iff.mpr
      rw [show ‖a y‖ = ‖y‖ from rkE y]
      exact mem_closedBall_zero_iff.mp hy
    · intro hx
      exact ⟨a.symm x, by simpa only [mem_closedBall_zero_iff, hnorm] using hx,
        a.apply_symm_apply x⟩
  have aXy : fF (e ∘ C) (closedBall (0 : V3) 1) := by
    have hh := htarget.b72 a.symm
    change fF (e ∘ C) (a '' closedBall (0 : V) 1) at hh
    rwa [hball] at hh
  have iPH (x : V3) (hx : 2 ≤ ‖x‖) : C x = x := by
    have hfix := (HB.prop 1).2.1 (a.symm x) (by rwa [hnorm])
    change HB (1, a.symm x) = a.symm x at hfix
    rw [HB.apply_one] at hfix
    change B (a.symm x) = a.symm x at hfix
    change a (B (a.symm x)) = x
    rw [hfix, a.apply_symm_apply]
  have ab8 : StarConvex ℝ (0 : V3) (ap1 (∅ : Finset (Fin 3))) :=
    (gXl ∅).starConvex (by intro j hj; simp at hj)
  exact ⟨C, aXy, ⟨C.iYY (by norm_num) iPH ab8
    (fun x hx => False.elim (hx (aAA.symm ▸ mem_univ x)))⟩⟩
end PoincareMT.aY
end
