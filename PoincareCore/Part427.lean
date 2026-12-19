/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part424
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
structure cFe {ι : Type*}
    (e : ι → Qa X0 V3) (R : Set X0) (phi : C(H0, H0)) (a b : ℝ) : Prop where
  aHW : ∀ side : Bool,
    let N := R ∩ aau phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
        (R ∩ aau phi ⁻¹' {(b : C0)})) ∧
    ∀ s ∈ ({a, b} : Set ℝ),
      ∃ hSN : R ∩ aau phi ⁻¹' {(s : C0)} ⊆ N,
        ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)
  groups : ∀ s ∈ ({a, b} : Set ℝ),
    ∀ x : ↥(R ∩ aau phi ⁻¹' {(s : C0)}),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(R ∩ aau phi ⁻¹' {(s : C0)}), X0)) x)
private def fyd {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (R : Set X0) (phi : C(H0, H0)) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (eta : C(H0, H0)) (K : Set X0), IsCompact K ∧ K ⊆ interior R ∧
    (∀ x ∉ K, q5 eta x = q5 phi x) ∧
    rG eta = rG phi ∧
    wM eta = wM phi ∧
    aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
    Nonempty (phi.HomotopyRel eta B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel eta B0) ∧
    Nonempty ((q5 phi).HomotopyRel (q5 eta) (interior R)ᶜ) ∧
    cFe e R eta a b ∧
    ∃ M : Fin n → Set X0,
      (⋃ i, M i) = (R ∩ aau eta ⁻¹' {(a : C0)}) ∪
        (R ∩ aau eta ⁻¹' {(b : C0)}) ∧
      ∀ i, IsConnected (M i)
theorem ab37
    {ι κ : Type*} (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (aSF phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R A0 : Set X0} (hI : alo e R)
    (hA0 : IsCompact A0) (fxT : A0 ⊆ interior R)
    (cP4 : ∀ x ∉ A0, q5 phi x = q5 aSF x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R aSF (theta : C0))
    (geometry : cFe e R phi a b)
    {cut alpha beta aZj u v : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p u v) :
    ∃ (eta : C(H0, H0)) (K : Set X0), IsCompact K ∧ K ⊆ interior R ∧
      (∀ x ∉ K, q5 eta x = q5 phi x) ∧
      rG eta = rG phi ∧
      wM eta = wM phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
      Nonempty (phi.HomotopyRel eta B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel eta B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 eta) (interior R)ᶜ) ∧
      cFe e R eta a b ∧
      ∀ theta ∈ ({a, b} : Set ℝ), ∀ S : Set X0, S.Nonempty →
        S ⊆ R ∩ aau eta ⁻¹' {(theta : C0)} →
        (∀ x ∈ S, connectedComponentIn
          (R ∩ aau eta ⁻¹' {(theta : C0)}) x = S) →
        (S ∩ frontier R).Nonempty := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hne : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  obtain ⟨n0, M0, hM0, hc0⟩ := ab5h
    e aSF phi hI.1 hA0 fxT cP4 hne hreg
      (geometry.aHW false).1 (geometry.aHW false).2.1
  have hex : ∃ n, fyd e d R phi a b n := by
    refine ⟨n0, phi, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, rfl, rfl,
      jw, ⟨ContinuousMap.HomotopyRel.refl phi B0⟩, ⟨F⟩,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩, geometry, M0, hM0, hc0⟩
  obtain ⟨eta, K, hK, hKR, nT, hnormal, d0r, jh, ⟨buz⟩, ⟨bh8⟩, ⟨b3G⟩,
      bt1, M, hM, hcM⟩ := Nat.find_spec hex
  refine ⟨eta, K, hK, hKR, nT, hnormal, d0r, jh, ⟨buz⟩, ⟨bh8⟩, ⟨b3G⟩, bt1, ?_⟩
  intro theta lX S hSne hS xO
  by_contra lW
  have hdis : Disjoint S (frontier R) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp lW)
  have hsupport : ∀ x ∉ A0 ∪ K,
      q5 eta x = q5 aSF x := by
    intro x hx
    exact (nT x (fun h => hx (Or.inr h))).trans
      (cP4 x (fun h => hx (Or.inl h)))
  have rr6 : R ⊆ rG eta ⁻¹' AddCircle.nV p alpha beta := by
    rw [hnormal]; exact fO
  have rr7 : R ⊆ wM eta ⁻¹' AddCircle.nV p u v := by
    rw [d0r]; exact kJ
  have aaW : Nonempty (oG e S) := by
    rcases lX with rfl | rfl
    · exact rr4 e aSF eta bh8 hI
        (hA0.union hK) (union_subset fxT hKR) hsupport hne (hreg theta (Or.inl rfl))
        (bt1.aHW false).1 (bt1.aHW false).2.1
        aal aam hu hv rr6 rr7 (bt1.groups theta (Or.inl rfl))
        hSne hS xO hdis
    · exact rr4 e aSF eta bh8 hI
        (hA0.union hK) (union_subset fxT hKR) hsupport hne.symm (hreg theta (Or.inr rfl))
        (bt1.aHW false).1 (by simpa only [union_comm] using (bt1.aHW false).2.1)
        aal aam hu hv rr6 rr7 (bt1.groups theta (Or.inr rfl))
        hSne hS xO hdis
  obtain ⟨sphere⟩ := aaW
  obtain ⟨psi, K', G, hK', iZS, fye, _, hzero, hone, cTx, _, _, aad,
      ⟨aXE⟩, ⟨auY⟩, ⟨naI⟩, dL1, ab5i, _, dXu, aQt, aJO, bUb⟩ :=
    ab5j e d hd eta jh bh8 hI ha hab hb
      (fun side => ⟨(bt1.aHW side).1, (bt1.aHW side).2.1⟩)
      bt1.groups lX hSne hS xO hdis sphere
  have nZ : (((R ∩ aau eta ⁻¹' {(a : C0)}) ∪
      (R ∩ aau eta ⁻¹' {(b : C0)})) ∩ K').Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    refine ⟨x, ?_, interior_subset (fye hx)⟩
    rcases lX with rfl | rfl
    · exact Or.inl (hS hx)
    · exact Or.inr (hS hx)
  obtain ⟨m, U, hmn, hU, hcU⟩ := acr.m8V
    M hM hcM hK'.isClosed dXu nZ
  have iZT : ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
      (R ∩ aau psi ⁻¹' {(b : C0)})) =
      ((R ∩ aau eta ⁻¹' {(a : C0)}) ∪
        (R ∩ aau eta ⁻¹' {(b : C0)})) \ K' := by
    rw [aQt a (Or.inl rfl), aQt b (Or.inr rfl), union_sdiff_distrib]
  have hnew : fyd e d R phi a b m := by
    refine ⟨psi, K ∪ K', hK.union hK', union_subset hKR iZS, ?_,
      dL1.trans hnormal, ab5i.trans d0r, aad, ⟨buz.trans aXE⟩, ⟨auY⟩,
      ⟨b3G.trans naI⟩, ⟨aJO, ?_⟩, U, hU.trans iZT.symm, hcU⟩
    · intro x hx
      exact ((hone x).symm.trans (cTx 1 x
        (fun hi => hx (Or.inr (interior_subset hi))))).trans
          (nT x (fun h => hx (Or.inl h)))
    · intro s hs x
      obtain ⟨_, _, kp9⟩ := bUb s hs
      exact (kp9 x).2
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hnew)) hmn
end PoincareMT.aY
end
