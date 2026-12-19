/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part359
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
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5y
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : IsCompact (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    {j : V2 → X0} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z))
    (hjN : MapsTo j D (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (kZ : ∀ z : D,
      j z ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔
        (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ R ∩ aau phi ⁻¹' {(b : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ aau phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.2 = wM phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (R ∩ aau psi ⁻¹' {(b : C0)}) =
        ((R ∩ aau phi ⁻¹' {(b : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ aau psi ⁻¹' {(a : C0)}) =
        (R ∩ aau phi ⁻¹' {(a : C0)}) ∧
      (R ∩ aau psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ aau phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ aau phi ⁻¹' {(b : C0)}) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let N := R ∩ aau phi ⁻¹' AddCircle.nV p a b
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have naT (z : D) : aau phi (j z) ≠ (a : C0) := by
    intro hz
    have hzb : j z ∈ R ∩ aau phi ⁻¹' {(a : C0)} := ⟨(hjN z.property).1, hz⟩
    have avH : j z ∈ frontier N := cW.symm.subset (Or.inr (Or.inl hzb))
    have hza := lW z ((kZ z).mp avH)
    exact habq (hz.symm.trans hza.2)
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    ab5z e d hd phi jw ha hab hb
      (R := R) (by
        rw [cW]
        congr 1
        ext x
        simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff]
        tauto)
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hjN hz) (kO ⟨z, hz⟩) (naT ⟨z, hz⟩)
  have hD : IsCompact (j '' D) :=
    (isCompact_closedBall (0 : V2) 1).image_of_continuousOn hj.continuousOn
  have a90 : (j '' D).Nonempty := ⟨j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn a90 (hf.abs.mono hDU)
  let rho := (|f y| + (b - a)) / 2
  have jD : 0 < rho := by dsimp [rho]; linarith [abs_nonneg (f y)]
  have dhZ : rho < b - a := by dsimp [rho]; linarith [hbound y (hDU hy)]
  have dh0 : |f y| < rho := by dsimp [rho]; linarith [hbound y (hDU hy)]
  let eta := (p - (b - a)) / 2
  have jh : 0 < eta := by dsimp [eta]; linarith
  have dh1 : eta < p - (b - a) := by dsimp [eta]; linarith
  have bZQ (x : X0) (hx : x ∈ j '' D) : 0 ≤ f x := by
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases aXc : j z ∈ frontier N
    · exact ((hzero _ (hDU ⟨z, hz, rfl⟩)).mp aXc).ge
    · exact ((hpos _ (hDU ⟨z, hz, rfl⟩)).mp
        ((mem_interior_iff_notMem_frontier (hjN hz)).mpr aXc)).le
  let V := U ∩ f ⁻¹' Ioo (-eta) rho
  have hV : IsOpen V := hf.isOpen_inter_preimage hU isOpen_Ioo
  have hDV : j '' D ⊆ V := fun x hx => ⟨hDU hx,
    lt_of_lt_of_le (neg_lt_zero.mpr jh) (bZQ x hx),
    (le_abs_self (f x)).trans_lt ((hmax hx).trans_lt dh0)⟩
  obtain ⟨P, hPV, hopen, j8, hcompact, _, _, _, _, _⟩ :=
    fyf hN he hj hi hjN kZ hV hDV
  have hSV : P.wR ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPV ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfV (i : ι) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' V) :=
    (asx i).mono ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV)
      (fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨psi, A, G, hA, heA, hSA, hAV, hstart, j6, nT, hnormal, d0r,
      aad, hF, hF0, fO, kJ, hGa, hGb, abC⟩ :=
    ab5A hd jw F0 P hN he hopen hV
      (inter_subset_left.trans hUR) hSV (hf.mono inter_subset_left) hfV
      (fun x hx => zW x hx.1) (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD dhZ dh1 (fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  refine ⟨P, psi, A, G, ?_, j8, hcompact, hA, heA, hSA,
    hAV.trans (inter_subset_left.trans hUR), hstart, j6, nT, hnormal, d0r,
    aad, hF, hF0, fO, kJ, hGa, hGb, abC, hopen, ?_⟩
  · intro z hz bBl
    exact disjoint_left.mp disjoint_interior_frontier (hUR (hPV hz).1) bBl
  · intro z hz aXc
    refine ⟨interior_subset (hUR (hPV hz).1), ?_⟩
    change aau phi (P.map z) = (b : C0)
    rw [zW _ (hPV hz).1, (hzero _ (hPV hz).1).mp aXc]
    simp
end PoincareMT.aY
end
