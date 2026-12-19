/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part309
import PoincareCore.Part358
import PoincareCore.Part357
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
def c3S.zC8
    {d : alJ M P p e} {η : Real} (a : c3S d η)
    (d' : alJ M P p e) (hF : d'.aa7 = d.aa7)
    (he : d'.ap8 = d.ap8) : c3S d' η := {
  a with
  dsc := by simpa only [hF] using a.dsc
  j6p := by simpa only [hF, he] using a.j6p
  iHK := by simpa only [hF] using a.iHK
  j6q := by simpa only [hF] using a.j6q
  iHL := by simpa only [hF] using a.iHL
  j6r := by
    have hh : (fun q : S2 => inner Real (M.v : E3) (d'.aa7 q)) =
        (fun q : S2 => inner Real (M.v : E3) (d.aa7 q)) := by
      funext q
      rw [hF]
    intro q hq
    rw [hh]
    exact a.j6r q (by simpa only [hF] using hq)
  j6s := by
    have hh : (fun q : S2 => inner Real (M.v : E3) (d'.aa7 q)) =
        (fun q : S2 => inner Real (M.v : E3) (d.aa7 q)) := by
      funext q
      rw [hF]
    intro q hq
    rw [hh]
    exact a.j6s q (by simpa only [hF] using hq) }
theorem zzw
    (M : ama f) (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (d : alJ M P p e) :
    ∃ d' : alJ M P p e,
      d'.flatten = d.flatten ∧ d'.aa7 = d.aa7 ∧
      d'.scale = d.scale ∧ d'.aPi = d.aPi ∧
      d'.A = d.A ∧ d'.B = d.B ∧ d'.I ⊆ d.I ∧
      Nonempty (c3S d' d'.eta) := by
  obtain ⟨ε, hε, ahw⟩ := zCf d zF
  obtain ⟨d', hη, hηε, _, _, _, _, _, _, _, _, _, _, _, _, _, jg,
    lC, aao, _, iHv, czN, hA, hB, _, hI⟩ :=
    qpW M hg P hP adJ hp hc
      e he0 hep he hei zF d hε
  obtain ⟨a⟩ := ahw d'.eta ⟨hη, hηε.le⟩
  exact ⟨d', iHv, czN, jg, aao, hA, hB, hI,
    ⟨a.zC8 d' czN lC⟩⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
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
theorem ab8F
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : IsCompact (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    {j : V2 → X0} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z))
    (hjN : MapsTo j D (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (kZ : ∀ z : D,
      j z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔
        (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ R ∩ wM phi ⁻¹' {(b : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ wM phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (R ∩ wM psi ⁻¹' {(b : C0)}) =
        ((R ∩ wM phi ⁻¹' {(b : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ wM psi ⁻¹' {(a : C0)}) =
        (R ∩ wM phi ⁻¹' {(a : C0)}) ∧
      (R ∩ wM psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ wM phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ wM phi ⁻¹' {(b : C0)}) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let N := R ∩ wM phi ⁻¹' AddCircle.nV p a b
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have naT (z : D) : wM phi (j z) ≠ (a : C0) := by
    intro hz
    have hzb : j z ∈ R ∩ wM phi ⁻¹' {(a : C0)} := ⟨(hjN z.property).1, hz⟩
    have avH : j z ∈ frontier N := cW.symm.subset (Or.inr (Or.inl hzb))
    have hza := lW z ((kZ z).mp avH)
    exact habq (hz.symm.trans hza.2)
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    ab8G e d hd phi jw ha hab hb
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
  obtain ⟨psi, A, G, hA, heA, hSA, hAV, hstart, j6, nT, hnormal, aad, hF, hF0,
      fO, hGa, hGb, abC⟩ :=
    ab8H hd jw F0 P hN he hopen hV
      (inter_subset_left.trans hUR) hSV (hf.mono inter_subset_left) hfV
      (fun x hx => zW x hx.1) (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD dhZ dh1 (fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  refine ⟨P, psi, A, G, ?_, j8, hcompact, hA, heA, hSA,
    hAV.trans (inter_subset_left.trans hUR), hstart, j6, nT, hnormal, aad,
    hF, hF0, fO, hGa, hGb, abC, hopen, ?_⟩
  · intro z hz bBl
    exact disjoint_left.mp disjoint_interior_frontier (hUR (hPV hz).1) bBl
  · intro z hz aXc
    refine ⟨interior_subset (hUR (hPV hz).1), ?_⟩
    change wM phi (P.map z) = (b : C0)
    rw [zW _ (hPV hz).1, (hzero _ (hPV hz).1).mp aXc]
    simp
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abYT
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : IsCompact (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ v7 phi (a : C))
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e (wQ phi a b) j) (psi : C(H, H)) (A : Set X),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ IsCompact P.vY ∧
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      v7 psi (a : C) = (v7 phi (a : C) \ P.acw) ∪ P.agy ∧
      v7 psi (b : C) = v7 phi (b : C) ∧
      wQ psi a b = P.vY ∧ psi ⁻¹' B = phi ⁻¹' B ∧
      IsOpen ((Subtype.val : wQ phi a b → X) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I, P.map z ∈ frontier (wQ phi a b) →
        P.map z ∈ v7 phi (a : C)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have habq : (a : C) ≠ (b : C) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have e4U (z : D) : aT3 phi (j z) ≠ (b : C) := by
    intro hz
    have hzR := a7n phi a b (hjN z.property)
    have hzb : j z ∈ v7 phi (b : C) := by
      rw [bpG]
      exact ⟨hzR, hz⟩
    have avH : j z ∈ frontier (wQ phi a b) := cW.symm.subset (Or.inr (Or.inr hzb))
    have hza := lW z ((kZ z).mp avH)
    rw [bpG] at hza
    exact habq (hza.2.symm.trans hz)
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    abYR e d hd phi jw ha hab hb cW
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hjN hz) (kO ⟨z, hz⟩) (e4U ⟨z, hz⟩)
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
  have bZQ (x : X) (hx : x ∈ j '' D) : 0 ≤ f x := by
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases aXc : j z ∈ frontier (wQ phi a b)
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
  have hfV (i : α) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' V) :=
    (asx i).mono ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV)
      (fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨psi, A, hA, heA, hSA, hAV, aad, hF, hF0, nT, hGa, hGb, abC, fq⟩ :=
    abYS hd jw F0 P hN he hopen hV
      (inter_subset_left.trans hUR) hSV (hf.mono inter_subset_left) hfV
      (fun x hx => zW x hx.1) (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD dhZ dh1 (fun _ hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  refine ⟨P, psi, A, ?_, j8, hcompact, hA, heA, hSA,
    hAV.trans (inter_subset_left.trans hUR), aad, hF, hF0, nT, hGa, hGb,
    abC, fq, hopen, ?_⟩
  · intro z hz bBl
    exact disjoint_left.mp disjoint_interior_frontier (hUR (hPV hz).1) bBl
  · intro z hz aXc
    rw [bpG]
    refine ⟨interior_subset (hUR (hPV hz).1), ?_⟩
    change aT3 phi (P.map z) = (a : C)
    rw [zW _ (hPV hz).1, (hzero _ (hPV hz).1).mp aXc]
    simp
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acv1
    {X ι E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {τ : C3 → X}
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    {c : P2 → E} (hc : fF c source) (hci : InjOn c source) :
    ∃ g : E → X, e5 e g (c '' aow false) ∧
      InjOn g (c '' aow false) ∧
      (∀ p ∈ aow false, g (c p) = τ (bNn p)) ∧
      g '' (c '' aow false) =
        τ '' ((Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)}) ×ˢ Icc (0 : ℝ) 1) := by
  have kF := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := kF
  have ej9 : K.space = aow false := hKs
  have eQe : fF c (aow false) := by
    rw [← ej9]
    exact hc.restrict K hK (ej9.subset.trans (bNo false))
  obtain ⟨H, hH, anh⟩ := eQe.akI (hci.mono (bNo false))
  obtain ⟨u, hu, aw6⟩ := hH.symm
  have azI : MapsTo u (c '' aow false) (aow false) := by
    intro x hx
    rw [← aw6 ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have huc (p : P2) (hp : p ∈ aow false) : u (c p) = p := by
    have hv := aw6 (H ⟨p, hp⟩)
    rw [H.symm_apply_apply] at hv
    simpa only [anh] using hv.symm
  have hui : InjOn u (c '' aow false) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((aw6 ⟨x, hx⟩).trans (hxy.trans (aw6 ⟨y, hy⟩).symm))))
  have hb : e5 e (τ ∘ bNn) (aow false) := by
    rw [← ej9]
    exact hτ.afH K hK (ej9.symm ▸ acv3)
      (fun p hp ↦ dIh (ej9.subset hp))
  let g : E → X := (τ ∘ bNn) ∘ u
  have hg : e5 e g (c '' aow false) := by
    obtain ⟨L, hL, hLs, hLf⟩ := hu
    rw [← hLs]
    exact hb.afH L hL ⟨L, hL, rfl, hLf⟩
      (fun x hx ↦ azI (hLs.subset hx))
  have hgi : InjOn g (c '' aow false) :=
    (hτi.comp qTJ.injOn dIh).comp hui azI
  have hvalue (p : P2) (hp : p ∈ aow false) : g (c p) = τ (bNn p) := by
    simp only [g, Function.comp_apply, huc p hp]
  refine ⟨g, hg, hgi, hvalue, ?_⟩
  calc
    g '' (c '' aow false) = (g ∘ c) '' aow false := (image_comp _ _ _).symm
    _ = (τ ∘ bNn) '' aow false := image_congr hvalue
    _ = τ '' (bNn '' aow false) := image_comp _ _ _
    _ = _ := by rw [qUj]
end PoincareMT.aY.dO.Annuli.cpf
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Topology Geometry
open Geometry.aaU
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
open dO dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciS
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (O : aqA X) (he : j3 e R)
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (hdis : Disjoint (F false) (F true))
    (g : (V1 × V2) → X) (f : C(source, R))
    (hg : e5 e g source)
    (hgf : ∀ x : source, g x = (f x : X))
    (hmark : ∀ (b : Bool) (u : Q2), g (endpoint b, u) ∈ F b)
    (anv : ∀ b, ¬ (a8s f b).Nullhomotopic) :
    ∃ S : SimplicialComplex ℝ (V1 × V2), S.faces.Finite ∧ S.space = source ∧
      ∃ (r : X → ℝ) (C : Set X) (s0 st : Stage e S g r C),
        IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
        ∃ (k : (V1 × V2) → st.Carrier) (f : C(source, R)),
          e5 st.charts k source ∧
          Topology.IsEmbedding (fun x : source ↦ k x) ∧
          (∀ x : source, (f x : X) = st.projection (k x)) ∧
          (∀ (b : Bool) (u : Q2), st.projection (k (endpoint b, u)) ∈ F b) ∧
          (∀ b, ¬ (a8s f b).Nullhomotopic) ∧
          ∀ x : source, k x ∈ frontier (st.projection ⁻¹' R) ↔
            (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have hgR : MapsTo g source R := by
    intro x hx
    rw [hgf ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).property
  have cW (b : Bool) (u : Q2) : g (endpoint b, u) ∈ frontier R := hF b (hmark b u)
  obtain ⟨S, hS, hSs, r, C, s0, st, hs0, hreach, ⟨N⟩, yP⟩ :=
    aciB he hg hgR (cW false)
  obtain ⟨a, gamma, a3w, hai, kN, hnon, hsub, cpw⟩ :=
    N.aciH hSs cW f hgf anv F hdis hmark
  have aciT (b : Bool) (u : Q2) : (N.originalProjection (gamma b u) : X) ∈ F b := by
    obtain ⟨v, hv⟩ := hsub b (mem_image_of_mem (a b) u.property)
    have heq : N.ejV hSs cW b v = gamma b u :=
      Subtype.ext (hv.trans (kN b u).symm)
    rw [← heq, N.krc]
    exact hmark b v
  obtain ⟨P⟩ := N.aciU hSs (cW false) yP
    a gamma a3w hai kN hnon cpw F aciT
  obtain ⟨O', _⟩ := rwb
    st.projection st.e2f O
  obtain ⟨j, f', hj, hji, hjf, dzD, aciV, brJ⟩ :=
    P.aciW O' hF
  exact ⟨S, hS, hSs, r, C, s0, st, hs0, hreach,
    j, f', hj, hji, hjf, dzD, aciV, brJ⟩
end PoincareMT.aY
end
