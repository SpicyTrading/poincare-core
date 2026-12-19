/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part352
import PoincareCore.Part351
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
theorem zz7
    (d : alJ M P p e) (s : eYr d)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (Q : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hQi : ContDiff Real ∞ (fun z : Real × E2 => (Q z.1).symm z.2))
    {a ε : Real} (hε : 0 < ε) (aby : 8 * d.r < a)
    (amm : ∀ t, ∀ x ∈ agC a, -x 0 ^ 2 + x 1 ^ 2 = t →
      Q t x = Saddle.toE2 (d.flatten (g (e x)))) :
    let c := inner Real (M.v : E3) (g p)
    ∃ (δ : Real) (C K O N : Set E2) (V : Set E3),
      0 < δ ∧ δ ≤ ε ∧ δ ≤ d.delta ∧ δ < d.eta ∧
      IsCompact C ∧ C ⊆ Q 0 '' aiU (2 * d.r) ∧ IsCompact K ∧ IsOpen O ∧
      C ⊆ O ∧ Disjoint K O ∧ IsOpen N ∧ C ⊆ N ∧
      N ⊆ Q 0 '' aiU (2 * d.r) ∧ IsOpen V ∧
      (d.flatten ∘ g) '' (e '' agC d.r) ⊆ V ∧
      (∀ t ∈ Icc (-δ) δ,
        {x : E2 | Saddle.toE3 x (c + t) ∈
          (d.flatten ∘ g) '' (e '' agC d.r)} ⊆ C) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x, Saddle.toE3 x (c + t) ∈ V → x ∈ C) ∧
      (∀ t ∈ Icc (-δ) δ, d.A (c + t) \ C = d.A c \ C) ∧
      (∀ t ∈ Icc (-δ) δ, d.A (c + t) ∩ N = d.B (c + t) ∩ N) ∧
      (∀ t ∈ Icc (-δ) δ, C ⊆ Q t '' aiU (4 * d.r)) ∧
      ∃ Psi : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Psi 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Psi z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Psi z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Psi t x = x) ∧
        (∀ t x, x ∈ O → Psi t x = x) ∧
        ∀ t ∈ Icc (-δ) δ, Psi t '' (d.B c \ C) = d.B (c + t) \ C := by
  dsimp only
  let bQv := Q 0 '' aiU (2 * d.r)
  have eeE : IsOpen bQv := (Q 0).toHomeomorph.isOpenMap _ (drY _)
  have hra : d.r < a := by linarith [d.r_pos]
  have f2V : Saddle.toE2 '' (((d.flatten ∘ g) '' (e '' agC d.r)) ∩
      {y : E3 | y 2 = inner Real (M.v : E3) (g p)}) ⊆ bQv := by
    rintro _ ⟨y, ⟨⟨q, ⟨x, hx, rfl⟩, rfl⟩, hz⟩, rfl⟩
    have hxt : -x 0 ^ 2 + x 1 ^ 2 = 0 := by
      change d.frame (d.D (g (e x))) 2 = _ at hz
      rw [d.bjF, d.brz, zF x (d.dGM hx)] at hz
      linarith
    refine ⟨x, ?_, amm 0 x ⟨hx.1.trans hra.le, hx.2.trans hra.le⟩ hxt⟩
    exact ⟨hx.1.trans_lt (by linarith [d.r_pos]), hx.2.trans_lt (by linarith [d.r_pos])⟩
  obtain ⟨δ₀, C, K, O, N, V, hδ₀, zz8, hC, eeF, hK, hO, hCO, hKO,
      hN, hCN, f2W, hV, mqQ, qqm, hfibers, aX7, agh,
      Psi, bWb, aMq, zz9, eYh, j5S, aeF⟩ :=
    zAa d s hg hsize zF bQv eeE f2V
  have coi : C ⊆ Q 0 '' aiU (4 * d.r) := by
    apply eeF.trans
    apply image_mono
    intro x hx
    exact ⟨hx.1.trans (by linarith [d.r_pos]), hx.2.trans (by linarith [d.r_pos])⟩
  obtain ⟨δQ, hδQ, lU⟩ := qqn Q hQi.continuous
    hC (drY _) coi
  let δ := min ε (min δ₀ (min δQ (d.eta / 2)))
  have hδ : 0 < δ := lt_min hε (lt_min hδ₀ (lt_min hδQ (half_pos d.aIP)))
  have hδε : δ ≤ ε := min_le_left _ _
  have qqo : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have zAb : δ ≤ δQ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδη : δ < d.eta :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self d.aIP)
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-δ₀) δ₀ :=
    ⟨by linarith [ht.1], ht.2.trans qqo⟩
  refine ⟨δ, C, K, O, N, V, hδ, hδε, qqo.trans zz8, hδη,
    hC, eeF, hK, hO, hCO, hKO, hN, hCN, f2W, hV, mqQ,
    (fun t ht => qqm t (htime ht)), (fun t ht => hfibers t (htime ht)),
    (fun t ht => aX7 t (htime ht)), (fun t ht => agh t (htime ht)),
    (fun t ht => lU t ((abs_le.mpr ht).trans zAb)),
    Psi, bWb, aMq, zz9, eYh, j5S, fun t ht => aeF t (htime ht)⟩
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
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.ab2d {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 64)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {j : V2 → X0} (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (kZ : ∀ z : D, j z ∈ frontier
      (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, rG phi (j z) = (b : C0)) :
    let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
    ∃ (P : uY e R j) (G : C(unitInterval × X0, X0)) (N : Set X0),
      j3 e P.vY ∧ IsCompact P.vY ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      IsCompact N ∧ j3 e N ∧ P.wR ⊆ interior N ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior N → G (t, x) = q5 phi x) ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(b : C0)} =
        (rG phi ⁻¹' {(b : C0)} \ P.acw) ∪ P.agy ∧
      (∀ t : unitInterval, (fun x => (Q0 (G (t, x))).2) ⁻¹' {(a : C0)} =
        rG phi ⁻¹' {(a : C0)}) ∧
      IsOpen ((Subtype.val : frontier R → X0) ⁻¹'
        (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))) ∧
      MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1)
        (rG phi ⁻¹' {(a : C0)})ᶜ ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' AddCircle.nV (4 * 16) a b = P.vY ∧
      Disjoint N (rG phi ⁻¹' {(a : C0)}) ∧
      frontier P.vY = (fun x => (Q0 (G (1, x))).2) ⁻¹' {(a : C0), (b : C0)} ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  intro R
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  have habq : (b : C0) ≠ (a : C0) := by
    intro h
    have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h.symm)
  have kO (z : V2) (hz : z ∈ D) : rG phi (j z) ≠ (a : C0) := by
    intro h
    have avH : j z ∈ frontier R := by rw [cW]; exact Or.inl h
    have brL := (kZ ⟨z, hz⟩).mp avH
    exact habq ((lW z brL).symm.trans h)
  obtain ⟨f, U, hU, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    jw.ab2e hd ha hab (by linarith) cW
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hDR hz) (kO z hz)
  have hD : IsCompact (j '' D) :=
    (isCompact_closedBall (0 : V2) 1).image_of_continuousOn hj.continuousOn
  have a90 : (j '' D).Nonempty :=
    ⟨j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn a90 (hf.abs.mono hDU)
  let rho := (|f y| + (b - a)) / 2
  have jD : 0 < rho := by dsimp only [rho]; linarith [abs_nonneg (f y)]
  have dhZ : rho < b - a := by dsimp only [rho]; linarith [hbound y (hDU hy)]
  have dh0 : |f y| < rho := by dsimp only [rho]; linarith [hbound y (hDU hy)]
  let eta := (4 * (16 : ℝ) - (b - a)) / 2
  have jh : 0 < eta := by dsimp only [eta]; linarith
  have dh1 : eta < 64 - (b - a) := by dsimp only [eta]; linarith
  have hsum : eta + rho < 64 := by linarith
  have hnonneg (x : X0) (hx : x ∈ j '' D) : 0 ≤ f x := by
    have hxU := hDU hx
    by_cases hi : x ∈ interior R
    · exact ((hpos x hxU).mp hi).le
    · have hxR : x ∈ R := by obtain ⟨z, hz, rfl⟩ := hx; exact hDR hz
      have ag8 : x ∈ frontier R := by
        rw [frontier, he.closed.closure_eq]
        exact ⟨hxR, hi⟩
      exact le_of_eq ((hzero x hxU).mp ag8).symm
  let V := U ∩ f ⁻¹' Ioo (-eta) rho
  have hV : IsOpen V := hf.isOpen_inter_preimage hU isOpen_Ioo
  have hDV : j '' D ⊆ V := by
    intro x hx
    refine ⟨hDU hx, ?_, ?_⟩
    · linarith [hnonneg x hx]
    · exact (le_abs_self (f x)).trans_lt ((hmax hx).trans_lt dh0)
  obtain ⟨P, hPV, hopen, j8, hcompact, _, bUH, _, _, _⟩ :=
    fyf he.closed.isCompact he hj hemb hDR kZ hV hDV
  have hSV : P.wR ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPV ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfV (i : ι) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' V) :=
    (asx i).mono ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV)
      (fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨G, N, hN, heN, hSN, hNV, aoQ, a7m, hGa, eff, gdf, dh4⟩ :=
    P.ab2f hd jw F he.closed.isCompact he hopen hV hSV b
      (hf.mono inter_subset_left) hfV (fun x hx => zW x hx.1)
      (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD hsum (fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  have eNl : (a : C0) ∉ AddCircle.nV (4 * 16) (b - rho) (b + eta) := by
    rintro ⟨t, ht, htb⟩
    have htI : t ∈ Ico a (a + 4 * (16 : ℝ)) := by
      constructor <;> linarith [ht.1, ht.2]
    have hbI : a ∈ Ico a (a + 4 * (16 : ℝ)) := by
      constructor <;> linarith
    have hteq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI hbI).mp htb
    linarith [ht.1]
  have i0r : Disjoint N (rG phi ⁻¹' {(a : C0)}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxb
    have hxV := hNV hx
    apply eNl
    refine ⟨b - f x, ?_, ?_⟩
    · constructor <;> linarith [hxV.2.1, hxV.2.2]
    · exact (AddCircle.coe_sub (4 * (16 : ℝ)) b (f x)).trans
        ((zW x hxV.1).symm.trans hxb)
  have fyl : Disjoint V (rG phi ⁻¹' {(a : C0)}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxb
    apply eNl
    refine ⟨b - f x, ?_, ?_⟩
    · constructor <;> linarith [hx.2.1, hx.2.2]
    · exact (AddCircle.coe_sub (4 * (16 : ℝ)) b (f x)).trans
        ((zW x hx.1).symm.trans hxb)
  have m9P : Disjoint P.acw (rG phi ⁻¹' {(a : C0)}) := by
    apply i0r.mono_left
    intro x hx
    apply interior_subset (hSN ?_)
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
  have hGb := eff (a : C0) eNl
  have bjJ : frontier P.vY =
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(a : C0), (b : C0)} := by
    rw [bUH, cW]
    have hsplit (f : X0 → C0) : f ⁻¹' {(a : C0), (b : C0)} =
        (f ⁻¹' {(b : C0)}) ∪ (f ⁻¹' {(a : C0)}) := by ext x; simp [or_comm]
    rw [hsplit, hsplit, hGa, hGb]
    ext x
    have hdis : x ∈ P.acw → x ∉ rG phi ⁻¹' {(a : C0)} :=
      fun hx => Set.disjoint_left.mp m9P hx
    simp only [mem_union, mem_sdiff]
    tauto
  have bWL : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1)
      (rG phi ⁻¹' {(a : C0)})ᶜ := by
    intro z hz m9Q
    exact Set.disjoint_left.mp fyl (hPV hz) m9Q
  have ahi := P.f5G he.closed (by norm_num : (1 / 2 : ℝ) ≤ 1) hopen
  exact ⟨P, G, N, j8, hcompact, bUH, hN, heN, hSN, aoQ,
    a7m, hGa, hGb, ahi, bWL, gdf a dhZ dh1 rfl, i0r,
    bjJ, dh4⟩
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
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab8H
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {a b : ℝ}
    {j : (Fin 2 → ℝ) → X0}
    (P : uY e
      (R ∩ wM phi ⁻¹' AddCircle.nV p a b) j)
    (hN : IsCompact (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (hopen : IsOpen ((Subtype.val :
      ↥(R ∩ wM phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X0 → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, wM phi x = (b : C0) - (f x : C0))
    (hpos : ∀ x ∈ U,
      x ∈ interior (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U,
      x ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (R ∩ wM psi ⁻¹' {(b : C0)}) =
        ((R ∩ wM phi ⁻¹' {(b : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ wM psi ⁻¹' {(a : C0)}) =
        (R ∩ wM phi ⁻¹' {(a : C0)}) ∧
      (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
        P.vY := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := he.locallyCompactSpace
  let N := R ∩ wM phi ⁻¹' AddCircle.nV p a b
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    acr.gXW he hN ejA hA0
      hU aSt hf asx (fun x hx => hpos x (aSt hx))
      (fun x hx => hzero x (aSt hx)) hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    acr.gXX P hN he hopen isOpen_interior
      ejz cWV ho0 (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Continuous old := continuous_const.min (continuous_const.max cWV)
  have hgc : Continuous g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X0 → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : ι) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X0) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X0) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier N \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X0, ℝ) := ⟨fun x => old x - g x, hoc.sub hgc⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((ho i).add (hg i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X0) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx).symm
  obtain ⟨psi, G, hstart, j6, nT, hnormal, _, hPL, hF, hF0, fO, kJ⟩ :=
    jw.rtk hd F0 w hw ara
  have bvl (x : X0) (hx : x ∉ interior A) :
      wM psi x = wM phi x := by
    rw [kJ, ara x hx, AddCircle.coe_zero, add_zero]
  have cEW (x : X0) (hx : x ∈ interior A) :
      wM psi x = (b : C0) - (g x : C0) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    rw [kJ, zW x (aSt bjT)]
    change (b : C0) - (f x : C0) + ((old x - g x : ℝ) : C0) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have dvm (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (b : C0) - (u : C0) ≠ (a : C0) := by
    intro h
    have huI : b - u ∈ Ioc (b + rm - p) (b + rm - p + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have haI : a ∈ Ioc (b + rm - p) (b + rm - p + p) := by constructor <;> linarith
    rw [← AddCircle.coe_sub] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc huI haI).mp h
    linarith [hu.2]
  refine ⟨psi, A, G, hA, heA, hSA, hAU, hstart, j6, nT, hnormal,
    hPL, hF, hF0, fO, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier N ↔ x ∈ R ∩ wM phi ⁻¹' {(b : C0)} := by
        change _ ↔ x ∈ R ∧ wM phi x = (b : C0)
        rw [and_iff_right hxR, zW x hxU,
          (AddCircle.gXY p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      change (x ∈ R ∧ wM psi x = (b : C0)) ↔ _
      rw [and_iff_right hxR, cEW x hx, (AddCircle.gXY p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      change (x ∈ R ∧ wM psi x = (b : C0)) ↔
        ((x ∈ R ∧ wM phi x = (b : C0)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      rw [bvl x hx]
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · ext x
    change (x ∈ R ∧ wM psi x = (a : C0)) ↔
      (x ∈ R ∧ wM phi x = (a : C0))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [cEW x hx, zW x (aSt bjT)]
      simp only [dvm _ (aUM x), dvm _ (hbound x (aSt bjT)), and_false]
    · rw [bvl x hx]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      change (x ∈ R ∧ wM psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, cEW x hx,
        (AddCircle.m88 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change (x ∈ R ∧ wM psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ wM phi x ∈ AddCircle.nV p a b) ∧ x ∉ P.acw
      rw [and_iff_left bcT, bvl x hx]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abYS
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ}
    {j : (Fin 2 → ℝ) → X} (P : uY e (wQ phi a b) j)
    (hN : IsCompact (wQ phi a b)) (he : j3 e (wQ phi a b))
    (hopen : IsOpen ((Subtype.val : wQ phi a b → X) ⁻¹' P.acw))
    {U : Set X} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, aT3 phi x = (a : C) + (f x : C))
    (hpos : ∀ x ∈ U, x ∈ interior (wQ phi a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U, x ∈ frontier (wQ phi a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H, H)) (A : Set X), IsCompact A ∧ j3 e A ∧
      P.wR ⊆ interior A ∧ A ⊆ U ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      v7 psi (a : C) = (v7 phi (a : C) \ P.acw) ∪ P.agy ∧
      v7 psi (b : C) = v7 phi (b : C) ∧
      wQ psi a b = P.vY ∧ psi ⁻¹' B = phi ⁻¹' B := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    gXW he hN ejA hA0 hU aSt hf asx
      (fun x hx => hpos x (aSt hx)) (fun x hx => hzero x (aSt hx))
      hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    gXX P hN he hopen isOpen_interior ejz cWV ho0
      (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Continuous old := continuous_const.min (continuous_const.max cWV)
  have hgc : Continuous g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : α) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier (wQ phi a b) \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X, ℝ) := ⟨fun x => g x - old x, hgc.sub hoc⟩
  have hw (i : α) : k7 (w ∘ (e i).symm) (e i).target :=
    ((hg i).add (ho i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx)
  have hwB (x : X) (hx : x ∈ frontier R) : w x = 0 := by
    apply ara
    exact fun h => disjoint_left.mp disjoint_interior_frontier
      (hUR (hAU (interior_subset h))) hx
  let psi := c5U phi w
  obtain ⟨aad, hF, hF0, fq⟩ := rns hd jw F0 w hw hwB
  have nT (x : R) (hx : (x : X) ∉ interior A) :
      aT3 psi x = aT3 phi x := by
    rw [koW, ara _ hx, AddCircle.coe_zero, add_zero]
  have hnormal (x : X) (hx : x ∈ interior A) :
      aT3 psi x = (a : C) + (g x : C) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    have hxR : x ∈ R := interior_subset (hUR (hAU (interior_subset hx)))
    rw [koW phi w ⟨x, hxR⟩, zW x (aSt bjT)]
    change (a : C) + (f x : C) + ((g x - old x : ℝ) : C) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have cMX (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (a : C) + (u : C) ≠ (b : C) := by
    intro h
    have huI : a + u ∈ Ico (a - rm) (a - rm + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have hbI : b ∈ Ico (a - rm) (a - rm + p) := by constructor <;> linarith
    rw [← AddCircle.coe_add] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico huI hbI).mp h
    linarith [hu.2]
  refine ⟨psi, A, hA, heA, hSA, hAU, aad, hF, hF0, ?_, ?_, ?_, ?_, fq⟩
  · intro x hx
    change dvb (w _, phi x) = phi x
    rw [ara _ hx, koX]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier (wQ phi a b) ↔ x ∈ v7 phi (a : C) := by
        rw [bpG]
        change _ ↔ x ∈ R ∧ aT3 phi x = (a : C)
        rw [and_iff_right hxR, zW x hxU, (AddCircle.gc6 p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      rw [bpG psi]
      change (x ∈ R ∧ aT3 psi x = (a : C)) ↔ _
      rw [and_iff_right hxR, hnormal x hx, (AddCircle.gc6 p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      rw [bpG psi, bpG phi]
      change (x ∈ R ∧ aT3 psi x = (a : C)) ↔
        ((x ∈ R ∧ aT3 phi x = (a : C)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
      by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
  · rw [bpG, bpG]
    ext x
    change (x ∈ R ∧ aT3 psi x = (b : C)) ↔
      (x ∈ R ∧ aT3 phi x = (b : C))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [hnormal x hx, zW x (aSt bjT)]
      simp only [cMX _ (aUM x), cMX _ (hbound x (aSt bjT)), and_false]
    · by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      rw [ejh]
      change (x ∈ R ∧ aT3 psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, hnormal x hx, (AddCircle.m86 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change x ∈ wQ psi a b ↔ x ∈ wQ phi a b ∧ x ∉ P.acw
      rw [and_iff_left bcT, ejh, ejh]
      change (x ∈ R ∧ aT3 psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ aT3 phi x ∈ AddCircle.nV p a b)
      by_cases hxR : x ∈ R
      · rw [nT ⟨x, hxR⟩ hx]
      · simp only [hxR, false_and]
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type} [TopologicalSpace X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
theorem bw9.aciW
    (P : bw9 st R F) (O : aqA st.Carrier) (hF : ∀ b, F b ⊆ frontier R) :
    ∃ (k : (V1 × V2) → st.Carrier) (f : C(afx.source, R)),
      e5 st.charts k afx.source ∧
      Topology.IsEmbedding (fun x : afx.source ↦ k x) ∧
      (∀ x : afx.source, (f x : X) = st.projection (k x)) ∧
      (∀ (b : Bool) (u : Q2), st.projection (k (afx.endpoint b, u)) ∈ F b) ∧
      (∀ b, ¬ (a8s f b).Nullhomotopic) ∧
      ∀ x : afx.source,
        k x ∈ frontier (st.projection ⁻¹' R) ↔
          (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  classical
  obtain ⟨T, c, hT, hc, hBT, lW⟩ := P.acBp O
  obtain ⟨H, q, hH, hHv⟩ := afx.acBi c hc
    (fun b ↦ (P.aia b).space) hBT P.parametrization lW
  let N := P.model
  have hTK : T ⊆ N.complex.space :=
    hT.trans (SimplicialComplex.zV N.boundary_le)
  obtain ⟨a, ha, hav⟩ := hH
  have haT : MapsTo a afx.source T := by
    intro x hx
    rw [← hav ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have haK : MapsTo a afx.source N.complex.space := fun x hx ↦ hTK (haT hx)
  let j : (V1 × V2) → st.Carrier := fun x ↦ N.inverse (a x)
  have hj : e5 st.charts j afx.source := by
    obtain ⟨K, hK, hKs, hKa⟩ := ha
    exact hKs ▸ N.bbs.afH K hK ⟨K, hK, rfl, hKa⟩
      (fun x hx ↦ haK (hKs.subset hx))
  have hinv : InjOn (fun z ↦ (N.inverse z : st.Carrier)) N.complex.space := by
    intro x hx y hy hxy
    have heq : N.homeomorph.symm ⟨x, hx⟩ = N.homeomorph.symm ⟨y, hy⟩ :=
      Subtype.ext ((N.aU4 ⟨x, hx⟩).symm.trans
        (hxy.trans (N.aU4 ⟨y, hy⟩)))
    exact congrArg Subtype.val (N.homeomorph.symm.injective heq)
  let : CompactSpace afx.source := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
  have bQV : Topology.IsEmbedding (fun x : afx.source ↦ j x) := by
    apply (hj.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    apply H.injective
    apply Subtype.ext
    exact (hav x).trans ((hinv (haK x.property) (haK y.property) hxy).trans (hav y).symm)
  have hjB : MapsTo j afx.source (frontier N.region) := by
    intro x hx
    apply (PoincareMT.aY.bUK N.homeomorph N.graph N.inverse
      N.bnB N.aU4 N.compact.isClosed.frontier_subset ⟨a x, haK hx⟩).mpr
    rw [← N.bM0]
    exact hT (haT hx)
  have blP (b : Bool) (u : Q2) :
      st.projection (j (afx.endpoint b, u)) =
        (N.originalProjection (P.i25 b (q b u)) : X) := by
    let x : afx.source := ⟨(afx.endpoint b, u),
      sphere_subset_closedBall (afx.aOb b), u.property⟩
    have foU : a x = (P.parametrization b (q b u) : N.sample → ℝ × V3) :=
      (hav x).symm.trans (hHv b u)
    change st.projection (N.inverse (a x)) = _
    rw [foU]
    exact congrArg st.projection (N.aU4
      ⟨P.parametrization b (q b u), SimplicialComplex.zV
        ((P.bwS b).trans N.boundary_le) (P.parametrization b (q b u)).property⟩)
  obtain ⟨k, hk, hki, hkN, _, kZ, hfix⟩ :=
    afx.q4H N.compact N.domain hj bQV hjB
  let f : C(afx.source, R) := {
    toFun := fun x ↦ ⟨st.projection (k x), N.fvz (hkN x.property)⟩
    continuous_toFun := (st.projection.continuous.comp hk.continuousOn.domRestrict).subtype_mk _ }
  have brK (b : Bool) (u : Q2) : st.projection (k (afx.endpoint b, u)) =
      (N.originalProjection (P.i25 b (q b u)) : X) := by
    rw [hfix]
    exact blP b u
  have hmark (b : Bool) (u : Q2) : st.projection (k (afx.endpoint b, u)) ∈ F b := by
    rw [brK]
    exact P.marked b (q b u)
  refine ⟨k, f, hk, hki, fun _ ↦ rfl, hmark, ?_, ?_⟩
  · intro b hn
    have wL : (a8s f b).comp ((q b).symm : C(Q2, Q2)) =
        N.originalProjection.comp (P.i25 b) := by
      apply ContinuousMap.ext
      intro u
      apply Subtype.ext
      change st.projection (k (afx.endpoint b, (q b).symm u)) = _
      rw [brK, (q b).apply_symm_apply]
      rfl
    exact P.essential b (wL ▸ hn.comp_left ((q b).symm : C(Q2, Q2)))
  · intro x
    constructor
    · intro hf
      by_contra hx
      have hxN : k x ∈ interior N.region :=
        (mem_interior_iff_notMem_frontier (hkN x.property)).mpr
          (fun h ↦ hx ((kZ x).mp h).1)
      exact hf.2 (interior_mono N.fvz hxN)
    · intro hx
      obtain ⟨b, hb⟩ := (afx.ehS _).mp hx
      have hpair : (x : V1 × V2) = (afx.endpoint b, (x : V1 × V2).2) :=
        Prod.ext hb rfl
      rw [st.bNu R]
      change st.projection (k x) ∈ frontier R
      rw [hpair]
      exact hF b (hmark b ⟨(x : V1 × V2).2, x.property.2⟩)
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable def bNn : P2 →ᴬ[ℝ] C3 :=
  (((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ P2 1).prod (ContinuousAffineMap.const ℝ P2 1)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
theorem ftU (p : P2) :
    bNn p = ((2 * p.2 + 1, 1), p.1) := rfl
theorem dIh : MapsTo bNn (aow false) iG := by
  intro p hp
  change ((-1 ≤ 2 * p.2 + 1 ∧ 2 * p.2 + 1 ≤ 1) ∧
    (1 : ℝ) ∈ Icc (-1) 1) ∧ p.1 ∈ Icc (0 : ℝ) 1
  refine ⟨⟨⟨?_, ?_⟩, by norm_num⟩, hp.1⟩ <;> linarith [hp.2.1, hp.2.2]
theorem qTJ : Function.Injective bNn := by
  intro p q hpq
  have ht := congrArg Prod.snd hpq
  have hu := congrArg (fun z : C3 ↦ z.1.1) hpq
  apply Prod.ext ht
  change 2 * p.2 + 1 = 2 * q.2 + 1 at hu
  linarith
theorem qUj :
    bNn '' aow false =
      (Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)}) ×ˢ Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨(dIh hp).1.1, rfl⟩, hp.1⟩
  · rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩
    have hy' : y = 1 := hy
    subst y
    refine ⟨(t, (x - 1) / 2), ⟨ht, ?_⟩, ?_⟩
    · change -1 ≤ (x - 1) / 2 ∧ (x - 1) / 2 ≤ 0
      constructor <;> linarith [hx.1, hx.2]
    · rw [ftU]
      congr 2
      ring
theorem acv3 :
    fF bNn (aow false) := by
  have afm := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := afm
  exact ⟨K, hK, hKs, K.wY bNn⟩
end PoincareMT.aY.dO.Annuli.cpf
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open aqa
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
local notation "T2" => (AddCircle (64 : ℝ) × AddCircle (64 : ℝ))
theorem j3.acur
    {ι : Type*} {e : ι → Qa X0 V3} {R : Set X0}
    (he : j3 e R) (hR : IsCompact R) (S : Bool → Set X0)
    (hS : ∀ b, S b ⊆ frontier R) (x : ∀ b, S b)
    (xO : ∀ b, _root_.connectedComponentIn (frontier R) (x b : X0) = S b)
    (hnt : ∀ b, Nontrivial (FundamentalGroup (S b) (x b)))
    (hinj : ∀ b, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S b, X0)) (x b))) :
    ∃ (T : ∀ b, T2 ≃ₜ S b) (v : Bool → ℝ × ℝ → X0),
      (∀ b, e5 e (v b) (aMN 64)) ∧
      (∀ b (z : Square 64), v b (z.1, z.2) = (T b (projection 64 z) : X0)) ∧
      (∀ b, v b '' aMN 64 = S b) := by
  classical
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  have u7 (b : Bool) := he.acuq hR (hS b)
    (x b) (xO b) (hnt b) (hinj b)
  choose T v hv hvalue using u7
  refine ⟨T, v, hv, hvalue, ?_⟩
  intro b
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    let z' : Square 64 := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    exact (hvalue b z').symm ▸ (T b (projection 64 z')).property
  · intro hy
    obtain ⟨z, hz⟩ := e5f (64 : ℝ) ((T b).symm ⟨y, hy⟩)
    refine ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, ?_⟩
    rw [hvalue, hz, (T b).apply_symm_apply]
end PoincareMT.aY
end
