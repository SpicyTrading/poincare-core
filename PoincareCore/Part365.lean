/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part356
import PoincareCore.Part357
import PoincareCore.Part310
import PoincareCore.Part358
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => IsCompact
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
theorem zzh
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ d : alJ M P p e,
      Nat.card d.ends.aE1 = 1 ∨
      ∃ δ : Real, 0 < δ ∧ δ ≤ d.delta ∧ δ < d.eta ∧
        ∃ (K : Set E2) (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞),
          Qb K ∧ (∀ z x, Φ 0 z x = x) ∧
          ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
          ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
          (∀ u z x, x ∉ K → Φ u z x = x) ∧
          (∀ z ∈ Icc (inner Real (M.v : E3) (g p) - δ)
              (inner Real (M.v : E3) (g p) + δ), Φ 1 z '' d.A z = d.B z) ∧
          ∃ ρ : Real, 0 < ρ ∧ ∃ U : Set E3, IsOpen U ∧
            agC ρ ⊆ e.source ∧
            (∀ x ∈ agC ρ,
              (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
            (d.flatten ∘ g ∘ e) '' agC ρ ⊆ U ∧
            ∀ u, EqOn (ayP Φ u) id U := by
  classical
  obtain ⟨ds, hm0, hm1, hm2, _, lC, _, _, aLO, hcount, bpj, aae⟩ :=
    zAu
      M hg P hP adJ hp hc e he0 hep he hei zF
  rcases hcount with hone | htwo
  · exact ⟨ds 0, Or.inl hone⟩
  have hsize (i) := (aae i).2.1
  have hcs (i : Fin 3) := (aae i).2.2
  choose a ε ha hε aby hεd hεη hsource N0 hN0 oQC Q hQ hQi amm oW
    afuy afuz afuA afuB using hcs
  have adx (i : Fin 3) := zz7 (ds i)
    (Classical.choice (bpj i)) (M.tree.bhS hg)
    (hsize i) zF (Q i) (hQi i) (hε i) (aby i) (amm i)
  choose δ C K O N V hδ hδε hδd hδη hC jtH hK hO hCO hKO hN hCN eeE
    hV mqQ qqm aiS aX7 agh lU Ψ hΨ0 hΨ hΨi drU hΨO aJy
    using adx
  have jg : (ds 2).scale = (ds 1).scale :=
    (aLO 2).2.2.2.2.2.2.2.2.2.2.2.trans (aLO 1).2.2.2.2.2.2.2.2.2.2.2.symm
  obtain ⟨εC, hεC, a8Y⟩ := zAv hg ds
    hm0 hm1 hm2 jg lC (fun i => (aLO i).1) (fun i => (aLO i).2.1)
    hP adJ (interior_subset hp) hc hunique he0 hep he hei zF htwo
  let β := min (δ 0) (min (δ 1) (δ 2))
  have hβ : 0 < β := lt_min (hδ 0) (lt_min (hδ 1) (hδ 2))
  have hβδ (i : Fin 3) : β ≤ δ i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let τ := min εC (min β ((ds 0).r ^ 2)) / 2
  have hτ : 0 < τ := half_pos (lt_min hεC (lt_min hβ (sq_pos_of_pos (ds 0).r_pos)))
  have zAw : τ < εC := (half_lt_self
    (lt_min hεC (lt_min hβ (sq_pos_of_pos (ds 0).r_pos)))).trans_le (min_le_left _ _)
  have hτβ : τ < β := by
    have := min_le_right εC (min β ((ds 0).r ^ 2))
    have := min_le_left β ((ds 0).r ^ 2)
    dsimp [τ] at hτ ⊢
    linarith
  have hτr : τ < (ds 0).r ^ 2 := by
    have := min_le_right εC (min β ((ds 0).r ^ 2))
    have := min_le_right β ((ds 0).r ^ 2)
    dsimp [τ] at hτ ⊢
    linarith
  obtain ⟨k, AC, BC, hAC, hBC, zAx, zAy, zAz, zAA, zAB, zAC, ake⟩ :=
    a8Y τ ⟨hτ, zAw.le⟩
  have hτδ : τ ≤ δ k := (hτβ.trans_le (hβδ k)).le
  have zAD : τ < (ds k).r ^ 2 := by rwa [(aLO k).2.2.1]
  have htime : -τ ∈ Icc (-(δ k)) (δ k) := ⟨by linarith, by linarith [hδ k]⟩
  have dWe : -τ ∈ Icc (-(ε k)) (ε k) :=
    ⟨by linarith [hδε k], by linarith [hε k]⟩
  have hcenter (i : Fin 2) : Q k (-τ) (aUW τ i 0) ∈
      range (AC i) ∩ range (BC i) := by
    have hta : τ < (a k) ^ 2 := by nlinarith [aby k, (ds k).r_pos]
    have hx : aUW τ i 0 ∈ agC (a k) :=
      (gNU (ha k) hτ hta i 0).mpr
        ⟨by linarith [bUy hta], (bUy hta).le⟩
    rw [amm k (-τ) _ hx (iHu hτ i 0)]
    exact ⟨zAB i, zAC i⟩
  have hclosed : closure (C k) = C k := (hC k).isClosed.closure_eq
  obtain ⟨KQ, hKQ, zAE, R, hR0, hR, hRi, bfi, _, hmatch, UQ, hUQ, mqY, qqx⟩ :=
    zAF (ds k) (Q k (-τ)) (aby k)
      hτ zAD (by
        intro x hx
        simpa only [sub_eq_add_neg] using oW k x hx (-τ) dWe)
      AC BC hAC hBC zAx zAy zAz zAA ake hcenter (C k)
      (by rw [hclosed]; exact lU k (-τ) htime)
  rw [hclosed] at mqY zAE
  let c := inner Real (M.v : E3) (g p)
  have qps (t : Real) (ht : t ∈ Icc (-(δ k)) (δ k)) :
      (ds k).A (c + t) ∩ C k = (ds k).B (c + t) ∩ C k := by
    ext x
    constructor
    · intro hx
      have hh := (agh k t ht).subset ⟨hx.1, hCN k hx.2⟩
      exact ⟨hh.1, hx.2⟩
    · intro hx
      have hh := (agh k t ht).symm.subset ⟨hx.1, hCN k hx.2⟩
      exact ⟨hh.1, hx.2⟩
  obtain ⟨L, _, hL, Φ0, oA, zAG, hΦ0, zAH, zAI, _, zAJ⟩ :=
    zAK
      (fun t => (ds k).A (c + t)) (fun t => (ds k).B (c + t)) (C k)
      (Icc (-(δ k)) (δ k)) htime
      (by simpa only [add_zero] using aX7 k) qps
      (Ψ k) R (hΨ k) (hΨi k) hR hRi
      (fun t x hx => hΨO k t x (hCO k hx))
      (fun u x hx => qqx u (mqY hx)) (K k) KQ (hK k) hKQ (drU k) bfi
      (by simpa only [add_zero] using aJy k) hR0
      (by simpa only [sub_eq_add_neg] using hmatch)
  let Φ (u z : Real) := Φ0 u (z - c)
  let W := O k ∩ UQ
  have hW : IsOpen W := (hO k).inter hUQ
  have hCW : C k ⊆ W := subset_inter (hCO k) mqY
  have hΦW (u z : Real) : EqOn (Φ u z) id W := by
    intro x hx
    change Φ0 u (z - c) x = x
    rw [oA, qqx u hx.2]
    have hinv : (Ψ k (-τ)).symm x = x := by
      apply (Ψ k (-τ)).injective
      change Ψ k (-τ) ((Ψ k (-τ)).symm x) = Ψ k (-τ) x
      rw [Diffeomorph.apply_symm_apply, hΨO k (-τ) x hx.1]
    simpa only [id_eq, hinv] using hΨO k (-τ + u * (z - c - -τ)) x hx.1
  obtain ⟨ρ, hρ, _, _, iHF, zAM, hU, zAN⟩ :=
    zAO (ds k) (hsize k) zF
      (hδ k) (C k) (V k) (mqQ k) (aiS k) W hW hCW
  refine ⟨ds k, Or.inr ⟨δ k, hδ k, hδd k, hδη k, L, Φ, hL, ?_, ?_, ?_, ?_, ?_,
    ρ, hρ, Saddle.toE2 ⁻¹' W, hU, iHF, zAM, zAN, ?_⟩⟩
  · intro z x
    exact zAG (z - c) x
  · exact hΦ0.comp (show ContDiff Real ∞
      (fun q : Real × Real × E2 => (q.1, q.2.1 - c, q.2.2)) by fun_prop)
  · exact zAH.comp (show ContDiff Real ∞
      (fun q : Real × Real × E2 => (q.1, q.2.1 - c, q.2.2)) by fun_prop)
  · intro u z x hx
    exact zAI u (z - c) x hx
  · intro z hz
    have ht : z - c ∈ Icc (-(δ k)) (δ k) := by constructor <;> linarith [hz.1, hz.2]
    simpa only [add_sub_cancel] using zAJ (z - c) ht
  · intro u y hy
    change Saddle.toE3 (Φ u (y 2) (Saddle.toE2 y)) (y 2) = y
    rw [hΦW u (y 2) hy]
    ext i
    fin_cases i <;> rfl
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
theorem ab5x
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qb (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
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
    (lW : ∀ z ∈ Q, j z ∈ R ∩ aau phi ⁻¹' {(a : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ aau phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ Qb P.vY ∧
      Qb A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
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
      (R ∩ aau psi ⁻¹' {(a : C0)}) =
        ((R ∩ aau phi ⁻¹' {(a : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ aau psi ⁻¹' {(b : C0)}) =
        (R ∩ aau phi ⁻¹' {(b : C0)}) ∧
      (R ∩ aau psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ aau phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ aau phi ⁻¹' {(a : C0)}) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let N := R ∩ aau phi ⁻¹' AddCircle.nV p a b
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have e4U (z : D) : aau phi (j z) ≠ (b : C0) := by
    intro hz
    have hzb : j z ∈ R ∩ aau phi ⁻¹' {(b : C0)} := ⟨(hjN z.property).1, hz⟩
    have avH : j z ∈ frontier N := cW.symm.subset (Or.inr (Or.inr hzb))
    have hza := lW z ((kZ z).mp avH)
    exact habq (hza.2.symm.trans hz)
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    ab5t e d hd phi jw ha hab hb
      (R := R) (by
        rw [cW]
        congr 1
        ext x
        simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff]
        tauto)
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hjN hz) (kO ⟨z, hz⟩) (e4U ⟨z, hz⟩)
  have hD : Qb (j '' D) :=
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
    ab5w hd jw F0 P hN he hopen hV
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
    change aau phi (P.map z) = (a : C0)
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
theorem abY1
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qb (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ v7 phi (b : C))
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e (wQ phi a b) j) (psi : C(H, H)) (A : Set X),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ Qb P.vY ∧
      Qb A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      v7 psi (b : C) = (v7 phi (b : C) \ P.acw) ∪ P.agy ∧
      v7 psi (a : C) = v7 phi (a : C) ∧
      wQ psi a b = P.vY ∧ psi ⁻¹' B = phi ⁻¹' B ∧
      IsOpen ((Subtype.val : wQ phi a b → X) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I, P.map z ∈ frontier (wQ phi a b) →
        P.map z ∈ v7 phi (b : C)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have habq : (a : C) ≠ (b : C) := by
    intro h
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have e4U (z : D) : aT3 phi (j z) ≠ (a : C) := by
    intro hz
    have hzR := a7n phi a b (hjN z.property)
    have hzb : j z ∈ v7 phi (a : C) := by
      rw [bpG]
      exact ⟨hzR, hz⟩
    have avH : j z ∈ frontier (wQ phi a b) := cW.symm.subset (Or.inr (Or.inl hzb))
    have hza := lW z ((kZ z).mp avH)
    rw [bpG] at hza
    exact habq (hza.2.symm.trans hz).symm
  obtain ⟨f, U, hU, hUR, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    abY2 e d hd phi jw ha hab hb cW
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hjN hz) (kO ⟨z, hz⟩) (e4U ⟨z, hz⟩)
  have hD : Qb (j '' D) :=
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
    abY0 hd jw F0 P hN he hopen hV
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
    change aT3 phi (P.map z) = (b : C)
    rw [zW _ (hPV hz).1, (hzero _ (hPV hz).1).mp aXc]
    simp
end PoincareMT.aY.acr
end
