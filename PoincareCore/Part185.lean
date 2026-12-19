/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import PoincareCore.Part180
import PoincareCore.Part179
import PoincareCore.Part181
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => FundamentalGroup
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => IsCoveringMap
local notation:max "Qi" => Continuous
local notation:max "Qk" => AddCircle
local notation:max "Ql" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
private abbrev E1 := EuclideanSpace Real (Fin 1)
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private instance : ConnectedSpace S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
private theorem zIJ
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) :
    ∃ δ : Real, 0 < δ ∧ ∀ p, h p ∈ Icc (a - δ) (b + δ) →
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0 := by
  let K := h '' {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}
  have hclosed : IsClosed K :=
    Poincare.Geometry.Manifold.nMa (hh.of_le (by simp))
  have ha : a ∈ Kᶜ := by
    rintro ⟨p, hp, hpa⟩
    exact l7 p (by rw [hpa]; exact ⟨le_rfl, hab⟩) hp
  have hb : b ∈ Kᶜ := by
    rintro ⟨p, hp, hpb⟩
    exact l7 p (by rw [hpb]; exact ⟨hab, le_rfl⟩) hp
  obtain ⟨ra, hra, zIK⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds ha)
  obtain ⟨rb, hrb, zIL⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hb)
  let δ := min ra rb / 2
  have hδ : 0 < δ := half_pos (lt_min hra hrb)
  have hδa : δ < ra := by dsimp [δ]; linarith [min_le_left ra rb]
  have hδb : δ < rb := by dsimp [δ]; linarith [min_le_right ra rb]
  refine ⟨δ, hδ, ?_⟩
  intro p hp aqb
  by_cases hpa : h p < a
  · apply zIK (show h p ∈ ball a ra by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hp.1])
    exact ⟨p, aqb, rfl⟩
  by_cases hpb : b < h p
  · apply zIL (show h p ∈ ball b rb by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hp.2])
    exact ⟨p, aqb, rfl⟩
  exact l7 p ⟨le_of_not_gt hpa, le_of_not_gt hpb⟩ aqb
private theorem zIM
    {h : S2 → Real} {a b l u : Real} (hab : a ≤ b) (hla : l < a) (hbu : b < u)
    (F : Qa (S1 × Real) S2)
    (hsource : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    {p : S2} (hp : p ∈ range (fun q : S1 => F (q, a))) :
    F '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p := by
  let B := h ⁻¹' Icc a b
  let K := F '' (univ ×ˢ Icc a b)
  have hsub : univ ×ˢ Icc a b ⊆ F.source := by
    rw [hsource]
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    exact ⟨hq, ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩⟩
  have hKcompact : Qe K :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (F.continuousOn.mono hsub)
  have a89 : IsPreconnected K :=
    (isPreconnected_univ.prod isPreconnected_Icc).image _ (F.continuousOn.mono hsub)
  have bQc : K = F.target ∩ B := by
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, hqt, rfl⟩
      refine ⟨F.map_source (hsub hqt), ?_⟩
      change h (F (q, t)) ∈ Icc a b
      rw [ju q t ⟨hla.trans_le hqt.2.1, hqt.2.2.trans_lt hbu⟩]
      exact hqt.2
    · rintro ⟨hy, hyt⟩
      have hx := F.map_target hy
      rw [hsource] at hx
      have ht : (F.symm y).2 ∈ Icc a b := by
        change h y ∈ Icc a b at hyt
        rw [← F.right_inv hy, ju _ _ hx.2] at hyt
        exact hyt
      exact ⟨F.symm y, ⟨mem_univ _, ht⟩, F.right_inv hy⟩
  have hKB : K ⊆ B := bQc ▸ inter_subset_right
  have hpK : p ∈ K := by
    obtain ⟨q, rfl⟩ := hp
    exact ⟨(q, a), ⟨mem_univ _, ⟨le_rfl, hab⟩⟩, rfl⟩
  apply Subset.antisymm (a89.subset_connectedComponentIn hpK hKB)
  have hclopen : IsClopen ((Subtype.val : B → S2) ⁻¹' K) := by
    refine ⟨hKcompact.isClosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : B → S2) ⁻¹' K = Subtype.val ⁻¹' F.target := by
      ext x
      simp only [mem_preimage, bQc, mem_inter_iff, and_iff_left_iff_imp]
      exact fun _ => x.property
    rw [heq]
    exact F.open_target.preimage continuous_subtype_val
  rw [connectedComponentIn_eq_image (hKB hpK)]
  rintro y ⟨x, hx, rfl⟩
  exact hclopen.connectedComponent_subset hpK hx
theorem zIN
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (U : Opens S2) (hreg : ∀ p ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    {a b : Real} (hab : a < b)
    {δ : Real} (hδ : 0 < δ)
    (hcompact : Qe ((U : Set S2) ∩ h ⁻¹' Icc (a - δ) (b + δ)))
    (p : S2) (hpU : p ∈ U) (hp : h p = a) :
    ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (a - δ) (b + δ) ∧
      Ql Iprod (𝓡 2) ∞ F F.source ∧
      Ql (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t) ∧
      range (fun q : S1 => F (q, a)) = connectedComponentIn (h ⁻¹' {a}) p ∧
      F '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p ∧
      F.target ⊆ U := by
  let a₀ := a - δ
  let b₀ := b + δ
  have hab₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
  obtain ⟨V, ε, Φ, hV, acR, hVU, hε, hΦ, eYj, qtW, ao2⟩ :=
    (ady 2).abj.nSt
      hh U hreg hab₀ hcompact
  have dG7 : a ∈ Icc a₀ b₀ := by dsimp [a₀, b₀]; constructor <;> linarith
  have qtY : Qe ((U : Set S2) ∩ h ⁻¹' {a}) := by
    convert hcompact.inter_right (isClosed_singleton.preimage hh.continuous) using 1
    ext x
    constructor
    · rintro ⟨hxU, hxa⟩
      exact ⟨⟨hxU, show h x ∈ Icc a₀ b₀ from hxa ▸ dG7⟩, hxa⟩
    · exact fun hx => ⟨hx.1.1, hx.2⟩
  let := ahu hh U hreg 1 a₀
  let := alx hh U hreg 1 a₀
  let := ahu hh U hreg 1 a
  let := alx hh U hreg 1 a
  let pa : akZ h U a := ⟨⟨p, hpU⟩, hp⟩
  obtain ⟨ea, hea⟩ := ao2 a dG7
  obtain ⟨d⟩ :=
    qtV hh U hreg a qtY pa
  let C := Poincare.atD E1 pa
  let k : S1 → akZ h U a := fun q => (d q : akZ h U a)
  have hk : ContMDiff (𝓡 1) (𝓡 1) ∞ k := contMDiff_subtype_val.comp d.contMDiff
  have bB0 : Function.Injective k := Subtype.val_injective.comp d.injective
  have czG (q : S1) : Function.Injective (mfderiv (𝓡 1) (𝓡 1) k q) := by
    change Function.Injective (mfderiv (𝓡 1) (𝓡 1) (Subtype.val ∘ d) q)
    rw [mfderiv_comp q ((contMDiff_subtype_val (n := ∞) (d q)).mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiable (by simp) q), a6g]
    exact (d.mfderivToContinuousLinearEquiv (by simp) q).injective
  let L : S1 → akZ h U a₀ := ea.symm ∘ k
  have hL : ContMDiff (𝓡 1) (𝓡 1) ∞ L := ea.symm.contMDiff.comp hk
  have c3W : Function.Injective L := ea.symm.injective.comp bB0
  have d5S (q : S1) : Function.Injective (mfderiv (𝓡 1) (𝓡 1) L q) := by
    rw [show L = ea.symm ∘ k from rfl,
      mfderiv_comp q (ea.symm.contMDiff.mdifferentiable (by simp) (k q))
        (hk.mdifferentiable (by simp) q)]
    exact (ea.symm.mfderivToContinuousLinearEquiv (by simp) (k q)).injective.comp (czG q)
  let j : S1 → S2 := aai h U a₀ ∘ L
  have hj : ContMDiff (𝓡 1) (𝓡 2) ∞ j :=
    (aTb hh U hreg 1 a₀).comp hL
  have hjV (q : S1) : j q ∈ V := acR ⟨(L q).val.property, (L q).property⟩
  let G : S1 × Real → S2 := fun z => Φ (z.2 - a₀, j z.1)
  let s : Set (S1 × Real) := univ ×ˢ Ioo a₀ b₀
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hG : Ql Iprod (𝓡 2) ∞ G s := by
    apply hΦ.comp
      ((contMDiff_snd.sub contMDiff_const).prodMk
        (hj.comp contMDiff_fst)).contMDiffOn
    intro z hz
    exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, hjV z.1⟩
  have ju (z : S1 × Real) (hz : z ∈ s) : h (G z) = z.2 := by
    obtain ⟨et, het⟩ := ao2 z.2 (Ioo_subset_Icc_self hz.2)
    rw [show G z = aai h U z.2 (et (L z.1)) from (het _).symm]
    exact (et (L z.1)).property
  have bqU : InjOn G s := by
    intro z hz w hw heq
    have ht : z.2 = w.2 := by
      have := congrArg h heq
      rwa [ju z hz, ju w hw] at this
    obtain ⟨et, het⟩ := ao2 z.2 (Ioo_subset_Icc_self hz.2)
    have hq : z.1 = w.1 := by
      apply c3W
      apply et.injective
      apply (bHy h U z.2).injective
      change aai h U z.2 (et (L z.1)) = aai h U z.2 (et (L w.1))
      rw [het, het]
      simpa only [G, j, Function.comp_apply, ht] using heq
    exact Prod.ext hq ht
  have sO (z : S1 × Real) (hz : z ∈ s) :
      Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun q => G (q, z.2)) z.1) := by
    let := ahu hh U hreg 1 z.2
    let := alx hh U hreg 1 z.2
    obtain ⟨et, het⟩ := ao2 z.2 (Ioo_subset_Icc_self hz.2)
    have heq : (fun q => G (q, z.2)) = aai h U z.2 ∘ et ∘ L := by
      funext q
      exact (het (L q)).symm
    rw [heq, mfderiv_comp z.1
      ((aTb hh U hreg 1 z.2).mdifferentiable (by simp) _)
      ((et.contMDiff.comp hL).mdifferentiable (by simp) _),
      mfderiv_comp z.1 (et.contMDiff.mdifferentiable (by simp) _)
        (hL.mdifferentiable (by simp) _)]
    exact (eGW hh U hreg 1 z.2 _).comp
      ((et.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (d5S _))
  obtain ⟨F, hFs, hFG, hF, auc⟩ :=
    mtv hs hG bqU
      (mtw hh hs hG 0
        (fun z hz => by simpa only [zero_add] using ju z hz) sO)
  have bph (q : S1) (t : Real) (ht : t ∈ Ioo a₀ b₀) : h (F (q, t)) = t := by
    rw [hFG]
    exact ju (q, t) ⟨mem_univ _, ht⟩
  have hcenter : range (fun q : S1 => F (q, a)) = connectedComponentIn (h ⁻¹' {a}) p := by
    have agO (q : S1) : F (q, a) = aai h U a (k q) := by
      rw [hFG]
      change Φ (a - a₀, aai h U a₀ (ea.symm (k q))) = _
      rw [← hea, ea.apply_symm_apply]
    simp_rw [agO]
    change range (fun q => aai h U a (k q)) =
      connectedComponentIn (h ⁻¹' {a}) (aai h U a pa)
    rw [← zIF U a qtY pa]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨k q, (d q).property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq⟩ := d.surjective ⟨y, hy⟩
      exact ⟨q, congrArg (fun z : C => aai h U a z.val) hq⟩
  refine ⟨δ, hδ, F, hFs, hF, auc, bph, hcenter, ?_, ?_⟩
  · apply zIM hab.le (by dsimp [a₀]; linarith)
      (by dsimp [b₀]; linarith) F hFs bph
    rw [hcenter]
    exact mem_connectedComponentIn hp
  · intro y hy
    have hx := F.map_target hy
    rw [hFs] at hx
    have ht : (F.symm y).2 - a₀ ∈ Ioo (-ε) (b₀ - a₀ + ε) := by
      constructor <;> linarith [hx.2.1, hx.2.2]
    have hGU := (qtW _ (hjV (F.symm y).1)).1 _ ht
    change G (F.symm y) ∈ U at hGU
    rw [← hFG, F.right_inv hy] at hGU
    exact hGU
theorem iIH
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a < b)
    (l7 : ∀ p : S2, h p ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (p : S2) (hp : h p = a) :
    ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (a - δ) (b + δ) ∧
      Ql Iprod (𝓡 2) ∞ F F.source ∧
      Ql (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t) ∧
      range (fun q : S1 => F (q, a)) = connectedComponentIn (h ⁻¹' {a}) p ∧
      F '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p := by
  obtain ⟨δ, hδ, zIO⟩ := zIJ hh hab.le l7
  obtain ⟨U, _, _, hcompact, kL, hreg, _⟩ :=
    f2X hh
      (show a - δ ≤ b + δ by linarith) zIO
  have hpU : p ∈ U := inter_eq_right.mp (kL a ⟨by linarith, by linarith⟩) hp
  obtain ⟨ε, hε, F, hFs, hF, hFi, ju, hcenter, sW, _⟩ :=
    zIN hh U hreg hab hδ hcompact p hpU hp
  exact ⟨ε, hε, F, hFs, hF, hFi, ju, hcenter, sW⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
theorem qp3
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A 1 '' closedBall 0 1 ⊆ A 0 '' ball 0 1)
    (hB : B 1 '' closedBall 0 1 ⊆ B 0 '' ball 0 1)
    {r t w a ρ : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hρ : 0 < ρ) (hρa : ρ < a) (haw : a < w) (hwr : w ≤ aFW r t)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1))
    (eYn : ∀ x ∈ aiU r,
      x ∈ (A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (d2z : ∀ x ∈ aiU r,
      x ∈ (B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    let P := (fun z : Real × Real =>
      bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
        (Icc (-a) a ×ˢ Icc 0 1)
    ρ < r ∧ ∃ K : Set E2, IsCompact K ∧ Disjoint K P ∧
      Disjoint K (agC ρ) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        (∀ i, Φ 1 '' (A i '' sphere 0 1) = B i '' sphere 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧ P ⊆ U ∧ agC ρ ⊆ U ∧
          ∀ u, EqOn (Φ u) id U := by
  have ha : 0 < a := hρ.trans hρa
  obtain ⟨K, hK, hKP, Φ, hΦ0, hΦs, hΦi, bJO, f28, _, V, hV, hPV, hΦV⟩ :=
    Nested.zy1
      A B hA hB hr ht htr ha haw hwr u6 eYn d2z
  let P := (fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
    (Icc (-a) a ×ˢ Icc 0 1)
  let W := V ∩ Kᶜ
  have hW : IsOpen W := hV.inter hK.isClosed.isOpen_compl
  have hPW : P ⊆ W := fun x hx => ⟨hPV hx, fun hk => disjoint_left.mp hKP hk hx⟩
  have har : t + a ^ 2 < r ^ 2 := by
    have hlt := haw.trans_le hwr
    have hs := f3l htr.le
    have hp := bUy htr
    nlinarith
  obtain ⟨J, _, h4O, mrJ, H, auH, iHO, f3m⟩ :=
    qrw hr ht hρ hρa har W hW hPW
  have hHP (x : E2) (hx : x ∈ P) : H x = x := by
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hx
    apply iHO
    change |(2 * u - 1) * Real.sqrt (t + s ^ 2)| ≤ Real.sqrt (t + s ^ 2)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hu' : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa using mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)
  have bs7 (D : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
      (oW : ∀ x ∈ aiU r,
        x ∈ (D 0 '' sphere (0 : E2) 1) ∪ (D 1 '' sphere (0 : E2) 1) →
        -(x 0)^2 + (x 1)^2 = -t) (i : Fin 2) :
      H '' (D i '' closedBall 0 1) = D i '' closedBall 0 1 := by
    have hfix : ∀ x ∈ D i '' sphere (0 : E2) 1, H x = x := by
      intro x hx
      apply auH
      intro hxJ
      apply disjoint_left.mp mrJ hxJ
      apply oW x (h4O hxJ)
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    have ciq : ((D i).trans H).toHomeomorph '' sphere (0 : E2) 1 =
        (D i).toHomeomorph '' sphere (0 : E2) 1 := by
      change (H ∘ D i) '' sphere (0 : E2) 1 = D i '' sphere 0 1
      rw [image_comp]
      exact (image_congr hfix).trans (image_id _)
    have hdim : 1 < Module.rank Real E2 := by
      rw [← Module.finrank_eq_rank]
      norm_num
    have h := ((D i).trans H).toHomeomorph.eX9
      (D i).toHomeomorph hdim ciq
    change (H ∘ D i) '' closedBall (0 : E2) 1 = D i '' closedBall 0 1 at h
    simpa only [image_comp] using h
  have hHA := bs7 A eYn
  have hHB := bs7 B d2z
  have f3n (i : Fin 2) : H.symm '' (B i '' closedBall 0 1) = B i '' closedBall 0 1 := by
    calc
      H.symm '' (B i '' closedBall 0 1) = H.symm '' (H '' (B i '' closedBall 0 1)) :=
        congrArg (image H.symm) (hHB i).symm
      _ = B i '' closedBall 0 1 := H.toEquiv.symm_image_image _
  let Ψ (u : Real) := (H.trans (Φ u)).trans H.symm
  let L := H.symm '' K
  have hL : IsCompact L := hK.image H.symm.continuous
  have cvR (u : Real) (x : E2) (hx : x ∉ L) : Ψ u x = x := by
    have hHx : H x ∉ K := fun hh => hx ⟨H x, hh, H.symm_apply_apply x⟩
    change H.symm (Φ u (H x)) = x
    rw [bJO u _ hHx, H.symm_apply_apply]
  have hLP : Disjoint L P := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have he : y = H.symm y := (H.apply_symm_apply y).symm.trans (hHP _ hx)
    exact disjoint_left.mp hKP hy (he.symm ▸ hx)
  have bOR : Disjoint L (agC ρ) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have hh := (f3m (mem_image_of_mem H hx)).2
    rw [H.apply_symm_apply] at hh
    exact hh hy
  have hmatch (i : Fin 2) : Ψ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1 := by
    change (H.symm ∘ Φ 1 ∘ H) '' (A i '' closedBall 0 1) = _
    rw [image_comp, image_comp, hHA i, f28 i, f3n i]
  have hρr : ρ < r := hρa.trans ((haw.trans_le hwr).trans (gNW hr ht htr))
  refine ⟨hρr, L, hL, hLP, bOR, Ψ, ?_, ?_, ?_, cvR, hmatch, ?_,
    H ⁻¹' W, hW.preimage H.continuous, ?_, ?_, ?_⟩
  · intro x
    change H.symm (Φ 0 (H x)) = x
    rw [hΦ0, H.symm_apply_apply]
  · exact H.symm.contDiff.comp (hΦs.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · exact H.symm.contDiff.comp (hΦi.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · intro i
    have hf (D : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) :
        frontier (D '' closedBall 0 1) = D '' sphere 0 1 := by
      have h := D.toHomeomorph.image_frontier (closedBall (0 : E2) 1)
      rw [frontier_closedBall _ one_ne_zero] at h
      exact h.symm
    rw [← hf, ← hf, ← hmatch i]
    exact (Ψ 1).toHomeomorph.image_frontier _
  · intro x hx
    change H x ∈ W
    rw [hHP x hx]
    exact hPW hx
  · intro x hx
    exact f3m (mem_image_of_mem H hx)
  · intro u x hx
    change H.symm (Φ u (H x)) = x
    rw [hΦV u hx.1, id_eq, H.symm_apply_apply]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] {T : azB E}
theorem dZQ.iWF (P : dZQ T)
    (p : (T.marked 2).vertices)
    (ah0 : (p : E) ∈ (T.marked 1).space) :
    Nonempty (reB P p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let A := T.aCI {(p : E)} ∩ (T.marked 1).space
  let F := (T.aiQ p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.aiQ p).link p).space
  obtain ⟨a, ha, hA, hf, hzero, ajO⟩ := T.iWC p ah0
  have haA (i : Bool) : a i ∈ A := by
    apply hA.1
    cases i <;> simp
  have haQ (i : Bool) : a i ∈ Q := by
    apply (ajO.symm.subset ?_).1
    cases i <;> simp
  have bOz (i : Bool) : ∃ s : Finset (E),
      s ∈ (T.marked 2).faces ∧ s ∈ (T.marked 1).faces ∧
      (p : E) ∈ s ∧ s.card = 2 ∧ s.centroid ℝ id = a i :=
    (T.fwR p ah0 (a i)).mp
      ⟨haA i, (haQ i).2⟩
  choose s hsD hsF hps hsc hsa using bOz
  have bjQ (i : Bool) : 2 ≤ (s i).card := by rw [hsc i]
  have bEj (i : Bool) : a i ∈ T.aCI (s i) := by
    rw [← hsa i]
    have hxD : (s i).centroid ℝ id ∈ (T.marked 2).space :=
      (T.marked 2).convexHull_subset_space (hsD i)
        ((s i).centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces (hsD i)))
    exact ⟨⟨(T.ambient.m6 (s i)).vertices_subset_space
      (T.ambient.blJ (T.arG 2 (hsD i))),
      T.eD1 hxD⟩, hxD⟩
  let fiber : Bool → ℝ → (E) := fun i t => P.map (s i) (a i, t)
  have hI := aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have aiS (i : Bool) : fF (fiber i) I := by
    let f : ℝ →ᴬ[ℝ] (E) × ℝ :=
      (ContinuousAffineMap.const ℝ ℝ (a i)).prod (ContinuousAffineMap.id ℝ ℝ)
    have m1g : fF f I := ⟨K, hK, hKI, K.wY f⟩
    exact (P.afd (s i) (hsD i) (bjQ i)).comp m1g
      (fun _ ht => ⟨bEj i, ht⟩)
  have hfi (i : Bool) : InjOn (fiber i) I := by
    intro x hx y hy he
    exact congrArg Prod.snd
      (P.injective (s i) (hsD i) (bjQ i) ⟨bEj i, hx⟩ ⟨bEj i, hy⟩ he)
  have hfa (i : Bool) : fiber i 0 = a i :=
    P.central (s i) (hsD i) (bjQ i) (a i) (bEj i)
  have aNM (i : Bool) : fiber i '' I = T.ad3 (s i) ∩ (T.marked 1).space := by
    change (fun t => P.map (s i) (a i, t)) '' I = _
    rw [← hsa i]
    exact P.bM0 (s i) (hsD i) (hsc i) (hsF i)
  have hfQ (i : Bool) : fiber i '' I ⊆ Q := by
    intro x hx
    have hxR := (aNM i).subset hx
    have dtq := T.e3W p (hsD i) (hsc i) (hps i) hxR.1.1
    have hxN : x ∈ (T.aiQ p).space :=
      SimplicialComplex.zV
        (show (T.aiQ p).link p ≤ T.aiQ p from fun _ ht => ht.1) dtq
    exact ⟨⟨hxN, hxR.2⟩, dtq⟩
  have hdis : Disjoint (fiber false '' I) (fiber true '' I) := by
    apply disjoint_left.mpr
    rintro y ⟨t, ht, hty⟩ ⟨u, hu, huy⟩
    have hy0 : y ∈ T.ad3 (s false) :=
      (P.image_eq _ (hsD false) (bjQ false)).subset
        ⟨(a false, t), ⟨bEj false, ht⟩, hty⟩
    have hy1 : y ∈ T.ad3 (s true) :=
      (P.image_eq _ (hsD true) (bjQ true)).subset
        ⟨(a true, u), ⟨bEj true, hu⟩, huy⟩
    obtain ⟨x, hx, hxy⟩ :=
      (P.cEu _ (hsD false) (bjQ false) _ (hsD true) (bjQ true)).symm.subset
        ⟨hy0, hy1⟩
    have hx0 : x = (a false, t) :=
      P.injective _ (hsD false) (bjQ false) ⟨hx.1.1, hx.2⟩ ⟨bEj false, ht⟩
        (hxy.trans hty.symm)
    have hx1 : x = (a true, u) :=
      P.injective _ (hsD true) (bjQ true) ⟨hx.1.2, hx.2⟩ ⟨bEj true, hu⟩
        ((P.agrees _ (hsD false) (bjQ false) _ (hsD true) (bjQ true) x hx).symm.trans
          (hxy.trans huy.symm))
    exact ha (congrArg Prod.fst (hx0.symm.trans hx1))
  have hfpos (i : Bool) (t : ℝ) (ht : t ∈ I) :
      0 ≤ T.height p (fiber i t) ↔ 0 ≤ t :=
    P.positive _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  have hfneg (i : Bool) (t : ℝ) (ht : t ∈ I) :
      T.height p (fiber i t) ≤ 0 ↔ t ≤ 0 :=
    P.negative _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  obtain ⟨H, hH, hH0, hHF, hHQ, hHP, hHM⟩ :=
    PoincareMT.aY.afP.gWy a
      (T.iWA p ah0) hA ha (T.height p) hf hzero ajO
      fiber aiS hfi hfa hfQ hdis hfpos hfneg
  obtain ⟨g, hg, hgH⟩ := hH
  have bVa (x : E) (hx : x ∈ A) :
      x ∈ ((T.aiQ p).link p).space ↔ x ∈ ({a false, a true} : Set (E)) := by
    have hz := hzero.symm.subset hx
    constructor
    · exact fun hl => ajO.subset ⟨⟨hz.1, hl⟩, hz.2⟩
    · exact fun he => (ajO.symm.subset he).1.2
  refine ⟨{
    map := g
    afd := hg
    injective := ?_
    image_eq := ?_
    central := ?_
    rim := ?_
    positive := ?_
    negative := ?_
    dYB := ?_ }⟩
  · intro x hx y hy he
    have heH : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hgH ⟨x, hx⟩).trans (he.trans (hgH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective heH)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hgH ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hgH, H.apply_symm_apply]
  · intro x hx
    exact (hgH ⟨(x, 0), hx, by norm_num⟩).symm.trans (hH0 ⟨x, hx⟩)
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    have hmem : (H ⟨x, hx⟩ : E) ∈ ((T.aiQ p).link p).space ↔
        (H ⟨x, hx⟩ : E) ∈ Q :=
      (and_iff_right (H ⟨x, hx⟩).property).symm
    exact hmem.trans ((hHQ ⟨x, hx⟩).trans (or_congr (bVa x.1 hx.1).symm Iff.rfl))
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHP ⟨x, hx⟩
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHM ⟨x, hx⟩
  · intro t htD htF hpt htc v hv
    have j6 := (T.fwR p ah0
      (t.centroid ℝ id)).mpr ⟨t, htD, htF, hpt, htc, rfl⟩
    have he := (bVa _ j6.1).mp j6.2
    have aas (i : Bool) (hi : t.centroid ℝ id = a i) :
        g (t.centroid ℝ id, v) = P.map t (t.centroid ℝ id, v) := by
      have hts : t = s i := by
        have h : (⟨t, T.arG 2 htD⟩ : T.ambient.faces) =
            ⟨s i, T.arG 2 (hsD i)⟩ := T.ambient.aGt
          (show (t.centroid ℝ id) = (s i).centroid ℝ id from hi.trans (hsa i).symm)
        exact congrArg Subtype.val h
      rw [hi, ← hgH ⟨(a i, v), haA i, hv⟩]
      exact (hHF i ⟨v, hv⟩).trans (by change P.map (s i) _ = P.map t _; rw [hts])
    rcases he with he | he
    · exact aas false he
    · exact aas true he
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abBq
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [Nonempty X]
    {e : ι → Qa X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (f : E → X) (hfY : MapsTo f K.space Y)
    (B : K.vertices → Qa X V3)
    (lV : ∀ v i, (e i).symm.trans (B v) ∈ jz V3)
    (hsource : ∀ v : K.vertices, MapsTo f (K.jZ v).space (B v).source)
    (jU : ∀ v : K.vertices, (K.jZ v).n9 (B v ∘ f)) :
    ∃ (a b : {s : K.faces // s.val.card = 2} → K.vertices)
      (v : {s : K.faces // s.val.card = 3} → K.vertices)
      (W : {s : K.faces // s.val.card = 3} → Set V3)
      (T : SimplicialComplex ℝ E) (G : C(I × T.space, X))
      (g : E → X) (p : K.vertices → C(I, X)),
      (∀ k, (a k : E) ≠ b k) ∧
      (∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val) ∧
      (∀ s, (v s : E) ∈ s.val.val) ∧
      (∀ s, IsOpen (W s) ∧ Convex ℝ (W s) ∧ W s ⊆ (B (v s)).target ∧
        MapsTo (B (v s)).symm (W s) Y ∧
        MapsTo (B (v s) ∘ f) (convexHull ℝ (s.val.val : Set E)) (W s)) ∧
      T.faces.Finite ∧ T ≤ K ∧ T.space = ⋃ k, segment ℝ (a k : E) (b k : E) ∧
      (∀ v, p v 0 = f v) ∧ (∀ v t, p v t ∈ Y) ∧
      (∀ v : K.vertices, f v ∉ F → ∀ t, p v t = f v) ∧
      (∀ v (t : I), 0 < (t : ℝ) → p v t ∉ F) ∧
      (∀ z, G z ∈ Y) ∧
      (∀ k (t r : I) (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T.space),
        G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (B (a k)).source ∧
        B (a k) (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) =
          AffineMap.lineMap (B (a k) (p (a k) t)) (B (a k) (p (b k) t)) (r : ℝ)) ∧
      (∀ s k, k.val.val ⊆ s.val.val → ∀ (t r : I)
        (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T.space),
        G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (B (v s)).source ∧
        B (v s) (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) ∈ W s) ∧
      (∀ k (t : I) (ha : (a k : E) ∈ T.space) (hb : (b k : E) ∈ T.space),
        G (t, ⟨a k, ha⟩) = p (a k) t ∧ G (t, ⟨b k, hb⟩) = p (b k) t) ∧
      (∀ x : T.space, G (0, x) = f x) ∧
      (∀ x : T.space, G (1, x) = g x) ∧ e5 e g T.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨a, b, hab, hpair, hinj⟩ := K.abBr
  have alO (k : {s : K.faces // s.val.card = 2}) :
      {(a k : E), (b k : E)} ∈ K.faces := (hpair k).symm ▸ k.val.property
  choose w hw using fun s : {s : K.faces // s.val.card = 3} =>
    K.nonempty_of_mem_faces s.val.property
  have hwK (s : {s : K.faces // s.val.card = 3}) : w s ∈ K.vertices :=
    K.down_closed s.val.property (Finset.singleton_subset_iff.mpr (hw s))
      (Finset.singleton_nonempty _)
  let v : {s : K.faces // s.val.card = 3} → K.vertices := fun s => ⟨w s, hwK s⟩
  have ab8 (s : {s : K.faces // s.val.card = 3}) :
      s.val.val ∈ (K.jZ (v s)).faces := by
    refine ⟨s.val.property, ?_⟩
    change insert (w s) s.val.val ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (hw s)] using s.val.property
  obtain ⟨W, U, hW, hU, hinc⟩ :=
    OpenPartialHomeomorph.abBs K f hY hfY
      (fun s : {s : K.faces // s.val.card = 3} => s.val) (fun s => B (v s))
      (fun s _ hx => hsource (v s) (convexHull_subset_space (ab8 s) hx))
      (fun s => jU (v s) _ (ab8 s))
      (fun k => (a k : E)) (fun k => (b k : E)) alO
  have bO9 (k : {s : K.faces // s.val.card = 2}) :
      MapsTo f (segment ℝ (a k : E) (b k : E)) (B (a k)).source := by
    have hs : {(a k : E), (b k : E)} ∈ (K.jZ (a k)).faces := by
      refine ⟨alO k, ?_⟩
      simpa only [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] using alO k
    intro x hx
    apply hsource (a k) (convexHull_subset_space hs ?_)
    simpa only [Finset.coe_pair, convexHull_pair] using hx
  let U' := fun k => U k ∩ (B (a k)).source
  obtain ⟨T, G, g, p, hT, hTK, hTS, hp0, hpY, bM6, c5L,
    hGY, oA, j6, hG0, hG1, abw⟩ :=
    hN.abBt hY j8 K f hfY a b hab alO hinj
      (fun k => B (a k)) (fun k => lV (a k))
      (fun k => hsource (a k)) (fun k => jU (a k)) U'
      (fun k => (hU k).1.inter (B (a k)).open_source)
      (fun k => inter_subset_left.trans (hU k).2.1)
      (fun k _ hx => ⟨(hU k).2.2 hx, bO9 k hx⟩)
  refine ⟨a, b, v, W, T, G, g, p, hab, hpair, hw, hW, hT, hTK, hTS,
    hp0, hpY, bM6, c5L, hGY,
    fun k t r hx => ⟨(oA k t r hx).1.2, (oA k t r hx).2⟩,
    ?_, j6, hG0, hG1, abw⟩
  intro s k hks t r hx
  exact hinc k s ((hpair k).symm ▸ hks) (oA k t r hx).1.1
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCz
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : OpenPartialHomeomorph X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y)))
    (c : A.lJ.pZ.ConnectedComponent)
    {R C F T : Set X} (HC : (A.abX c).space ≃ₜ T)
    (hHC : ∀ z, (HC z : X) = g z)
    (hTF : T ⊆ F) (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    let J := A.abX c
    ∃ (number : J.vertices ↪ ℕ)
      (sigma : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
      ∀ (t u : Triangle J.lJ.toPreAbstractSimplicialComplex), t ≠ u →
        ∀ s : Edge J.lJ.toPreAbstractSimplicialComplex,
          s.val ⊆ t.val → s.val ⊆ u.val →
          (sigma t + aqM number t.val s.val) +
            (sigma u + aqM number u.val s.val) = 1 := by
  let J := A.abX c
  have hJK : J ≤ K := (A.aqj c).trans hAK
  have hJ : J.faces.Finite := hA.subset (A.aqj c)
  have abCH : MapsTo g J.space (frontier N) :=
    fun _ hz => cW (Geometry.SimplicialComplex.zV (A.aqj c) hz)
  have ae0 := abCd
    e hcover lV A hA c HC hTF hFU hloops
  obtain ⟨hq, label, apo⟩ := ae0
  let charts := {H : OpenPartialHomeomorph X V3 |
    ∀ i, (e i).symm.trans H ∈ jz V3}
  let restrict (H : charts) : C({z : J.space | g z ∈ H.val.source},
      {z : J.space | (HC z : X) ∈ H.val.source}) :=
    ⟨fun z => ⟨z.val, by
      change (HC z.val : X) ∈ H.val.source
      rw [hHC]
      exact z.property⟩,
      continuous_subtype_val.subtype_mk
        (fun z => by
          change (HC z.val : X) ∈ H.val.source
          rw [hHC]
          exact z.property)⟩
  let labels (H : charts) := LocallyConstant.comap (restrict H) (label H)
  apply fvq e K J hJK hJ g N hgi abCH ac6
    hq labels
  intro H D z hH hD
  have hH' : (HC z : X) ∈ H.val.source := (hHC z).symm ▸ hH
  have hD' : (HC z : X) ∈ D.val.source := (hHC z).symm ▸ hD
  have h := apo H D z hH' hD'
  dsimp only [labels, LocallyConstant.coe_comap_apply, restrict, ContinuousMap.coe_mk]
  have hs : (⟨g z, hH, hD⟩ : (H.val.source ∩ D.val.source : Set X)) =
      ⟨HC z, hH', hD'⟩ := Subtype.ext (hHC z).symm
  have hsign := congrArg (a8o (fun H : charts => H.val) hq H D) hs
  rw [hsign]
  exact h
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem Stage.abe4
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3} {S : SimplicialComplex ℝ A}
    {f : A → M} {r : M → ℝ} {C R : Set M}
    (s : Stage e S f r C) (hS : S.space = afx.source)
    (period : Circle ≃ₜ sphere (0 : V2) 1) (H : Ann ≃ₜ S.space)
    (hHi : H.symm.f8)
    (hHv : ∀ b z, (H (ab3 b z) : A) = (afx.endpoint b, (period z : V2)))
    (hHb : ∀ x : Ann, (H x : A) ∈ Rim ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (p : P2 → s.Carrier) (hp : e5 s.charts p Ann)
    (hpi : IsEmbedding (fun x : Ann ↦ p x))
    (hpR : MapsTo p Ann (s.projection ⁻¹' R))
    (ah0 : ∀ x ∈ Ann, p x ∈ frontier (s.projection ⁻¹' R) ↔
      depth 8 x = -1 ∨ depth 8 x = 1)
    (oL : ∀ b z, p (ab3 b z) = s.aRB hS b (period z)) :
    ∃ g : A → s.Carrier, e5 s.charts g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧ MapsTo g S.space (s.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, g x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : sphere (0 : V2) 1),
        g (afx.endpoint b, u) = s.aRB hS b u := by
  obtain ⟨F, hF, hFv⟩ := hHi
  let g := p ∘ F
  have hval (x : S.space) : g x = p (H.symm x) := congrArg p (hFv x).symm
  have hmap : MapsTo F S.space Ann := by
    intro x hx
    rw [← hFv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  obtain ⟨K, hK, hKS, q7⟩ := hF
  have hg : e5 s.charts g S.space := by
    have hh := hp.afH K hK ⟨K, hK, rfl, q7⟩
      (fun x hx ↦ hmap (hKS.subset hx))
    simpa only [hKS] using hh
  have hgi : IsEmbedding (fun x : S.space ↦ g x) := by
    have hh := hpi.comp H.symm.isEmbedding
    convert hh using 1
    funext x
    exact hval x
  refine ⟨g, hg, hgi, fun x hx ↦ hpR (hmap hx), ?_, ?_⟩
  · intro x hx
    rw [hval ⟨x, hx⟩, ah0 _ (H.symm ⟨x, hx⟩).property, ← hHb,
      H.apply_symm_apply]
  · intro b u
    let z := period.symm u
    have hx : (afx.endpoint b, (u : V2)) ∈ S.space :=
      hS.symm ▸ ⟨sphere_subset_closedBall (aOb b), u.property⟩
    have hpoint : H.symm ⟨(afx.endpoint b, (u : V2)), hx⟩ = ab3 b z := by
      apply H.injective
      apply Subtype.ext
      rw [H.apply_symm_apply, hHv]
      exact Prod.ext rfl (congrArg Subtype.val (period.apply_symm_apply u)).symm
    rw [hval ⟨_, hx⟩, hpoint, oL]
    exact congrArg (s.aRB hS b) (period.apply_symm_apply u)
end Geometry.aaU
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem q7A
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (hemb : IsEmbedding (fun z : K.space ↦ f z))
    (G : Qa X V3)
    (lV : ∀ i, (e i).symm.trans G ∈ jz V3)
    (z : K.space) (hzG : f z ∈ G.source)
    (q : Qa K.space V2) (hzq : z ∈ q.source)
    (akv : k7 (fun u ↦ (q.symm u : E)) q.target)
    {U : Set X} (hU : IsOpen U) (f9W : f z ∈ U) :
    ∃ H : Qa X C3,
      f z ∈ H.source ∧ H.source ⊆ U ∩ G.source ∧
      H.target = interior (alF.box 1) ∧ H (f z) = 0 ∧
      (∀ x ∈ H.source, x ∈ f '' K.space ↔ (H x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
  obtain ⟨N, W, hN, hNK, hW, hzW, hWN, hNG, aae⟩ :=
    hf.eBY K hK G lV z hzG
  let A := q.target ∩ q.symm ⁻¹' W
  have hA : IsOpen A := q.isOpen_inter_preimage_symm hW
  have hqzA : q z ∈ A := ⟨q.map_source hzq, by
    change q.symm (q z) ∈ W
    rw [q.left_inv hzq]
    exact hzW⟩
  obtain ⟨L, hL, hzL, hLA⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton hA (singleton_subset_iff.mpr hqzA)
  have q7B : q z ∈ interior L.space := hzL (mem_singleton _)
  let lift : V2 → E := fun u ↦ q.symm u
  have hLN : MapsTo lift L.space N.space :=
    fun u hu ↦ hWN ⟨q.symm u, (hLA hu).2, rfl⟩
  have dVI : L.space ⊆ q.target := fun _ hu ↦ (hLA hu).1
  have hPL : fF ((G ∘ f) ∘ lift) L.space :=
    aae.comp (akv.afb L hL dVI) hLN
  have hinj : InjOn ((G ∘ f) ∘ lift) L.space := by
    intro u hu v hv huv
    have hfuv : f (lift u) = f (lift v) := G.injOn (hNG (hLN hu)) (hNG (hLN hv)) huv
    have hq : q.symm u = q.symm v := hemb.injective hfuv
    exact q.symm.injOn (dVI hu) (dVI hv) hq
  let P := lift '' L.space
  have hPK : P ⊆ K.space := by
    rintro _ ⟨u, _, rfl⟩
    exact (q.symm u).property
  have hPG : MapsTo f P G.source := by
    rintro _ ⟨u, hu, rfl⟩
    exact hNG (hLN hu)
  let W' := q.source ∩ q ⁻¹' interior L.space
  have hW' : IsOpen W' := q.isOpen_inter_preimage isOpen_interior
  have mWW : z ∈ W' := ⟨hzq, q7B⟩
  have mWX : Subtype.val '' W' ⊆ P := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨q v, interior_subset hv.2, congrArg Subtype.val (q.left_inv hv.1)⟩
  obtain ⟨O, hO, hzO, hOt, kL⟩ :=
    hemb.kke G hPK hPG z W' hW' mWW mWX
  let V := O ∩ G '' (U ∩ G.source)
  let T := G '' (f '' K.space ∩ G.source)
  have hV : IsOpen V := hO.inter
    (G.isOpen_image_of_subset_source (hU.inter G.open_source) inter_subset_right)
  have hzV : G (f z) ∈ V := ⟨hzO, ⟨f z, ⟨f9W, hzG⟩, rfl⟩⟩
  have hVt : V ⊆ G.target := fun _ hx ↦ hOt hx.1
  have q7C : lift (q z) = (z : E) := congrArg Subtype.val (q.left_inv hzq)
  have mWY : T ∩ V = (((G ∘ f) ∘ lift) '' L.space) ∩ V := by
    have b4q : T ∩ O = (((G ∘ f) ∘ lift) '' L.space) ∩ O := by
      simpa only [T, P, image_image, Function.comp_def] using kL
    ext x
    exact ⟨fun hx ↦ ⟨(b4q.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩,
      fun hx ↦ ⟨(b4q.symm.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩⟩
  obtain ⟨C, hzC, hCV, hCt, hC, hCi, hCz, hCS⟩ :=
    afP.q7D (by simp)
      hPL hinj q7B hV (by simpa only [Function.comp_apply, q7C] using hzV) mWY
  simp only [Function.comp_apply, q7C] at hzC hCz
  let H := G.trans C
  have hHt : H.target = C.target := by
    apply inter_eq_left.mpr
    intro x hx
    exact hVt (hCV (C.map_target hx))
  have hHU : H.source ⊆ U ∩ G.source := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hCV hx.2).2
    exact ⟨G.injOn hy.2 hx.1 hyx ▸ hy.1, hx.1⟩
  refine ⟨H, ⟨hzG, hzC⟩, hHU, hHt.trans hCt, hCz, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ f '' K.space ↔ G x ∈ T := by
      constructor
      · intro hxS
        exact ⟨x, ⟨hxS, hx.1⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hyG⟩, hyx⟩
        exact G.injOn hyG hx.1 hyx ▸ hyS
    exact hmem.trans (hCS (G x) hx.2)
  · intro i
    have hc := (aTW V3 _).mp (lV i)
    have yI : k7 (((e i).symm.trans G).trans C)
        (((e i).symm.trans G).trans C).source := hC.comp hc.1
    have yQ : k7 (C.symm.trans (G.symm.trans (e i)))
        (C.symm.trans (G.symm.trans (e i))).source := hc.2.comp hCi
    constructor
    · simpa only [H, OpenPartialHomeomorph.trans_assoc] using yI
    · simpa only [H, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using yQ
namespace afx
local notation "V1" => (Fin 1 → ℝ)
theorem abfn
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ (V1 × V2)) (hK : K.faces.Finite)
    (hKs : K.space = source)
    {f : (V1 × V2) → X} (hf : e5 e f K.space)
    (hemb : IsEmbedding (fun z : K.space ↦ f z))
    (G : Qa X V3)
    (lV : ∀ i, (e i).symm.trans G ∈ jz V3)
    (z : K.space) (hzr : (z : V1 × V2).1 ∉ sphere (0 : V1) 1)
    (hzG : f z ∈ G.source) {U : Set X} (hU : IsOpen U) (f9W : f z ∈ U) :
    ∃ H : Qa X C3,
      f z ∈ H.source ∧ H.source ⊆ U ∩ G.source ∧
      H.target = interior (alF.box 1) ∧ H (f z) = 0 ∧
      (∀ x ∈ H.source, x ∈ f '' K.space ↔ (H x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
  let eK : K.space ≃ₜ source := Homeomorph.setCongr hKs
  obtain ⟨q₀, O, F, hzq, _, _, _, _, _, akv⟩ :=
    q7p (eK z) hzr
  let q := eK.toOpenPartialHomeomorph.trans q₀
  have hqt : q.target = q₀.target := by
    change q₀.target ∩ q₀.symm ⁻¹' (univ : Set source) = q₀.target
    rw [preimage_univ, inter_univ]
  have hq : k7 (fun u ↦ (q.symm u : V1 × V2)) q.target := by
    rw [hqt]
    exact akv
  exact q7A K hK hf hemb G lV z hzG q
    ⟨mem_univ _, hzq⟩ hq hU f9W
end afx
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aa93
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (B : Bool → Set E) (hB : ∀ b, B b ⊆ T)
    (gamma : ∀ b, Q2 ≃ₜ B b) (kN : ∀ b, (gamma b).f8)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : ℝ × ℝ) = (if b then 1 else -1) ↔ (c x : E) ∈ B b)
    (radial : C(T, Q2))
    (ads : ∀ (b : Bool) (u : Q2),
      radial ⟨gamma b u, hB b (gamma b u).property⟩ = u) :
    ∃ H : source ≃ₜ T, H.f8 ∧ ∀ (b : Bool) (u : Q2),
      (H ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩ : E) =
        (gamma b u : E) := by
  obtain ⟨j, A, bJ1, hA, _, hAv, _⟩ := kiV
  let g : ∀ b, Circle ≃ₜ B b := fun b ↦ j.trans (gamma b)
  have abw (b : Bool) : fF
      (fun s : ℝ ↦ (g b ((32 * s : ℝ) : Circle) : E)) (Icc 0 1) := by
    obtain ⟨f, hf, hfv⟩ := kN b
    exact (hf.comp bJ1 (fun s _ ↦ (j _).property)).congr
      (fun s _ ↦ (hfv (j ((32 * s : ℝ) : Circle))).symm)
  let r : C(T, Circle) := ⟨fun x ↦ j.symm (radial x), j.symm.continuous.comp radial.continuous⟩
  have hr (b : Bool) (z : Circle) : r ⟨g b z, hB b (g b z).property⟩ = z := by
    change j.symm (radial ⟨gamma b (j z), hB b (gamma b (j z)).property⟩) = z
    rw [ads, j.symm_apply_apply]
  obtain ⟨H, hH, hHv⟩ := mTo c hc B hB g abw lW r hr
  refine ⟨A.trans H, hA.trans hH, ?_⟩
  intro b u
  have hu : j (j.symm u) = u := j.apply_symm_apply u
  have hv := hAv b (j.symm u)
  rw [hu] at hv
  change (H (A _) : E) = _
  rw [hv, hHv]
  change (gamma b (j (j.symm u)) : E) = _
  rw [hu]
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.mVk
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X} {x y : E}
    (C : arZ e f S R x y) (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' aac f S ↔ z ∈ R ∧ C.chart z 0 = 0 ∧ C.chart z 1 = 0 := by
  have hpair : z ∈ f '' aac f S ↔ z ∈ f '' C.left ∧ z ∈ f '' C.right := by
    constructor
    · rintro ⟨a, ⟨ha, b, hb, hab, hne⟩, haz⟩
      have hbz : f b = z := hab.symm.trans haz
      have ha' := C.aS1.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      have hb' := C.aS1.subset ⟨hb, by change f b ∈ C.chart.source; rwa [hbz]⟩
      rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
      · exact (hne (congrArg Subtype.val (C.brY.injective
          (a₁ := ⟨a, haL⟩) (a₂ := ⟨b, hbL⟩) hab))).elim
      · exact ⟨⟨a, haL, haz⟩, ⟨b, hbR, hbz⟩⟩
      · exact ⟨⟨b, hbL, hbz⟩, ⟨a, haR, haz⟩⟩
      · exact (hne (congrArg Subtype.val (C.brZ.injective
          (a₁ := ⟨a, haR⟩) (a₂ := ⟨b, hbR⟩) hab))).elim
    · rintro ⟨⟨a, ha, haz⟩, b, hb, hbz⟩
      refine ⟨a, ⟨C.b7Z ha, b, C.b70 hb, haz.trans hbz.symm, ?_⟩, haz⟩
      rintro rfl
      exact disjoint_left.mp C.disjoint ha hb
  rw [hpair, C.blR z hz, C.blS z hz]
  tauto
theorem asJ.mVl
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X}
    (M : asJ f S) (hf : e5 e f S)
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ O : Set X, IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' aac f S) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.dsM
  let C : Set E := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : Qe C := isCompact_iUnion (fun j ↦ M.f9f j.val)
  have hCD : C ⊆ S := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.aDw j.val hj).1
  have hCf : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := W \ (f '' C)
  have hAO : f '' M.pieces i ⊆ O := by
    intro z hz
    refine ⟨hAW hz, ?_⟩
    rintro ⟨x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxim := (M.cES i x (M.aDw j.val hj).1).mp
      (hxz.symm ▸ hz)
    exact hxim.elim (disjoint_left.mp (M.disjoint j.property.1) hj)
      (disjoint_left.mp (M.disjoint j.property.2) hj)
  refine ⟨O, hW.sdiff hCf, hAO, sdiff_subset, ?_⟩
  apply Subset.antisymm
  · rintro z ⟨hzO, x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.cover.subset (M.space.symm.subset hx))
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxz⟩
    by_cases hjm : j = M.mate i
    · exact (M.gU1 i).subset ⟨x, hjm ▸ hj, hxz⟩
    · exact (hzO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxz⟩).elim
  · intro z hz
    exact ⟨hAO hz, image_mono (M.aDw i) hz⟩
theorem asJ.mUC
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (M : asJ f S) (hf : e5 e f S)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ (O : Set X) (B : f '' M.pieces i → Qa X V3),
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' aac f S) = f '' M.pieces i ∧
      ∀ z : f '' M.pieces i,
        (z : X) ∈ (B z).source ∧ (B z).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B z) ∈ jz V3) ∧
        (∀ y ∈ (B z).source,
          y ∈ f '' M.pieces i ↔ y ∈ R ∧ B z y 0 = 0 ∧ B z y 1 = 0) ∧
        ∃ (x y : E) (C : arZ e f S R x y),
          f x = z ∧ (B z : X → V3) = C.chart ∧ (B z).source ⊆ C.chart.source := by
  classical
  obtain ⟨O, hO, hAO, hOW, c9w⟩ := M.mVl hf i hW hAW
  have abp (z : f '' M.pieces i) : ∃ B : Qa X V3,
      (z : X) ∈ B.source ∧ B.source ⊆ O ∧
      (∀ k, (e k).symm.trans B ∈ jz V3) ∧
      (∀ y ∈ B.source,
        y ∈ f '' M.pieces i ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0) ∧
      ∃ (x y : E) (C : arZ e f S R x y),
        f x = z ∧ (B : X → V3) = C.chart ∧ B.source ⊆ C.chart.source := by
    obtain ⟨x, hx, hxz⟩ := z.property
    let a : M.graph.space := ⟨x, M.space.symm.subset (M.aDw i hx)⟩
    obtain ⟨C⟩ := mD x (M.e2O i hx) (M.ae4 a)
      (M.space.subset (M.ae4 a).property).1 (M.free a).symm (M.value a).symm
    let B := C.chart.restrOpen O hO
    refine ⟨B, ⟨hxz ▸ C.point, hAO z.property⟩, fun _ hy ↦ hy.2, ?_, ?_,
      x, M.ae4 a, C, hxz, rfl, fun _ hy ↦ hy.1⟩
    · intro k
      apply (amL _).mpr
      exact ((amL _).mp (C.compatible k)).mono
        ((e k).symm.trans B).open_source (fun _ hy ↦ ⟨hy.1, hy.2.1⟩)
    · intro y hy
      rw [← c9w, mem_inter_iff, and_iff_right hy.2]
      exact C.mVk y hy.1
  choose B hB using abp
  exact ⟨O, B, hO, hAO, hOW, c9w, hB⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.asJ
theorem kjc
    {E Y X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb Y] [T2Space Y]
    {f : E → X} {g : Y → X} {S K : Set E} {T : Set Y}
    (M : asJ f S) (hKS : K ⊆ S)
    (oL : ∀ i, M.pieces i ⊆ K ∨ Disjoint (M.pieces i) K)
    (j : K → Y) (hji : Function.Injective j) (hjc : Qi j)
    (hnew : aac g T =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (i : M.Index) (a3i : ¬ M.pieces i ⊆ K) :
    Nat.card (ConnectedComponents (aac g T)) <
      Nat.card (ConnectedComponents (aac f S)) := by
  classical
  let : Finite M.Index := M.dsM
  have hdec := q5k
    (G := M.graph.space) (G' := aac g T) (Q := (∅ : Set E)) (Q' := (∅ : Set Y))
    M.pieces M.mate M.ae4 M.space M.cover.symm
    M.f9f M.cwY M.disjoint
    (fun x ↦ (M.value x).symm) (fun x ↦ Ne.symm (M.free x))
    (fun x y hy hxy hne ↦ M.unique x y hy hne hxy)
    (fun k x hx ↦ (M.bU3 k x).mp hx)
    hKS oL j hji hjc hnew (fun _ ↦ by simp) i (by simp) a3i
  have hlt := hdec.2
  simp only [preimage_empty, image_empty, compl_empty, Set.ncard_univ] at hlt
  change Nat.card (ConnectedComponents (aac g T)) <
    Nat.card (ConnectedComponents M.graph.space) at hlt
  rw [M.space] at hlt
  exact hlt
end PoincareMT.aY.dO.Annuli.asJ
end
section
open Set Geometry wZ
namespace dO
theorem kji
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {A₀ A₁ : Set E} {L d : ℝ} {m n : ℕ}
    (Q₀ : Polygon E (m + 3)) (Q₁ : Polygon E (n + 3))
    (hQ₀ : Q₀.vH) (hQ₀i : Function.Injective Q₀)
    (hsub₀ : Q₀.boundary ℝ ⊆ A₀) (hsub₁ : Q₁.boundary ℝ ⊆ A₁)
    (c₀ : m9 L d ≃ₜ A₀) (c₁ : m9 L d ≃ₜ A₁)
    (hc₀ : c₀.f8) (hc₁ : c₁.f8)
    (mYc : ∀ p, (c₀ p : E) ∈ Q₀.boundary ℝ ↔ depth L p = d)
    (q91 : ∀ p, (c₁ p : E) ∈ Q₁.boundary ℝ ↔ depth L p = d) :
    ∃ eb : Q₀.boundary ℝ ≃ₜ Q₁.boundary ℝ,
      eb.f8 ∧ eb.symm.f8 ∧
      (∀ x : Q₀.boundary ℝ,
        (eb x : E) = c₁ (c₀.symm ⟨x, hsub₀ x.property⟩)) ∧
      ∀ (p : m9 L d) (hp : depth L p = d),
        (eb ⟨c₀ p, (mYc p).mpr hp⟩ : E) = c₁ p := by
  let e := c₀.symm.trans c₁
  obtain ⟨f, hf, hef⟩ := hc₀.symm.trans hc₁
  obtain ⟨_, heQ, _⟩ := Q₀.gVK hQ₀ hQ₀i
    aDv.atV aDv.ciL
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := heQ
  have hfQ : fF f (Q₀.boundary ℝ) := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hsub₀)
  have hfi : InjOn f (Q₀.boundary ℝ) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hsub₀ hx⟩).trans (hxy.trans (hef ⟨y, hsub₀ hy⟩).symm))))
  have him : f '' Q₀.boundary ℝ = Q₁.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hsub₀ hx⟩]
      apply (q91 _).mpr
      apply (mYc _).mp
      change (c₀ (c₀.symm ⟨x, hsub₀ hx⟩) : E) ∈ Q₀.boundary ℝ
      simpa only [c₀.apply_symm_apply] using hx
    · intro hy
      let p := c₁.symm ⟨y, hsub₁ hy⟩
      have hp : depth L p = d := (q91 p).mp (by
        simpa only [p, c₁.apply_symm_apply] using hy)
      refine ⟨c₀ p, (mYc p).mpr hp, ?_⟩
      rw [← hef]
      change (c₁ (c₀.symm (c₀ p)) : E) = y
      rw [c₀.symm_apply_apply]
      exact congrArg Subtype.val (c₁.apply_symm_apply _)
  obtain ⟨b, hb, hbf⟩ := hfQ.akI hfi
  let eb := b.trans (Homeomorph.setCongr him)
  have heb : eb.f8 := by
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨g, hg, hbg⟩
  have heval (x : Q₀.boundary ℝ) :
      (eb x : E) = c₁ (c₀.symm ⟨x, hsub₀ x.property⟩) :=
    (hbf x).trans (hef ⟨x, hsub₀ x.property⟩).symm
  refine ⟨eb, heb, heb.symm, heval, ?_⟩
  intro p hp
  rw [heval]
  exact congrArg (fun q ↦ (c₁ q : E)) (c₀.symm_apply_apply p)
end dO
end
section
namespace PoincareMT.aY.dO
def gVA (first last eix dZq : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ aCH (dZq i)
    (aCH (last i) (aCH (first i) (eix i)))
theorem abja
    (first last eix dZq : Fin 2 → Bool) (x : oN) :
    azU last (azU dZq
      (azU (gVA first last eix dZq) x)) =
      azU first (azU eix x) := by
  simp only [mXM]
  congr 1
  apply congrArg azU
  funext i
  dsimp only [gVA]
  cases first i <;> cases last i <;> cases eix i <;> cases dZq i <;> rfl
theorem abjb (n : ℕ)
    (left right : Fin (n + 2) → Fin 2 → Bool)
    (first last initial : Fin 2 → Bool) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool),
      frame 0 = initial ∧
      (∀ (e : Fin (n + 2)) (i : Fin 2),
        aCH (left e i) (frame e.castSucc i) =
          aCH (right e i) (frame e.succ i)) ∧
      closing = gVA first last (frame 0) (frame (Fin.last (n + 2))) ∧
      ∀ x : oN,
        azU last (azU (frame (Fin.last (n + 2)))
          (azU closing x)) =
            azU first (azU (frame 0) x) := by
  obtain ⟨frame, h0, hframe⟩ := q9m (n + 1) left right initial
  exact ⟨frame, gVA first last (frame 0) (frame (Fin.last (n + 2))),
    h0, hframe, rfl, abja _ _ _ _⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
noncomputable def b3z (L d α β : ℝ) : C3 →ᴬ[ℝ] C3 :=
  ((cLG.toContinuousLinearMap.comp
    (d⁻¹ • ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap).prod
    (ContinuousAffineMap.const ℝ C3 α +
      (((β - α) / (4 * L)) • ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap)
theorem mXZ (L d α β : ℝ) (z : C3) :
    b3z L d α β z =
      (cLG (d⁻¹ • z.1), α + ((β - α) / (4 * L)) * z.2) := rfl
theorem e25 {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β) :
    MapsTo (b3z L d α β) (_root_.dO.aeU L d)
      (oN ×ˢ Icc α β) := by
  rintro ⟨⟨x, y⟩, s⟩ ⟨⟨hx, hy⟩, hs⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (β - α) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  refine ⟨(gQ4 _).mpr ?_, ?_, ?_⟩
  · change (-1 ≤ d⁻¹ * x ∧ d⁻¹ * x ≤ 1) ∧
      (-1 ≤ d⁻¹ * y ∧ d⁻¹ * y ≤ 1)
    simp only [← div_eq_inv_mul, le_div_iff₀ hd, div_le_iff₀ hd, neg_one_mul, one_mul]
    exact ⟨hx, hy⟩
  · change α ≤ α + ((β - α) / (4 * L)) * s
    nlinarith [mul_nonneg hc.le hs.1]
  · change α + ((β - α) / (4 * L)) * s ≤ β
    have h := mul_le_mul_of_nonneg_left hs.2 hc.le
    rw [div_mul_cancel₀ _ hp.ne'] at h
    linarith
theorem kjF {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β) :
    b3z L d α β '' _root_.dO.aeU L d =
      oN ×ˢ Icc α β := by
  apply Subset.antisymm
  · exact (e25 hL hd hab).image_subset
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    let w := cLG.symm v
    have hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      (gQ4 w).mp (by simpa only [w,
        ContinuousLinearEquiv.apply_symm_apply] using hv)
    have hp : 0 < 4 * L := by positivity
    have hdiff : 0 < β - α := sub_pos.mpr hab
    refine ⟨(d • w, (4 * L) * ((t - α) / (β - α))), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · change (-d ≤ d * w.1 ∧ d * w.1 ≤ d) ∧
          (-d ≤ d * w.2 ∧ d * w.2 ≤ d)
        constructor <;> constructor <;> nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
      · exact mul_nonneg hp.le (div_nonneg (sub_nonneg.mpr ht.1) hdiff.le)
      · have hr : (t - α) / (β - α) ≤ 1 :=
          (div_le_one hdiff).mpr (by linarith [ht.2])
        nlinarith
    · rw [mXZ, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      apply Prod.ext
      · exact cLG.apply_symm_apply v
      · dsimp
        field_simp
        ring
theorem mUX {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (α β : ℝ) : fF (b3z L d α β)
      (_root_.dO.aeU L d) := by
  have agg := ((aa2 (show -d < d by linarith)).prod
    (aa2 (show -d < d by linarith))).prod
    (aa2 (show (0 : ℝ) < 4 * L by positivity))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  exact ⟨K, hK, hKs, K.wY (b3z L d α β)⟩
theorem abjM {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β)
    (j : Fin 2) (z : C3) (hz : z ∈ _root_.dO.aeU L d) :
    (b3z L d α β z).1 ∈ alP j ↔
      z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  have hm := (e25 hL hd hab hz).1
  rw [bBn _ hm]
  rw [mXZ, gVz]
  fin_cases j <;> norm_num <;> constructor <;> intro h
  · have h' : d⁻¹ * z.1.1 = d⁻¹ * z.1.2 := by linarith
    exact (mul_left_cancel₀ (inv_ne_zero hd.ne') h').symm
  · simp [h]
  · have h' : d⁻¹ * z.1.2 = d⁻¹ * (-z.1.1) := by linarith
    exact mul_left_cancel₀ (inv_ne_zero hd.ne') h'
  · simp [h]
end PoincareMT.aY.dO
end
section
open Set
namespace OpenPartialHomeomorph
theorem q8J {E X : Type*}
    [Qb E] [Qb X]
    (Q : Qa E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hKS : K ⊆ Q.source) (hfix : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (ayo : EqOn F id (Q '' K)ᶜ) :
    EqOn F.symm (Q.symm.trans (H.symm.toOpenPartialHomeomorph.trans Q)) Q.target ∧
      EqOn F.symm id (Q '' K)ᶜ := by
  have dZm : EqOn H.symm id Kᶜ := by
    intro x hx
    apply H.injective
    change H (H.symm x) = H x
    rw [H.apply_symm_apply, hfix hx]
    rfl
  have hsource : MapsTo H.symm Q.source Q.source := by
    intro x hx
    by_contra hn
    have cdc : H.symm x ∉ K := fun h => hn (hKS h)
    have he : H.symm x = x := H.symm.injective (dZm cdc)
    exact hn (he.symm ▸ hx)
  constructor
  · intro y hy
    have hx : H.symm (Q.symm y) ∈ Q.source := hsource (Q.map_target hy)
    apply F.injective
    change F (F.symm y) = F (Q (H.symm (Q.symm y)))
    rw [F.apply_symm_apply, hFQ (Q.map_source hx)]
    change y = Q (H (Q.symm (Q (H.symm (Q.symm y)))))
    rw [Q.left_inv hx, H.apply_symm_apply, Q.right_inv hy]
  · intro y hy
    apply F.injective
    change F (F.symm y) = F y
    rw [F.apply_symm_apply, ayo hy]
    rfl
end OpenPartialHomeomorph
end
section
open Set
namespace OpenPartialHomeomorph
theorem iUD {E X : Type*}
    [Qb E] [Qb X]
    (Q : Qa E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K B : Set E} {R : Set X} (hKQ : K ⊆ Q.source)
    (hfix : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (ayo : EqOn F id (Q '' K)ᶜ)
    (oq : ∀ z ∈ Q.source, Q z ∈ R ↔ z ∈ B)
    (hB : ∀ z, H z ∈ B ↔ z ∈ B) : F ⁻¹' R = R := by
  have hsource : MapsTo H Q.source Q.source := by
    intro x hx
    by_contra hn
    have cdc : H x ∉ K := fun h => hn (hKQ h)
    have he : H x = x := H.injective (hfix cdc)
    exact hn (he.symm ▸ hx)
  ext y
  change F y ∈ R ↔ y ∈ R
  by_cases hy : y ∈ Q.target
  · rw [hFQ hy]
    change Q (H (Q.symm y)) ∈ R ↔ y ∈ R
    rw [oq _ (hsource (Q.map_target hy)), hB]
    simpa only [Q.right_inv hy] using (oq _ (Q.map_target hy)).symm
  · have hout : y ∉ Q '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hy (Q.map_source (hKQ hz))
    rw [ayo hout]
    rfl
end OpenPartialHomeomorph
namespace Homeomorph
theorem abhp {X : Type*} [Qb X]
    (F : X ≃ₜ X) {R C W : Set X} (hR : F ⁻¹' R = R)
    (hfix : EqOn F id Cᶜ) (hCW : C ⊆ W) :
    F ⁻¹' frontier R = frontier R ∧
      F ⁻¹' (frontier R ∩ W) = frontier R ∩ W := by
  have cW : F ⁻¹' frontier R = frontier R := by
    rw [F.preimage_frontier, hR]
  have hW : F ⁻¹' W = W := F.injective.fwc
    (fun _ hx => hfix (fun h => hx (hCW h)))
  exact ⟨cW, by rw [preimage_inter, cW, hW]⟩
end Homeomorph
namespace Topology
theorem mXr {X : Type*} [Qb X]
    {R F : Set X} (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F)) :
    ∃ W : Set X, IsOpen W ∧ F = frontier R ∩ W := by
  obtain ⟨W, hW, heq⟩ := isOpen_induced_iff.mp hopen
  refine ⟨W, hW, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hF hx, ?_⟩
    have hm : (⟨x, hF hx⟩ : frontier R) ∈ (Subtype.val : frontier R → X) ⁻¹' F := hx
    rw [← heq] at hm
    exact hm
  · rintro ⟨hxR, hxW⟩
    have hm : (⟨x, hxR⟩ : frontier R) ∈ (Subtype.val : frontier R → X) ⁻¹' W := hxW
    rw [heq] at hm
    exact hm
end Topology
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem aa8L
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i : ι) (hi : (e i).source = univ) (S : Set X) :
    ∃ label : ∀ j, LocallyConstant {z : S | (z : X) ∈ (e j).source} buv,
      ∀ j k (z : S) (hj : (z : X) ∈ (e j).source)
        (hk : (z : X) ∈ (e k).source),
        (label k ⟨z, hk⟩).val =
          a8o e lV j k ⟨z, hj, hk⟩ * (label j ⟨z, hj⟩).val := by
  have hi' (z : X) : z ∈ (e i).source := hi ▸ mem_univ z
  let q (j : ι) : {z : S | (z : X) ∈ (e j).source} →
      ((e i).source ∩ (e j).source : Set X) := fun z ↦ ⟨z.val, hi' z.val, z.property⟩
  have hq (j : ι) : Qi (q j) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let sign (j : ι) := a8o e lV i j ∘ q j
  have hc (j : ι) : Qi (sign j) :=
    ((kiO e lV i j).comp_continuous (hq j)).continuous
  let label (j : ι) :
      LocallyConstant {z : S | (z : X) ∈ (e j).source} buv :=
    ⟨fun z ↦ ⟨sign j z, gUr e lV i j (q j z)⟩,
      (IsLocallyConstant.iff_continuous _).mpr ((hc j).subtype_mk _)⟩
  refine ⟨label, ?_⟩
  intro j k z hj hk
  exact (iSn e lV i j k z (hi' z) hj hk).symm
theorem aa8K
    (K A : SimplicialComplex ℝ V3) (hAK : A ≤ K) (hA : A.faces.Finite)
    (R : Set V3) (cW : A.space ⊆ frontier R)
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qa V3 V3,
      C ∈ jz V3 ∧ (K.jZ p).space ⊆ C.source ∧
      (K.jZ p).n9 C ∧
      (C.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ R ↔ 0 ≤ ell (C y))) :
    ∃ (number : A.vertices ↪ ℕ)
      (sigma : Triangle A.lJ.toPreAbstractSimplicialComplex → ZMod 2),
      ∀ (t u : Triangle A.lJ.toPreAbstractSimplicialComplex), t ≠ u →
        ∀ s : Edge A.lJ.toPreAbstractSimplicialComplex,
          s.val ⊆ t.val → s.val ⊆ u.val →
          (sigma t + aqM number t.val s.val) +
            (sigma u + aqM number u.val s.val) = 1 := by
  classical
  let e : Unit → Qa V3 V3 := fun _ ↦ OpenPartialHomeomorph.refl V3
  let charts := {H : Qa V3 V3 |
    ∀ k, (e k).symm.trans H ∈ jz V3}
  let q : charts → Qa V3 V3 := Subtype.val
  have lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3 := by
    intro i j
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
      using (jz V3).id_mem
  have hq : ∀ H J, (q H).symm.trans (q J) ∈ jz V3 :=
    fun H J ↦ e1u e (fun x ↦ ⟨(), mem_univ x⟩)
      lV H J H.property J.property
  let base : charts := ⟨e (), fun j ↦ lV j ()⟩
  obtain ⟨label, agN⟩ := aa8L q hq base rfl A.space
  apply fvq e K A hAK hA id R
    (fun _ _ _ _ h ↦ h) cW ?_ hq label agN
  intro p hp
  obtain ⟨C, hC, hsource, q7, wD⟩ := ac6 p hp
  refine ⟨C, ?_, hsource, q7, wD⟩
  intro j
  simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using hC
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem rbQ
    {E : Type*} [Qc E] [Qd ℝ E]
    {N F : Set E} (S : Fin 2 → Set E)
    (H : ↥(oN ×ˢ I) ≃ₜ N) (hH : H.f8)
    (b : I → E)
    (mJ : ∀ t : I, (H ⟨((0, 0), t), axu 0 false
      (left_mem_segment ℝ _ _), t.property⟩ : E) = b t)
    (aer : ∀ i (x : ↥(oN ×ˢ I)),
      (x : C3).1 ∈ alP i ↔ (H x : E) ∈ S i)
    (afW : ∀ x : ↥(oN ×ˢ I),
      (H x : E) ∈ F ↔ (x : C3).2 = 0 ∨ (x : C3).2 = 1) :
    ∃ τ : C3 → E,
      fF τ aef.iG ∧
      InjOn τ aef.iG ∧
      τ '' aef.iG = N ∧
      (∀ t : I, τ ((0, 0), t) = b t) ∧
      (∀ i z, z ∈ aef.iG →
        (τ z ∈ S i ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1)) ∧
      ∀ z, z ∈ aef.iG →
        (τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1) := by
  let map := gVO.trans H
  obtain ⟨τ, hτ, hval⟩ := ablz.trans hH
  have hvalue (x : aef.iG) : (map x : E) = τ x := hval x
  have hinj : InjOn τ aef.iG := by
    intro x hx y hy he
    exact congrArg Subtype.val (map.injective (Subtype.ext
      ((hvalue ⟨x, hx⟩).trans (he.trans (hvalue ⟨y, hy⟩).symm))))
  have himage : τ '' aef.iG = N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hvalue ⟨x, hx⟩]
      exact (map ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := map.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hvalue x).symm.trans (congrArg Subtype.val hx)⟩
  refine ⟨τ, hτ, hinj, himage, ?_, ?_, ?_⟩
  · intro t
    let x : aef.iG := ⟨((0, 0), t),
      ⟨⟨by norm_num, by norm_num⟩, t.property⟩⟩
    have hx : gVO x =
        ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ := Subtype.ext (ablA t)
    exact (hvalue x).symm.trans ((congrArg (fun z => (H z : E)) hx).trans (mJ t))
  · intro i z hz
    rw [← hvalue ⟨z, hz⟩]
    change (H (gVO ⟨z, hz⟩) : E) ∈ S i ↔ _
    rw [← aer]
    exact ablx z.1 hz.1 i
  · intro z hz
    rw [← hvalue ⟨z, hz⟩]
    exact afW (gVO ⟨z, hz⟩)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abmI
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let Lp := (V.link v).space
    let J := K.m6 s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign => {z | z ∈ face i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let cMI := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (theta : V.space ≃ₜ C0)
      (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E)
      (G : oN ≃ₜ J.space) (eta : Fin 2 → Bool) (b : Fin 2 → Bool → E)
      (bND : oN ≃ₜ ↥(V.space ∩ (M fr).space)),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ B v (g z) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ B v (g z) j)) ∧
      Disjoint J.space (M fr).space ∧ J.space ⊆ V.space ∧
      J.space ∩ (M arc).space = {m} ∧ J.space ⊆ Lp ∧
      (v : E) ≠ m ∧ bZ = {(v : E), m} ∧
      c8 ℝ Z bZ ∧
      (∀ i sign, c8 P2 (face i sign) (Z ∪ outer i sign) ∧
        c8 ℝ (outer i sign) bZ) ∧
      (∀ i sign, b i sign ≠ (v : E) ∧
        c8 ℝ (cMI i sign) {(v : E), b i sign} ∧
        cMI i sign ∩ Lp = {b i sign}) ∧
      (∀ i sign, cMI i sign ⊆ D.space) ∧
      (∀ i sign,
        let bKm := aCH (eta i.rev) sign
        c8 ℝ (rad i sign) {m, a i sign} ∧
        rad i sign ⊆ outer i bKm ∧
        cMI i bKm ⊆ outer i bKm ∧
        Disjoint (cMI i bKm) (rad i sign) ∧
        Z ∩ outer i bKm = {(v : E), m} ∧ a i sign ≠ m ∧ rad i sign ⊆ J.space) ∧
      G.f8 ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q eps delta) ∧
      (∀ i sign (x : oN),
        (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign) ∧
      (G ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = m ∧
      (∀ i sign,
        (G ⟨aoj i sign,
          axu i sign (right_mem_segment ℝ _ _)⟩ : E) = a i sign) ∧
      bND.f8 ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔ (bND x : E) ∈ foot ![eps, delta]) ∧
      (∀ i sign (x : oN),
        (x : P2) ∈ afy i sign ↔ (bND x : E) ∈ cMI i sign) ∧
      (∀ i sign (x : afy i sign),
        ((bND ⟨x, axu i sign x.property⟩ : E) = (v : E) ↔
          (x : P2) = (0, 0)) ∧
        ((bND ⟨x, axu i sign x.property⟩ : E) = b i sign ↔
          (x : P2) = aoj i sign)) ∧
      (∀ eps delta (x : ahI eps delta),
        (x : P2) ∈ bU5 eps delta ↔
          (bND ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            foot ![eps, delta] ∩ Lp) ∧
      ((azU eta).trans bND).f8 ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔
          ((azU eta).trans bND x : E) ∈
            foot ![aCH (eta 0) eps, aCH (eta 1) delta]) ∧
      (∀ i sign (x : oN),
        (x : P2) ∈ afy i sign ↔
          ((azU eta).trans bND x : E) ∈
            cMI i (aCH (eta i.rev) sign)) ∧
      ∀ signs : Fin 2 → Bool,
        let aWO := fun i => if eta i then signs i else !(signs i)
        let iVz := cMI 0 (aWO 1) ∪ cMI 1 (aWO 0)
        let three := (face 0 (aWO 1) ∪ face 1 (aWO 0)) ∪ foot aWO
        let rim := ((outer 0 (aWO 1) ∪ outer 1 (aWO 0)) ∪
          ((foot aWO ∩ Lp) ∪ iVz)) \ (iVz \ {b 0 (aWO 1), b 1 (aWO 0)})
        let eDP := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let Qj := Q (signs 0) (signs 1)
        let iVA := (rim ∪ ((Qj ∩ q) ∪ eDP)) \ (eDP \ {a 0 (signs 1), a 1 (signs 0)})
        let eDM := {z | z ∈ D.space ∧
          (∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0) ∧
          (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
        c8 P2 (three ∪ Qj) iVA ∧
        three ∩ Qj = eDP ∧ three ∪ Qj ⊆ eDM ∧
        (eDM \ (three ∪ Qj)).Nonempty ∧
        c8 V3
          (D.space ∩ {z | ∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0}) eDM ∧
        c8 P2 (eDM \ ((three ∪ Qj) \ iVA)) iVA ∧
        face 0 (aWO 1) ∩ face 1 (aWO 0) = Z ∧
        (∀ i, foot aWO ∩ face i (aWO i.rev) = cMI i (aWO i.rev)) ∧
        (∀ i, Qj ∩ face i (aWO i.rev) = rad i (signs i.rev)) ∧
        Disjoint Qj (foot aWO) := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Lp := (V.link v).space
  let J := K.m6 s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign => {z | z ∈ face i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let cMI := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  obtain ⟨p, T, G, hG, hps, kk9, kla, kcv, gaK,
    mYK, afzS, afzT, dYm, aso, cUm, abz, eDO,
    bpD, apo⟩ := klc
      hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB s hs hcard
  obtain ⟨eta, afzU, jh⟩ := apo v hvs
  obtain ⟨C0, theta, b, bND, hC, hcv, hzero, lX, eiH, ace, hmarks,
    hZ, q7, kk8, mYJ, eiI, iVo, mYL, klb,
    raW, hb⟩ :=
    ablK
    hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer
    v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 wD bc5
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad := fun i sign => segment ℝ m (a i sign)
  let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
    (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
    if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  have hJD : J.space ⊆ D.space := by
    rw [dYm]
    exact zV ((M reg).a04
      (Finset.singleton_subset_iff.mpr hvs))
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hvV : (v : E) ∈ V.space := by
    have h := V.vertices_subset_space (K.blJ hvK)
    simpa only [Finset.centroid_singleton, id_eq] using h
  have e3C : (v : E) ∈ (M arc).space := (M arc).vertices_subset_space v.property
  have klm : (v : E) ∈ (M fr).space :=
    (hfr v (K.vertices_subset_space hvK)).mpr bc5
  have kln : m ∈ J.space ∩ (M arc).space := cUm.superset rfl
  have hJV : J.space ⊆ V.space := zV
    (K.a04 (Finset.singleton_subset_iff.mpr hvs))
  have hvm : (v : E) ≠ m := fun heq =>
    disjoint_left.mp aso (heq ▸ kln.1) klm
  have gaI : {z | z ∈ V.space ∩ (M arc).space ∧
      (z ∈ Lp ∨ z ∈ (M fr).space)} = {(v : E), m} := by
    obtain ⟨x, y, hxy, hpair⟩ := hZ.brT
    have hv : (v : E) ∈ ({x, y} : Set E) :=
      hpair.subset ⟨⟨hvV, e3C⟩, Or.inr klm⟩
    have hm : m ∈ ({x, y} : Set E) :=
      hpair.subset ⟨⟨hJV kln.1, kln.2⟩, Or.inl (abz v hvs kln.1)⟩
    rw [hpair]
    rcases hv with hv | hv <;> rcases hm with hm | hm
    · exact False.elim (hvm (hv.trans hm.symm))
    · simp only [hv, show m = y from hm]
    · rw [hv, show m = x from hm, pair_comm]
    · exact False.elim (hvm (hv.trans hm.symm))
  have klo (i : Fin 2) (sign : Bool) :
      rad i sign ⊆ J.space ∩ (M (sheet i)).space ∧
      ∀ z ∈ rad i sign,
        if sign then 0 ≤ B p (g z) i.rev.castSucc else B p (g z) i.rev.castSucc ≤ 0 := by
    fin_cases i
    · have h := (bpD false sign).2.2.2.2.1
      exact ⟨fun z hz => ⟨(h.symm.subset hz).1.1, (h.symm.subset hz).2⟩,
        fun z hz => (h.symm.subset hz).1.2.2⟩
    · have h := (bpD sign false).2.2.2.2.2.1
      exact ⟨fun z hz => ⟨(h.symm.subset hz).1.1, (h.symm.subset hz).2⟩,
        fun z hz => (h.symm.subset hz).1.2.1⟩
  have aboi (i : Fin 2) (sign : Bool) :
      rad i sign ⊆ outer i (aCH (eta i.rev) sign) := by
    intro z hz
    have hj := (klo i sign).1 hz
    exact ⟨⟨hJD hj.1, hj.2, (jh i.rev sign z hj.1).mp ((klo i sign).2 z hz)⟩,
      Or.inl (abz v hvs hj.1)⟩
  have aboj (i : Fin 2) (sign : Bool) : cMI i sign ⊆ outer i sign :=
    fun z hz => ⟨⟨mYJ i sign hz, hz.2.2.1, hz.2.2.2⟩, Or.inr hz.2.1⟩
  have abok (i : Fin 2) (sign : Bool) :
      (V.space ∩ (M arc).space) ∩ outer i sign = {(v : E), m} := by
    rw [← gaI]
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2.2⟩
    · intro hz
      exact ⟨hz.1, (q7 i sign).1.1 (Or.inl hz.1), hz.2⟩
  refine ⟨C0, theta, p, T, G, eta, b, bND, hC, hcv, hzero, lX, eiH,
    ace, hmarks, aso,
    zV (K.a04 (Finset.singleton_subset_iff.mpr hvs)),
    cUm, abz v hvs, hvm, gaI, hZ, q7, kk8, mYJ, ?_,
    hG, kk9, kla, gaK, mYK,
    eiI, iVo, mYL, klb, raW,
    kkW eiI eta,
    rbg bND (fun eps delta => foot ![eps, delta])
      iVo eta,
    abnj bND cMI mYL eta, ?_⟩
  · intro i sign
    refine ⟨?_, aboi i sign, aboj i _, ?_, abok i _, eDO i sign,
      (klo i sign).1.trans inter_subset_left⟩
    · have h := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
        (ContinuousAffineMap.lineMap m (a i sign))
        (AffineMap.lineMap_injective ℝ (eDO i sign).symm).injOn
      change c8 ℝ
        ((AffineMap.lineMap m (a i sign)) '' Icc (0 : ℝ) 1)
        ((AffineMap.lineMap m (a i sign)) '' ({0, 1} : Set ℝ)) at h
      rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] at h
      exact h
    · exact disjoint_left.mpr (fun z hf hj => disjoint_left.mp aso
        ((klo i sign).1 hj).1 hf.2.1)
  intro signs
  let aWO := fun i => if eta i then signs i else !(signs i)
  let iVz := cMI 0 (aWO 1) ∪ cMI 1 (aWO 0)
  let three := (face 0 (aWO 1) ∪ face 1 (aWO 0)) ∪ foot aWO
  let rim := ((outer 0 (aWO 1) ∪ outer 1 (aWO 0)) ∪
    ((foot aWO ∩ Lp) ∪ iVz)) \ (iVz \ {b 0 (aWO 1), b 1 (aWO 0)})
  let eDP := rad 0 (signs 1) ∪ rad 1 (signs 0)
  let Qj := Q (signs 0) (signs 1)
  have rbE {z : E} (hz : z ∈ Qj) (i : Fin 2) :
      if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
    apply (jh i (signs i) z hz.1).mp
    fin_cases i
    · exact hz.2.1
    · exact hz.2.2
  have fww (i : Fin 2) : rad i (signs i.rev) ⊆ Qj := by
    fin_cases i
    · exact fun _ hz => ((bpD (signs 0) (signs 1)).2.2.2.2.1.superset hz).1
    · exact fun _ hz => ((bpD (signs 0) (signs 1)).2.2.2.2.2.1.superset hz).1
  have abol (i : Fin 2) : rad i (signs i.rev) ⊆ (M (sheet i)).space := by
    fin_cases i
    · exact fun _ hz => ((bpD (signs 0) (signs 1)).2.2.2.2.1.superset hz).2
    · exact fun _ hz => ((bpD (signs 0) (signs 1)).2.2.2.2.2.1.superset hz).2
  have gVZ (i : Fin 2) : rad i (signs i.rev) ⊆ face i (aWO i.rev) := by
    intro z hz
    exact ⟨hJD (fww i hz).1, abol i hz, rbE (fww i hz) i.rev⟩
  have rbF : Qj ∩ face 0 (aWO 1) = rad 0 (signs 1) := by
    ext z
    exact ⟨fun h => (bpD (signs 0) (signs 1)).2.2.2.2.1.subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨fww 0 h, gVZ 0 h⟩⟩
  have rbG : Qj ∩ face 1 (aWO 0) = rad 1 (signs 0) := by
    ext z
    exact ⟨fun h => (bpD (signs 0) (signs 1)).2.2.2.2.2.1.subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨fww 1 h, gVZ 1 h⟩⟩
  have rbH : Disjoint Qj (foot aWO) := disjoint_left.mpr
    (fun z hz hf => disjoint_left.mp aso hz.1 hf.2.1)
  have nZ : three ∩ Qj = eDP := by
    ext z
    constructor
    · rintro ⟨(hz | hz) | hz, hq⟩
      · exact Or.inl (rbF.subset ⟨hq, hz⟩)
      · exact Or.inr (rbG.subset ⟨hq, hz⟩)
      · exact (disjoint_left.mp rbH hq hz).elim
    · rintro (hz | hz)
      · exact ⟨Or.inl (Or.inl (gVZ 0 hz)), fww 0 hz⟩
      · exact ⟨Or.inl (Or.inr (gVZ 1 hz)), fww 1 hz⟩
  have hUQ : eDP ⊆ Qj := fun _ hz => hz.elim (fun h => fww 0 h) (fun h => fww 1 h)
  have mOg : eDP ⊆ outer 0 (aWO 1) ∪ outer 1 (aWO 0) := by
    intro z hz
    have hl : z ∈ Lp := abz v hvs (hUQ hz).1
    rcases hz with hz | hz
    · exact Or.inl ⟨gVZ 0 hz, Or.inl hl⟩
    · exact Or.inr ⟨gVZ 1 hz, Or.inl hl⟩
  have dX6 : eDP ⊆ rim := by
    intro z hz
    refine ⟨Or.inl (mOg hz), ?_⟩
    rintro ⟨huf, _⟩
    have hf : z ∈ (M fr).space := huf.elim (fun h => h.2.1) (fun h => h.2.1)
    exact disjoint_left.mp aso (hUQ hz).1 hf
  have rP : a 0 (signs 1) ≠ a 1 (signs 0) := by
    intro heq
    have h0 : a 0 (signs 1) ∈ rad 0 (signs 1) := right_mem_segment ℝ _ _
    have h1 : a 0 (signs 1) ∈ rad 1 (signs 0) := heq ▸ right_mem_segment ℝ _ _
    exact eDO 0 (signs 1)
      ((bpD (signs 0) (signs 1)).2.2.2.2.2.2.subset ⟨h0, h1⟩)
  let iVA := (rim ∪ ((Qj ∩ q) ∪ eDP)) \ (eDP \ {a 0 (signs 1), a 1 (signs 0)})
  let eDM := {z | z ∈ D.space ∧
    (∀ i : Fin 2, if aWO i then 0 ≤ B v (g z) i.castSucc
      else B v (g z) i.castSucc ≤ 0) ∧
    (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  have rbI : c8 P2 (three ∪ Qj) iVA :=
    (hb aWO).1.fum
    (bpD (signs 0) (signs 1)).1 (bpD (signs 0) (signs 1)).2.1
      dX6 (fun _ hz => Or.inr hz) rP nZ
  have rbJ : three ∪ Qj ⊆ eDM := by
    intro z hz
    rcases hz with hz | hz
    · exact (hb aWO).2.1 hz
    · exact ⟨hJD hz.1, rbE hz, Or.inl (abz v hvs hz.1)⟩
  have rbK : (eDM \ (three ∪ Qj)).Nonempty := by
    obtain ⟨z, hzD, bps, hzJ, f5S, rbL, cV9⟩ :=
      abnK K M hMK reg fr arc sheet
        (fun z => (g z : X)) R S hreg hfr aer v (B v) (hB v).1 (hB v).2.2.2
        wD bc5 C0 theta hC hcv hzero ace hmarks J.space
        (J.adC (K.cwl s))
        (zV (K.a04
          (Finset.singleton_subset_iff.mpr hvs))) hJD aso aWO
    have abom (i : Fin 2) :
        if aWO i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
      have hi := cV9 i
      cases hs : aWO i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        exact hi.le
    refine ⟨z, ⟨hzD, abom, Or.inl bps⟩, ?_⟩
    rintro (((hz | hz) | hz) | hz)
    · exact rbL 0 hz.2.1
    · exact rbL 1 hz.2.1
    · exact f5S hz.2.1
    · exact hzJ hz.1
  have hball := abod hAC S K H g hg M hMK
    reg fr arc sheet hreg hfr afn aer v (B v) (hB v).1 (hB v).2.1
    (hB v).2.2.1 (hB v).2.2.2 wD bc5 aWO
  refine ⟨rbI, nZ, rbJ, rbK, hball,
    hball.cc1 (by simp) rbI rbJ rbK,
    (hb aWO).2.2.2.1, (hb aWO).2.2.2.2, ?_, rbH⟩
  intro i
  fin_cases i
  · exact rbF
  · exact rbG
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem mEc
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0)) :
    let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
    ∃ (G : ∀ s : Edge, oN ≃ₜ (K.m6 s).space)
      (eta : ∀ (s : Edge) (v : (M arc).vertices), (v : E) ∈ (s : Finset E) → Fin 2 → Bool),
      (∀ s, (G s).f8) ∧
      (∀ s, (G s ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
          (s : Finset E).centroid ℝ id) ∧
      ∀ (s : Edge) (v : (M arc).vertices) (hv : (v : E) ∈ (s : Finset E))
        eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔
          (G s x : E) ∈ a8p (K.m6 s).space
            (fun i z => B v (g z) i.castSucc) (eta s v hv) eps delta := by
  classical
  let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
  have acg (s : Edge) :
      ∃ G : oN ≃ₜ (K.m6 s).space,
        G.f8 ∧
        (G ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
          (s : Finset E).centroid ℝ id ∧
        ∀ (v : (M arc).vertices), (v : E) ∈ (s : Finset E) → ∃ eta : Fin 2 → Bool,
          ∀ eps delta (x : oN),
            (x : P2) ∈ ahI eps delta ↔
              (G x : E) ∈ a8p (K.m6 s).space
                (fun i z => B v (g z) i.castSucc) eta eps delta := by
    obtain ⟨p, T, G, hG, hps, aiw, aao, ra3, hcenter, aCa,
      ra4, ra5, iVp, aso, ra6, abz, hne, apj, apo⟩ :=
      klc hAC hAR hAF S K F hF H hH g hg abw
        M hMK kL reg fr arc sheet hreg hfr afn aer B hB s s.property.1 s.property.2
    refine ⟨G, hG, hcenter, ?_⟩
    intro v hv
    obtain ⟨eta, jh, aeF⟩ := apo v hv
    refine ⟨eta, ?_⟩
    intro eps delta x
    rw [aiw]
    exact and_congr Iff.rfl (and_congr
      (aeF 0 eps (G x) (G x).property)
      (aeF 1 delta (G x) (G x).property))
  choose G hG hcenter bcq using acg
  choose eta jh using bcq
  exact ⟨G, eta, hG, hcenter, jh⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem mYs
    {E : Type*} [Qb E] (J : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (G : oN ≃ₜ J)
    (hQ : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p J c eta eps delta)
    (eps delta : Bool) (x : oN) :
    (x : P2) ∈ ahI eps delta ↔
      ((azU eta).trans G x : E) ∈
        a8p J c (fun _ => true) eps delta := by
  have h := rbg G
    (a8p J c eta) hQ eta eps delta x
  simp only [a8p] at h ⊢
  simp only [gVL] at h
  simpa only [aCH, ↓reduceIte] using h
theorem gUU
    {E : Type*} [Qb E] (J : Set E) (c : Fin 2 → E → ℝ)
    (G : oN ≃ₜ J)
    (hQ : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p J c (fun _ => true) eps delta)
    (i : Fin 2) (sign : Bool) (x : oN) :
    (x : P2) ∈ afy i sign ↔
      (G x : E) ∈ cw3 J c (fun _ => true) i sign := by
  fin_cases i
  · change (x : P2) ∈ afy 0 sign ↔
      (G x : E) ∈ cw3 J c (fun _ => true) 0 sign
    rw [← eiC false sign]
    change ((x : P2) ∈ ahI false sign ∧
      (x : P2) ∈ ahI (!false) sign) ↔ _
    rw [hQ, hQ]
    exact Set.ext_iff.mp (dJf J c (fun _ => true) false sign).2.1 (G x)
  · change (x : P2) ∈ afy 1 sign ↔
      (G x : E) ∈ cw3 J c (fun _ => true) 1 sign
    rw [← eiB sign false]
    change ((x : P2) ∈ ahI sign false ∧
      (x : P2) ∈ ahI sign (!false)) ↔ _
    rw [hQ, hQ]
    exact Set.ext_iff.mp (dJf J c (fun _ => true) sign false).1 (G x)
theorem mUL
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {J r : Set E} (G : oN ≃ₜ J) (hG : G.f8)
    (i : Fin 2) (sign : Bool) (hr : r ⊆ J)
    (hmem : ∀ x : oN,
      (x : P2) ∈ afy i sign ↔ (G x : E) ∈ r) :
    c8 ℝ r
      {(G ⟨(0, 0), axu i sign (left_mem_segment ℝ _ _)⟩ : E),
        (G ⟨aoj i sign,
          axu i sign (right_mem_segment ℝ _ _)⟩ : E)} := by
  obtain ⟨f, hf, hval⟩ := hG
  have hfi : InjOn f oN := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' afy i sign = r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hval ⟨x, axu i sign hx⟩]
      exact (hmem _).mp hx
    · intro hy
      let x := G.symm ⟨y, hr hy⟩
      have hGx : (G x : E) = y := congrArg Subtype.val (G.apply_symm_apply _)
      exact ⟨x, (hmem x).mpr (hGx.symm ▸ hy), (hval x).symm.trans hGx⟩
  have hball := (fvo i sign).aqT hf
    (axu i sign) hfi
  rw [himage, image_pair] at hball
  rw [← hval ⟨(0, 0), axu i sign (left_mem_segment ℝ _ _)⟩,
    ← hval ⟨aoj i sign,
      axu i sign (right_mem_segment ℝ _ _)⟩] at hball
  exact hball
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem abpa (eps delta : Bool) :
    ∃ x ∈ ahI eps delta,
      x ∉ afy 0 delta ∧ x ∉ afy 1 eps := by
  let x : P2 := (1 / 2 : ℝ) • aoj 1 eps +
    (1 / 2 : ℝ) • aoj 0 delta
  have hc₁ : aoj 1 eps ∈ ahI eps delta :=
    subset_convexHull ℝ _ ⟨1, rfl⟩
  have hc₀ : aoj 0 delta ∈ ahI eps delta :=
    subset_convexHull ℝ _ ⟨2, rfl⟩
  have hx : x ∈ ahI eps delta :=
    (convex_convexHull ℝ _) hc₁ hc₀ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨x, hx, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have he := congrArg Prod.fst heq
    cases eps <;> cases delta <;> norm_num [x, aoj] at he
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have he := congrArg Prod.snd heq
    cases eps <;> cases delta <;> norm_num [x, aoj] at he
theorem aboT
    {E : Type*} [Qb E] (J : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool)
    (G : oN ≃ₜ J)
    (aiw : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p J c eta eps delta)
    (signs : Fin 2 → Bool) :
    ∃ y ∈ J, ∀ i : Fin 2, if signs i then 0 < c i y else c i y < 0 := by
  let eps := aCH (eta 0) (signs 0)
  let delta := aCH (eta 1) (signs 1)
  obtain ⟨x, hx, hxr₀, hxr₁⟩ := abpa eps delta
  let xd : oN := ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩⟩
  have hq := (aiw eps delta xd).mp hx
  have hn₀ : c 0 (G xd) ≠ 0 := by
    intro hz
    have abZ : (G xd : E) ∈ a8p J c eta (!eps) delta := by
      refine ⟨(G xd).property, ?_, hq.2.2⟩
      rw [hz]
      cases aCH (eta 0) (!eps) <;> exact le_rfl
    have hi := (eiC eps delta).subset
      ⟨hx, (aiw (!eps) delta xd).mpr abZ⟩
    exact hxr₀ hi
  have hn₁ : c 1 (G xd) ≠ 0 := by
    intro hz
    have abZ : (G xd : E) ∈ a8p J c eta eps (!delta) := by
      refine ⟨(G xd).property, hq.2.1, ?_⟩
      rw [hz]
      cases aCH (eta 1) (!delta) <;> exact le_rfl
    have hi := (eiB eps delta).subset
      ⟨hx, (aiw eps (!delta) xd).mpr abZ⟩
    exact hxr₁ hi
  have gaU : bU7 (signs 0) (c 0 (G xd)) := by
    simpa only [eps, gVL] using hq.2.1
  have gaV : bU7 (signs 1) (c 1 (G xd)) := by
    simpa only [delta, gVL] using hq.2.2
  refine ⟨G xd, (G xd).property, ?_⟩
  intro i
  fin_cases i
  · change if signs 0 then 0 < c 0 (G xd) else c 0 (G xd) < 0
    cases hs : signs 0 <;> simp only [bU7, hs,
      Bool.false_eq_true, ↓reduceIte] at gaU ⊢
    · exact lt_of_le_of_ne gaU hn₀
    · exact lt_of_le_of_ne gaU hn₀.symm
  · change if signs 1 then 0 < c 1 (G xd) else c 1 (G xd) < 0
    cases hs : signs 1 <;> simp only [bU7, hs,
      Bool.false_eq_true, ↓reduceIte] at gaV ⊢
    · exact lt_of_le_of_ne gaV hn₁
    · exact lt_of_le_of_ne gaV hn₁.symm
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem f9u
    {E : Type*} [Qb E] {D J : Set E} {α β t : ℝ}
    (ht : t ∈ Icc α β)
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D) (G : oN ≃ₜ J)
    (aas : ∀ x : oN, (H ⟨(x, t), x.property, ht⟩ : E) = G x)
    (x : ↥(oN ×ˢ Icc α β)) :
    (H x : E) ∈ J ↔ (x : P2 × ℝ).2 = t := by
  constructor
  · intro hx
    let y : oN := G.symm ⟨H x, hx⟩
    have he : (H ⟨(y, t), y.property, ht⟩ : E) = H x :=
      (aas y).trans (congrArg Subtype.val (G.apply_symm_apply _))
    exact (congrArg (fun z : ↥(oN ×ˢ Icc α β) => (z : P2 × ℝ).2)
      (H.injective (Subtype.ext he))).symm
  · intro hx
    let y : oN := ⟨(x : P2 × ℝ).1, x.property.1⟩
    have he : x = ⟨(y, t), y.property, ht⟩ := Subtype.ext (Prod.ext rfl hx)
    rw [he, aas]
    exact (G y).property
theorem abnR
    {E : Type*} [Qb E] {D Z : Set E} {α β : ℝ}
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D) (Q : Bool → Bool → Set E)
    (hQ : ∀ eps delta (x : ↥(oN ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ ahI eps delta ↔ (H x : E) ∈ Q eps delta)
    (aIK : Q false false ∩ Q true true = Z)
    (x : ↥(oN ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z := by
  rw [← mem_singleton_iff, ← e3w false false]
  change ((x : P2 × ℝ).1 ∈ ahI false false ∧
    (x : P2 × ℝ).1 ∈ ahI true true) ↔ _
  rw [hQ, hQ]
  exact Set.ext_iff.mp aIK (H x)
theorem iTj
    {E : Type*} [Qb E] {D Z : Set E} {α β : ℝ}
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D) (c : Fin 2 → E → ℝ)
    (hQ : ∀ eps delta (x : ↥(oN ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ ahI eps delta ↔
        (H x : E) ∈ D ∩ {z | ∀ i : Fin 2,
          if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0})
    (aIK : {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} = Z)
    (x : ↥(oN ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 = (0, 0) ↔ (H x : E) ∈ Z := by
  have bKj (eps delta : Bool) :
      D ∩ {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0} =
        a8p D c (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  apply abnR H
    (fun eps delta => a8p D c (fun _ => true) eps delta)
    (fun eps delta y => by rw [← bKj]; exact hQ eps delta y) ?_ x
  exact (dJf D c (fun _ => true) false false).2.2.1.trans aIK
theorem kjB
    {E : Type*} [Qb E] {D : Set E} {α β : ℝ}
    (H : ↥(oN ×ˢ Icc α β) ≃ₜ D) (c : Fin 2 → E → ℝ)
    (hQ : ∀ eps delta (x : ↥(oN ×ˢ Icc α β)),
      (x : P2 × ℝ).1 ∈ ahI eps delta ↔
        (H x : E) ∈ D ∩ {z | ∀ i : Fin 2,
          if (![eps, delta] i) then 0 ≤ c i z else c i z ≤ 0})
    (i : Fin 2) (x : ↥(oN ×ˢ Icc α β)) :
    (x : P2 × ℝ).1 ∈ alP i ↔ c i (H x) = 0 := by
  have bKj (eps delta : Bool) :
      (x : P2 × ℝ).1 ∈ ahI eps delta ↔
        (H x : E) ∈ a8p D c (fun _ => true) eps delta := by
    refine (hQ eps delta x).trans ?_
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro k
      fin_cases k
      · exact h0
      · exact h1
  have czB (i : Fin 2) (sign : Bool) :
      (x : P2 × ℝ).1 ∈ afy i sign ↔
        (H x : E) ∈ cw3 D c (fun _ => true) i sign := by
    fin_cases i
    · change (x : P2 × ℝ).1 ∈ afy 0 sign ↔ _
      rw [← eiC false sign]
      change ((x : P2 × ℝ).1 ∈ ahI false sign ∧
        (x : P2 × ℝ).1 ∈ ahI (!false) sign) ↔ _
      rw [bKj, bKj]
      exact Set.ext_iff.mp (dJf D c (fun _ => true) false sign).2.1 (H x)
    · change (x : P2 × ℝ).1 ∈ afy 1 sign ↔ _
      rw [← eiB sign false]
      change ((x : P2 × ℝ).1 ∈ ahI sign false ∧
        (x : P2 × ℝ).1 ∈ ahI sign (!false)) ↔ _
      rw [bKj, bKj]
      exact Set.ext_iff.mp (dJf D c (fun _ => true) sign false).1 (H x)
  change ((x : P2 × ℝ).1 ∈ afy i false ∨
    (x : P2 × ℝ).1 ∈ afy i true) ↔ _
  rw [czB, czB]
  constructor
  · rintro (hx | hx) <;> exact hx.2.1
  · intro hx
    rcases le_total (c i.rev (H x)) 0 with hneg | hpos
    · exact Or.inl ⟨(H x).property, hx, hneg⟩
    · exact Or.inr ⟨(H x).property, hx, hpos⟩
theorem mEb (eta : Fin 2 → Bool) (i : Fin 2) (x : P2) :
    bcX eta x ∈ alP i ↔ x ∈ alP i := by
  have h := (mYR eta i false x).or
    (mYR eta i true x)
  change (_ ∈ afy i false ∨ _ ∈ afy i true) ↔
    (x ∈ afy i false ∨ x ∈ afy i true)
  cases he : eta i.rev
  · simpa only [he, aCH, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, or_comm] using h
  · simpa only [he, aCH, ↓reduceIte] using h
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem mYB (signs : Fin 2 → Bool) (i : Fin 2) :
    afy i (signs i.rev) ⊆ bQ9 (signs 0) (signs 1) := by
  fin_cases i
  · exact subset_union_left
  · exact subset_union_right
theorem c5u (signs : Fin 2 → Bool) (i : Fin 2) :
    afy i (signs i.rev) ⊆ ahI (signs 0) (signs 1) := by
  fin_cases i
  · exact fun _ hx => (bgr (signs 0) (signs 1)).1 (Or.inr (Or.inl hx))
  · exact fun _ hx => (bgr (signs 0) (signs 1)).1 (Or.inr (Or.inr hx))
theorem ablS
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (signs : Fin 2 → Bool) (α β : ℝ) (hαβ : α < β)
    (F : Fin 2 → Set E) (Q : Bool → Set E) (Z : Set E)
    (f : ∀ i, ↥(afy i (signs i.rev) ×ˢ Icc α β) ≃ₜ F i)
    (e : ∀ j, ahI (signs 0) (signs 1) ≃ₜ Q j)
    (hf : ∀ i, (f i).f8) (he : ∀ j, (e j).f8)
    (hinter : F 0 ∩ F 1 = Z) (hdisj : Disjoint (Q false) (Q true))
    (z : Icc α β → E)
    (mJ : ∀ x : ↥(afy 0 (signs 1) ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f 0 x : E) ∈ Z)
    (hz : ∀ i (t : Icc α β),
      (f i ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (kS : ∀ j i (x : ahI (signs 0) (signs 1)),
      (e j x : E) ∈ F i ↔ (x : P2) ∈ afy i (signs i.rev))
    (aas : ∀ i j (x : afy i (signs i.rev)),
      (f i ⟨(x, if j then β else α), x.property,
        by cases j <;> simp [hαβ.le]⟩ : E) =
          e j ⟨x, c5u signs i x.property⟩) :
    ∃ H : cMx (signs 0) (signs 1) α β ≃ₜ
        ↥((F 0 ∪ F 1) ∪ (Q false ∪ Q true)),
      H.f8 ∧
      (∀ i (x : ↥(afy i (signs i.rev) ×ˢ Icc α β)),
        (H ⟨x, Or.inl ⟨mYB signs i x.property.1,
          x.property.2⟩⟩ : E) = f i x) ∧
      ∀ j (x : ahI (signs 0) (signs 1)),
        (H ⟨(x, if j then β else α), Or.inr ⟨x.property,
          by cases j <;> simp⟩⟩ : E) = e j x := by
  classical
  let R := bQ9 (signs 0) (signs 1)
  let gVQ := ahI (signs 0) (signs 1)
  let time := fun j : Bool => if j then β else α
  have htime (j : Bool) : time j ∈ Icc α β := by cases j <;> exact (by simpa [time] using hαβ.le)
  have hRQ : R ⊆ gVQ :=
    fun _ hx => (bgr (signs 0) (signs 1)).1 (Or.inr hx)
  obtain ⟨r, hr, hr0, hr1⟩ := ablT (signs 0) (signs 1) α β
    (f 0) (f 1) (hf 0) (hf 1) hinter z mJ (hz 0) (hz 1)
  have hrad (i : Fin 2) : afy i (signs i.rev) ⊆ R :=
    mYB signs i
  have f74 (i : Fin 2) (x : ↥(afy i (signs i.rev) ×ˢ Icc α β)) :
      (r ⟨x, hrad i x.property.1, x.property.2⟩ : E) = f i x := by
    fin_cases i
    · exact hr0 x
    · exact hr1 x
  have hpre (i : Fin 2) (j : Bool)
      (x : ↥(afy i (signs i.rev) ×ˢ Icc α β)) :
      (x : P2 × ℝ).2 = time j ↔ (f i x : E) ∈ Q j :=
    ablU (signs 0) (signs 1) i (signs i.rev) α β
      (time j) (htime j) (c5u signs i)
      (f i) (e j) (kS j i) (aas i j) x
  have fox (j : Bool) (x : ↥(R ×ˢ Icc α β)) :
      (x : P2 × ℝ).2 = time j ↔ (r x : E) ∈ Q j := by
    rcases x.property.1 with hx | hx
    · have hv := f74 0 ⟨x, hx, x.property.2⟩
      exact (hpre 0 j ⟨x, hx, x.property.2⟩).trans (by rw [← hv])
    · have hv := f74 1 ⟨x, hx, x.property.2⟩
      exact (hpre 1 j ⟨x, hx, x.property.2⟩).trans (by rw [← hv])
  have fQQ (j : Bool) (x : R) :
      (r ⟨(x, time j), x.property, htime j⟩ : E) = e j ⟨x, hRQ x.property⟩ := by
    rcases x.property with hx | hx
    · exact (f74 0 ⟨(x, time j), hx, htime j⟩).trans (aas 0 j ⟨x, hx⟩)
    · exact (f74 1 ⟨(x, time j), hx, htime j⟩).trans (aas 1 j ⟨x, hx⟩)
  obtain ⟨d, hd, hd0, hd1⟩ := ablV
    (signs 0) (signs 1) α β hαβ (e false) (e true) (he false) (he true) hdisj
  have mYC (j : Bool) (x : gVQ) :
      (d ⟨(x, time j), x.property, by cases j <;> simp [time]⟩ : E) = e j x := by
    cases j
    · exact hd0 x
    · exact hd1 x
  have adq (x : ↥(R ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ gVQ ×ˢ ({α, β} : Set ℝ) ↔ (r x : E) ∈ Q false ∪ Q true := by
    have h0 := fox false x
    have h1 := fox true x
    simpa only [mem_prod, hRQ x.property.1, true_and, mem_insert_iff,
      mem_singleton_iff, mem_union, time, Bool.false_eq_true, if_false, if_true] using h0.or h1
  have hagree (x : P2 × ℝ) (hxR : x ∈ R ×ˢ Icc α β)
      (hxQ : x ∈ gVQ ×ˢ ({α, β} : Set ℝ)) :
      (r ⟨x, hxR⟩ : E) = d ⟨x, hxQ⟩ := by
    rcases x with ⟨y, t⟩
    rcases hxQ.2 with h | h
    · change t = α at h
      subst t
      exact (fQQ false ⟨y, hxR.1⟩).trans (mYC false ⟨y, hxQ.1⟩).symm
    · change t = β at h
      subst t
      exact (fQQ true ⟨y, hxR.1⟩).trans (mYC true ⟨y, hxQ.1⟩).symm
  obtain ⟨H, hH, hHr, hHd⟩ := Homeomorph.a8h r d hr hd adq hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro i x
    exact (hHr ⟨x, hrad i x.property.1, x.property.2⟩).trans (f74 i x)
  · intro j x
    exact (hHd ⟨(x, time j), x.property, by cases j <;> simp [time]⟩).trans (mYC j x)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
structure cEH
    {X : Type*} [Qb X]
    (f : V2 → X) (wS : Set X)
    (base : wS) (J : Subgroup (Qf wS base))
    (c : Bool → P2 → V2) (τ : C3 → X) (b : ℝ) where
  A : Set V2
  M : Set V2
  C : Set V2
  L : Set V2
  R : Set V2
  s0 : Bool
  s1 : Bool
  u : V2
  v : V2
  pA : cV2 wS f (A ∩ Q2)
    (c false (0, adl (!s0))) (c false (1, adl (!s0)))
  pC : cV2 wS f (C ∩ Q2)
    (c true (1, adl (!s1))) (c true (0, adl (!s1)))
  pL : cV2 wS f L (c false (0, adl s0)) u
  pR : cV2 wS f R v (c false (1, adl s0))
  E0 : b7V wS (τ ∘ aBL s0 s1) b 0
  E1 : b7V wS (τ ∘ aBL s0 s1) b 1
  D0 : fvr E0
  D1 : fvr E1
  ehF : c8 P2 A ((A ∩ Q2) ∪ c false '' arm (adl (!s0)))
  eC0 : c8 P2 M
    (((M ∩ Q2) ∪ c false '' arm (adl s0)) ∪ c true '' arm (adl s1))
  ehG : c8 P2 C ((C ∩ Q2) ∪ c true '' arm (adl (!s1)))
  e2w : Disjoint A M
  e2v : Disjoint M C
  dYS : Disjoint A C
  cover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = D2
  gT4 : (c false '' source) ∩ A = c false '' arm (adl (!s0))
  gT6 : (c false '' source) ∩ M = c false '' arm (adl s0)
  gT7 : (c true '' source) ∩ M = c true '' arm (adl s1)
  gT9 : (c true '' source) ∩ C = c true '' arm (adl (!s1))
  gT5 : Disjoint A (c true '' source)
  gT8 : Disjoint C (c false '' source)
  q3S : c8 ℝ (A ∩ Q2)
    {c false (0, adl (!s0)), c false (1, adl (!s0))}
  q3T : c8 ℝ (C ∩ Q2)
    {c true (0, adl (!s1)), c true (1, adl (!s1))}
  q3U : u ≠ v
  gUt : c8 ℝ L {c false (0, adl s0), u}
  gUu : c8 ℝ R {v, c false (1, adl s0)}
  gUv : Disjoint L R
  gUw : L ∪ R = M ∩ Q2
  q3V : L ∩ c false '' arm (adl s0) = {c false (0, adl s0)}
  q3W : R ∩ c false '' arm (adl s0) = {c false (1, adl s0)}
  q3X : L ∩ c true '' arm (adl s1) = {u}
  q3Y : R ∩ c true '' arm (adl s1) = {v}
  H : Q2 ≃ₜ Q2
  q3Z : H.f8
  H_base : (H ajf : V2) = c false (0, adl (!s0))
  rho : Path E0.a E0.a
  complement : Path E0.a E1.a
  mS4 : ∀ t : unitInterval, (rho t : X) = f (H (acZ t))
  cases :
    ((u = c true (0, adl s1) ∧ v = c true (1, adl s1)) ∧
      ∃ (a : Path E0.a E1.a) (β : Path E1.r E1.l)
        (γ : Path E1.c E0.c) (d : Path E0.l E0.r),
        (∀ t : unitInterval, (a t : X) = f (pA.chart t)) ∧
        (∀ t : unitInterval, (β t : X) = f (pR.chart (unitInterval.symm t))) ∧
        (∀ t : unitInterval, (γ t : X) = f (pC.chart t)) ∧
        (∀ t : unitInterval, (d t : X) = f (pL.chart (unitInterval.symm t))) ∧
        complement = ((((((D0.AR.trans d.symm).trans D0.CL.symm).trans γ.symm).trans
          D1.CL).trans β.symm).trans D1.AR.symm) ∧
        rho.Homotopic (a.trans complement.symm) ∧
        ∀ (p : Path base E0.z) (q : Path base E1.z),
          awt (p.trans E0.ra) (q.trans E1.ra) a *
            awt (q.trans E1.rr) (q.trans E1.rl) β *
            awt (q.trans E1.rc) (p.trans E0.rc) γ *
            awt (p.trans E0.rl) (p.trans E0.rr) d ∉ J) ∨
    ((u = c true (1, adl s1) ∧ v = c true (0, adl s1)) ∧
      ∃ (a : Path E1.a E0.a) (β : Path E0.r E1.l)
        (γ : Path E1.c E0.c) (d : Path E0.l E1.r),
        (∀ t : unitInterval, (a t : X) = f (pA.chart (unitInterval.symm t))) ∧
        (∀ t : unitInterval, (β t : X) = f (pL.chart t)) ∧
        (∀ t : unitInterval, (γ t : X) = f (pC.chart t)) ∧
        (∀ t : unitInterval, (d t : X) = f (pR.chart t)) ∧
        complement = ((((((D0.AR.trans β).trans D1.CL.symm).trans γ).trans
          D0.CL).trans d).trans D1.AR.symm) ∧
        rho.Homotopic (a.symm.trans complement.symm) ∧
        ∀ (p : Path base E0.z) (q : Path base E1.z),
          awt (q.trans E1.ra) (p.trans E0.ra) a *
            awt (p.trans E0.rr) (q.trans E1.rl) β *
            awt (q.trans E1.rc) (p.trans E0.rc) γ *
            awt (p.trans E0.rl) (q.trans E1.rr) d ∉ J)
theorem aa6R
    {X : Type*} [Qb X] {wS : Set X}
    {base : wS} {J : Subgroup (Qf wS base)} [J.Normal]
    (f : V2 → X) (hf : Qg f D2) (rim : C(Q2, wS))
    (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ J)
    (c : Bool → P2 → V2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (τ : C3 → X) (hτ : Qg τ iG)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    (egn : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (e0N : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    {b : ℝ} (hb : b < 1) :
    Nonempty (cEH f wS base J c τ b) := by
  have hS : c8 P2 D2 Q2 :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have aZ8 : MapsTo f Q2 wS := by
    intro x hx
    rw [fq ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  have hc (i : Bool) : Qg (c i) source := (apZ i).continuousOn
  have hfQ := hf.mono hS.1
  obtain ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR, E0, E1,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, huv, hLI, hRI, hLR, dYW, hLW, hRW, hLZ, hRZ, hcases⟩ :=
    aa84 hS c apZ hci hcS hcQ hdisj f
      hf aZ8 τ hτ bQ4 egn e0N hb
  let τ' := τ ∘ aBL s0 s1
  have hτ' : Qg τ' iG := hτ.comp
    (aBL s0 s1).continuous.continuousOn
    (fun z hz ↦ (brR s0 s1 z).mpr hz)
  have kiR (z : C3) (hz : z ∈ iG) (ht : z.2 = 0 ∨ z.2 = 1) : τ' z ∈ wS := by
    apply bQ4 _ ((brR s0 s1 z).mpr hz)
    simpa only [eCg] using ht
  obtain ⟨D0⟩ := q30 τ' hτ' kiR 0 (by simp) E0
  obtain ⟨D1⟩ := q30 τ' hτ' kiR 1 (by simp) E1
  have hD0 := q31 f (c false) (c true) τ
    (hc false) (hc true) egn e0N s0 s1 0 E0 D0
  have hD1 := q31 f (c false) (c true) τ
    (hc false) (hc true) egn e0N s0 s1 1 E1 D1
  have hane : c false (0, adl (!s0)) ≠ c false (1, adl (!s0)) := by
    have acH : adl (!s0) ∈ Icc (-1 : ℝ) 1 := by
      cases s0 <;> norm_num [adl]
    intro he
    have hh := hci false (show (0, adl (!s0)) ∈ source from ⟨by norm_num, acH⟩)
      (show (1, adl (!s0)) ∈ source from ⟨by norm_num, acH⟩) he
    have := congrArg Prod.fst hh
    norm_num at this
  have j5s (t : unitInterval) : pL.eDd t ∈ M ∩ Q2 :=
    dYW.subset (Or.inl (pL.chart t).property)
  have drS (t : unitInterval) : pR.eDd t ∈ M ∩ Q2 :=
    dYW.subset (Or.inr (pR.chart t).property)
  rcases hcases with ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _⟩ |
    ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _⟩
  · let LP := pL.eDd.cast rfl hu.symm
    let KP := pC.eDd.symm
    let NP := pR.eDd.cast hv.symm rfl
    obtain ⟨H, rho, B, hH, hbase, hB, jD, hhom⟩ :=
      q32 hS c hc hcQ hAM hAC hcover s0 s1
        h0A hA1 hAI hane pA.chart pA.bG9 pA.cvM pA.ehP
        0 1 (by simp) (by simp) LP KP NP j5s
        (fun r ↦ (pC.chart (unitInterval.symm r)).property) drS
        f hfQ aZ8 a ha
    let T := ((((((D0.AR.trans d.symm).trans D0.CL.symm).trans γ.symm).trans
      D1.CL).trans β.symm).trans D1.AR.symm)
    let P := ((((((bU4 (c false) (hc false) 0 s0).trans LP).trans
      (bU4 (c true) (hc true) 0 s1).symm).trans KP).trans
      (bU4 (c true) (hc true) 1 s1)).trans NP).trans
      (bU4 (c false) (hc false) 1 s0).symm
    have hTB : T = B := by
      apply Path.ext
      funext r
      apply Subtype.ext
      apply Eq.trans _ (hB r).symm
      have hT : ∀ r, (T r : X) = f (P r) := by
        dsimp only [T, P]
        repeat' apply q33 f
        · exact fun s ↦ (hD0 s).1
        · intro s
          simpa [LP, cV2.eDd] using hd (unitInterval.symm s)
        · exact fun s ↦ (hD0 (unitInterval.symm s)).2
        · exact fun s ↦ hγ (unitInterval.symm s)
        · exact fun s ↦ (hD1 s).2
        · intro s
          simpa [NP, cV2.eDd] using hβ (unitInterval.symm s)
        · exact fun s ↦ (hD1 (unitInterval.symm s)).1
      exact hT r
    have hout (p : Path base E0.z) (q : Path base E1.z) :
        awt (p.trans E0.ra) (q.trans E1.ra) a *
          awt (q.trans E1.rr) (q.trans E1.rl) β *
          awt (q.trans E1.rc) (p.trans E0.rc) γ *
          awt (p.trans E0.rl) (p.trans E0.rr) d ∉ J := by
      have hex := q34 f rim fq aFh abY
        H rho jD (p.trans E0.ra)
      rw [Path.gUx _ hhom] at hex
      have he : (a.trans B.symm).Homotopic
          (((((((a.trans D1.AR).trans β).trans D1.CL.symm).trans γ).trans D0.CL).trans d).trans
            D0.AR.symm) := by
        rw [← hTB]
        apply Path.Homotopic.Quotient.eq.mp
        simp only [T, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.trans_assoc]
      rw [Path.gUx _ he] at hex
      intro hin
      apply hex
      apply J.inv_mem_iff.mp
      change awt _ _ _ ∈ J
      rwa [aa85 E0 E1 D0 D1 base p q a β γ d]
    exact ⟨{
      A := A, M := M, C := C, L := L, R := R, s0 := s0, s1 := s1, u := u, v := v
      pA := pA, pC := pC, pL := pL, pR := pR, E0 := E0, E1 := E1, D0 := D0, D1 := D1
      ehF := hA, eC0 := hM, ehG := hC
      e2w := hAM, e2v := hMC, dYS := hAC, cover := hcover
      gT4 := h0A, gT6 := h0M, gT7 := h1M, gT9 := h1C
      gT5 := hA1, gT8 := hC0, q3S := hAI, q3T := hCI
      q3U := huv, gUt := hLI, gUu := hRI
      gUv := hLR, gUw := dYW, q3V := hLW, q3W := hRW
      q3X := hLZ, q3Y := hRZ
      H := H, q3Z := hH, H_base := hbase, rho := rho, complement := B, mS4 := jD
      cases := Or.inl ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, hTB.symm, hhom, hout⟩ }⟩
  · let LP := pL.eDd.cast rfl hu.symm
    let KP := pC.eDd
    let NP := pR.eDd.cast hv.symm rfl
    have ha' (r : unitInterval) : (a.symm r : X) = f (pA.chart r) := by
      simpa using ha (unitInterval.symm r)
    obtain ⟨H, rho, B, hH, hbase, hB, jD, hhom⟩ :=
      q32 hS c hc hcQ hAM hAC hcover s0 s1
        h0A hA1 hAI hane pA.chart pA.bG9 pA.cvM pA.ehP
        1 0 (by simp) (by simp) LP KP NP j5s
        (fun r ↦ (pC.chart r).property) drS f hfQ aZ8 a.symm ha'
    let T := ((((((D0.AR.trans β).trans D1.CL.symm).trans γ).trans
      D0.CL).trans d).trans D1.AR.symm)
    let P := ((((((bU4 (c false) (hc false) 0 s0).trans LP).trans
      (bU4 (c true) (hc true) 1 s1).symm).trans KP).trans
      (bU4 (c true) (hc true) 0 s1)).trans NP).trans
      (bU4 (c false) (hc false) 1 s0).symm
    have hTB : T = B := by
      apply Path.ext
      funext r
      apply Subtype.ext
      apply Eq.trans _ (hB r).symm
      have hT : ∀ r, (T r : X) = f (P r) := by
        dsimp only [T, P]
        repeat' apply q33 f
        · exact fun s ↦ (hD0 s).1
        · exact hβ
        · exact fun s ↦ (hD1 (unitInterval.symm s)).2
        · exact hγ
        · exact fun s ↦ (hD0 s).2
        · exact hd
        · exact fun s ↦ (hD1 (unitInterval.symm s)).1
      exact hT r
    have hout (p : Path base E0.z) (q : Path base E1.z) :
        awt (q.trans E1.ra) (p.trans E0.ra) a *
          awt (p.trans E0.rr) (q.trans E1.rl) β *
          awt (q.trans E1.rc) (p.trans E0.rc) γ *
          awt (p.trans E0.rl) (q.trans E1.rr) d ∉ J := by
      have hex := q34 f rim fq aFh abY
        H rho jD (p.trans E0.ra)
      rw [Path.gUx _ hhom] at hex
      have he : (a.trans B).Homotopic
          (((((((a.trans D0.AR).trans β).trans D1.CL.symm).trans γ).trans D0.CL).trans d).trans
            D1.AR.symm) := by
        rw [← hTB]
        apply Path.Homotopic.Quotient.eq.mp
        simp only [T, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      intro hin
      have aFd : awt (q.trans E1.ra) (q.trans E1.ra) (a.trans B) ∈ J := by
        rw [fu5 _ _ he, aa86 E0 E1 D0 D1 base p q a β γ d]
        exact hin
      have hRot : awt (p.trans E0.ra) (p.trans E0.ra) (B.trans a) ∈ J :=
        (q35 J (q.trans E1.ra) (p.trans E0.ra) a B).mpr aFd
      have hInv : awt (p.trans E0.ra) (p.trans E0.ra) (a.symm.trans B.symm) ∈ J := by
        rw [← Path.trans_symm, dg4]
        exact J.inv_mem hRot
      exact hex (J.inv_mem_iff.mp hInv)
    exact ⟨{
      A := A, M := M, C := C, L := L, R := R, s0 := s0, s1 := s1, u := u, v := v
      pA := pA, pC := pC, pL := pL, pR := pR, E0 := E0, E1 := E1, D0 := D0, D1 := D1
      ehF := hA, eC0 := hM, ehG := hC
      e2w := hAM, e2v := hMC, dYS := hAC, cover := hcover
      gT4 := h0A, gT6 := h0M, gT7 := h1M, gT9 := h1C
      gT5 := hA1, gT8 := hC0, q3S := hAI, q3T := hCI
      q3U := huv, gUt := hLI, gUu := hRI
      gUv := hLR, gUw := dYW, q3V := hLW, q3W := hRW
      q3X := hLZ, q3Y := hRZ
      H := H, q3Z := hH, H_base := hbase, rho := rho, complement := B, mS4 := jD
      cases := Or.inr ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, hTB.symm, hhom, hout⟩ }⟩
theorem cEH.aa6J
    {X : Type*} [Qb X] {wS : Set X}
    {base : wS} {J : Subgroup (Qf wS base)}
    {f : V2 → X}
    {c : Bool → P2 → V2} {τ : C3 → X} {b : ℝ}
    (D : cEH f wS base J c τ b)
    (rim : C(Q2, wS)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf)) :
    Nonempty (Path base D.E0.z × Path base D.E1.z) := by
  obtain ⟨p⟩ := aa88 f rim fq aFh D.H D.rho D.mS4
  exact ⟨p.trans D.E0.ra.symm, (p.trans D.complement).trans D.E1.ra.symm⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem acMG
    {D E F X : Type*}
    [Qc D] [Qd ℝ D] [FiniteDimensional ℝ D]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F]
    [Qb X] [T2Space X]
    (Q : Qa E X) (H : Qa E E)
    (T : Qa D X) {c : E} {K : Set E} {U : Set X}
    (hK : Qe K) (hKS : K ⊆ Q.source)
    (hHS : H.source = Q.source \ {c}) (hHT : H.target ⊆ Q.source)
    (hH : k7 H H.source)
    (hTQ : k7 (T.trans Q.symm) (T.trans Q.symm).source)
    (C : X → X)
    (ejd : EqOn C (Q.symm.trans (H.trans Q)) (Q.symm.trans (H.trans Q)).source)
    (bM2 : EqOn C id (Q '' K)ᶜ)
    (himage : Q '' H.target ⊆ U) (abY : (Q '' K)ᶜ ⊆ U)
    (f : X → F)
    (hFQ : k7 (f ∘ Q) (Q.source ∩ Q ⁻¹' U))
    (hFT : k7 (f ∘ T) (T.source ∩ T ⁻¹' U)) :
    k7 (f ∘ C ∘ T) (T.source ∩ T ⁻¹' {Q c}ᶜ) := by
  let e := Q.symm.trans (H.trans Q)
  let DQ := T.trans Q.symm
  let V := T.source ∩ T ⁻¹' {Q c}ᶜ
  let O := (Q '' K)ᶜ
  have hV : IsOpen V :=
    T.continuousOn_toFun.isOpen_inter_preimage T.open_source isClosed_singleton.isOpen_compl
  have hO : IsOpen O :=
    (hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  have hES (z : X) (hzQ : z ∈ Q.target) (hz : z ∈ ({Q c} : Set X)ᶜ) :
      z ∈ e.source := by
    have hxH : Q.symm z ∈ H.source := by
      rw [hHS]
      refine ⟨Q.map_target hzQ, ?_⟩
      intro he
      have he' : Q.symm z = c := mem_singleton_iff.mp he
      exact hz (mem_singleton_iff.mpr ((Q.right_inv hzQ).symm.trans (congrArg Q he')))
    exact ⟨hzQ, hxH, hHT (H.map_source hxH)⟩
  have lU := (hFQ.comp hH).comp hTQ
  apply k7.locality
  intro x hx
  by_cases hzQ : T x ∈ Q.target
  · let N := (T.trans e).source
    have hxN : x ∈ N := ⟨hx.1, hES (T x) hzQ hx.2⟩
    refine ⟨N, hxN, ?_⟩
    have hsub : V ∩ N ⊆ DQ.source ∩ DQ ⁻¹'
        (H.source ∩ H ⁻¹' (Q.source ∩ Q ⁻¹' U)) := by
      intro y hy
      have hye : T y ∈ e.source := hy.2.2
      change (T y ∈ Q.target ∧ Q.symm (T y) ∈ H.source ∧
        H (Q.symm (T y)) ∈ Q.source) at hye
      refine ⟨⟨hy.2.1, hye.1⟩, hye.2.1, hye.2.2, ?_⟩
      exact himage ⟨H (Q.symm (T y)), H.map_source hye.2.1, rfl⟩
    apply (lU.mono (hV.inter (T.trans e).open_source) hsub).congr
    intro y hy
    change f (Q (H (Q.symm (T y)))) = f (C (T y))
    exact congrArg f (ejd hy.2.2).symm
  · have hzO : T x ∈ O := by
      rintro ⟨y, hyK, he⟩
      exact hzQ (he ▸ Q.map_source (hKS hyK))
    let N := T.source ∩ T ⁻¹' O
    have hN : IsOpen N := T.continuousOn_toFun.isOpen_inter_preimage T.open_source hO
    refine ⟨N, ⟨hx.1, hzO⟩, ?_⟩
    have hsub : V ∩ N ⊆ T.source ∩ T ⁻¹' U :=
      fun _ hy => ⟨hy.2.1, abY hy.2.2⟩
    apply (hFT.mono (hV.inter hN) hsub).congr
    intro y hy
    change f (T y) = f (C (T y))
    exact congrArg f (bM2 hy.2.2).symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem eZ2
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (Q A B : Qa E X) (H : E ≃ₜ E) (F : X ≃ₜ X)
    {K : Set E} (hK : Qe K) (hKS : K ⊆ Q.source)
    (auH : EqOn H id Kᶜ)
    (hFQ : EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target)
    (ayo : EqOn F id (Q '' K)ᶜ)
    (apQ : H.toOpenPartialHomeomorph ∈ jz E)
    (hAQ : A.trans Q.symm ∈ jz E)
    (hBQ : B.trans Q.symm ∈ jz E)
    (hAB : A.trans B.symm ∈ jz E) :
    A.trans (F.toOpenPartialHomeomorph.trans B.symm) ∈ jz E := by
  let T := A.trans (F.toOpenPartialHomeomorph.trans B.symm)
  let D := A.trans Q.symm
  let C := Q.trans B.symm
  let G := D.trans (H.toOpenPartialHomeomorph.trans C)
  let O := (Q '' K)ᶜ
  have hHS : MapsTo H Q.source Q.source := by
    intro x hx
    by_contra hn
    have cdc : H x ∉ K := fun h => hn (hKS h)
    have he : H x = x := H.injective (auH cdc)
    exact hn (he.symm ▸ hx)
  have hO : IsOpen O :=
    (hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  have aXy : C ∈ jz E :=
    (jz E).symm hBQ
  have anu : k7 G G.source :=
    (aTW E G).mp
      ((jz E).trans hAQ
        ((jz E).trans apQ aXy)) |>.1
  have nfo := (aTW E (A.trans B.symm)).mp hAB |>.1
  apply (amL T).mpr
  apply k7.locality
  intro x hx
  by_cases hxQ : A x ∈ Q.target
  · refine ⟨D.source, ⟨hx.1, hxQ⟩, ?_⟩
    have hsub : T.source ∩ D.source ⊆ G.source := by
      intro y hy
      refine ⟨hy.2, mem_univ _, hHS (Q.map_target hy.2.2), ?_⟩
      have hval : F (A y) = Q (H (Q.symm (A y))) := hFQ hy.2.2
      change Q (H (Q.symm (A y))) ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (anu.mono (T.open_source.inter D.open_source) hsub).congr
    intro y hy
    change B.symm (Q (H (Q.symm (A y)))) = B.symm (F (A y))
    exact congrArg B.symm (hFQ hy.2.2).symm
  · have xQ : A x ∈ O := by
      rintro ⟨y, hy, he⟩
      exact hxQ (he ▸ Q.map_source (hKS hy))
    let W := A.source ∩ A ⁻¹' O
    have hW : IsOpen W := A.continuousOn_toFun.isOpen_inter_preimage A.open_source hO
    refine ⟨W, ⟨hx.1, xQ⟩, ?_⟩
    have hsub : T.source ∩ W ⊆ (A.trans B.symm).source := by
      intro y hy
      refine ⟨hy.1.1, ?_⟩
      have hval : F (A y) = A y := ayo hy.2.2
      change A y ∈ B.target
      rw [← hval]
      exact hy.1.2.2
    apply (nfo.mono (T.open_source.inter hW) hsub).congr
    intro y hy
    change B.symm (A y) = B.symm (F (A y))
    exact congrArg B.symm (ayo hy.2.2).symm
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abRo (W : aIv E)
    {q : E} {β γ : ℝ}
    (M : aml W.carrier W.height q β)
    (bby : aml W.carrier (-W.height) q γ)
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i k => (P i).boundary ℝ ∩ (P k).boundary ℝ ⊆ {q}))
    (ajQ : ¬ Pairwise (fun i k => Disjoint ((P i).boundary ℝ) ((P k).boundary ℝ)))
    (kL : W.carrier ∩ {x | W.height x = 0} = ⋃ i, (P i).boundary ℝ)
    (hcount : aJW (fun i => (P i).boundary ℝ) = W.aDx 0)
    (j : Fin m) (hqP : q ∈ (P j).boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d ((P j).boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ ((P j).boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ ((P j).boundary ℝ))
    (hunion : s₀ ∪ s₁ = W.carrier) (hinter : s₀ ∩ s₁ = (P j).boundary ℝ)
    (aiW : d ⊆ {x | W.height x = 0}) (hcap : d ∩ W.carrier = (P j).boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : W.carrier ∩ {x | W.height x = 0} = (P j).boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s' ((P j).boundary ℝ) ∧
      s ∪ s' = W.carrier ∧ s ∩ s' = (P j).boundary ℝ ∧
      ∃ H G : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (G : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        fF (G : E → E) (s' ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' (P j).boundary ℝ) ∧
        c8 (ℝ × ℝ) (G '' d) (G '' (P j).boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧ (∀ x ∈ bby.residual, G x = x) ∧
        (∀ x, x ∉ U → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |W.height x| → H x = x ∧ G x = x) ∧
        (∀ x, W.height x ≤ W.height (H x) ∧ W.height (G x) ≤ W.height x) ∧
        ((H '' (s ∪ d)) ∩ {x | W.height x = 0} =
          (((s ∪ d) ∩ {x | W.height x = 0}) \ d) ∪ (d ∩ {q})) ∧
        ((G '' (s' ∪ d)) ∩ {x | W.height x = 0} =
          (((s' ∪ d) ∩ {x | W.height x = 0}) \ d) ∪ (d ∩ {q})) ∧
        Nonempty (aml (H '' (s ∪ d)) W.height q β) ∧
        Nonempty (aml (H '' (s ∪ d)) (-W.height) q γ) ∧
        Nonempty (aml (G '' (s' ∪ d)) W.height q β) ∧
        Nonempty (aml (G '' (s' ∪ d)) (-W.height) q γ) ∧
        ((∀ x ∈ W.carrier, W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
            x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) →
          (∀ x ∈ H '' (s ∪ d), W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height x < W.height y})) ∧
          (∀ x ∈ G '' (s' ∪ d), W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
            x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height x < W.height y}))) ∧
        (∀ C : Set ℝ, C.Finite →
          (∀ c ∈ Ioo (-γ) β, c ≠ 0 → c ∉ C) →
          (∀ x ∈ W.carrier, W.height x ∉ C →
            x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) →
          (insert 0 C).Finite ∧
          (∀ x ∈ H '' (s ∪ d), W.height x ∉ insert 0 C →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height x < W.height y})) ∧
          (∀ x ∈ G '' (s' ∪ d), W.height x ∉ insert 0 C →
            x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height x < W.height y}))) ∧
        (∀ c : ℝ, c ≠ 0 →
          (∃ F : (s ∩ {x | W.height x = c} : Set E) ≃ₜ
            ((H '' (s ∪ d)) ∩ {x | W.height x = c} : Set E), F.f8) ∧
          (∃ F : (s' ∩ {x | W.height x = c} : Set E) ≃ₜ
            ((G '' (s' ∪ d)) ∩ {x | W.height x = c} : Set E), F.f8)) ∧
        (∃ e : (H '' (s ∪ d) : Set E) ≃ₜ frontier (aoI.aqr 1),
          e.f8) ∧
        (∃ e : (G '' (s' ∪ d) : Set E) ≃ₜ frontier (aoI.aqr 1),
          e.f8) ∧
        ∃ L R : aIv E,
          L.carrier = H '' (s ∪ d) ∧ R.carrier = G '' (s' ∪ d) ∧
          L.height = W.height ∧ R.height = W.height ∧
          L.complexity + R.complexity < W.complexity ∧
          L.complexity < W.complexity ∧ R.complexity < W.complexity ∧
          (∀ c, L.aDx c + R.aDx c ≤ W.aDx c) ∧
          Function.support L.aDx ⊆ Function.support W.aDx ∧
          Function.support R.aDx ⊆ Function.support W.aDx ∧
          L.aDx 0 + R.aDx 0 < W.aDx 0 ∧
          (W.bwY →
            (∀ x ∈ W.carrier, W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
              x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
                x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) →
            L.bwY ∧ R.bwY) ∧
          (W.bRc →
            (∀ c, W.aDx c ≠ 0 → c ≠ 0 → δ < |c|) →
            L.bRc ∧ R.bRc) := by
  let ε := min δ (min β γ) / 2
  have cQ : 0 < min δ (min β γ) := lt_min hδ (lt_min M.anr bby.anr)
  have hε : 0 < ε := half_pos cQ
  have hεδ : ε ≤ δ := (half_lt_self cQ).le.trans (min_le_left _ _)
  have hεβ : ε < β :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : ε < γ :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
      cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
      hfix, abC, aD3, a6S, cCB, i30, gfl,
      ge9, i4i, ajv, ao2⟩ :=
    M.acNX bby
      (P j) (hP j).2 (hP j).1 hqP hd hs₀ hs₁ hunion hinter aiW hcap
      N hN adi hdN hU hdU hε
  obtain ⟨a₀, a₁, cAQ, bIb, hstrict⟩ :=
    Polygon.acOe
      (Z := {x | W.height x = 0}) n P hP q hpair ajQ j hqP
      hs.isCompact.isClosed hs'.isCompact.isClosed bnH
      (by simpa only [hss] using hcap) (by simpa only [hss] using kL)
  rw [← a6S] at cAQ
  rw [← cCB] at bIb
  have j8 : s ∩ s' ⊆ {x | W.height x = 0} :=
    bnH.subset.trans (hd.1.trans aiW)
  obtain ⟨L, R, hL, hR, hLA, hRA, hlt, bZW, aFu, hpoint, i4k, i4l⟩ :=
    W.rG5 hs.isCompact.isClosed hs'.isCompact.isClosed
      hss j8 (fun c hc => Or.inr (ao2 c hc)) cAQ bIb
      (hstrict.trans_eq hcount)
  have nki : L.aDx 0 + R.aDx 0 < W.aDx 0 := by
    rw [bZW, aFu]
    exact hstrict.trans_eq hcount
  have hsd : s ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => hcap.subset ⟨hx.2, hss.subset (Or.inl hx.1)⟩
    · exact fun x hx => ⟨hs.1 hx, hd.1 hx⟩
  have fxX : s' ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => hcap.subset ⟨hx.2, hss.subset (Or.inr hx.1)⟩
    · exact fun x hx => ⟨hs'.1 hx, hd.1 hx⟩
  have eSS := hs.kuJ hd hsd H cWL
  have gct := hs'.kuJ hd fxX G cWM
  have dJV (hW : W.bRc)
      (o8 : ∀ c, W.aDx c ≠ 0 → c ≠ 0 → δ < |c|) :
      L.bRc ∧ R.bRc := by
    have dit := hs
    have nkj := hs'
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks', ej9, nkl, _⟩, _⟩, _⟩ := nkj
    have acOJ : (H '' (s ∪ d)) ∩ {x | W.height x = 0} ⊆
        s ∩ {x | W.height x = 0} := by
      intro x hx
      refine ⟨?_, hx.2⟩
      rcases a6S.subset hx with ajL | hxq
      · exact ajL.1.1.resolve_right ajL.2
      · exact (mem_singleton_iff.mp hxq.2).symm ▸ hs.1 hqP
    have nkm : (G '' (s' ∪ d)) ∩ {x | W.height x = 0} ⊆
        s' ∩ {x | W.height x = 0} := by
      intro x hx
      refine ⟨?_, hx.2⟩
      rcases cCB.subset hx with ajL | hxq
      · exact ajL.1.1.resolve_right ajL.2
      · exact (mem_singleton_iff.mp hxq.2).symm ▸ hs'.1 hqP
    exact ⟨hW.kuK L H hL hLA i4k hs.isCompact.isClosed
      hs'.isCompact.isClosed hss Ks hKs blV j8 aiW hδ o8
      (fun x hx => (abC x (hεδ.trans hx)).1) n P hP kL hpair acOJ
      (fun _ => ⟨i30, gfl⟩),
      hW.kuK R G hR hRA i4l hs'.isCompact.isClosed
        hs.isCompact.isClosed (by simpa only [union_comm] using hss) Ks' ej9 nkl
        (by simpa only [inter_comm] using j8) aiW hδ o8
        (fun x hx => (abC x (hεδ.trans hx)).2) n P hP kL hpair nkm
        (fun _ => ⟨ge9, i4i⟩)⟩
  have gcu (hW : W.bwY)
      (hsource : ∀ x ∈ W.carrier, W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
        x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
          x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) :
      L.bwY ∧ R.bwY := by
    obtain ⟨ekr, eks⟩ := ajv hsource
    obtain ⟨MH⟩ := i30
    obtain ⟨acOK⟩ := gfl
    obtain ⟨MG⟩ := ge9
    obtain ⟨acOL⟩ := i4i
    have hH := H.kuL
      (F := ∅) W.height W.height.continuous_of_finiteDimensional
      hs'.isCompact.isClosed hss j8 aiW hε hεβ hεγ
      (fun x hx => (abC x hx).1) hW
      (fun x hx amE hacc => MH.rGd
        acOK ⟨hx, amE⟩ hacc)
      (fun x hx hxA amE _ => ekr x hx hxA amE)
      (fun _ hx => hx.elim)
    have hG := G.kuL
      (F := ∅) W.height W.height.continuous_of_finiteDimensional
      hs.isCompact.isClosed (by simpa only [union_comm] using hss)
      (by simpa only [inter_comm] using j8) aiW hε hεβ hεγ
      (fun x hx => (abC x hx).2) hW
      (fun x hx amE hacc => MG.rGd
        acOL ⟨hx, amE⟩ hacc)
      (fun x hx hxA amE _ => eks x hx hxA amE)
      (fun _ hx => hx.elim)
    exact ⟨by simpa only [bwY, hL, hLA] using hH,
      by simpa only [bwY, hR, hRA] using hG⟩
  refine ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
    cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
    hfix, (fun x hx => abC x (hεδ.trans hx)), aD3, a6S, cCB,
    i30, gfl, ge9, i4i, ajv, ?_,
    ao2, eSS, gct,
    L, R, hL, hR, hLA, hRA, hlt, by omega, by omega,
    hpoint, i4k, i4l, nki, gcu, dJV⟩
  intro C hC o8 hsource
  obtain ⟨ekr, eks⟩ := ajv
    (fun x hx hxA amE => hsource x hx (o8 _ hxA amE))
  have hH := H.kuM
    (F := ∅) W.height W.height.continuous_of_finiteDimensional hs'.isCompact.isClosed
    hss j8 aiW hε hεβ hεγ (fun x hx => (abC x hx).1) hC finite_empty hsource
    (fun x hx hxA amE _ => ekr x hx hxA amE)
  have hG := G.kuM
    (F := ∅) W.height W.height.continuous_of_finiteDimensional hs.isCompact.isClosed
    (by simpa only [union_comm] using hss) (by simpa only [inter_comm] using j8)
    aiW hε hεβ hεγ (fun x hx => (abC x hx).2) hC finite_empty hsource
    (fun x hx hxA amE _ => eks x hx hxA amE)
  simpa only [image_empty, union_empty] using And.intro hH.1 (And.intro hH.2 hG.2)
end Geometry.aIv
end
section
open Set Geometry
namespace eko
theorem acKJ (p : ℝ) [Fact (0 < p)]
    {d : ℝ} (hd : 0 < d) (a8Z : d < p / 2) :
    let Q := AddCircle.bRf p
    let K := {x : ayp.Ambient | ‖x‖ ≤ p / 2 - d / 2}
    ∃ (H : OpenPartialHomeomorph ayp.Ambient ayp.Ambient)
      (C : ((AddCircle p × AddCircle p) × AddCircle p) →
        ((AddCircle p × AddCircle p) × AddCircle p)),
      H.source = {x | ‖x‖ ∈ Ioo 0 (p / 2)} ∧
      H.target = {x | ‖x‖ ∈ Ioo (p / 2 - d) (p / 2)} ∧
      H ∈ jz ayp.Ambient ∧
      IsLocalHomeomorphOn C {Q 0}ᶜ ∧ MapsTo C {Q 0}ᶜ (cqe p d) ∧
      EqOn C (Q.symm.trans (H.trans Q)) (Q.symm.trans (H.trans Q)).source ∧
      EqOn C id (Q '' K)ᶜ ∧ EqOn C id (cqe p (d / 2)) := by
  let Q := AddCircle.bRf p
  let K := {x : ayp.Ambient | ‖x‖ ≤ p / 2 - d / 2}
  have hR : 0 < p / 2 - d / 2 := by linarith
  have hRB : p / 2 - d / 2 < p / 2 := by linarith
  obtain ⟨H, hHS, hHT, apQ, auH⟩ :=
    ayp.acKK
      (r := p / 2 - d) (R := p / 2 - d / 2) (B := p / 2)
      (by linarith) (by linarith) hRB
  have hK : IsCompact K := by
    simpa only [K, Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : ayp.Ambient) (p / 2 - d / 2)
  have hKS : K ⊆ Q.source := rGU p hRB
  have hzero : (0 : ayp.Ambient) ∈ K := by
    change ‖(0 : ayp.Ambient)‖ ≤ p / 2 - d / 2
    simpa only [norm_zero] using hR.le
  have hsource : H.source = Q.source \ {0} := by
    rw [hHS, AddCircle.e4t]
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, mem_sdiff, mem_singleton_iff,
      norm_pos_iff, and_comm]
  have htarget : H.target ⊆ Q.source := by
    intro x hx
    rw [hHT] at hx
    rw [AddCircle.e4t]
    exact hx.2
  have nT : EqOn H id (Q.source \ K) := by
    intro x hx
    apply auH
    have hxB : ‖x‖ < p / 2 := by
      simpa only [Q, AddCircle.e4t, mem_ofPred_eq] using hx.1
    have hxR : p / 2 - d / 2 < ‖x‖ := lt_of_not_ge hx.2
    exact ⟨hxR.le, hxB.le⟩
  have himage : Q '' H.target ⊆ cqe p d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hHT] at hx
    exact (kug p hd a8Z hx.2).mpr hx.1
  have abY : (Q '' K)ᶜ ⊆ cqe p d :=
    rGV p hd a8Z (by linarith)
  obtain ⟨C, hC, cv2, ejd, bM2⟩ :=
    Q.rGW H hK hKS hzero hsource htarget nT himage abY
  refine ⟨H, C, hHS, hHT, apQ, hC, cv2, ejd, bM2, ?_⟩
  exact bM2.mono (acKL p
    (by linarith : 0 < d / 2) (by linarith) le_rfl)
end eko
end
section
open Set
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem m6s {R : ℝ} (hR : R < p / 2) :
    {x : ℝ × ℝ | ‖x‖ ≤ R} ⊆ (b75 p).source := by
  intro x hx
  rw [fxQ]
  exact hx.trans_lt hR
theorem abOo {R : ℝ} (hR : R < p / 2) :
    Qe (b75 p '' {x : ℝ × ℝ | ‖x‖ ≤ R}) := by
  have hK : Qe {x : ℝ × ℝ | ‖x‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : ℝ × ℝ) R
  exact hK.image_of_continuousOn ((b75 p).continuousOn_toFun.mono
    (m6s p hR))
end AddCircle
namespace wZ
theorem acNB {L d R : ℝ}
    (hL : 0 < L) (hd : 0 < d) (a8Z : d < (4 * L) / 2)
    (hR : R ≤ (4 * L) / 2 - d) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    cdn L d ⊆
      (AddCircle.b75 (4 * L) '' {x : ℝ × ℝ | ‖x‖ ≤ R})ᶜ := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  intro z hz
  rintro ⟨x, hx, rfl⟩
  have hxB : ‖x‖ < (4 * L) / 2 := lt_of_le_of_lt hx (by linarith)
  have aYU := (koi hL hd a8Z hxB).mp hz
  exact (not_lt_of_ge (le_trans hx hR)) aYU
theorem rlH {L d R : ℝ}
    (hL : 0 < L) (hd : 0 < d) (a8Z : d < (4 * L) / 2)
    (hR : (4 * L) / 2 - d ≤ R) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    (AddCircle.b75 (4 * L) '' {x : ℝ × ℝ | ‖x‖ ≤ R})ᶜ ⊆
      cdn L d := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let Q := AddCircle.b75 (4 * L)
  intro z hz
  by_cases hzQ : z ∈ Q.target
  · have hxQ : Q.symm z ∈ Q.source := Q.map_target hzQ
    have hxB : ‖Q.symm z‖ < (4 * L) / 2 := by
      simpa only [Q, AddCircle.fxQ, mem_ofPred_eq] using hxQ
    have hxR : R < ‖Q.symm z‖ := by
      by_contra h
      exact hz ⟨Q.symm z, le_of_not_gt h, Q.right_inv hzQ⟩
    have sW := (koi hL hd a8Z hxB).mpr
      (hR.trans_lt hxR)
    change Q (Q.symm z) ∈ cdn L d at sW
    simpa only [Q.right_inv hzQ] using sW
  · exact acW5 hL hd z hzQ
end wZ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "D" => dO.oN
theorem aaue
    {T triangle sphere : Set V3}
    (iG : ↥(D ×ˢ I) ≃ₜ T) (ajU : iG.f8)
    (adp : ∀ x : ↥(D ×ˢ I),
      (x : P3).1 ∈ dO.alP 0 ↔ (iG x : V3) ∈ triangle)
    (aaW : ∀ x : ↥(D ×ˢ I),
      (x : P3).1 ∈ dO.alP 1 ↔ (iG x : V3) ∈ sphere)
    (R : V3 →ᴬ[ℝ] P2) (F : P2 → V3) (hFR : EqOn (F ∘ R) id triangle)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ f : P2 → P2,
      fF f (Icc (-r) r ×ˢ I) ∧
      InjOn f (Icc (-r) r ×ˢ I) ∧
      MapsTo f (Icc (-r) r ×ˢ I) (R '' triangle) ∧
      (∀ (c : Icc (-r) r) (t : I),
        f (c, t) = R (iG ⟨((0, c), t),
          (dO.bQK (0, c)).mpr
            (by simpa using (abs_le.mpr c.property).trans hr1), t.property⟩ : V3)) ∧
      (∀ z ∈ Icc (-r) r ×ˢ I,
        f z ∈ R '' (triangle ∩ sphere) ↔ z.1 = 0) ∧
      (∀ t ∈ I, Qg (fun c => f (c, t)) (Icc (-r) r) ∧
        InjOn (fun c => f (c, t)) (Icc (-r) r)) ∧
      (∀ z ∈ Ioo (-r) r ×ˢ Ioo (0 : ℝ) 1,
        f z ∈ interior (R '' triangle)) ∧
      (∀ c ∈ Icc (-r) r,
        fF (fun t => f (c, t)) I ∧
        InjOn (fun t => f (c, t)) I ∧
        c8 ℝ ((fun t => f (c, t)) '' I) {f (c, 0), f (c, 1)} ∧
        (c ≠ 0 → Disjoint ((fun t => f (c, t)) '' I) (R '' (triangle ∩ sphere)))) := by
  classical
  have hRi : InjOn R triangle := by
    intro x hx y hy hxy
    exact (hFR hx).symm.trans ((congrArg F hxy).trans (hFR hy))
  have hI := aa2 (show (0 : ℝ) < 1 by norm_num)
  have afm := (aa2 (show -r < r by linarith)).prod hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := afm
  let sheet : P2 →ᴬ[ℝ] P3 :=
    ((ContinuousAffineMap.const ℝ P2 (0 : ℝ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have aayh : fF sheet (Icc (-r) r ×ˢ I) :=
    ⟨K, hK, hKs, K.wY sheet⟩
  have aer (z : P2) (hz : z ∈ Icc (-r) r ×ˢ I) : sheet z ∈ D ×ˢ I :=
    ⟨(dO.bQK (0, z.1)).mpr
      (by simpa using (abs_le.mpr hz.1).trans hr1), hz.2⟩
  obtain ⟨old, hold, hval⟩ := ajU
  let g : P2 → V3 := old ∘ sheet
  have hg : fF g (Icc (-r) r ×ˢ I) :=
    hold.comp aayh (fun z hz => aer z hz)
  have ag6 (z : P2) (hz : z ∈ Icc (-r) r ×ˢ I) :
      g z = (iG ⟨sheet z, aer z hz⟩ : V3) :=
    (hval ⟨sheet z, aer z hz⟩).symm
  have hgT (z : P2) (hz : z ∈ Icc (-r) r ×ˢ I) : g z ∈ triangle := by
    rw [ag6 z hz]
    apply (adp _).mp
    exact (dO.bBn (0, z.1) (aer z hz).1 0).mpr (by simp)
  let f : P2 → P2 := R ∘ g
  have hf : fF f (Icc (-r) r ×ˢ I) := by
    obtain ⟨N, hN, hNs, hgN⟩ := hg
    exact ⟨N, hN, hNs, hgN.postcomp R⟩
  have hfi : InjOn f (Icc (-r) r ×ˢ I) := by
    intro x hx y hy hxy
    have hgeq : g x = g y := hRi (hgT x hx) (hgT y hy) hxy
    have hteq : iG ⟨sheet x, aer x hx⟩ = iG ⟨sheet y, aer y hy⟩ := by
      apply Subtype.ext
      exact (ag6 x hx).symm.trans (hgeq.trans (ag6 y hy))
    have hseq := congrArg Subtype.val (iG.injective hteq)
    exact Prod.ext (congrArg (fun z : P3 => z.1.2) hseq)
      (congrArg (fun z : P3 => z.2) hseq)
  have hmap : MapsTo f (Icc (-r) r ×ˢ I) (R '' triangle) :=
    fun z hz => ⟨g z, hgT z hz, rfl⟩
  have hs (z : P2) (hz : z ∈ Icc (-r) r ×ˢ I) :
      f z ∈ R '' (triangle ∩ sphere) ↔ z.1 = 0 := by
    have hgS : g z ∈ sphere ↔ z.1 = 0 := by
      rw [ag6 z hz, ← aaW]
      exact dO.bBn (0, z.1) (aer z hz).1 1
    constructor
    · rintro ⟨y, hy, heq⟩
      have he : y = g z := hRi hy.1 (hgT z hz) heq
      exact hgS.mp (he ▸ hy.2)
    · intro h
      exact ⟨g z, ⟨hgT z hz, hgS.mpr h⟩, rfl⟩
  refine ⟨f, hf, hfi, hmap, ?_, hs, ?_, ?_, ?_⟩
  · intro c t
    exact congrArg R (ag6 (c, t) ⟨c.property, t.property⟩)
  · intro t ht
    refine ⟨hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun c hc => ⟨hc, ht⟩), ?_⟩
    intro c hc d hd heq
    exact congrArg Prod.fst (hfi ⟨hc, ht⟩ ⟨hd, ht⟩ heq)
  · intro z hz
    apply interior_mono (show f '' (Icc (-r) r ×ˢ I) ⊆ R '' triangle from
      image_subset_iff.mpr hmap)
    apply hf.ciM rfl hfi
    simpa only [interior_prod_eq, interior_Icc] using hz
  · intro c hc
    let line : ℝ →ᴬ[ℝ] P2 :=
      (ContinuousAffineMap.const ℝ ℝ c).prod (ContinuousAffineMap.id ℝ ℝ)
    have hcopy := hI
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := hcopy
    have w8 : fF line I :=
      ⟨L, hL, hLs, L.wY line⟩
    have hfc : fF (fun t => f (c, t)) I :=
      hf.comp w8 (fun t ht => ⟨hc, ht⟩)
    have hci : InjOn (fun t => f (c, t)) I := by
      intro t ht u hu heq
      exact congrArg Prod.snd (hfi ⟨hc, ht⟩ ⟨hc, hu⟩ heq)
    refine ⟨hfc, hci, ?_, ?_⟩
    · simpa only [image_pair] using hI.image hfc hci
    · intro hc0
      apply disjoint_left.mpr
      rintro _ ⟨t, ht, rfl⟩ hS
      exact hc0 ((hs (c, t) ⟨hc, ht⟩).mp hS)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X E ι : Type*} [Qb X]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  {e : ι → Qa X V3} {S : Set X}
omit [FiniteDimensional ℝ E] in
theorem oG.iOB
    (s : oG e S) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set E} (hN : N = F '' S) :
    ∃ H : sphere (0 : V3) 1 ≃ₜ N, H.f8 ∧
      ∀ x : sphere (0 : V3) 1, (H x : E) = F (s.map x) := by
  classical
  have bSy : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := s.parametrization.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (s.map_eq x).trans (congrArg Subtype.val hx)⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let A := K.aVZ (closedBall (0 : V3) 1)
  have hA : A.faces.Finite := K.a8i _ hK
  have hAs : A.space = sphere (0 : V3) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  have hsA : e5 e s.map A.space := hAs.symm ▸ s.afd
  have hFs : fF (F ∘ s.map) (sphere (0 : V3) 1) := by
    rw [← hAs]
    exact hsA.aQN A hA hF
  have hinj : InjOn (F ∘ s.map) (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    have hmap := hFi (bSy.subset (mem_image_of_mem s.map hx))
      (bSy.subset (mem_image_of_mem s.map hy)) hxy
    have hp : s.parametrization ⟨x, hx⟩ = s.parametrization ⟨y, hy⟩ :=
      Subtype.ext (by rw [← s.map_eq ⟨x, hx⟩, ← s.map_eq ⟨y, hy⟩]; exact hmap)
    exact congrArg Subtype.val (s.parametrization.injective hp)
  obtain ⟨H, hH, hval⟩ := hFs.akI hinj
  have himage : (F ∘ s.map) '' sphere (0 : V3) 1 = N := by
    calc
      _ = F '' (s.map '' sphere (0 : V3) 1) := (image_image F s.map _).symm
      _ = N := by rw [bSy, ← hN]
  exact ⟨H.trans (Homeomorph.setCongr himage), hH.setCongr rfl himage, hval⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
open dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aaqm : Convex ℝ oN := by
  have hpre : oN =
      cLG.symm ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    simpa using gQ4 (cLG.symm x)
  rw [hpre]
  exact ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).linear_preimage
    cLG.symm.toLinearMap
theorem qNl
    {E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a ≤ b) (sigma : C3 → E)
    (aUT : Qg sigma (oN ×ˢ Icc a b))
    (A : E →ᴬ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hzero : ∀ x ∈ oN ×ˢ Icc a b,
      A (sigma x) = 0 ↔ x.1.1 = 0)
    (hinterior : sigma ((0, 0), a) ∈
      interior (sigma '' (oN ×ˢ Icc a b))) :
    ((∀ x ∈ oN ×ˢ Icc a b, 0 < x.1.1 → 0 < A (sigma x)) ∧
      (∀ x ∈ oN ×ˢ Icc a b, x.1.1 < 0 → A (sigma x) < 0)) ∨
    ((∀ x ∈ oN ×ˢ Icc a b, 0 < x.1.1 → A (sigma x) < 0) ∧
      (∀ x ∈ oN ×ˢ Icc a b, x.1.1 < 0 → 0 < A (sigma x))) := by
  let D : Set C3 := oN ×ˢ Icc a b
  let f : C3 → ℝ := A ∘ sigma
  let p : C3 →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
  let Dp : Set C3 := D ∩ p ⁻¹' Ioi 0
  let Dn : Set C3 := D ∩ p ⁻¹' Iio 0
  have hconv : Convex ℝ D := aaqm.prod (convex_Icc a b)
  have hfp : IsPreconnected (f '' Dp) :=
    (hconv.inter ((convex_Ioi 0).linear_preimage p)).isPreconnected.image f
      ((A.continuous.comp_continuousOn aUT).mono inter_subset_left)
  have hfn : IsPreconnected (f '' Dn) :=
    (hconv.inter ((convex_Iio 0).linear_preimage p)).isPreconnected.image f
      ((A.continuous.comp_continuousOn aUT).mono inter_subset_left)
  have hdis : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    exact disjoint_left.mpr (fun x hn hp =>
      (lt_trans (show x < 0 from hn) (show 0 < x from hp)).false)
  have kH (B : Set C3) (hB : B ⊆ D) (hnz : ∀ x ∈ B, p x ≠ 0)
      (hconn : IsPreconnected (f '' B)) :
      f '' B ⊆ Iio 0 ∨ f '' B ⊆ Ioi 0 := by
    apply hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdis
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : f x ≠ 0 := fun hz => hnz x hx ((hzero x (hB hx)).mp hz)
    exact lt_or_gt_of_ne hx0
  have hp := kH Dp inter_subset_left (fun x hx => hx.2.ne') hfp
  have hn := kH Dn inter_subset_left (fun x hx => hx.2.ne) hfn
  have mJ : ((0, 0), a) ∈ D := by
    exact ⟨(bQK _).mpr (by norm_num), le_rfl, hab⟩
  have aaqn : A (sigma ((0, 0), a)) = 0 := (hzero _ mJ).mpr rfl
  have hK8 : Function.Surjective A :=
    A.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hA)
  have hopen : IsOpen (A '' interior (sigma '' D)) :=
    A.toAffineMap.isOpenMap A.continuous hK8 _ isOpen_interior
  have hmem : (0 : ℝ) ∈ A '' interior (sigma '' D) :=
    ⟨sigma ((0, 0), a), hinterior, aaqn⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  have aeB : (r / 2) ∈ A '' interior (sigma '' D) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_pos (half_pos hr)]
    linarith
  have aec : (-r / 2) ∈ A '' interior (sigma '' D) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_neg (by linarith : -r / 2 < 0)]
    linarith
  obtain ⟨yp, hyp, hAp⟩ := aeB
  obtain ⟨xp, hxp, rfl⟩ := interior_subset hyp
  obtain ⟨yn, hyn, hAn⟩ := aec
  obtain ⟨xn, hxn, rfl⟩ := interior_subset hyn
  have hfpos : 0 < f xp := by change 0 < A (sigma xp); rw [hAp]; positivity
  have hfneg : f xn < 0 := by change A (sigma xn) < 0; rw [hAn]; linarith
  have aaqo : p xp ≠ 0 := fun hz => (hfpos.ne') ((hzero xp hxp).mpr hz)
  have aaqp : p xn ≠ 0 := fun hz => hfneg.ne ((hzero xn hxn).mpr hz)
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · exfalso
    rcases lt_or_gt_of_ne aaqo with hx | hx
    · exact (lt_trans (hn ⟨xp, ⟨hxp, hx⟩, rfl⟩) hfpos).false
    · exact (lt_trans (hp ⟨xp, ⟨hxp, hx⟩, rfl⟩) hfpos).false
  · exact Or.inr ⟨fun x hx hs => hp ⟨x, ⟨hx, hs⟩, rfl⟩,
      fun x hx hs => hn ⟨x, ⟨hx, hs⟩, rfl⟩⟩
  · exact Or.inl ⟨fun x hx hs => hp ⟨x, ⟨hx, hs⟩, rfl⟩,
      fun x hx hs => hn ⟨x, ⟨hx, hs⟩, rfl⟩⟩
  · exfalso
    rcases lt_or_gt_of_ne aaqp with hx | hx
    · exact (lt_trans hfneg (hn ⟨xn, ⟨hxn, hx⟩, rfl⟩)).false
    · exact (lt_trans hfneg (hp ⟨xn, ⟨hxn, hx⟩, rfl⟩)).false
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set CategoryTheory Limits HomologicalComplex
open Poincare.Topology
universe u v w
namespace PoincareMT.aY.gQE
theorem aaAO (b : Bool) : ContractibleSpace (c4p b) := by
  apply (convex_Ioo _ _).contractibleSpace
  apply nonempty_Ioo.mpr
  cases b <;> norm_num
theorem aaAP
    {X κ : Type u} [Qb X] [T2Space X] [Finite κ]
    {A : κ → Type u} [∀ i, Qb (A i)]
    [∀ i, CompactSpace (A i)] [∀ i, SimplyConnectedSpace (A i)]
    {C : κ → Set X}
    (R : Set X) (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hCR : ∀ i, C i ⊆ R) (hOC : ∀ i, O i ⊆ C i)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    IsZero (a3x.homology
      ↥(b21 R W ∩ dfW R O) 1) := by
  let : ∀ b, ContractibleSpace (c4p b) := aaAO
  let : ∀ k : κ × Bool, SimplyConnectedSpace (A k.1 × c4p k.2) :=
    fun _ => _root_.Poincare.Topology.gCz
  obtain ⟨H, _⟩ := aals R O W hCR hOC hdis hO
  let iso := TopCat.toSSet.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (Σ k : κ × Bool, A k.1 × c4p k.2))
      (Y := TopCat.of ↥(b21 R W ∩ dfW R O)) H)
  let e := ((homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) 1).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
      a3x.coefficient).mapIso iso))
  exact (aaAQ (fun k : κ × Bool => A k.1 × c4p k.2)).of_iso e.symm
theorem aaAR
    {X : Type u} {κ : Type v} [Qb X] [T2Space X] [Finite κ]
    {A : κ → Type u} [∀ i, Qb (A i)]
    [∀ i, CompactSpace (A i)] [∀ i, SimplyConnectedSpace (A i)]
    {C : κ → Set X}
    (R : Set X) (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hCR : ∀ i, C i ⊆ R) (hOC : ∀ i, O i ⊆ C i)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    IsZero (a3x.homology
      ↥(b21 R W ∩ dfW R O) 1) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let J := ULift.{u} (Fin (Fintype.card κ))
  let E : J ≃ κ := Equiv.ulift.trans (Fintype.equivFin κ).symm
  have hh := aaAP R (fun j : J => O (E j))
    (fun j : J => W (E j)) (fun j => hCR (E j)) (fun j => hOC (E j))
    (fun _ _ h => hdis (fun he => h (E.injective he))) (fun j => hO (E j))
  have o9 : b21 R (fun j : J => W (E j)) = b21 R W := by
    exact congrArg (fun T : Set X => (Subtype.val : R → X) ⁻¹' Tᶜ)
      (E.surjective.iUnion_comp (fun i => dXs (W i)))
  have hinner : dfW R (fun j : J => O (E j)) = dfW R O := by
    unfold dfW
    rw [E.surjective.iUnion_comp]
  rw [o9, hinner] at hh
  exact hh
theorem aaAu
    {X : Type u} {κ : Type v} {ι : Type w} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X (Fin 3 → ℝ)} {S : κ → Set X}
    (sS : ∀ i, oG e (S i))
    (R Q : Set X) (O : κ → Set X) (B : κ × Bool → Set X)
    (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (H : ∀ i b, S i ≃ₜ B (i, b))
    (hQ : Q = R \ ⋃ i, O i)
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hinc : ∀ i, closure (O i) ∩ Q = B (i, false) ∪ B (i, true))
    (hW : ∀ i a, (W i (a, 0) : X) = H i false a ∧
      (W i (a, 1) : X) = H i true a) :
    IsZero (a3x.homology
      ↥(b21 R W ∩ dfW R O) 1) := by
  let : CompactSpace (Metric.sphere (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : ∀ i, CompactSpace (S i) := fun i => (sS i).parametrization.compactSpace
  let : ∀ i, SimplyConnectedSpace (S i) := fun i => (sS i).simplyConnectedSpace
  exact aaAR R O W hCR (fun _ => subset_closure) hdis
    (mC3 R Q O B W H hQ hCR hdis hinc hW)
end PoincareMT.aY.gQE
end
end
section
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
noncomputable def bBm (β : ℝ) (side positive : Bool) : P2 →ᴬ[ℝ] C3 :=
  let x : P2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ P2 (1 / 8) -
    ((1 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let y : P2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ P2 (1 / 4) +
    ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  ((if positive then x else -x).prod (if side then y else -y)).prod
    ((β / 32) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
theorem df8 (β : ℝ) (side positive : Bool) (p : P2) :
    bBm β side positive p =
      ((if positive then (1 - p.2) / 8 else -(1 - p.2) / 8,
        if side then (p.2 + 1) / 4 else -(p.2 + 1) / 4), β / 32 * p.1) := by
  cases side <;> cases positive <;> ext <;> simp [bBm] <;> ring
theorem dHO {β : ℝ} (hβ : 0 < β) (side positive : Bool) :
    MapsTo (bBm β side positive) (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
      (oN ×ˢ Icc 0 β) := by
  rintro ⟨s, u⟩ ⟨hs, hu⟩
  rw [df8]
  refine ⟨(bQK _).mpr ?_, ?_, ?_⟩
  · have h₁ : 0 ≤ 1 - u := by linarith [hu.2]
    have h₂ : 0 ≤ u + 1 := by linarith [hu.1]
    cases side <;> cases positive <;>
      simp only [Bool.false_eq_true, if_false, if_true, abs_div, abs_neg,
        abs_of_nonneg h₁, abs_of_nonneg h₂] <;>
      norm_num <;> linarith [hu.1, hu.2]
  · change 0 ≤ β / 32 * s
    exact mul_nonneg (by positivity) hs.1
  · change β / 32 * s ≤ β
    nlinarith [hs.2]
private theorem aapl (β : ℝ) (side positive : Bool) :
    fF (bBm β side positive)
      (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) := by
  have agg := (aa2 (by norm_num : (0 : ℝ) < 4 * 8)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  exact ⟨K, hK, hKs, K.wY (bBm β side positive)⟩
private theorem aapm
    {X : Type*} {β : ℝ} (hβ : 0 < β) (τ : C3 → X)
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    (side positive : Bool) :
    ∀ p ∈ Icc 0 (4 * 8) ×ˢ Icc (-1) 1, ∀ q ∈ Icc 0 (4 * 8) ×ˢ Icc (-1) 1,
      (τ ∘ bBm β side positive) p = (τ ∘ bBm β side positive) q ↔
        p.2 = q.2 ∧ (p.1 : Qk (4 * 8 : ℝ)) = (q.1 : Qk (4 * 8 : ℝ)) := by
  intro p hp q hq
  let : Fact (0 < (4 * 8 : ℝ)) := ⟨by norm_num⟩
  have hxy : (bBm β side positive p).1 =
      (bBm β side positive q).1 ↔ p.2 = q.2 := by
    rw [df8, df8]
    constructor
    · intro h
      have hy := congrArg Prod.snd h
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hy <;>
        linarith
    · intro h
      rw [h]
  have ht (s t : ℝ) : β / 32 * s = β / 32 * t ↔ s = t :=
    mul_right_inj' (by positivity)
  have hzero (s : ℝ) : β / 32 * s = 0 ↔ s = 0 := by
    simpa only [mul_zero] using ht s 0
  have j6 (s : ℝ) : β / 32 * s = β ↔ s = 4 * 8 := by
    have hv : β / 32 * (4 * 8) = β := by ring
    simpa only [hv] using ht s (4 * 8)
  rw [Function.comp_apply, Function.comp_apply,
    abD _ (dHO hβ side positive hp)
      _ (dHO hβ side positive hq), hxy,
    AddCircle.coR hp.1 hq.1]
  change p.2 = q.2 ∧
    (β / 32 * p.1 = β / 32 * q.1 ∨
      (β / 32 * p.1 = 0 ∧ β / 32 * q.1 = β) ∨
      (β / 32 * p.1 = β ∧ β / 32 * q.1 = 0)) ↔ _
  rw [ht, hzero, j6, j6, hzero]
theorem qMR
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    (side : Bool) :
    let B : Bool → Set E := fun positive =>
      (τ ∘ bBm β side positive) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
    let q : Set E := (fun s : ℝ => τ ((0, if side then 1 / 2 else -1 / 2), β / 32 * s)) ''
      Icc 0 (4 * 8)
    ∃ c : ∀ positive : Bool, m9 8 1 ≃ₜ B positive,
      (∀ positive, (c positive).f8 ∧ (c positive).symm.f8 ∧
        (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
          (c positive ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
            _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) =
            τ (bBm β side positive (s, u))) ∧
        B positive ⊆ τ '' (oN ×ˢ Icc 0 β) ∧
        B positive ∩ (τ '' {z | z ∈ oN ×ˢ Icc 0 β ∧ z.1.1 = 0}) = q ∧
        B positive ∩ (τ '' {z | z ∈ oN ×ˢ Icc 0 β ∧ z.1.2 = 0}) =
          (fun s : ℝ => τ ((if positive then 1 / 4 else -1 / 4, 0), β / 32 * s)) '' Icc 0 (4 * 8)) ∧
      B true ∩ B false = q := by
  classical
  dsimp only
  let B : Bool → Set E := fun positive =>
    (τ ∘ bBm β side positive) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
  let q : Set E := (fun s : ℝ => τ ((0, if side then 1 / 2 else -1 / 2), β / 32 * s)) '' Icc 0 (4 * 8)
  have hφ (positive : Bool) : fF (τ ∘ bBm β side positive)
      (Icc 0 (4 * 8) ×ˢ Icc (-1) 1) :=
    hτ.comp (aapl β side positive) (dHO hβ side positive)
  choose c hc hci p8 ahb using fun positive =>
    _root_.dO.df9
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8)
      (τ ∘ bBm β side positive) (hφ positive)
      (aapm hβ τ abD side positive)
  have hinner (positive : Bool) (s : ℝ) :
      bBm β side positive (s, 1) =
        ((0, if side then 1 / 2 else -1 / 2), β / 32 * s) := by
    cases side <;> cases positive <;> norm_num [df8]
  have o9 (positive : Bool) (s : ℝ) :
      bBm β side positive (s, -1) =
        ((if positive then 1 / 4 else -1 / 4, 0), β / 32 * s) := by
    cases side <;> cases positive <;> norm_num [df8]
  have hqB (positive : Bool) : q ⊆ B positive := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, 1), ⟨hs, by norm_num⟩, congrArg τ (hinner positive s)⟩
  have aRd : q ⊆ τ '' {z | z ∈ oN ×ˢ Icc 0 β ∧ z.1.1 = 0} := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨bBm β side true (s, 1),
      ⟨dHO hβ side true ⟨hs, by norm_num⟩, ?_⟩,
      congrArg τ (hinner true s)⟩
    rw [hinner]
  refine ⟨c, ?_, ?_⟩
  · intro positive
    refine ⟨hc positive, hci positive, p8 positive, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, dHO hβ side positive hp, rfl⟩
    · apply Subset.antisymm
      · rintro y ⟨⟨p, hp, hpy⟩, z, ⟨hz, hz0⟩, hzy⟩
        have he := ((abD _ (dHO hβ side positive hp) z hz).mp
          (hpy.trans hzy.symm)).1
        have hn := congrArg Prod.fst he
        rw [df8] at hn
        have hu : p.2 = 1 := by
          cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at hn <;>
            rw [hz0] at hn <;> linarith
        refine ⟨p.1, hp.1, ?_⟩
        change τ (bBm β side positive p) = y at hpy
        have hpv : p = (p.1, 1) := Prod.ext rfl hu
        rw [hpv, hinner] at hpy
        exact hpy
      · exact subset_inter (hqB positive) aRd
    · apply Subset.antisymm
      · rintro y ⟨⟨p, hp, hpy⟩, z, ⟨hz, hz0⟩, hzy⟩
        have he := ((abD _ (dHO hβ side positive hp) z hz).mp
          (hpy.trans hzy.symm)).1
        have hn := congrArg Prod.snd he
        rw [df8] at hn
        have hu : p.2 = -1 := by
          cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hn <;>
            rw [hz0] at hn <;> linarith
        refine ⟨p.1, hp.1, ?_⟩
        change τ (bBm β side positive p) = y at hpy
        have hpv : p = (p.1, -1) := Prod.ext rfl hu
        rw [hpv, o9] at hpy
        exact hpy
      · rintro _ ⟨s, hs, rfl⟩
        refine ⟨⟨(s, -1), ⟨hs, by norm_num⟩, congrArg τ (o9 positive s)⟩,
          bBm β side positive (s, -1),
          ⟨dHO hβ side positive ⟨hs, by norm_num⟩, ?_⟩,
          congrArg τ (o9 positive s)⟩
        rw [o9]
  · apply Subset.antisymm
    · rintro y ⟨⟨p, hp, hpy⟩, q', hq', hqy⟩
      have he := ((abD _ (dHO hβ side true hp)
        _ (dHO hβ side false hq')).mp (hpy.trans hqy.symm)).1
      have hn := congrArg Prod.fst he
      rw [df8, df8] at hn
      change (1 - p.2) / 8 = -(1 - q'.2) / 8 at hn
      have hu : p.2 = 1 := by linarith [hp.2.2, hq'.2.2]
      refine ⟨p.1, hp.1, ?_⟩
      change τ (bBm β side true p) = y at hpy
      have hpv : p = (p.1, 1) := Prod.ext rfl hu
      rw [hpv, hinner] at hpy
      exact hpy
    · exact subset_inter (hqB true) (hqB false)
theorem f5O {X : Type*} {β : ℝ} (hβ : 0 < β)
    (τ : C3 → X) (v : P2) :
    (fun s : ℝ => τ (v, β / 32 * s)) '' Icc 0 (4 * 8) =
      (fun t : ℝ => τ (v, t)) '' Icc 0 β := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨β / 32 * s, ⟨mul_nonneg (by positivity) hs.1, ?_⟩, rfl⟩
    nlinarith [hs.2]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨32 * (t / β), ⟨mul_nonneg (by norm_num) (div_nonneg ht.1 hβ.le), ?_⟩, ?_⟩
    · have hquot : t / β ≤ 1 := (div_le_one hβ).mpr ht.2
      nlinarith
    · have hval : β / 32 * (32 * (t / β)) = t := by field_simp
      exact congrArg (fun s => τ (v, s)) hval
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem mI1
    {m n : ℕ} (P : Polygon P2 (m+3)) (Q : Polygon P2 (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (hPd : ∀ z ∈ P.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (hQd : ∀ z ∈ Q.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside)
    (ake : closure P.inside ⊆ Q.inside) :
    let I := Ann ∩ closure P.inside
    let M := closure Q.inside \ P.inside
    let O := Ann \ Q.inside
    IsCompact I ∧ IsCompact M ∧ IsCompact O ∧
      (I ∪ M) ∪ O = Ann ∧ I ∩ M = P.boundary ℝ ∧ M ∩ O = Q.boundary ℝ ∧
      Disjoint I O ∧
      (∀ z ∈ I, -1 < depth 8 z) ∧
      (∀ z ∈ M, -1 < depth 8 z ∧ depth 8 z < 1) ∧
      ∀ z ∈ O, depth 8 z < 1 := by
  intro I M O
  have hPc : IsCompact (closure P.inside) := (P.aK1 hP hPi).isCompact
  have hQc : IsCompact (closure Q.inside) := (Q.aK1 hQ hQi).isCompact
  have hPo := P.aP6 hP hPi
  have hQo := Q.aP6 hQ hQi
  have hPB : closure P.inside \ P.inside = P.boundary ℝ := by
    rw [←P.aDc hP hPi, frontier, hPo.interior_eq]
  have hQB : closure Q.inside \ Q.inside = Q.boundary ℝ := by
    rw [←Q.aDc hQ hQi, frontier, hQo.interior_eq]
  have e1i : IsCompact Ann :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  have hPlo : ∀ z ∈ closure P.inside, -1 < depth 8 z := by
    intro z hz
    exact (_root_.dO.bgn 8 (-1) z).mp
      ((dO.Annuli.dX3 P hP hPi hPd).2.1 hz)
  have dCO : ∀ z ∈ closure Q.inside, -1 < depth 8 z := by
    intro z hz
    exact (_root_.dO.bgn 8 (-1) z).mp
      ((dO.Annuli.dX3 Q hQ hQi hQd).2.1 hz)
  have hMd : ∀ z ∈ M, -1 < depth 8 z ∧ depth 8 z < 1 := by
    intro z hz
    refine ⟨dCO z hz.1, lt_of_not_ge ?_⟩
    intro hh
    exact hz.2 (beB ((_root_.dO.a0d 8 1 z).mpr hh))
  have hMA : M ⊆ Ann := fun z hz => arO.mpr
    ⟨(hMd z hz).1.le, (hMd z hz).2.le⟩
  have hPA : P.boundary ℝ ⊆ Ann := fun z hz =>
    arO.mpr ⟨(hPd z hz).1.le,(hPd z hz).2.le⟩
  have hQA : Q.boundary ℝ ⊆ Ann := fun z hz =>
    arO.mpr ⟨(hQd z hz).1.le,(hQd z hz).2.le⟩
  refine ⟨e1i.inter_right isClosed_closure, hQc.diff hPo, e1i.diff hQo, ?_, ?_, ?_,
    disjoint_left.mpr (fun _ hx hy => hy.2 (ake hx.2)),
    fun z hz => hPlo z hz.2, hMd, ?_⟩
  · apply Subset.antisymm
    · exact union_subset (union_subset inter_subset_left hMA) sdiff_subset
    · intro z hz
      by_cases hq : z ∈ Q.inside
      · by_cases hp : z ∈ P.inside
        · exact Or.inl (Or.inl ⟨hz,subset_closure hp⟩)
        · exact Or.inl (Or.inr ⟨subset_closure hq,hp⟩)
      · exact Or.inr ⟨hz,hq⟩
  · apply Subset.antisymm
    · exact fun z hz => hPB.subset ⟨hz.1.2,hz.2.2⟩
    · intro z hz
      obtain ⟨bxJ,bi6⟩ := hPB.symm.subset hz
      exact ⟨⟨hPA hz,bxJ⟩,subset_closure (ake bxJ),bi6⟩
  · apply Subset.antisymm
    · exact fun z hz => hQB.subset ⟨hz.1.1,hz.2.2⟩
    · intro z hz
      obtain ⟨bxJ,bi6⟩ := hQB.symm.subset hz
      exact ⟨⟨bxJ,fun hp => bi6 (ake (subset_closure hp))⟩,hQA hz,bi6⟩
  · intro z hz
    apply lt_of_not_ge
    intro hh
    exact hz.2 (ake (subset_closure (beB
      ((_root_.dO.a0d 8 1 z).mpr hh))))
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : cwo K L}
  {P : cLH T}
local notation "I" => Icc (0 : ℝ) 1
theorem ege.mEF (F : ege P)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces) :
    ∃ H : (L.space ×ˢ I : Set (E × ℝ)) ≃ₜ (K.ai9 L).space,
      H.f8 ∧
      (∀ (x : E) (hx : x ∈ L.space),
        (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ x : (L.space ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0) ∧
      ∀ (p : L.vertices)
        (x : ((L.m6 {(p : E)}).space ×ˢ I : Set (E × ℝ))),
        (H ⟨x, ⟨L.azA.aaN.subset
          (zV (L.bbp {(p : E)}) x.property.1),
          x.property.2⟩⟩ : E) = F.chart p x := by
  classical
  let : Finite L.vertices := (L.asy (Set.toFinite L.faces)).to_subtype
  let W : L.vertices → Set E := fun p => (L.m6 {(p : E)}).space
  let N : L.vertices → Set E := fun p => (K.m6 {(p : E)}).space
  have hW : (⋃ p : L.vertices, W p) = L.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact L.azA.aaN.subset
        (zV (L.bbp {(p : E)}) hp)
    · intro x hx
      have hxN := L.c4t (L := L) le_rfl hx
      rw [L.cVy L] at hxN
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxN
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  have hN : (⋃ p : L.vertices, N p) = (K.ai9 L).space := by
    rw [K.cVy L]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p, p.property, hp⟩
    · intro hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  have hWI : (⋃ p : L.vertices, W p ×ˢ I) = L.space ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨hW.subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨p, hp, hx.2⟩
  obtain ⟨H, hH, aas⟩ := Homeomorph.cwF
    (fun p : L.vertices => W p ×ˢ I) N F.chart F.afd
    (F.aaXe kL) F.agrees
  let G := (Homeomorph.setCongr hWI.symm).trans (H.trans (Homeomorph.setCongr hN))
  have hG : G.f8 := by
    obtain ⟨g, hg, hval⟩ := hH
    refine ⟨g, ?_, ?_⟩
    · rwa [hWI] at hg
    · intro x
      exact hval ((Homeomorph.setCongr hWI.symm) x)
  have cDx (p : L.vertices) (x : (W p ×ˢ I : Set (E × ℝ))) :
      (G ⟨x, hWI.subset (mem_iUnion.mpr ⟨p, x.property⟩)⟩ : E) = F.chart p x :=
    aas p x
  refine ⟨G, hG, ?_, ?_, cDx⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset hx)
    exact (cDx p ⟨(x, 0), ⟨hp, le_rfl, zero_le_one⟩⟩).trans (F.central p x hp)
  · intro x
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hW.symm.subset x.property.1)
    have heq : (G x : E) = F.chart p ⟨x, ⟨hp, x.property.2⟩⟩ :=
      cDx p ⟨x, ⟨hp, x.property.2⟩⟩
    rw [heq]
    exact F.boundary p ⟨x, ⟨hp, x.property.2⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private noncomputable def aart : V3 ≃ₜ C3 :=
  let L : V3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x 1, x 2), x 0)
      invFun := fun z => ![z.2, z.1.1, z.1.2]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearEquiv.toHomeomorph
theorem oG.aaru
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (e i).source) :
    ∃ W Rpos aZd : Set X, IsOpen W ∧ S ⊆ W ∧
      Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' Rpos) ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' aZd) ∧
      ∀ x ∈ S, ∃ B : Qa X V3,
        x ∈ B.source ∧ B.source ⊆ W ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        ∀ y ∈ B.source,
          (y ∈ S ↔ (B y) 0 = 0) ∧
          (y ∈ Rpos ↔ 0 ≤ (B y) 0) ∧
          (y ∈ aZd ↔ (B y) 0 ≤ 0) := by
  obtain ⟨B, hxB, hBS, hB, hagree⟩ :=
    s.aarv lV hcover
  let E := fun x => (B x).transHomeomorph aart
  have a1g (x : S) : (x : X) ∈ (E x).source := hxB x
  have aarw (i : S) (y : X) (hy : y ∈ (E i).source) :
      y ∈ S ↔ (E i y).2 = 0 := hBS i y hy
  have lWh (i j : S) (x : S)
      (hx : (x : X) ∈ (E i).source ∩ (E j).source) :
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => SignType.sign (E i y).2)
          (fun y => SignType.sign (E j y).2) V := by
    obtain ⟨V, hV, hxV, _, heq⟩ := hagree i j x hx
    exact ⟨V, hV, hxV, heq⟩
  obtain ⟨W, Rp, Rn, hW, hSW, hu, hi, hpc, hnc, hlocal⟩ :=
    amA.qN5 s.isCompact E a1g aarw lWh
  refine ⟨W, Rp, Rn, hW, hSW, hu, hi, hpc, hnc, ?_⟩
  intro x hx
  obtain ⟨i, V, hV, hxV, hVB, hVW, kH⟩ := hlocal ⟨x, hx⟩
  let C := (B i).restrOpen V hV
  have hCB : C.source ⊆ (B i).source := inter_subset_left
  refine ⟨C, ⟨hVB hxV, hxV⟩, inter_subset_right.trans hVW, ?_, ?_⟩
  · intro j
    exact ⟨(hB j i).1.mono ((e j).symm.trans C).open_source
      (fun z hz => ⟨hz.1, hz.2.1⟩),
      (hB j i).2.mono ((e j).symm.trans C).symm.open_source
        (fun z hz => ⟨hz.1.1, hz.2⟩)⟩
  · intro y hy
    exact ⟨hBS i y (hCB hy), kH y hy.2⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.arQ
variable {X Y ι : Type*} [Qb X] [T2Space X]
  [Qb Y] [T2Space Y]
  {e : ι → Qa X (Fin 3 → ℝ)} {N F : Set X}
def ftu (M : arQ e N F) (i : Fin M.count) :
    C(M.components i, F) := ContinuousMap.inclusion (M.component i).2.2.1
theorem acG1
    (M : arQ e N F) (i : Fin M.count) :
    IsOpenEmbedding (M.ftu i) := by
  classical
  let inc := M.ftu i
  have hi : Function.Injective inc := by
    intro x y h
    apply Subtype.ext
    simpa [inc, ftu, ContinuousMap.inclusion] using
      congrArg (fun z : F => (z : X)) h
  let B : Set X := ⋃ j : Fin M.count, if j = i then ∅ else M.components j
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => by
    split_ifs
    · exact isClosed_empty
    · exact (M.component j).1.isClosed
  have hrange : range inc = (Subtype.val ⁻¹' B : Set F)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      by_cases hji : j = i
      · simp [hji] at hj
      · have hj' : (y : X) ∈ M.components j := by
          simpa [hji, inc, ftu, ContinuousMap.inclusion] using hj
        exact disjoint_left.mp (M.disjoint hji) hj' y.property
    · intro hx
      have hxF : (x : X) ∈ ⋃ j, M.components j := M.cover.symm ▸ x.property
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
      have hji : j = i := by
        by_contra hji
        exact hx (mem_iUnion.mpr ⟨j, by simpa [hji] using hj⟩)
      exact ⟨⟨x, hji ▸ hj⟩, Subtype.ext rfl⟩
  let : CompactSpace (M.components i) := isCompact_iff_compactSpace.mp (M.component i).1
  exact ⟨(inc.continuous.isClosedEmbedding hi).isEmbedding,
    hrange ▸ (hB.preimage continuous_subtype_val).isOpen_compl⟩
theorem rq4
    (M : arQ e N F) (g : C(F, Y)) (hg : Qh g)
    (i : Fin M.count) : Qh (g.comp (M.ftu i)) := by
  let : CompactSpace (M.components i) := isCompact_iff_compactSpace.mp (M.component i).1
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (hg.isLocalHomeomorph.comp (M.acG1 i).isLocalHomeomorph)
end PoincareMT.aY.arQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem mYr
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (z : D) :
    ∃ H : Qa X C3,
      j z ∈ H.source ∧ H.target = interior (alF.box 1) ∧
      H (j z) = 0 ∧
      (∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ j '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0)) := by
  obtain ⟨_, _, _, _, _, _, oq, _⟩ :=
    arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  have hjK : e5 e j K.space := hKD.symm ▸ hj
  have e4Y : Topology.IsEmbedding (fun x : K.space => j x) := by
    exact hemb.comp (Homeomorph.setCongr hKD).isEmbedding
  let zK : K.space := ⟨z, hKD.symm.subset z.property⟩
  by_cases hz : (z : V2) ∈ Q
  · obtain ⟨G, A, hzG, hGz, hA, dXR, rqt, bpx⟩ :=
      he.gSf ((kZ z).mpr hz)
    obtain ⟨H, B, hzH, hHz, hB, _, hHi, gde, aRy⟩ :=
      keL hz
    have kF : ∀ x ∈ H.source, x ∈ K.space ↔ 0 ≤ B (H x) := by
      simpa only [hKD] using gde
    have mo (x : V2) (hx : x ∈ K.space) (hxG : j x ∈ G.source) :
        0 ≤ A (G (j x)) := (rqt (j x) hxG).mp (hDR (hKD.subset hx))
    have hzero (x : V2) (hx : x ∈ K.space) (hxH : x ∈ H.source)
        (hxG : j x ∈ G.source) : A (G (j x)) = 0 ↔ B (H x) = 0 :=
      (bpx (j x) hxG).symm.trans
        ((kZ ⟨x, hKD.subset hx⟩).trans (aRy x hxH))
    obtain ⟨C, hzC, hCG, hCt, hCz, hCA, hCS, gWE⟩ :=
      m9E K hK hjK e4Y zK H hzH hHz hHi
        B hB kF G dXR hzG hGz A hA mo hzero
    refine ⟨C, hzC, hCt, hCz, gWE, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      exact (rqt x (hCG hx)).trans (hCA x hx)
    · simpa only [hKD] using hCS
  · have hzint : (z : V2) ∈ interior D := by
      by_contra hnot
      have cW : (z : V2) ∈ frontier D :=
        isClosed_closedBall.frontier_eq.symm.subset ⟨z.property, hnot⟩
      rw [frontier_closedBall _ one_ne_zero] at cW
      exact hz cW
    have m9F : j z ∈ interior R := by
      by_contra hnot
      exact hz ((kZ z).mp
        (he.closed.frontier_eq.symm.subset ⟨hDR z.property, hnot⟩))
    obtain ⟨i, hi⟩ := he.cover (j z)
    have m9G : (zK : V2) ∈ interior K.space := by
      simpa only [hKD] using hzint
    obtain ⟨H, hzH, b6E, hHt, hHz, hHS, gdc⟩ :=
      m9H K hK hjK e4Y (e i)
        (fun a => he.compatible a i) zK m9G hi isOpen_interior m9F
    refine ⟨H, hzH, hHt, hHz, gdc, Or.inl ⟨?_, ?_⟩⟩
    · exact fun x hx => (b6E hx).1
    · simpa only [hKD] using hHS
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "C64" => AddCircle (4 * (16 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => unitInterval
theorem rtp
    (f : C(Ann, I × C64)) (g : C(C32, C64)) (hg : Qh g)
    (U : C32 ≃ₜ C32) (L : (ContinuousMap.id C32).Homotopy (U : C(C32, C32)))
    (hlift : ∀ t z, g (L (t, z)) = (f (axd (t, z))).2)
    (hnormal : ∀ side z, (f (ab3 side z)).1 = if side then 1 else 0)
    (A : Ann ≃ₜ Ann) (hA : A.f8)
    (hA0 : ∀ z, A (ab3 false z) = ab3 false z)
    (hA1 : ∀ z, A (ab3 true z) = ab3 true (U z)) :
    ∃ D : Ann ≃ₜ Ann, D.f8 ∧
      ∃ c : C(Ann, I × C64), Qh c ∧
        (∀ x, c x =
          ((axd.symm (D x)).1,
            g (axd.symm (D x)).2)) ∧
        Nonempty (f.HomotopyRel c bpH) := by
  let C := axd
  let lift : C(Ann, I × C32) :=
    ⟨fun x => ((f x).1, L (C.symm x)), by fun_prop⟩
  have gcV (z : C32) : lift (ab3 false z) = (0, z) := by
    apply Prod.ext
    · exact hnormal false z
    · change L (C.symm (ab3 false z)) = z
      rw [← dtM, Homeomorph.symm_apply_apply, L.apply_zero]
      rfl
  have iZL (z : C32) : lift (ab3 true z) = (1, U z) := by
    apply Prod.ext
    · exact hnormal true z
    · change L (C.symm (ab3 true z)) = U z
      rw [← dJ6, Homeomorph.symm_apply_apply, L.apply_one]
      rfl
  let normalized := lift.comp ⟨A.symm, A.symm.continuous⟩
  have apy (side : Bool) (z : C32) :
      normalized (ab3 side z) = (if side then 1 else 0, z) := by
    cases side
    · change lift (A.symm (ab3 false z)) = _
      rw [← hA0 z, A.symm_apply_apply, gcV]
      rfl
    · change lift (A.symm (ab3 true z)) = _
      rw [← U.apply_symm_apply z, ← hA1, A.symm_apply_apply, iZL, U.apply_symm_apply]
      rfl
  obtain ⟨T, hT, fxG, ⟨HT⟩⟩ := roF normalized apy
  let D := A.trans T.symm
  let c : C(Ann, I × C64) :=
    ⟨fun x => ((C.symm (D x)).1, g (C.symm (D x)).2), by fun_prop⟩
  have hc : Qh c :=
    hg.id_prod.comp_homeomorph (D.trans C.symm)
  have hstart (x : Ann) :
      ((HT (0, D x)).1, g (HT (0, D x)).2) = f x := by
    rw [HT.apply_zero]
    change ((lift (A.symm (T (T.symm (A x))))).1,
      g (lift (A.symm (T (T.symm (A x))))).2) = f x
    rw [T.apply_symm_apply, A.symm_apply_apply]
    apply Prod.ext
    · rfl
    · change g (L (C.symm x)) = (f x).2
      have h := hlift (C.symm x).1 (C.symm x).2
      change g (L (C.symm x)) = (f (C (C.symm x))).2 at h
      simpa only [C.apply_symm_apply] using h
  have dWJ (x : Ann) (hx : x ∈ bpH) : D x ∈ bpH := by
    rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · change T.symm (A (ab3 false z)) ∈ bpH
      rw [hA0, ← fxG false z, T.symm_apply_apply]
      exact Or.inl ⟨z, rfl⟩
    · change T.symm (A (ab3 true z)) ∈ bpH
      rw [hA1, ← fxG true (U z), T.symm_apply_apply]
      exact Or.inr ⟨U z, rfl⟩
  refine ⟨D, hA.trans hT.symm, c, hc, fun _ => rfl, ⟨{
    toFun := fun z => ((HT (z.1, D z.2)).1, g (HT (z.1, D z.2)).2)
    continuous_toFun := by fun_prop
    map_zero_left := hstart
    map_one_left := by intro x; rw [HT.apply_one]; rfl
    prop' := by
      intro t x hx
      change ((HT (t, D x)).1, g (HT (t, D x)).2) = f x
      rw [HT.eq_fst t (dWJ x hx)]
      have h := hstart x
      rw [HT.apply_zero] at h
      exact h }⟩⟩
noncomputable def gYp (reverse : Bool) : (I × C64) ≃ₜ (I × C64) :=
  (if reverse then unitInterval.symmHomeomorph else Homeomorph.refl I).prodCongr
    (Homeomorph.refl C64)
theorem ab9e (reverse : Bool) (x : I × C64) :
    gYp reverse (gYp reverse x) = x := by
  cases reverse <;> simp [gYp]
  rcases x with ⟨t, z⟩
  exact Prod.ext (unitInterval.symm_symm t) rfl
theorem ab9a
    (f : C(Ann, I × C64)) (g : C(C32, C64)) (hg : Qh g)
    (U : C32 ≃ₜ C32) (L : (ContinuousMap.id C32).Homotopy (U : C(C32, C32)))
    (hlift : ∀ t z, g (L (t, z)) = (f (axd (t, z))).2)
    (label : Bool → Bool) (hdiff : label false ≠ label true)
    (hnormal : ∀ side z, (f (ab3 side z)).1 = if label side then 1 else 0)
    (A : Ann ≃ₜ Ann) (hA : A.f8)
    (hA0 : ∀ z, A (ab3 false z) = ab3 false z)
    (hA1 : ∀ z, A (ab3 true z) = ab3 true (U z)) :
    ∃ D : Ann ≃ₜ Ann, D.f8 ∧
      ∃ c : C(Ann, I × C64), Qh c ∧
        (∀ x, c x = gYp (label false)
          ((axd.symm (D x)).1,
            g (axd.symm (D x)).2)) ∧
        Nonempty (f.HomotopyRel c bpH) := by
  let R := gYp (label false)
  let reflected := (R : C(I × C64, I × C64)).comp f
  have apy (side : Bool) (z : C32) :
      (reflected (ab3 side z)).1 = if side then 1 else 0 := by
    change (R (f (ab3 side z))).1 = _
    change ((if label false then unitInterval.symmHomeomorph else Homeomorph.refl I)
      (f (ab3 side z)).1) = _
    rw [hnormal]
    cases side <;> cases h0 : label false <;> cases h1 : label true <;>
      simp_all
  obtain ⟨D, hD, c, hc, oA, ⟨H⟩⟩ :=
    rtp reflected g hg U L hlift apy
      A hA hA0 hA1
  let result := (R : C(I × C64, I × C64)).comp c
  have akj : Qh result := hc.homeomorph_comp R
  have mqJ : (R : C(I × C64, I × C64)).comp reflected = f := by
    apply ContinuousMap.ext
    intro x
    exact ab9e _ (f x)
  exact ⟨D, hD, result, akj, fun x => congrArg R (oA x),
    ⟨(H.compContinuousMap (R : C(I × C64, I × C64))).cast mqJ rfl⟩⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem rnH
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {N F : Set X}
    (M : arQ e N F) (i : Fin M.count)
    (x : F) (hx : (x : X) ∈ M.components i) :
    connectedComponent x = (Subtype.val : F → X) ⁻¹' M.components i := by
  apply (Set.image_injective.mpr Subtype.val_injective)
  rw [← connectedComponentIn_eq_image x.property, (M.component i).2.2.2 x hx,
    Subtype.image_preimage_coe, inter_eq_right.mpr (M.component i).2.2.1]
theorem abVb
    {X Y ι κ : Type*} [Qb X] [Qb Y]
    {e : ι → Qa X V3} {d : κ → Qa Y V3}
    {N F : Set X} {N' F' : Set Y}
    (M : arQ e N F) (M' : arQ d N' F')
    (H : F ≃ₜ F') :
    ∃ r : Fin M.count ≃ Fin M'.count,
      ∀ (i : Fin M.count) (x : F), (x : X) ∈ M.components i ↔
        (H x : Y) ∈ M'.components (r i) := by
  classical
  have hex (i : Fin M.count) : ∃ j : Fin M'.count,
      ∀ x : F, (x : X) ∈ M.components i ↔ (H x : Y) ∈ M'.components j := by
    obtain ⟨x0, hx0⟩ := (M.component i).2.1.nonempty
    let x : F := ⟨x0, (M.component i).2.2.1 hx0⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M'.cover.symm.subset (H x).property)
    have hS := rnH M i x hx0
    have hT := rnH M' j (H x) hj
    refine ⟨j, ?_⟩
    intro y
    constructor
    · intro hy
      have hyC : y ∈ connectedComponent x := hS.symm.subset hy
      exact hT.subset (H.continuous.mapsTo_connectedComponent x hyC)
    · intro hy
      have hyC : H y ∈ connectedComponent (H x) := hT.symm.subset hy
      have h := H.symm.continuous.mapsTo_connectedComponent (H x) hyC
      change y ∈ (Subtype.val : F → X) ⁻¹' M.components i
      exact hS.subset (by simpa only [H.symm_apply_apply] using h)
  choose f hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    obtain ⟨x0, hx0⟩ := (M.component i).2.1.nonempty
    let x : F := ⟨x0, (M.component i).2.2.1 hx0⟩
    have hxj : (x : X) ∈ M.components j := (hf j x).mpr (hij ▸ (hf i x).mp hx0)
    by_contra hne
    exact disjoint_left.mp (M.disjoint hne) hx0 hxj
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨y0, hy0⟩ := (M'.component j).2.1.nonempty
    let y : F' := ⟨y0, (M'.component j).2.2.1 hy0⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (M.cover.symm.subset (H.symm y).property)
    refine ⟨i, ?_⟩
    have hyi : (y : Y) ∈ M'.components (f i) := by
      simpa only [H.apply_symm_apply] using (hf i (H.symm y)).mp hi
    by_contra hne
    exact disjoint_left.mp (M'.disjoint hne) hyi hy0
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hf⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.acr
local notation "I" => unitInterval
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "T" => (Fin 2 → C)
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def eEv (n : Fin 2 → ℤ) : (I × T) ≃ₜ (I × T) where
  toFun x := (x.1, fun i => x.2 i + ((p * (n i : ℝ) * (x.1 : ℝ) : ℝ) : C))
  invFun x := (x.1, fun i => x.2 i - ((p * (n i : ℝ) * (x.1 : ℝ) : ℝ) : C))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem roC (n : Fin 2 → ℤ) (x : I × T)
    (hx : x.1 = 0 ∨ x.1 = 1) : eEv n x = x := by
  apply Prod.ext
  · rfl
  · funext i
    have hn : ((p * (n i : ℝ) : ℝ) : C) = 0 :=
      (AddCircle.coe_eq_zero_iff p).mpr ⟨n i, by simp [zsmul_eq_mul]; ring⟩
    rcases hx with hx | hx <;> simp [eEv, hx, hn]
theorem abW3 (f : C(I × T, I × T))
    (hzero : ∀ z, f (0, z) = (0, z)) (hone : ∀ z, f (1, z) = (1, z)) :
    ∃ n : Fin 2 → ℤ, Nonempty ((f.comp
      ⟨eEv n, (eEv n).continuous⟩).HomotopyRel
        (ContinuousMap.id (I × T)) {x | x.1 = 0 ∨ x.1 = 1}) := by
  classical
  let error (i : Fin 2) : C(I × T, C) := ⟨fun x => (f x).2 i - x.2 i, by fun_prop⟩
  let e4L : C(T, ℝ) := ContinuousMap.const T 0
  have he0 (i : Fin 2) (z : T) : error i (0, z) = (e4L z : C) := by
    change (f (0, z)).2 i - z i = (0 : C)
    rw [hzero]
    simp
  let cov := AddCircle.isCoveringMap_coe p
  let lift (i : Fin 2) := cov.liftHomotopy (error i) e4L (he0 i)
  have hlift (i : Fin 2) (x : I × T) : (lift i x : C) = (f x).2 i - x.2 i :=
    congrFun (cov.liftHomotopy_lifts (error i) e4L (he0 i)) x
  have gcV (i : Fin 2) (z : T) : lift i (0, z) = 0 :=
    cov.liftHomotopy_zero (error i) e4L (he0 i) z
  have iZL (i : Fin 2) (z : T) : lift i (1, z) = lift i (1, 0) := by
    apply cov.const_of_comp (g := fun z : T => lift i (1, z)) (by fun_prop) _ z 0
    intro z w
    rw [hlift, hlift, hone, hone]
    simp
  have htop (i : Fin 2) : (lift i (1, 0) : C) = 0 := by rw [hlift, hone]; simp
  have hn : ∀ i : Fin 2, ∃ n : ℤ, p * (n : ℝ) = lift i (1, 0) := by
    intro i
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).mp (htop i)
    exact ⟨n, by rw [← hn]; simp [zsmul_eq_mul]; ring⟩
  choose n hn using hn
  have hn' (i : Fin 2) (z : T) : lift i (1, z) = p * (n i : ℝ) :=
    (iZL i z).trans (hn i).symm
  let shift : C(I × T, I × T) :=
    ⟨eEv (-n), (eEv (-n)).continuous⟩
  let g := f.comp shift
  let remaining (i : Fin 2) : C(I × T, ℝ) :=
    ⟨fun x => lift i (shift x) + p * ((-n i : ℤ) : ℝ) * (x.1 : ℝ), by fun_prop⟩
  have b0R (i : Fin 2) (x : I × T) :
      (remaining i x : C) = (g x).2 i - x.2 i := by
    change ((lift i (shift x) + p * ((-n i : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : C) = _
    rw [AddCircle.coe_add, hlift]
    change (f (shift x)).2 i -
      (x.2 i + ((p * ((-n i : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : C)) +
      ((p * ((-n i : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : C) = (f (shift x)).2 i - x.2 i
    abel
  have abW5 (i : Fin 2) (x : I × T) (hx : x.1 = 0 ∨ x.1 = 1) :
      remaining i x = 0 := by
    change lift i (shift x) + p * ((-n i : ℤ) : ℝ) * (x.1 : ℝ) = 0
    rw [show shift x = x from roC (-n) x hx]
    rcases x with ⟨t, z⟩
    rcases hx with hx | hx
    · change t = 0 at hx
      subst t
      simp [gcV]
    · change t = 1 at hx
      subst t
      rw [hn']
      simp
  have iR6 (x : I × T) (hx : x.1 = 0 ∨ x.1 = 1) : g x = x := by
    change f (shift x) = x
    rw [show shift x = x from roC (-n) x hx]
    rcases x with ⟨t, z⟩
    rcases hx with hx | hx
    · change t = 0 at hx
      subst t
      exact hzero z
    · change t = 1 at hx
      subst t
      exact hone z
  refine ⟨-n, ⟨{
    toFun := fun z => (Icc.convexComb (g z.2).1 z.2.1 z.1,
      fun i => z.2.2 i + (((1 - (z.1 : ℝ)) * remaining i z.2 : ℝ) : C))
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      apply Prod.ext
      · change Icc.convexComb (g x).1 x.1 0 = (g x).1
        simp
      · funext i
        change x.2 i + (((1 - (0 : ℝ)) * remaining i x : ℝ) : C) = (g x).2 i
        simp only [sub_zero, one_mul, b0R]
        abel
    map_one_left := by intro x; simp
    prop' := by
      intro t x hx
      change (Icc.convexComb (g x).1 x.1 t,
        fun i => x.2 i + (((1 - (t : ℝ)) * remaining i x : ℝ) : C)) = g x
      rw [iR6 x hx]
      apply Prod.ext
      · simp
      · funext i
        change x.2 i + (((1 - (t : ℝ)) * remaining i x : ℝ) : C) = x.2 i
        rw [abW5 i x hx]
        simp }⟩⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem aH5.acyH
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S Q : Set E} {R : Set X} (D : aH5 e f S Q R) :
    aQS f S Q = 0 ↔ Disjoint (aac f S) Q := by
  have : Finite D.Index := D.dsM
  rw [D.fvk.1, Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro hzero
    apply Set.disjoint_left.mpr
    intro x hx hQ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (D.gZp.symm.subset hx)
    exact Set.notMem_empty i (hzero ▸ (show (D.pieces i ∩ Q).Nonempty from ⟨x, hi, hQ⟩))
  · intro hdis
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨x, hix, hxQ⟩
    exact Set.disjoint_left.mp hdis
      (D.gZp.subset (mem_iUnion.mpr ⟨i, hix⟩)) hxQ
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bjV
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
local notation "O" => (Set.ofPred (fun x : P2 ↦ x ∈ m9 8 1 ∧ depth 8 x = -1))
theorem rB1
    {X : Type*} [Qb X] {R : Set X}
    {f : Fin 2 → P2 → X} {g : P2 → X} (C : bjV f g)
    (hg : Qg g (m9 8 1)) (hgR : MapsTo g (m9 8 1) R)
    {x y : R} (A B : Path x y)
    (hA : ∀ t : I, (A t : X) = f 0 (t, 0))
    (hB : ∀ t : I, (B t : X) = f 1 (t, 0))
    (hnon : ¬ (A.trans B.symm).Homotopic (Path.refl x)) :
    ∃ rim : C(O, R), (∀ z : O, (rim z : X) = g z) ∧ ¬ rim.Nullhomotopic := by
  let rim : C(O, R) :=
    { toFun z := ⟨g z, hgR z.property.1⟩
      continuous_toFun := (hg.comp_continuous continuous_subtype_val
        (fun z ↦ z.property.1)).subtype_mk _ }
  let z (t : I) : Sq := ⟨(t, 0), t.property, by norm_num⟩
  let w (j : Fin 2) (t : I) : O :=
    ⟨C.chart j (z t), C.fk5 j (z t), (C.outer j (z t)).mpr rfl⟩
  have hw (j : Fin 2) : Qi (w j) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((C.chart j).continuous.comp (by fun_prop))
  have hzero : w 0 0 = w 1 0 :=
    Subtype.ext ((C.cross (z 0) (z 0)).mpr ⟨rfl, Or.inl rfl⟩)
  have hone : w 0 1 = w 1 1 :=
    Subtype.ext ((C.cross (z 1) (z 1)).mpr ⟨rfl, Or.inr rfl⟩)
  let P : Path (w 0 0) (w 0 1) := ⟨⟨w 0, hw 0⟩, rfl, rfl⟩
  let Q : Path (w 0 0) (w 0 1) := ⟨⟨w 1, hw 1⟩, hzero.symm, hone.symm⟩
  let L := P.trans Q.symm
  have ae5 (t : I) : ((L.map rim.continuous) t : X) = (A.trans B.symm) t := by
    change g (L t) = ((A.trans B.symm) t : X)
    simp only [L, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (C.val 0 _).trans (hA _).symm
    · exact (C.val 1 _).trans (hB _).symm
  have hbase : rim (w 0 0) = x := by
    apply Subtype.ext
    exact (C.val 0 (z 0)).trans ((hA 0).symm.trans (congrArg Subtype.val A.source))
  refine ⟨rim, fun _ ↦ rfl, ?_⟩
  intro aag
  have h := Path.Homotopic.gR3 aag L
  have hleft : (L.map rim.continuous).toContinuousMap = (A.trans B.symm).toContinuousMap :=
    ContinuousMap.ext (fun t ↦ Subtype.ext (ae5 t))
  have hright : (Path.refl (rim (w 0 0))).toContinuousMap = (Path.refl x).toContinuousMap :=
    ContinuousMap.ext (fun _ ↦ hbase)
  change (L.map rim.continuous).toContinuousMap.HomotopicRel
    (Path.refl (rim (w 0 0))).toContinuousMap {0, 1} at h
  rw [hleft, hright] at h
  exact hnon h
end PoincareMT.aY.dO.bjV
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bVn
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
local notation "Piece" => cXb
local notation "Index" => (Piece ⊕ Bool)
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  (H : bVn s D)
def aqs (_H : bVn s D) : Index → Set P2
  | .inl i => s.aUK i \ interior D
  | .inr _ => Strip
def dil : (i : Index) → H.aqs i → T
  | .inl i, x => s.bRs i ⟨x, x.property.1⟩
  | .inr b, x => s.d0L b x
theorem rCp (i : Index) : Topology.IsEmbedding (H.dil i) := by
  cases i with
  | inl i =>
    exact (s.ngr i).comp (Topology.IsEmbedding.inclusion sdiff_subset)
  | inr b => exact s.rCm b
theorem i2R (i : Index) (x : H.aqs i) :
    (H.dil i x : P2) ∈ T \ interior H.carrier := by
  refine ⟨(H.dil i x).property, ?_⟩
  cases i with
  | inl i => exact fun hx => x.property.2 ((H.ngq i _).mp hx)
  | inr b => exact fun hx => H.rCg b x (interior_subset hx)
theorem rCq :
    (⋃ i, range (fun x : H.aqs i => (H.dil i x : P2))) =
      T \ interior H.carrier := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hz
    exact H.i2R i x
  · rintro ⟨hz, hout⟩
    rcases s.acAx ⟨z, hz⟩ with ⟨i, x, hx⟩ | ⟨b, x, hx⟩
    · have hxo : (x : P2) ∉ interior D := by
        intro hxi
        exact hout (by simpa only [hx] using (H.ngq i x).mpr hxi)
      exact mem_iUnion.mpr ⟨.inl i, ⟨x, x.property, hxo⟩, congrArg Subtype.val hx⟩
    · exact mem_iUnion.mpr ⟨.inr b, x, congrArg Subtype.val hx⟩
theorem cMt
    (hS : ∀ i, c8 P2 (s.aUK i) (frontier (s.aUK i)))
    (hD : c8 P2 D (frontier D)) (i : Index) :
    ∃ K : SimplicialComplex ℝ P2, K.faces.Finite ∧ K.space = H.aqs i := by
  cases i with
  | inl i =>
    by_cases hi : i = H.piece
    · subst i
      obtain ⟨q, hq, _, _⟩ := dYu hD (hS H.piece)
        H.ngo (show (0 : ℝ) < 1 by norm_num) (show (2 : ℝ) * 1 < 8 by norm_num)
      obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hq.symm
      exact ⟨K, hK, hKs⟩
    · have heq : s.aUK i \ interior D = s.aUK i := by
        apply sdiff_eq_left.mpr
        exact (H.acAm i hi).mono_right interior_subset
      obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hS i
      exact ⟨K, hK, hKs.trans heq.symm⟩
  | inr b =>
    have hr := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hr
    exact ⟨K, hK, hKs⟩
theorem rCo
    (hS : ∀ i, c8 P2 (s.aUK i) (frontier (s.aUK i)))
    (hD : c8 P2 D (frontier D)) (i : Index) :
    ∃ c : P2 → P2, fF c (H.aqs i) ∧
      ∀ x : H.aqs i, (H.dil i x : P2) = c x := by
  cases i with
  | inl i =>
    obtain ⟨c, hc, hcv⟩ := s.rCh i
    obtain ⟨K, hK, hKs⟩ := H.cMt hS hD (.inl i)
    refine ⟨c, ?_, fun x => hcv ⟨x, x.property.1⟩⟩
    rw [← hKs]
    exact hc.restrict K hK (hKs.subset.trans sdiff_subset)
  | inr b => exact s.acAu b
end PoincareMT.aY.dO.bVn
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
structure bRr (c : Bool → P2 → P2) (D T : Set P2) where
  first : Set P2
  middle : Set P2
  last : Set P2
  s0 : Bool
  s1 : Bool
  aP1 : c8 P2 first
    ((first ∩ frontier T) ∪ c false '' arm (adl (!s0)))
  gZu : c8 P2 middle
    (((middle ∩ frontier T) ∪ c false '' arm (adl s0)) ∪
      c true '' arm (adl s1))
  gZv : c8 P2 last
    ((last ∩ frontier T) ∪ c true '' arm (adl (!s1)))
  cW8 : Disjoint first middle
  cXa : Disjoint middle last
  cW9 : Disjoint first last
  cover : ((first ∪ middle) ∪ last) ∪ (c false '' source ∪ c true '' source) = T
  rB5 : c false '' source ∩ first = c false '' arm (adl (!s0))
  rB6 : c false '' source ∩ middle = c false '' arm (adl s0)
  rB9 : c true '' source ∩ middle = c true '' arm (adl s1)
  rCa : c true '' source ∩ last = c true '' arm (adl (!s1))
  rB8 : Disjoint first (c true '' source)
  rB7 : Disjoint last (c false '' source)
  acAd : ∀ j b,
    (c j '' arm (adl b)) ∩ frontier T =
      {c j (0, adl b), c j (1, adl b)}
  chain : bBA first middle last
    (fun t ↦ c false ((t : ℝ), adl (!s0)))
    (fun t ↦ c true ((t : ℝ), adl s1))
    (fun t ↦ c false ((t : ℝ), adl s0))
    (fun t ↦ c true ((t : ℝ), adl (!s1)))
  hole : bVn chain D
theorem aczV
    {D T : Set P2} (hT : c8 P2 T (frontier T))
    (hD : c8 P2 D (frontier D)) (hDT : D ⊆ interior T)
    (c : Bool → P2 → P2) (apZ : ∀ j, fF (c j) source)
    (hci : ∀ j, InjOn (c j) source) (hcT : ∀ j, MapsTo (c j) source T)
    (hcQ : ∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source))
    (kO : Disjoint (c false '' source ∪ c true '' source) D) :
    Nonempty (bRr c D T) := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0, E, hE, hDE, _⟩ :=
    aczS hT c apZ hci hcT hcQ hdis hD hDT kO
  have acH (b : Bool) : adl b ∈ Icc (-1 : ℝ) 1 := by
    cases b <;> norm_num [adl]
  obtain ⟨hWA, hane, pA, hpA, fvi⟩ := c5l
    (c false) (apZ false) (hci false) (adl (!s0)) (acH (!s0))
  obtain ⟨hWL, efs, pL, hpL, c5m⟩ := c5l
    (c true) (apZ true) (hci true) (adl s1) (acH s1)
  obtain ⟨hWR, _, pR, hpR, dYV⟩ := c5l
    (c false) (apZ false) (hci false) (adl s0) (acH s0)
  obtain ⟨hWC, hcne, pC, hpC, fvj⟩ := c5l
    (c true) (apZ true) (hci true) (adl (!s1)) (acH (!s1))
  have hLR := hdis.symm.mono (image_mono (b7L s1))
    (image_mono (b7L s0))
  have hchain := acAe hA hM hC hWA hWL hWR hWC
    subset_union_right subset_union_right (subset_union_right.trans subset_union_left)
    subset_union_right hLR hane efs hcne pA pL pR pC hpA hpL hpR hpC
    (fvi 0) (fvi 1) (c5m 0) (c5m 1) (dYV 0) (dYV 1)
    (fvj 0) (fvj 1)
  have acAf := funext fvi
  have acAg := funext c5m
  have acAh := funext dYV
  have acAi := funext fvj
  rw [acAf, acAg, acAh, acAi] at hchain
  obtain ⟨chain⟩ := hchain
  have hAf (t : I01) : c false ((t : ℝ), adl (!s0)) ∈ frontier A := by
    rw [hA.aGR rfl]
    exact Or.inr ⟨((t : ℝ), adl (!s0)), ⟨t.property, rfl⟩, rfl⟩
  have hLf (t : I01) : c true ((t : ℝ), adl s1) ∈ frontier M := by
    rw [hM.aGR rfl]
    exact Or.inr ⟨((t : ℝ), adl s1), ⟨t.property, rfl⟩, rfl⟩
  have hRf (t : I01) : c false ((t : ℝ), adl s0) ∈ frontier M := by
    rw [hM.aGR rfl]
    exact Or.inl (Or.inr ⟨((t : ℝ), adl s0), ⟨t.property, rfl⟩, rfl⟩)
  have hCf (t : I01) : c true ((t : ℝ), adl (!s1)) ∈ frontier C := by
    rw [hC.aGR rfl]
    exact Or.inr ⟨((t : ℝ), adl (!s1)), ⟨t.property, rfl⟩, rfl⟩
  have aeG : ∃ k : cXb,
      D ⊆ interior (chain.aUK k) ∧
      ∀ j, j ≠ k → Disjoint (chain.aUK j) D := by
    rcases hE with rfl | rfl | rfl
    · refine ⟨.first, hDE, ?_⟩
      intro j hj
      cases j
      · exact (hj rfl).elim
      · exact hAM.symm.mono_right (hDE.trans interior_subset)
      · exact hAC.symm.mono_right (hDE.trans interior_subset)
    · refine ⟨.middle, hDE, ?_⟩
      intro j hj
      cases j
      · exact hAM.mono_right (hDE.trans interior_subset)
      · exact (hj rfl).elim
      · exact hMC.symm.mono_right (hDE.trans interior_subset)
    · refine ⟨.last, hDE, ?_⟩
      intro j hj
      cases j
      · exact hAC.mono_right (hDE.trans interior_subset)
      · exact hMC.mono_right (hDE.trans interior_subset)
      · exact (hj rfl).elim
  obtain ⟨k, hk, abZ⟩ := aeG
  obtain ⟨hole⟩ := chain.acAj hD k hk abZ hAf hLf hRf hCf
  exact ⟨⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0,
    fun j b ↦ fu4 (c j) (hcQ j) _ (acH b), chain, hole⟩⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczt
    {X : Type*} {d q : P2 → X} {U : Set X}
    (hpre : ∀ z : Sq, d z ∈ U ↔ (z : P2).1 = 0 ∨ (z : P2).1 = 1)
    (hqU : MapsTo q Sq U) (hqi : InjOn q Sq)
    (hleft : ∀ t : I, d (0, t) = q (0, t))
    (hright : ∀ t : I, d (1, t) = q (1, t)) (u v : Sq) :
    d u = q v ↔ u = v ∧ ((u : P2).1 = 0 ∨ (u : P2).1 = 1) := by
  have hagree (z : Sq) (hz : (z : P2).1 = 0 ∨ (z : P2).1 = 1) : d z = q z := by
    rcases hz with hz | hz
    · rw [show (z : P2) = (0, z.val.2) from Prod.ext hz rfl]
      exact hleft ⟨z.val.2, z.property.2⟩
    · rw [show (z : P2) = (1, z.val.2) from Prod.ext hz rfl]
      exact hright ⟨z.val.2, z.property.2⟩
  constructor
  · intro huv
    have kH := (hpre u).mp (huv ▸ hqU v.property)
    exact ⟨Subtype.ext (hqi u.property v.property ((hagree u kH).symm.trans huv)), kH⟩
  · rintro ⟨rfl, kH⟩
    exact hagree u kH
namespace bjV
theorem aczp
    {X : Type*} {f : Fin 2 → P2 → X} {g : P2 → X}
    (C : bjV f g) {U : Set X}
    (hpre : ∀ z : Sq, f 0 z ∈ U ↔ (z : P2).1 = 0 ∨ (z : P2).1 = 1)
    (hqU : MapsTo (f 1) Sq U) (hqi : InjOn (f 1) Sq)
    (hleft : ∀ t : I, f 0 (0, t) = f 1 (0, t))
    (hright : ∀ t : I, f 0 (1, t) = f 1 (1, t)) :
    {x : P2 | x ∈ m9 8 1 ∧
      ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
    (fun z : Sq ↦ (C.chart 0 z : P2)) ''
      {u : Sq | ∃ v : Sq, v ≠ u ∧ f 0 v = f 0 u} := by
  have mD := aczt hpre hqU hqi hleft hright
  ext x
  constructor
  · rintro ⟨hx, y, hy, hyx, hval⟩
    obtain ⟨j, u, rfl⟩ := C.gZs hx
    obtain ⟨k, v, rfl⟩ := C.gZs hy
    rw [C.val, C.val] at hval
    fin_cases j <;> fin_cases k
    · refine ⟨u, ⟨v, ?_, hval⟩, rfl⟩
      intro he
      exact hyx (congrArg (fun z : Sq ↦ (C.chart 0 z : P2)) he)
    · exact (hyx ((C.cross u v).mpr ((mD u v).mp hval.symm)).symm).elim
    · exact (hyx ((C.cross v u).mpr ((mD v u).mp hval))).elim
    · have he := hqi v.property u.property hval
      exact (hyx (congrArg (fun z : Sq ↦ (C.chart 1 z : P2)) (Subtype.ext he))).elim
  · rintro ⟨u, ⟨v, hv, hval⟩, rfl⟩
    refine ⟨C.fk5 0 u, C.chart 0 v, C.fk5 0 v, ?_, ?_⟩
    · intro he
      exact hv ((C.chart 0).injective (Subtype.ext he))
    · simpa only [C.val] using hval
end bjV
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bjV
def map {X Y : Type*} {f : Fin 2 → (ℝ × ℝ) → X} {g : (ℝ × ℝ) → X}
    (C : bjV f g) (p : X → Y) :
    bjV (fun j ↦ p ∘ f j) (p ∘ g) where
  piece := C.piece
  chart := C.chart
  bno := C.bno
  cover := C.cover
  val := fun j z ↦ congrArg p (C.val j z)
  cross := C.cross
  outer := C.outer
  inner := C.inner
end PoincareMT.aY.dO.bjV
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bjV
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
variable {X : Type*} {f : Fin 2 → P2 → X} {g : P2 → X}
def cW7 (C : bjV f g) {E : Set P2} (H : Sq ≃ₜ E) : E → P2 :=
  fun x ↦ C.chart 0 (H.symm x)
theorem ksO (C : bjV f g) {E : Set P2} (H : Sq ≃ₜ E) :
    Function.Injective (C.cW7 H) := by
  intro x y h
  exact H.symm.injective ((C.chart 0).injective (Subtype.ext h))
theorem ngf (C : bjV f g) {E : Set P2} (H : Sq ≃ₜ E) :
    Qi (C.cW7 H) :=
  continuous_subtype_val.comp ((C.chart 0).continuous.comp H.symm.continuous)
theorem ksN
    (C : bjV f g) {E : Set P2} (H : Sq ≃ₜ E) (old : P2 → X)
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)}) :
    aac g (m9 8 1) =
      C.cW7 H '' {x : E | ∃ y : E, old x = old y ∧ (x : P2) ≠ y} := by
  have cra : aac g (m9 8 1) =
      {x : P2 | x ∈ m9 8 1 ∧ ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} := by
    ext x
    simp only [aac, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, y, hy, hval, hne⟩
      exact ⟨hx, y, hy, hne.symm, hval.symm⟩
    · rintro ⟨hx, y, hy, hne, hval⟩
      exact ⟨hx, y, hy, hval.symm, hne.symm⟩
  rw [cra, aEM]
  apply Subset.antisymm
  · rintro x ⟨u, ⟨v, hv, he⟩, rfl⟩
    refine ⟨H u, ⟨H v, he.symm, ?_⟩, ?_⟩
    · intro huv
      exact hv (H.injective (Subtype.ext huv)).symm
    · simp only [cW7, Homeomorph.symm_apply_apply]
  · rintro x ⟨u, ⟨v, he, hne⟩, rfl⟩
    refine ⟨H.symm u, ⟨H.symm v, ?_, ?_⟩, rfl⟩
    · intro hvu
      exact hne (congrArg Subtype.val (H.symm.injective hvu).symm)
    · simpa only [Homeomorph.apply_symm_apply] using he.symm
theorem aczu
    (C : bjV f g) {E Q₀ Q₁ : Set P2} (H : Sq ≃ₜ E)
    (o9 : ∀ z : Sq, (H z : P2) ∈ Q₀ ↔ (z : P2).2 = 0)
    (hinner : ∀ z : Sq, (H z : P2) ∈ Q₁ ↔ (z : P2).2 = 1) (x : E) :
    (depth 8 (C.cW7 H x) = -1 ∨ depth 8 (C.cW7 H x) = 1) ↔
      (x : P2) ∈ Q₀ ∪ Q₁ := by
  change (depth 8 (C.chart 0 (H.symm x) : P2) = -1 ∨
    depth 8 (C.chart 0 (H.symm x) : P2) = 1) ↔ _
  rw [C.outer, C.inner, ← o9, ← hinner, Homeomorph.apply_symm_apply, mem_union]
end PoincareMT.aY.dO.bjV
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
  {S Q : Set E} {R : Set X}
theorem aH5.aDw
    (M : aH5 e f S Q R) (i : M.Index) :
    M.pieces i ⊆ aac f S := (M.c6a i).trans M.space.subset
theorem aH5.ehY
    (M : aH5 e f S Q R) (i : M.Index) (hi : M.mate i ≠ i) :
    InjOn f (M.pieces i) := by
  intro x hx y hy hxy
  by_contra hne
  have hp := M.unique ⟨x, M.c6a i hx⟩ y
    (M.aDw i hy).1 hne hxy
  exact disjoint_left.mp (M.disjoint hi)
    ((M.bU3 i ⟨x, M.c6a i hx⟩).mp hx) (hp ▸ hy)
theorem aH5.cES
    (M : aH5 e f S Q R) (i : M.Index) (x : E) (hx : x ∈ S) :
    f x ∈ f '' M.pieces i ↔ x ∈ M.pieces i ∪ M.pieces (M.mate i) := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ hy)
    · have h := M.unique ⟨y, M.c6a i hy⟩ x hx hyx hfy
      exact Or.inr (h.symm ▸ (M.bU3 i ⟨y, M.c6a i hy⟩).mp hy)
  · rintro (hi | hm)
    · exact ⟨x, hi, rfl⟩
    · exact M.gU1 i ▸ mem_image_of_mem f hm
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Metric Topology wZ
namespace PoincareMT.aY.dO
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "A" => (V1 × V2)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem ruL
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X E}
    (K : SimplicialComplex ℝ A)
    (hKs : K.space = afx.source)
    {j : A → X} (hj : e5 e j K.space)
    (hji : IsEmbedding (fun x : K.space => j x))
    {R : Set X} {F : Bool → Set X}
    (hjR : MapsTo j K.space R)
    (kZ : ∀ x : K.space,
      j x ∈ frontier R ↔ (x : A).1 ∈ sphere (0 : V1) 1)
    (hjF : ∀ b (z : sphere (0 : V2) 1), j (afx.endpoint b, z) ∈ F b) :
    ∃ (period : Circle ≃ₜ sphere (0 : V2) 1) (H : Ann ≃ₜ K.space) (g : P2 → X),
      H.f8 ∧ H.symm.f8 ∧
      (∀ x : Ann, g x = j (H x)) ∧
      (∀ b z, (H (ab3 b z) : A) = (afx.endpoint b, (period z : V2))) ∧
      e5 e g Ann ∧ IsEmbedding (fun x : Ann => g x) ∧
      MapsTo g Ann R ∧
      (∀ x : Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, g (ab3 b z) ∈ F b) ∧ g '' Ann = j '' K.space := by
  obtain ⟨period, H, _, hH, hHi, hHv, hHr⟩ :=
    afx.gVf hKs
  obtain ⟨L, hL, hLv⟩ := hH
  let g := j ∘ L
  have hvalue (x : Ann) : g x = j (H x) := congrArg j (hLv x).symm
  have hmap : MapsTo L Ann K.space := by
    intro x hx
    rw [← hLv ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  obtain ⟨D, hD, hDs, hLD⟩ := hL
  have hg : e5 e g Ann := by
    have hh := hj.afH D hD ⟨D, hD, rfl, hLD⟩
      (fun x hx => hmap (hDs.subset hx))
    simpa only [hDs] using hh
  refine ⟨period, H, g, ⟨L, ⟨D, hD, hDs, hLD⟩, hLv⟩, hHi, hvalue, hHv,
    hg, ?_, fun x hx => hjR (hmap hx), ?_, ?_, ?_⟩
  · have heq : (fun x : Ann => g x) = (fun x : K.space => j x) ∘ H :=
      funext hvalue
    rw [heq]
    exact hji.comp H.isEmbedding
  · intro x
    rw [hvalue, kZ]
    have hr := hHr x
    have hs := hKs.subset (H x).property
    exact (and_iff_left hs.2).symm.trans hr
  · intro b z
    rw [hvalue, hHv]
    exact hjF b (period z)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, hmap hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      rw [hvalue, H.apply_symm_apply]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric wZ
namespace PoincareMT.aY.dO
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Rims" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem acxe :
    ∃ K A : SimplicialComplex ℝ P2,
      K.faces.Finite ∧ A.faces.Finite ∧ K.space = Ann ∧
      A.space = {x | depth 8 x = -1 ∨ depth 8 x = 1} ∧
      A.space ⊆ K.space ∧
      (∀ a ∈ K.faces, a.card ≤ 3) ∧ (∀ a ∈ A.faces, a.card ≤ 2) := by
  obtain ⟨_, H, _, hH, hHi, _, hHr⟩ :=
    afx.gVf (S := afx.source) rfl
  obtain ⟨_, A₀, _, hA₀, _, duw, hA₀K, _⟩ :=
    afx.q4F
  obtain ⟨F, ⟨K, hK, hKs, hFK⟩, hF⟩ := hH
  obtain ⟨G, hG, hGv⟩ := hHi
  have nfV : A₀.space ⊆ afx.source := by
    rw [duw]
    exact fun _ hx => ⟨sphere_subset_closedBall hx.1, hx.2⟩
  obtain ⟨D, hD, hDs, hGD⟩ := hG.restrict A₀ hA₀ nfV
  obtain ⟨A, hA, hAs, hAc⟩ := hGD.a9z hD
  have hAr : A.space = {x | depth 8 x = -1 ∨ depth 8 x = 1} := by
    rw [hAs, hDs]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hv := hGv ⟨y, nfV hy⟩
      rw [← hv]
      apply (hHr (H.symm ⟨y, nfV hy⟩)).mp
      rw [H.apply_symm_apply]
      exact duw.subset hy
    · intro hx
      have e4M : x ∈ Ann := arO.mpr (by
        rcases hx with hx | hx <;> rw [hx] <;> norm_num)
      refine ⟨H ⟨x, e4M⟩, duw.symm.subset ((hHr ⟨x, e4M⟩).mpr hx), ?_⟩
      rw [← hGv (H ⟨x, e4M⟩), H.symm_apply_apply]
  refine ⟨K, A, hK, hA, hKs, hAr, ?_, ?_, ?_⟩
  · intro x hx
    rw [hKs, arO]
    rcases hAr.subset hx with hx | hx <;> rw [hx] <;> norm_num
  · intro a ha
    simpa only [Fintype.card_coe, Module.finrank_prod, Module.finrank_self] using
      (K.indep ha).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  · intro a ha
    obtain ⟨b, hb, _, hba⟩ := hAc a ha
    exact hba.trans (afx.acxf D
      (hDs.trans duw) hb)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
theorem neJ
    {E κ : Type*} [Qc E] [Qd ℝ E]
    (pieces : κ → Set E) (Q₀ Q₁ : Set E) (a : E)
    (hQ : Disjoint Q₀ Q₁)
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (fO : (⋃ i, pieces i) ∩ Q₀ = {a})
    (ayf : ∀ i, c8 ℝ (pieces i) (pieces i ∩ (Q₀ ∪ Q₁)) ∨
      ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
        P.vH ∧ P.boundary ℝ = pieces i ∧ Disjoint (pieces i) (Q₀ ∪ Q₁)) :
    ∃ (i : κ) (b : E), a ∈ Q₀ ∧ b ∈ Q₁ ∧ a ≠ b ∧
      c8 ℝ (pieces i) {a, b} ∧
      pieces i ∩ (Q₀ ∪ Q₁) = {a, b} ∧
      pieces i ∩ Q₀ = {a} ∧ pieces i ∩ Q₁ = {b} ∧
      (∀ j, (pieces j ∩ Q₀).Nonempty ↔ j = i) ∧
      ∀ j, j ≠ i → Disjoint (pieces j) Q₀ ∧
        pieces j ∩ (Q₀ ∪ Q₁) = pieces j ∩ Q₁ ∧
        (c8 ℝ (pieces j) (pieces j ∩ Q₁) ∨
          ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
            P.vH ∧ P.boundary ℝ = pieces j ∧ Disjoint (pieces j) (Q₀ ∪ Q₁)) := by
  have ha := fO.symm.subset (mem_singleton a)
  obtain ⟨i, hai⟩ := mem_iUnion.mp ha.1
  have hball : c8 ℝ (pieces i) (pieces i ∩ (Q₀ ∪ Q₁)) := by
    rcases ayf i with hi | ⟨_, _, _, _, _, hd⟩
    · exact hi
    · exact (disjoint_left.mp hd hai (Or.inl ha.2)).elim
  obtain ⟨u, v, huv, rP⟩ := hball.brT
  have acuX : a ∈ ({u, v} : Set E) := rP.subset ⟨hai, Or.inl ha.2⟩
  have abZ : ∃ b, a ≠ b ∧ pieces i ∩ (Q₀ ∪ Q₁) = {a, b} := by
    rcases acuX with rfl | h
    · exact ⟨v, huv, rP⟩
    · have hav : a = v := h
      subst a
      exact ⟨u, huv.symm, rP.trans (pair_comm u v)⟩
  obtain ⟨b, hab, hpair⟩ := abZ
  have hbQ : b ∈ Q₁ := by
    have hb := hpair.symm.subset (show b ∈ ({a, b} : Set E) from Or.inr rfl)
    rcases hb.2 with hb₀ | hb₁
    · have hba : b = a := fO.subset ⟨mem_iUnion.mpr ⟨i, hb.1⟩, hb₀⟩
      exact (hab hba.symm).elim
    · exact hb₁
  have cUt (j : κ) (hji : j ≠ i) : Disjoint (pieces j) Q₀ := by
    apply disjoint_left.mpr
    intro x hx hxQ
    have hxa : x = a := fO.subset ⟨mem_iUnion.mpr ⟨j, hx⟩, hxQ⟩
    exact disjoint_left.mp (hdis hji) hx (hxa.symm ▸ hai)
  have acuY : pieces i ∩ Q₀ = {a} := by
    apply subset_antisymm
    · exact fun x hx ↦ fO.subset ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩
    · rintro x rfl
      exact ⟨hai, ha.2⟩
  have acuZ : pieces i ∩ Q₁ = {b} := by
    apply subset_antisymm
    · intro x hx
      rcases hpair.subset ⟨hx.1, Or.inr hx.2⟩ with hxa | hxb
      · exact (disjoint_left.mp hQ (hxa.symm ▸ ha.2) hx.2).elim
      · exact hxb
    · rintro x rfl
      exact ⟨(hpair.symm.subset (Or.inr rfl)).1, hbQ⟩
  refine ⟨i, b, ha.2, hbQ, hab, hpair ▸ hball, hpair, acuY, acuZ, ?_, ?_⟩
  · intro j
    constructor
    · rintro ⟨x, hx, hxQ⟩
      by_contra hji
      exact disjoint_left.mp (cUt j hji) hx hxQ
    · rintro rfl
      exact ⟨a, hai, ha.2⟩
  · intro j hji
    have heq : pieces j ∩ (Q₀ ∪ Q₁) = pieces j ∩ Q₁ := by
      ext x
      constructor
      · rintro ⟨hx, hxQ | hxQ⟩
        · exact (disjoint_left.mp (cUt j hji) hx hxQ).elim
        · exact ⟨hx, hxQ⟩
      · rintro ⟨hx, hxQ⟩
        exact ⟨hx, Or.inr hxQ⟩
    refine ⟨cUt j hji, heq, ?_⟩
    rcases ayf j with hj | hj
    · exact Or.inl (heq ▸ hj)
    · exact Or.inr hj
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem mKJ
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    {A : Set P2} (hA : IsPreconnected A) (hdis : Disjoint A (P.boundary ℝ))
    (hout : ∃ x ∈ A, x ∉ closure P.inside) :
    Disjoint A (closure P.inside) := by
  have ao6 : A ⊆ P.inside ∨ A ⊆ P.outside := by
    apply hA.subset_or_subset (P.aP6 hP hi) (P.c4H hP hi)
      P.bjK
    rw [← P.cwy]
    exact fun x hx hp => Set.disjoint_left.mp hdis hx hp
  rcases ao6 with hin | abY
  · obtain ⟨x, hx, hxn⟩ := hout
    exact (hxn (subset_closure (hin hx))).elim
  · apply Set.disjoint_left.mpr
    intro x hx hp
    rw [P.dgE hP hi] at hp
    exact hp (abY hx)
theorem acpA
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    {L d : ℝ}
    (fq : ∀ x ∈ P.boundary ℝ, -d < depth L x ∧ depth L x < d)
    {A : Set P2} (hA : IsPreconnected A) (hdis : Disjoint A (P.boundary ℝ))
    (o9 : ∃ x ∈ A, depth L x = -d) :
    Disjoint A (closure P.inside) := by
  apply mKJ P hP hi hA hdis
  obtain ⟨x, hx, hd⟩ := o9
  refine ⟨x, hx, ?_⟩
  intro hp
  have hh := (bgn L (-d) x).mp
    ((dX3 P hP hi fq).2.1 hp)
  exact lt_irrefl (-d) (hd ▸ hh)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acqr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    {S₀ S₁ T₀ T₁ C₀ C₁ : Set P2} {f₀ f₁ f : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2)
    (hS₀ : Qe S₀) (hS₁ : Qe S₁) (hT₀ : Qe T₀) (hT₁ : Qe T₁)
    (ne4 : T₀ ⊆ S₀) (ne5 : T₁ ⊆ S₁)
    (hf₀ : Qg f₀ S₀) (hf₁ : Qg f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (hdis : Disjoint T₀ (a '' T₁))
    (hf : Qg f (T₀ ∪ a '' T₁))
    (a4Y : EqOn f f₀ T₀) (beD : ∀ x ∈ T₁, f (a x) = f₁ x)
    (hC₀ : {x | x ∈ T₀ ∧ f₀ x ∈ f₁ '' T₁} = C₀)
    (hC₁ : {y | y ∈ T₁ ∧ f₁ y ∈ f₀ '' T₀} = C₁)
    (hC₀T : C₀ ⊆ interior T₀) (hC₁T : C₁ ⊆ interior T₁)
    (hCR : MapsTo f₀ C₀ (interior R))
    (abp : ∀ x ∈ C₀, Nonempty (aes e (f₀ '' S₀) (f₁ '' S₁) (f₀ x) false)) :
    ∀ x ∈ T₀ ∪ a '' T₁, ∀ y ∈ T₀ ∪ a '' T₁, x ≠ y → f x = f y →
      Nonempty (arZ e f (T₀ ∪ a '' T₁) R x y) := by
  have bQT : InjOn f T₀ := by
    intro x hx y hy hxy
    exact bZb (ne4 hx) (ne4 hy) ((a4Y hx).symm.trans (hxy.trans (a4Y hy)))
  have bK5 : InjOn f (a '' T₁) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg a (hf₁i (ne5 hx) (ne5 hy)
      ((beD x hx).symm.trans (hxy.trans (beD y hy))))
  have dB8 : f '' T₀ = f₀ '' T₀ := image_congr a4Y
  have b58 : f '' (a '' T₁) = f₁ '' T₁ := by
    rw [← image_comp]
    exact image_congr beD
  have yI (x : P2) (hx : x ∈ T₀) (y : P2) (hy : y ∈ a '' T₁)
      (hxy : f x = f y) : Nonempty (arZ e f (T₀ ∪ a '' T₁) R x y) := by
    obtain ⟨v,hv,rfl⟩ := hy
    have heq : f₀ x = f₁ v := (a4Y hx).symm.trans (hxy.trans (beD v hv))
    have hxC := hC₀.subset (show x ∈ {x | x ∈ T₀ ∧ f₀ x ∈ f₁ '' T₁} from
      ⟨hx,⟨v,hv,heq.symm⟩⟩)
    have hvC := hC₁.subset (show v ∈ {y | y ∈ T₁ ∧ f₁ y ∈ f₀ '' T₀} from
      ⟨hv,⟨x,hx,heq⟩⟩)
    obtain ⟨C⟩ := abp x hxC
    obtain ⟨Q,hxQ,hQR,lV,fO,kJ⟩ :=
      acqK hS₀ hS₁ ne4 ne5 hf₀ hf₁ bZb hf₁i
        (hC₀T hxC) (hC₁T hvC) heq (hCR hxC) C
    apply rzC hT₀
      (hT₁.image a.continuous) hdis hf bQT bK5 hx ⟨v,hv,rfl⟩ hxy Q
      ((a4Y hx).symm ▸ hxQ) hQR lV
    · simpa only [dB8] using fO
    · simpa only [b58] using kJ
  intro x hx y hy hne heq
  rcases i2w bQT bK5 hx hy hne heq with h | h
  · exact yI x h.1 y h.2 heq
  · obtain ⟨C⟩ := yI y h.2 x h.1 heq.symm
    exact ⟨{C with
      labels := C.labels.elim (fun hh => Or.inr ⟨hh.2,hh.1⟩) (fun hh => Or.inl ⟨hh.2,hh.1⟩)
      point := heq.symm ▸ C.point}⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
theorem rzz
    {X : Type*} {S T C D : Set P2} {f g h : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2) (hdis : Disjoint S (a '' T))
    (hfi : InjOn f S) (hgi : InjOn g T)
    (a4Y : EqOn h f S) (beD : ∀ x ∈ T, h (a x) = g x)
    (hC : {x | x ∈ S ∧ f x ∈ g '' T} = C)
    (hD : {y | y ∈ T ∧ g y ∈ f '' S} = D) :
    InjOn h S ∧ InjOn h (a '' T) ∧ aac h (S ∪ a '' T) = C ∪ a '' D := by
  have hi₀ : InjOn h S := by
    intro x hx y hy hxy
    exact hfi hx hy ((a4Y hx).symm.trans (hxy.trans (a4Y hy)))
  have hi₁ : InjOn h (a '' T) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg a (hgi hx hy ((beD x hx).symm.trans (hxy.trans (beD y hy))))
  have dB8 : h '' S = f '' S := image_congr a4Y
  have b58 : h '' (a '' T) = g '' T := by
    rw [← image_comp]
    exact image_congr beD
  refine ⟨hi₀,hi₁,?_⟩
  rw [acqz hdis hi₀ hi₁,dB8,b58]
  have hleft : {x | x ∈ S ∧ h x ∈ g '' T} = C := by
    rw [← hC]
    ext x
    exact and_congr_right (fun hx => by rw [a4Y hx])
  have hright : {y | y ∈ a '' T ∧ h y ∈ f '' S} = a '' D := by
    rw [← hD]
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,(beD x hx) ▸ hy⟩,rfl⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(beD x hx).symm ▸ hy⟩
  rw [hleft,hright]
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    {S₀ S₁ : Set P2} {f₀ f₁ f : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2)
    (hS₀ : Qe S₀) (hS₁ : Qe S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (hdis : Disjoint S₀ (a '' S₁))
    (hf : Qg f (S₀ ∪ a '' S₁))
    (a4Y : EqOn f f₀ S₀) (beD : ∀ x ∈ S₁, f (a x) = f₁ x)
    (hR₀ : MapsTo f₀ S₀ R)
    (fq : ∀ x ∈ S₀, f₀ x ∈ f₁ '' S₁ → f₀ x ∈ frontier R →
      ∃ C : aes e (f₀ '' S₀) (f₁ '' S₁) (f₀ x) true,
        (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔
          0 ≤ (C.coordinates z).1.2) ∧
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
          (C.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ S₀, f₀ x ∈ f₁ '' S₁ → f₀ x ∈ interior R →
      Nonempty (aes e (f₀ '' S₀) (f₁ '' S₁) (f₀ x) false)) :
    ∀ x ∈ S₀ ∪ a '' S₁, ∀ y ∈ S₀ ∪ a '' S₁, x ≠ y → f x = f y →
      Nonempty (arZ e f (S₀ ∪ a '' S₁) R x y) := by
  have bQT : InjOn f S₀ := by
    intro x hx y hy hxy
    exact bZb hx hy ((a4Y hx).symm.trans (hxy.trans (a4Y hy)))
  have bK5 : InjOn f (a '' S₁) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg a (hf₁i hx hy ((beD x hx).symm.trans (hxy.trans (beD y hy))))
  have dB8 : f '' S₀ = f₀ '' S₀ := image_congr a4Y
  have b58 : f '' (a '' S₁) = f₁ '' S₁ := by
    rw [←image_comp]
    exact image_congr beD
  have yI (x : P2) (hx : x ∈ S₀) (y : P2) (hy : y ∈ a '' S₁)
      (hxy : f x = f y) : Nonempty (arZ e f (S₀ ∪ a '' S₁) R x y) := by
    obtain ⟨v,hv,rfl⟩ := hy
    have heq : f₀ x = f₁ v := (a4Y hx).symm.trans (hxy.trans (beD v hv))
    have hx₁ : f₀ x ∈ f₁ '' S₁ := ⟨v,hv,heq.symm⟩
    by_cases hxF : f₀ x ∈ frontier R
    · obtain ⟨C,hreg,cW⟩ := fq x hx hx₁ hxF
      obtain ⟨T,hxT,_,lV,fO,kJ,hRT,hFT⟩ :=
        acpt C hreg cW univ isOpen_univ (mem_univ _)
      apply acps hS₀
        (hS₁.image a.continuous) hdis hf bQT bK5 hx ⟨v,hv,rfl⟩ hxy T
        ((a4Y hx).symm ▸ hxT) lV
      · simpa only [dB8] using fO
      · simpa only [b58] using kJ
      · exact Or.inr ⟨hRT,hFT⟩
    · have hxR := (mem_interior_iff_notMem_frontier (hR₀ hx)).mpr hxF
      obtain ⟨C⟩ := hinterior x hx hx₁ hxR
      obtain ⟨T,hxT,hTR,lV,fO,kJ⟩ :=
        rzB C (interior R) isOpen_interior hxR
      apply rzC hS₀
        (hS₁.image a.continuous) hdis hf bQT bK5 hx ⟨v,hv,rfl⟩ hxy T
        ((a4Y hx).symm ▸ hxT) hTR lV
      · simpa only [dB8] using fO
      · simpa only [b58] using kJ
  intro x hx y hy hne heq
  rcases i2w bQT bK5 hx hy hne heq with h | h
  · exact yI x h.1 y h.2 heq
  · obtain ⟨C⟩ := yI y h.2 x h.1 heq.symm
    exact ⟨{C with
      labels := C.labels.elim (fun hh => Or.inr ⟨hh.2,hh.1⟩) (fun hh => Or.inl ⟨hh.2,hh.1⟩)
      point := heq.symm ▸ C.point}⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology Metric
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem acuC (A : V3 →ₗ[ℝ] ℝ) (hA : A ≠ 0) :
    ∃ L : V3 ≃ᴬ[ℝ] C3, L 0 = 0 ∧ ∀ z, (L z).2 = A z := by
  obtain ⟨q, _, hq⟩ := a3B.gWz
    (E := P2) A.toAffineMap hA (by simp) 0
  let L := q.symm.trans (ContinuousAffineEquiv.constVAdd ℝ C3 (-q.symm 0))
  refine ⟨L, ?_, ?_⟩
  · change -q.symm 0 + q.symm 0 = 0
    exact neg_add_cancel _
  · intro z
    change -(q.symm 0).2 + (q.symm z).2 = A z
    rw [hq, hq]
    simp
theorem j3.acuB
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R S T : Set X}
    (he : j3 e R) (hSR : S ⊆ R) (hTR : T ⊆ R)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (w : C3 → X)
    (hw : e5 e w
      ((Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r))
    (hwi : InjOn w ((Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r))
    (hwR : MapsTo w ((Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r) R)
    (chA : ∀ z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r,
      w z ∈ frontier R ↔ z.2 = 0)
    (hwS : ∀ z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r,
      w z ∈ S ↔ z.1.2 = 0)
    (hwT : ∀ z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r,
      w z ∈ T ↔ z.1.1 = 0) :
    ∃ C : aes e S T (w 0) true,
      (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0 := by
  let D := (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (0 : ℝ) r
  have h0 : (0 : C3) ∈ D := by
    exact ⟨⟨⟨neg_nonpos.mpr hd.le, hd.le⟩, ⟨neg_nonpos.mpr hd.le, hd.le⟩⟩,
      le_rfl, hr.le⟩
  obtain ⟨B, A, hB0, aQp, hA, hB, hBR, aCk⟩ :=
    he.gSf ((chA 0 h0).mpr rfl)
  obtain ⟨L, hL0, cow⟩ := acuC A hA
  have hpre := (hw.continuousOn 0 h0).preimage_mem_nhdsWithin (B.open_source.mem_nhds hB0)
  obtain ⟨eps, oQ, cQ⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let b := min d (min r (eps / 2))
  have hb : 0 < b := lt_min hd (lt_min hr (half_pos oQ))
  have hbd : b ≤ d := min_le_left _ _
  have hbr : b ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have d69 : b < eps := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self oQ)
  let U := Icc (-b) b ×ˢ Icc (-b) b
  have hsub : U ×ˢ Icc (0 : ℝ) b ⊆ D := by
    intro z hz
    exact ⟨⟨⟨(neg_le_neg hbd).trans hz.1.1.1, hz.1.1.2.trans hbd⟩,
      ⟨(neg_le_neg hbd).trans hz.1.2.1, hz.1.2.2.trans hbd⟩⟩,
      hz.2.1, hz.2.2.trans hbr⟩
  have hmap : MapsTo w (U ×ˢ Icc (0 : ℝ) b) B.source := by
    intro z hz
    apply cQ ⟨?_, hsub hz⟩
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, max_lt_iff]
    exact ⟨⟨((abs_le.mpr hz.1.1).trans_lt d69),
      ((abs_le.mpr hz.1.2).trans_lt d69)⟩,
      (abs_le.mpr ⟨(neg_nonpos.mpr hb.le).trans hz.2.1, hz.2.2⟩).trans_lt d69⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    (aa2 (show -b < b by linarith)).prod
      (aa2 (show -b < b by linarith))
  obtain ⟨K, hK, hKs⟩ := J.bJ0 hJ hb
  have hKU : K.space = U ×ˢ Icc (0 : ℝ) b := by rw [hKs, hJs]
  let f : C3 → C3 := L ∘ B ∘ w
  have hf : fF f (U ×ˢ Icc (0 : ℝ) b) := by
    rw [← hKU]
    exact (hw.gVk B hB K hK
      (hKU.subset.trans hsub) (fun _ hz => hmap (hKU.subset hz))).postcomp L.toContinuousAffineMap
  have aeh (z : C3) : f z = L (B (w z)) := rfl
  have hfinv (z : C3) (hz : z ∈ U ×ˢ Icc (0 : ℝ) b) :
      B.symm (L.symm (f z)) = w z := by rw [aeh, L.symm_apply_apply, B.left_inv (hmap hz)]
  have eLy : (0 : P2) ∈ interior U := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨neg_neg_of_pos hb, hb⟩, ⟨neg_neg_of_pos hb, hb⟩⟩
  have lYv (z : V3) (hz : z ∈ B.target) : B.symm z ∈ R ↔ 0 ≤ (L z).2 := by
    simpa only [cow, B.right_inv hz] using hBR _ (B.map_target hz)
  apply acuD B hB L hL0 hB0 aQp hSR hTR
    lYv hb eLy f hf
  · intro z hz v hv heq
    exact hwi (hsub hz) (hsub hv) (B.injOn (hmap hz) (hmap hv) (L.injective heq))
  · rw [aeh, aQp, hL0]
  · intro z hz
    rw [aeh, cow]
    exact (hBR _ (hmap hz)).mp (hwR (hsub hz))
  · intro z hz
    rw [aeh, cow, ← aCk _ (hmap hz)]
    exact chA _ (hsub hz)
  · intro z hz
    rw [hfinv z hz]
    exact hwS _ (hsub hz)
  · intro z hz
    rw [hfinv z hz]
    exact hwT _ (hsub hz)
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem acsm
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Source K : SimplicialComplex ℝ V2) (axH : Source.faces.Finite) (hK : K.faces.Finite)
    (hKs : K.space = m9 8 1)
    {f g : V2 → X} (hf : e5 e f Source.space)
    (hg : e5 e g K.space) (hfi : InjOn f Source.space) (hgi : InjOn g K.space)
    (mark : Set X) (hmark : IsClosed mark)
    (kZ : ∀ x ∈ K.space, g x ∈ mark → x ∈ frontier (m9 8 1))
    (fq : ∀ x ∈ frontier (m9 8 1), g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' K.space) (g x) true))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (R L : SimplicialComplex ℝ V2),
      0 < c ∧ c < δ ∧ R.faces.Finite ∧ R.aqi K ∧
      R.space = m9 8 1 ∧ L ≤ R ∧ L.faces.Finite ∧
      L.space = m9 8 1 ∩ {x | bVk x ≤ c} ∧
      frontier (m9 8 1) ⊆ L.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      {x | x ∈ m9 8 1 ∧ g x ∈ f '' Source.space ∧ bVk x = c}.Finite ∧
      (∀ p ∈ R.vertices, ∃ B : Qa X V3,
        MapsTo g (R.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (R.jZ p).n9 (B ∘ g)) ∧
      ∀ s ∈ R.faces, s ∉ L.faces →
        ∃ (B : Qa X V3) (A : V2 →ᴬ[ℝ] V3),
          (∀ i, (e i).symm.trans B ∈ jz V3) ∧
          Disjoint B.source mark ∧ MapsTo g (convexHull ℝ (s : Set V2)) B.source ∧
          EqOn (B ∘ g) A (convexHull ℝ (s : Set V2)) := by
  obtain ⟨c, R₀, M, _, hc, hcδ, hR₀, ksc, gOY, _, hM, hMs, fx5,
      _, _, _, _, _, hfinite, _⟩ :=
    acsn he Source K axH hK hKs
      hf hg hfi hgi fq hδ
  have hgR : e5 e g R₀.space := ksc.aaN.symm ▸ hg
  have hgiR : InjOn g R₀.space := ksc.aaN.symm ▸ hgi
  have acsp : M.space = R₀.space ∩ {x | bVk x ≤ c} := by
    rw [gOY]
    exact hMs
  obtain ⟨R, L, hR, d2T, hLR, hLs, kL, ac6, q7⟩ :=
    acsq he R₀ M hR₀ hM hgR hgiR mark hmark
      i2G hc acsp (by
        intro x hx cD9
        apply (gei (gOY.subset hx)).mpr
        exact kZ x (ksc.aaN.subset hx) cD9)
  refine ⟨c, R, L, hc, hcδ, hR, d2T.trans ksc, d2T.aaN.trans gOY,
    hLR, hR.subset hLR, hLs.trans hMs, fx5.trans hLs.symm.subset,
    kL, hfinite, ?_, q7⟩
  exact ac6
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
private theorem rxK
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (H J : Qa X C3)
    (hH : ∀ i, k7 (H.symm.trans (e i))
      (H.symm.trans (e i)).source)
    (hJ : ∀ i, k7 ((e i).symm.trans J)
      ((e i).symm.trans J).source) :
    k7 (H.symm.trans J) (H.symm.trans J).source := by
  apply k7.locality
  intro z hz
  obtain ⟨i, hi⟩ := hcover (H.symm z)
  let T := (H.symm.trans (e i)).trans ((e i).symm.trans J)
  have hzT : z ∈ T.source := by
    refine ⟨⟨hz.1, hi⟩, (e i).map_source hi, ?_⟩
    change (e i).symm (e i (H.symm z)) ∈ J.source
    rw [(e i).left_inv hi]
    exact hz.2
  have hT := (hJ i).comp (hH i)
  have hlocal : k7 (H.symm.trans J) T.source := by
    apply hT.congr
    intro y hy
    change J ((e i).symm (e i (H.symm y))) = J (H.symm y)
    have hyi : H.symm y ∈ (e i).source := hy.1.2
    rw [(e i).left_inv hyi]
  exact ⟨T.source, hzT, hlocal.mono
    ((H.symm.trans J).open_source.inter T.open_source) inter_subset_right⟩
theorem ackG
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    (j : V2 → X) (hj : e5 e j K.space)
    (hi : IsEmbedding (fun z : K.space => j z)) :
    ∃ A : amA.bBp P2 (j '' interior K.space)
        (j '' interior K.space),
      A.indexAt = id ∧
      (∀ x, A.chart x x = 0) ∧
      (∀ i x, k7 ((e i).symm.trans (A.chart x))
          ((e i).symm.trans (A.chart x)).source ∧
        k7 ((A.chart x).symm.trans (e i))
          ((A.chart x).symm.trans (e i)).source) ∧
      ∀ x y, A.transition x y ∈ jz C3 := by
  classical
  let S := j '' interior K.space
  have eZc : InjOn j K.space := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw)
  have cW : frontier K.space ⊆ K.space :=
    (K.adC hK).isClosed.frontier_subset
  have hclosed : IsClosed (j '' frontier K.space) :=
    ((K.adC hK).of_isClosed_subset isClosed_frontier cW).image_of_continuousOn
      (hj.continuousOn.mono cW) |>.isClosed
  have lC (x : S) : ∃ H : Qa X C3,
      (x : X) ∈ H.source ∧ H x = 0 ∧
      (∀ y ∈ H.source, y ∈ S ↔ (H y).2 = 0) ∧
      ∀ i, k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
    obtain ⟨z, hz, hzx⟩ := x.property
    obtain ⟨i, hxi⟩ := hcover x
    have gQP : j z ∈ (j '' frontier K.space)ᶜ := by
      rintro ⟨w, hw, hwz⟩
      have heq := eZc (cW hw) (interior_subset hz) hwz
      exact (heq ▸ hw).2 hz
    obtain ⟨H, hxH, hHs, _, hHx, hHS, hH⟩ :=
      m9H K hK hj hi (e i) (fun k => he k i)
        ⟨z, interior_subset hz⟩ hz (hzx.symm ▸ hxi) hclosed.isOpen_compl gQP
    refine ⟨H, hzx ▸ hxH, hzx ▸ hHx, ?_, hH⟩
    intro y hy
    refine Iff.trans ?_ (hHS y hy)
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_image_of_mem j (interior_subset hw)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      by_contra hn
      exact (hHs hy).1 ⟨w, ⟨subset_closure hw, hn⟩, rfl⟩
  choose H hxH hHx hHS hH using lC
  let A : amA.bBp P2 S S :=
    { chart := H
      pair := hHS
      indexAt := id
      mem_source_at := hxH }
  refine ⟨A, rfl, hHx, fun i x => hH x i, ?_⟩
  intro x y
  exact ⟨rxK e hcover (H x) (H y) (fun i => (hH x i).2)
      (fun i => (hH y i).1),
    rxK e hcover (H y) (H x) (fun i => (hH y i).2)
      (fun i => (hH x i).1)⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli.b8i
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/8 : ℝ)) (1/8)
local notation "Ann" => m9 (2 : ℝ) (1/8)
theorem acmy
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (f : Fin 8 → P2 → X) (g : P2 → X)
    (hg : e5 e g Ann)
    (hgi : Topology.IsEmbedding (fun x : Ann => g x))
    (p8 : ∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val+1) → ∀ u : J,
      g (aen 2 (by norm_num) ((s : AddCircle (4*(2 : ℝ))),u)) =
        f i (s-i.val,4*(u : ℝ)+1/2)) :
    ∃ b : V2 × ℝ → X, e5 e b (Rim ×ˢ I) ∧
      InjOn b (Rim ×ˢ I) ∧ b '' (Rim ×ˢ I) = g '' Ann ∧
      (∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val+1) → ∀ t ∈ I,
        b (afP.av8 ((s : ℝ) : Qk (4*(2 : ℝ))),t) = f i (s-i.val,t)) ∧
      ∀ t ∈ I, b '' (Rim ×ˢ {t}) = ⋃ i, f i '' (I ×ˢ {t}) := by
  let : Fact (0 < 4*(2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨C,hC,acmz⟩ := ryq
  obtain ⟨v,hv,atL⟩ := hC.symm
  have aBr : MapsTo v (Rim ×ˢ I) Ann := by
    intro p hp
    rw [← atL ⟨p,hp⟩]
    exact (C.symm ⟨p,hp⟩).property
  have hvi : InjOn v (Rim ×ˢ I) := by
    intro p hp q hq h
    exact congrArg Subtype.val (C.symm.injective (Subtype.ext
      ((atL ⟨p,hp⟩).trans (h.trans (atL ⟨q,hq⟩).symm))))
  have bJC : v '' (Rim ×ˢ I) = Ann := by
    apply Subset.antisymm (image_subset_iff.mpr aBr)
    intro x hx
    refine ⟨C ⟨x,hx⟩,(C ⟨x,hx⟩).property,?_⟩
    exact (atL (C ⟨x,hx⟩)).symm.trans (congrArg Subtype.val (C.symm_apply_apply ⟨x,hx⟩))
  have acmA : InjOn g Ann := fun x hx y hy h => congrArg Subtype.val
    (hgi.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  let b := g ∘ v
  have hb : e5 e b (Rim ×ˢ I) := by
    obtain ⟨K,hK,hKs,_⟩ := hv
    exact hKs ▸ hg.afH K hK
      ⟨K,hK,rfl,by assumption⟩ (fun p hp => aBr (hKs.subset hp))
  have dj3 (i : Fin 8) (s : ℝ) (hs : s ∈ Icc (i.val : ℝ) (i.val+1))
      (t : ℝ) (ht : t ∈ I) :
      b (afP.av8 ((s : ℝ) : Qk (4*(2 : ℝ))),t) = f i (s-i.val,t) := by
    let u : J := ⟨(t-1/2)/4,by constructor <;> linarith [ht.1,ht.2]⟩
    let q : Qk (4*(2 : ℝ)) × J := (s,u)
    let x : Ann := ⟨aen 2 (by norm_num) (q.1,q.2),
      _root_.dO.ax1 (by norm_num) (by norm_num) q.1 u⟩
    have htime : 4*(u : ℝ)+1/2=t := by dsimp [u]; ring
    have hx : (C x : V2 × ℝ) = ((afP.av8 ((s : ℝ) : Qk (4*(2 : ℝ))) : V2),t) := by
      simpa only [q,htime] using acmz q x rfl
    have hvx : v (afP.av8 ((s : ℝ) : Qk (4*(2 : ℝ))),t) = x := by
      rw [← hx,← atL,C.symm_apply_apply]
    change g (v _) = _
    rw [hvx]
    exact (p8 i s hs u).trans (by rw [htime])
  refine ⟨b,hb,acmA.comp hvi aBr,?_,dj3,?_⟩
  · change (g ∘ v) '' _ = _
    rw [image_comp,bJC]
  · intro t ht
    ext y
    constructor
    · rintro ⟨⟨z,v⟩,⟨hz,hvt⟩,rfl⟩
      have hv' : v=t := hvt
      subst v
      obtain ⟨θ,hθ⟩ := afP.av8.surjective ⟨z,hz⟩
      let s := AddCircle.equivIco (4*(2 : ℝ)) 0 θ
      have hs : (s : ℝ) ∈ Icc (0 : ℝ) 8 := by
        exact ⟨s.property.1,by
          have j4 := s.property.2.le
          norm_num only [show (4 : ℝ) * 2 = 8 by norm_num] at j4 ⊢
          exact j4⟩
      have hsθ : ((s : ℝ) : Qk (4*(2 : ℝ))) = θ := AddCircle.coe_equivIco
      have aPN : ((s : ℝ),t) ∈ Icc (0 : ℝ) 8 ×ˢ I := ⟨hs,ht⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cFi.gd3.symm.subset aPN)
      refine mem_iUnion.mpr ⟨i,((s : ℝ)-i.val,t),⟨⟨by linarith [hi.1.1],by linarith [hi.1.2]⟩,rfl⟩,?_⟩
      rw [← dj3 i s hi.1 t ht,hsθ,hθ]
    · intro hy
      obtain ⟨i,p,⟨hp,hpt⟩,rfl⟩ := mem_iUnion.mp hy
      have eB2 : p.2=t := hpt
      refine ⟨(afP.av8 (((p.1+i.val : ℝ)) : Qk (4*(2 : ℝ))),t),
        ⟨(afP.av8 _).property,rfl⟩,?_⟩
      rw [dj3 i (p.1+i.val) ⟨by linarith [hp.1],by linarith [hp.2]⟩ t ht,add_sub_cancel_right]
      exact congrArg (f i) (Prod.ext rfl eB2.symm)
end PoincareMT.aY.dO.Annuli.b8i
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
def aWM (a b : ℝ) : Set E :=
  (Q ×ˢ Icc a b) ∪ (D ×ˢ ({a, b} : Set ℝ))
theorem iXO {a b : ℝ} (hab : a < b) :
    c8 E (D ×ˢ Icc a b) (aWM a b) :=
  (arl (ι := Fin 2)).prod (aa2 hab)
theorem acio {a b : ℝ} (hab : a ≤ b) :
    frontier (D ×ˢ Icc a b) = aWM a b := by
  rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
    frontier_closedBall _ one_ne_zero, frontier_Icc hab, union_comm]
  rfl
theorem fuG {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = aWM a b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
    iXO hab
  have hne : (interior (D ×ˢ Icc a b)).Nonempty := by
    refine ⟨(0, (a + b) / 2), ?_⟩
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by linarith, by linarith⟩
  refine ⟨K.aVZ (D ×ˢ Icc a b),
    K.a8i _ hK, ?_⟩
  rw [K.a8j (isClosed_closedBall.prod isClosed_Icc)
    ((convex_closedBall _ _).prod (convex_Icc a b)) hne hKS,
    acio hab.le]
theorem fuF (t : ℝ) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = D ×ˢ ({t} : Set ℝ) := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  let A : V2 →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 t)
  have hA : J.n9 A := J.wY A
  have hi : InjOn A J.space := by
    intro x _ y _ heq
    exact congrArg (fun z : E => z.1) heq
  refine ⟨hA.afc hi, hA.apx hi hJ, ?_⟩
  rw [hA.akX hi, hJD]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · intro hz
    exact ⟨z.1, hz.1, Prod.ext rfl (show t = z.2 from hz.2.symm)⟩
theorem a2d {ι : Type*} [Fintype ι] :
    ∃ K : SimplicialComplex ℝ (ι → ℝ),
      K.faces.Finite ∧ K.space = sphere (0 : ι → ℝ) 1 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := ι)
  refine ⟨K.aVZ (closedBall (0 : ι → ℝ) 1),
    K.a8i _ hK, ?_⟩
  rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
    frontier_closedBall _ one_ne_zero]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
def rwI : D ≃ₜ (D ×ˢ ({0} : Set ℝ)) where
  toFun z := ⟨((z : V2), 0), z.property, rfl⟩
  invFun z := ⟨(z : E).1, z.property.1⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    have ht : (z : E).2 = 0 := z.property.2
    exact Prod.ext rfl ht.symm
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
theorem achY : rwI.f8 := by
  let a : V2 →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 (0 : ℝ))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  exact ⟨a, ⟨K, hK, hKD, K.wY a⟩, fun _ => rfl⟩
noncomputable def rwJ :
    afP.bRe (D ×ˢ I) rwI := by
  classical
  let f : E →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  let K := Classical.choose gYT
  have hK := (Classical.choose_spec gYT).1
  have hKS := (Classical.choose_spec gYT).2
  refine {
    map := f
    afd := ⟨K, hK, hKS, K.wY f⟩
    injective := ?_
    inside := ?_
    proper := ?_
    central := ?_ }
  · intro x _ y _ hxy
    have fO := congrArg (fun z : E => z.1) hxy
    change x.1 = y.1 at fO
    have kJ : (1 / 2 : ℝ) * x.2 = (1 / 2 : ℝ) * y.2 :=
      congrArg (fun z : E => z.2) hxy
    exact Prod.ext fO (by linarith)
  · intro x hx
    refine ⟨hx.1, ?_⟩
    change -1 ≤ (1 / 2 : ℝ) * x.2 ∧ (1 / 2 : ℝ) * x.2 ≤ 1
    constructor <;> linarith [hx.2.1, hx.2.2]
  · intro x hx
    rw [gdQ]
    change ((x.1 ∈ Q ∧ -1 ≤ (1 / 2 : ℝ) * x.2 ∧ (1 / 2 : ℝ) * x.2 ≤ 1) ∨
      (x.1 ∈ D ∧ ((1 / 2 : ℝ) * x.2 = -1 ∨ (1 / 2 : ℝ) * x.2 = 1))) ↔ x.1 ∈ Q
    constructor
    · rintro (h | h)
      · exact h.1
      · rcases h.2 with h | h <;> linarith [hx.2.1, hx.2.2]
    · intro h
      exact Or.inl ⟨h, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · intro x
    change ((x : V2), (1 / 2 : ℝ) * 0) = ((x : V2), 0)
    rw [mul_zero]
theorem rwK (z : E) :
    rwJ.map z = (z.1, (1 / 2 : ℝ) * z.2) := rfl
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem acif {A : Set E}
    (hA : A ⊆ Q ×ˢ Ioo (-1 : ℝ) 1)
    (hopen : IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹' A)) :
    IsOpen ((Subtype.val : frontier (D ×ˢ I) → E) ⁻¹' A) := by
  let f : Q × ℝ → E := fun z => ((z.1 : V2), z.2)
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.prodMap (Homeomorph.refl ℝ).isEmbedding
  obtain ⟨O, hO, hOp⟩ := hf.isInducing.isOpen_iff.mp hopen
  have hiff (z : E) (hz : z.1 ∈ Q) : z ∈ O ↔ z ∈ A := by
    have h := Set.ext_iff.mp hOp (⟨z.1, hz⟩, z.2)
    exact h
  have heq : (Subtype.val : frontier (D ×ˢ I) → E) ⁻¹' A =
      (Subtype.val : frontier (D ×ˢ I) → E) ⁻¹' O ∩
        (fun z : frontier (D ×ˢ I) => (z : E).2) ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext z
    constructor
    · intro hz
      exact ⟨(hiff z (hA hz).1).mpr hz, (hA hz).2⟩
    · rintro ⟨hzO, hzt⟩
      have hzQ : (z : E).1 ∈ Q := by
        have cW := gdQ.subset z.property
        rcases cW with h | h
        · exact h.1
        · have ht : (z : E).2 = -1 ∨ (z : E).2 = 1 := h.2
          rcases ht with h | h <;> linarith [hzt.1, hzt.2]
      exact (hiff z hzQ).mp hzO
  rw [heq]
  exact (hO.preimage continuous_subtype_val).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.arQ
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {N F : Set X}
def kqu (M : arQ e N F) {anW : Set X} (h : F = anW) :
    arQ e N anW := h ▸ M
@[simp] theorem acaJ (M : arQ e N F)
    {anW : Set X} (h : F = anW) :
    (M.kqu h).complexity = M.complexity := by cases h; rfl
@[simp] theorem acaK (M : arQ e N F)
    {anW : Set X} (h : F = anW) :
    (M.kqu h).count = M.count := by cases h; rfl
def retain (M : arQ e N F) {m : ℕ}
    (keep : Fin m ↪ Fin M.count) (hm : 0 < m) :
    arQ e N (⋃ i, M.components (keep i)) where
  vertices := M.vertices
  coordinates := M.coordinates
  complex := M.complex
  map := M.map
  count := m
  pick := keep.trans M.pick
  components := fun i => M.components (keep i)
  residual := fun i => M.residual (keep i)
  i0v := M.i0v
  cwB := M.cwB
  c4K := M.c4K
  finite := M.finite
  dimension := M.dimension
  pl := M.pl
  injective := M.injective
  inverse := M.inverse
  positive := hm
  images := fun i => M.images (keep i)
  cover := rfl
  disjoint := fun i j hij => M.disjoint (fun h => hij (keep.injective h))
  component := by
    intro i
    have hi : M.components (keep i) ⊆ ⋃ j, M.components (keep j) :=
      subset_iUnion (fun j : Fin m => M.components (keep j)) i
    have hsub : (⋃ j, M.components (keep j)) ⊆ F := by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact (M.component (keep j)).2.2.1 hj
    refine ⟨(M.component (keep i)).1, (M.component (keep i)).2.1, hi, ?_⟩
    intro x hx
    apply Subset.antisymm
    · exact ((connectedComponentIn_mono x hsub).trans
        ((M.component (keep i)).2.2.2 x hx).subset)
    · exact (M.component (keep i)).2.1.isPreconnected.subset_connectedComponentIn hx hi
  euler := fun i => M.euler (keep i)
  kpL := fun i => M.kpL (keep i)
theorem acaL (M : arQ e N F) {m : ℕ}
    (keep : Fin m ↪ Fin M.count) (hm : 0 < m) :
    (M.retain keep hm).complexity ≤ M.complexity := by
  classical
  change (∑ i : Fin m, (M.residual (keep i) - 1)) ≤
    ∑ i : Fin M.count, (M.residual i - 1)
  calc
    (∑ i : Fin m, (M.residual (keep i) - 1)) =
        ∑ i ∈ Finset.univ.map keep, (M.residual i - 1) := by rw [Finset.sum_map]
    _ ≤ ∑ i : Fin M.count, (M.residual i - 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem acaM (M : arQ e N F)
    (J : Finset (Fin M.count)) (hJ : J.Nonempty) :
    ∃ cde : arQ e N (⋃ j ∈ J, M.components j),
      cde.count = J.card ∧ cde.complexity ≤ M.complexity := by
  classical
  let keep : Fin J.card ↪ Fin M.count :=
    ⟨fun j => J.equivFin.symm j,
      fun j k h => J.equivFin.symm.injective (Subtype.ext h)⟩
  have aas : (⋃ j, M.components (keep j)) = ⋃ j ∈ J, M.components j := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨keep j, mem_iUnion.mpr ⟨(J.equivFin.symm j).property, hj⟩⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjJ, hxj⟩ := mem_iUnion.mp hj
      refine mem_iUnion.mpr ⟨J.equivFin ⟨j, hjJ⟩, ?_⟩
      have hp : keep (J.equivFin ⟨j, hjJ⟩) = j :=
        congrArg Subtype.val (J.equivFin.symm_apply_apply ⟨j, hjJ⟩)
      exact hp.symm ▸ hxj
  have hm : 0 < J.card := Finset.card_pos.mpr hJ
  let cde := M.retain keep hm
  have hcount : cde.count = J.card := rfl
  have gbf : cde.complexity ≤ M.complexity := M.acaL keep hm
  exact aas ▸ ⟨cde, hcount, gbf⟩
end PoincareMT.aY.arQ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
structure gYh
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3)
    (N F : Set X) where
  model : arQ e N F
  component : Fin model.count
  residual : model.residual component = 2
namespace gYh
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {N F : Set X}
  (C : gYh e N F)
noncomputable def surface : Set X := C.model.components C.component
end gYh
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry wZ
namespace AddCircle
end AddCircle
namespace PoincareMT.aY.dO
open _root_.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
private theorem accU :
    ∃ H : Circle ≃ₜ frontier (aeD 8 (-1)),
      ∀ z, (H z : P2) = (ab3 false z : P2) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let f : Circle → frontier (aeD 8 (-1)) := fun z =>
    ⟨ab3 false z, (bey _ _ _).mpr
      (bcZ false z)⟩
  have hf : Qi f :=
    (continuous_subtype_val.comp (b3t false)).subtype_mk _
  have hfi : Function.Injective f := by
    intro z w h
    exact fvv false
      (Subtype.ext (congrArg (fun x : frontier (aeD 8 (-1)) => (x : P2)) h))
  have hfs : Function.Surjective f := by
    intro x
    have hd : depth 8 (x : P2) = -1 :=
      (bey _ _ _).mp x.property
    have hx : (x : P2) ∈ Ann := arO.mpr
      ⟨hd.ge, by linarith⟩
    obtain ⟨z, hz⟩ := (beC false).symm.subset
      (show depth 8 ((⟨x, hx⟩ : Ann) : P2) = -1 from hd)
    exact ⟨z, Subtype.ext (congrArg (fun x : Ann => (x : P2)) hz)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hf, fun _ => rfl⟩
theorem accN
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (fq : ∀ p ∈ P.boundary ℝ, -1 < depth 8 p ∧ depth 8 p < 1)
    (gamma : C(Q2, Ann))
    (kN : ∀ x, (gamma x : P2) ∈ P.boundary ℝ)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1)
    (j : C(Circle, Ann)) (hji : Function.Injective j)
    (hj : range (fun z => (j z : P2)) = P.boundary ℝ) :
    ∃ q : Circle ≃ₜ Circle,
      Nonempty (j.Homotopy
        ⟨fun z => ab3 false (q z),
          (b3t false).comp q.continuous⟩) := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨aZe, _⟩ := kit P hP hi
    fq gamma kN anv
  obtain ⟨outer, inner, _, _, hoo, hoi, _, _, hcover, _⟩ :=
    Annuli.iSG P hP hi
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) * 1 < 8)
      fq aZe
  have hout : aeD 8 (-1) \ P.inside ⊆ Ann := by
    intro x hx
    rw [← hcover]
    exact Or.inl hx
  obtain ⟨H0, hH0⟩ := accU
  let jp : Circle → P.boundary ℝ := fun z => ⟨j z, hj ▸ mem_range_self z⟩
  have hjpc : Qi jp := (continuous_subtype_val.comp j.continuous).subtype_mk _
  have hjpi : Function.Injective jp := by
    intro z w h
    exact hji (Subtype.ext (congrArg (fun x : P.boundary ℝ => (x : P2)) h))
  have hjps : Function.Surjective jp := by
    intro x
    obtain ⟨z, hz⟩ := hj.symm.subset x.property
    exact ⟨z, Subtype.ext hz⟩
  let H1 : Circle ≃ₜ P.boundary ℝ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective jp ⟨hjpi, hjps⟩) hjpc
  let B : Bool → Set P2 := fun b => if b then P.boundary ℝ
    else frontier (aeD 8 (-1))
  let H : ∀ b, Circle ≃ₜ B b := fun b => by cases b; exact H0; exact H1
  have hB : ∀ b, B b ⊆ aeD 8 (-1) \ P.inside := by
    intro b x hx
    cases b
    · change x ∈ frontier (aeD 8 (-1)) at hx
      have hd := (bey _ _ _).mp hx
      refine ⟨(a0d _ _ _).mpr hd.ge, ?_⟩
      intro hp
      have hs := (Annuli.dX3 P hP hi fq).2.1
        (subset_closure hp)
      have hh := (bgn _ _ _).mp hs
      linarith
    · change x ∈ P.boundary ℝ at hx
      have hc : x ∈ closure P.inside := by
        rw [← P.aDc hP hi] at hx
        exact frontier_subset_closure hx
      refine ⟨interior_subset
        ((Annuli.dX3 P hP hi fq).2.1 hc), ?_⟩
      rw [← P.aDc hP hi, frontier,
        (P.aP6 hP hi).interior_eq] at hx
      exact hx.2
  have hmark : ∀ b (z : Ann),
      depth 8 (z : P2) = (if b then 1 else -1) ↔ (outer z : P2) ∈ B b := by
    intro b z
    cases b
    · exact (hoo z).trans (bey _ _ _).symm
    · exact hoi z
  obtain ⟨q, hq⟩ := kiT outer B hB H hmark
  let r : Circle ≃ₜ Circle := (q true).trans (q false).symm
  let rim : C(Circle, Ann) := ⟨fun z => ab3 false (r z),
    (b3t false).comp r.continuous⟩
  have hhom : Nonempty (rim.Homotopy j) := by
    refine ⟨{
    toFun := fun z => ⟨outer (bYZ (z.1, q true z.2)),
      hout (outer _).property⟩
    continuous_toFun := (continuous_subtype_val.comp (outer.continuous.comp
      (bYZ.continuous.comp
        (continuous_fst.prodMk ((q true).continuous.comp continuous_snd))))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    }⟩
    · intro z
      apply Subtype.ext
      dsimp only
      rw [gUA]
      have hr : q false (r z) = q true z := (q false).apply_symm_apply _
      rw [← hr, hq false]
      exact hH0 (r z)
    · intro z
      apply Subtype.ext
      dsimp only
      rw [gUB, hq true]
      rfl
  exact ⟨r, ⟨hhom.some.symm⟩⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "Circle" => AddCircle (4 * (8 : ℝ))
private instance : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
theorem acfk
    (g : (I × Circle) ≃ₜ (I × Circle))
    (hzero : ∀ z, g (0, z) = (0, z))
    (hone : ∀ z, g (1, z) = (1, z))
    (j8 : ∀ t, g (t, 0) = (t, 0)) :
    ∃ L : C(I × Circle, ℝ),
      (∀ x, (L x : Circle) = (g x).2 - x.2) ∧
      (∀ z, L (0, z) = 0) ∧ (∀ z, L (1, z) = 0) ∧
      (∀ t, L (t, 0) = 0) ∧
      ∀ (t : I) (s : ℝ), s ∈ Icc 0 32 →
        s + L (t, (s : Circle)) ∈ Icc 0 32 := by
  let error : C(I × Circle, Circle) := ⟨fun x => (g x).2 - x.2, by fun_prop⟩
  let z : C(Circle, ℝ) := ContinuousMap.const Circle 0
  have he0 (a : Circle) : error (0, a) = (z a : Circle) := by
    change (g (0, a)).2 - a = 0
    rw [hzero]
    simp
  let cov := AddCircle.isCoveringMap_coe (4 * (8 : ℝ))
  let L := cov.liftHomotopy error z he0
  have hlift (x : I × Circle) : (L x : Circle) = (g x).2 - x.2 :=
    congrFun (cov.liftHomotopy_lifts error z he0) x
  have hL0 (a : Circle) : L (0, a) = 0 := cov.liftHomotopy_zero error z he0 a
  have hLc (t : I) : L (t, 0) = 0 := by
    rw [cov.const_of_comp (g := fun t : I => L (t, 0)) (by fun_prop)
      (fun t u => by rw [hlift, hlift, j8, j8]) t 0, hL0]
  have hL1 (a : Circle) : L (1, a) = 0 := by
    rw [cov.const_of_comp (g := fun a : Circle => L (1, a)) (by fun_prop)
      (fun a b => by rw [hlift, hlift, hone, hone]; simp) a 0, hLc]
  have p8 : ((32 : ℝ) : Circle) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨1, by norm_num⟩
  have hnonzero (s : ℝ) (hs : s ∈ Ioo 0 32) : (s : Circle) ≠ 0 := by
    intro hz
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := 4 * (8 : ℝ)) (show s ∈ Ico 0 (4 * (8 : ℝ)) by
        constructor <;> linarith [hs.1, hs.2])).mp hz
    linarith [hs.1]
  have kO (s : ℝ) (hs : s ∈ Ioo 0 32) (t : I) :
      s + L (t, (s : Circle)) ≠ 0 ∧ s + L (t, (s : Circle)) ≠ 32 := by
    have hgc : (g (t, (s : Circle))).2 ≠ 0 := by
      intro h
      have he : g (t, (s : Circle)) = g ((g (t, (s : Circle))).1, 0) := by
        rw [j8]
        exact Prod.ext rfl h
      exact hnonzero s hs (congrArg Prod.snd (g.injective he))
    have hval : ((s + L (t, (s : Circle)) : ℝ) : Circle) =
        (g (t, (s : Circle))).2 := by
      rw [AddCircle.coe_add, hlift]
      abel
    constructor
    · intro h
      exact hgc (hval.symm.trans (by rw [h]; rfl))
    · intro h
      exact hgc (hval.symm.trans (by rw [h]; exact p8))
  refine ⟨L, hlift, hL0, hL1, hLc, ?_⟩
  intro t s hs
  by_cases h0 : s = 0
  · subst s
    simp [hLc]
  by_cases h32 : s = 32
  · subst s
    simp [p8, hLc]
  have hs' : s ∈ Ioo 0 32 := ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),
    lt_of_le_of_ne hs.2 h32⟩
  let f : I → ℝ := fun u => s + L (u, (s : Circle))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = s := by simp [f, hL0]
  constructor
  · by_contra hn
    have hn' : f t < 0 := lt_of_not_ge hn
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from bot_le)
      hf.continuousOn (show (0 : ℝ) ∈ Icc (f t) (f 0) by rw [hf0]; exact ⟨hn'.le, hs.1⟩)
    exact (kO s hs' u).1 hu
  · by_contra hn
    have hn' : 32 < f t := lt_of_not_ge hn
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (show (0 : I) ≤ t from bot_le)
      hf.continuousOn (show (32 : ℝ) ∈ Icc (f 0) (f t) by rw [hf0]; exact ⟨hs.2, hn'.le⟩)
    exact (kO s hs' u).2 hu
private theorem rvJ
    (g : (I × Circle) ≃ₜ (I × Circle))
    (hzero : ∀ z, g (0, z) = (0, z))
    (hone : ∀ z, g (1, z) = (1, z))
    (j8 : ∀ t, g (t, 0) = (t, 0)) :
    ∃ f : C(I × I, I × I),
      (∀ x, ((f x).1, ((32 * ((f x).2 : ℝ) : ℝ) : Circle)) =
        g (x.1, ((32 * (x.2 : ℝ) : ℝ) : Circle))) ∧
      ∀ x, x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1 → f x = x := by
  obtain ⟨L, hL, hL0, hL1, hLc, hbound⟩ :=
    acfk g hzero hone j8
  let a (x : I × I) : ℝ := 32 * (x.2 : ℝ) + L (x.1, ((32 * (x.2 : ℝ) : ℝ) : Circle))
  have ha (x : I × I) : a x ∈ Icc 0 32 :=
    hbound x.1 _ ⟨by linarith [x.2.property.1], by linarith [x.2.property.2]⟩
  let f : C(I × I, I × I) :=
    ⟨fun x => ((g (x.1, ((32 * (x.2 : ℝ) : ℝ) : Circle))).1,
      ⟨a x / 32, by constructor <;> linarith [ (ha x).1, (ha x).2]⟩), by
        dsimp [a]
        fun_prop⟩
  have p8 : ((32 : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨1, by norm_num⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · rfl
    · change ((32 * (a x / 32) : ℝ) : Circle) = _
      rw [show 32 * (a x / 32) = a x by ring]
      dsimp [a]
      rw [hL]
      abel
  · rintro ⟨t, s⟩ (ht | ht | hs | hs)
    · change t = 0 at ht
      subst t
      apply Prod.ext
      · exact congrArg (fun y : I × Circle => y.1) (hzero _)
      · apply Subtype.ext
        change (32 * (s : ℝ) + L (0, ((32 * (s : ℝ) : ℝ) : Circle))) / 32 = s
        rw [hL0]
        ring
    · change t = 1 at ht
      subst t
      apply Prod.ext
      · exact congrArg (fun y : I × Circle => y.1) (hone _)
      · apply Subtype.ext
        change (32 * (s : ℝ) + L (1, ((32 * (s : ℝ) : ℝ) : Circle))) / 32 = s
        rw [hL1]
        ring
    · change s = 0 at hs
      subst s
      apply Prod.ext
      · change (g (t, ((32 * (0 : ℝ) : ℝ) : Circle))).1 = t
        simpa using congrArg Prod.fst (j8 t)
      · apply Subtype.ext
        change (32 * (0 : ℝ) + L (t, ((32 * (0 : ℝ) : ℝ) : Circle))) / 32 = 0
        simp [hLc]
    · change s = 1 at hs
      subst s
      apply Prod.ext
      · change (g (t, ((32 * (1 : ℝ) : ℝ) : Circle))).1 = t
        simpa [p8] using congrArg Prod.fst (j8 t)
      · apply Subtype.ext
        change (32 * (1 : ℝ) + L (t, ((32 * (1 : ℝ) : ℝ) : Circle))) / 32 = 1
        simp [p8, hLc]
theorem aceX
    (g : (I × Circle) ≃ₜ (I × Circle))
    (hzero : ∀ z, g (0, z) = (0, z))
    (hone : ∀ z, g (1, z) = (1, z))
    (j8 : ∀ t, g (t, 0) = (t, 0)) :
    ∃ f : (I × I) ≃ₜ (I × I),
      (∀ x, ((f x).1, ((32 * ((f x).2 : ℝ) : ℝ) : Circle)) =
        g (x.1, ((32 * (x.2 : ℝ) : ℝ) : Circle))) ∧
      ∀ x, x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1 → f x = x := by
  obtain ⟨f, hf, hfix⟩ := rvJ g hzero hone j8
  obtain ⟨fi, hfi, j9i⟩ := rvJ g.symm
    (fun z => (g.symm_apply_eq.mpr (hzero z).symm))
    (fun z => (g.symm_apply_eq.mpr (hone z).symm))
    (fun t => (g.symm_apply_eq.mpr (j8 t).symm))
  let Q (x : I × I) : I × Circle := (x.1, ((32 * (x.2 : ℝ) : ℝ) : Circle))
  have hunique (a b : C(I × I, I × I))
      (hab : ∀ x, Q (a x) = Q (b x))
      (hbase : a (0, 0) = b (0, 0)) : a = b := by
    have heq : (fun x => 32 * ((a x).2 : ℝ)) = fun x => 32 * ((b x).2 : ℝ) :=
      (AddCircle.isCoveringMap_coe (4 * (8 : ℝ))).eq_of_comp_eq
        (by fun_prop) (by fun_prop)
        (funext fun x => congrArg Prod.snd (hab x)) (0, 0)
        (by rw [hbase])
    apply ContinuousMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun y : I × Circle => y.1) (hab x)
    · apply Subtype.ext
      have := congrFun heq x
      linarith
  have hleft : fi.comp f = ContinuousMap.id (I × I) := by
    apply hunique
    · intro x
      change Q (fi (f x)) = Q x
      dsimp only [Q]
      rw [hfi, hf, g.symm_apply_apply]
    · change fi (f (0, 0)) = (0, 0)
      rw [hfix _ (Or.inl rfl), j9i _ (Or.inl rfl)]
  have hright : f.comp fi = ContinuousMap.id (I × I) := by
    apply hunique
    · intro x
      change Q (f (fi x)) = Q x
      dsimp only [Q]
      rw [hf, hfi, g.apply_symm_apply]
    · change f (fi (0, 0)) = (0, 0)
      rw [j9i _ (Or.inl rfl), hfix _ (Or.inl rfl)]
  exact ⟨{ toFun := f
           invFun := fi
           left_inv := fun x => congrFun (congrArg DFunLike.coe hleft) x
           right_inv := fun x => congrFun (congrArg DFunLike.coe hright) x
           continuous_toFun := f.continuous
           continuous_invFun := fi.continuous }, hf, hfix⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem aceS
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (B : Bool → Set E) (hB : ∀ b, B b ⊆ T) (gamma : ∀ b, Circle ≃ₜ B b)
    (kN : ∀ b, fF
      (fun s : ℝ => (gamma b ((32 * s : ℝ) : Circle) : E)) I)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : P2) = (if b then 1 else -1) ↔ (c x : E) ∈ B b)
    (radial : C(T, Circle))
    (ncF : ∀ b, Nonempty
      ((⟨fun z => radial ⟨gamma b z, hB b (gamma b z).property⟩,
        radial.continuous.comp
          ((continuous_subtype_val.comp (gamma b).continuous).subtype_mk _)⟩ :
        C(Circle, Circle)).Homotopy (ContinuousMap.id Circle))) :
    ∃ H : Ann ≃ₜ T, H.f8 ∧
      ∀ (b : Bool) (z : Circle), (H (ab3 b z) : E) = (gamma b z : E) := by
  classical
  obtain ⟨q, hq, akv⟩ := mTk
    c hc B hB gamma kN lW
  let u (b : Bool) : C(Circle, Circle) :=
    ⟨fun z => radial (c (ab3 b z)), radial.continuous.comp
      (c.continuous.comp (b3t b))⟩
  let H := mTp ⟨c, c.continuous⟩ radial u (fun _ _ => rfl)
  have J (b : Bool) : Nonempty ((u b).Homotopy
      ⟨(q b).symm, (q b).symm.continuous⟩) := by
    obtain ⟨G⟩ := ncF b
    refine ⟨{
      toFun := fun z => G (z.1, (q b).symm z.2)
      continuous_toFun := G.continuous.comp
        (continuous_fst.prodMk ((q b).symm.continuous.comp continuous_snd))
      map_zero_left := ?_
      map_one_left := fun z => G.apply_one ((q b).symm z) }⟩
    intro z
    rw [G.apply_zero]
    change radial ⟨gamma b ((q b).symm z), _⟩ = radial (c (ab3 b z))
    apply congrArg radial
    apply Subtype.ext
    have h := hq b ((q b).symm z)
    rw [(q b).apply_symm_apply] at h
    exact h.symm
  obtain ⟨J0⟩ := J false
  obtain ⟨J1⟩ := J true
  obtain ⟨A, hA, hAv⟩ := kiW q
    (q4D q ((J0.symm.trans H).trans J1)) akv
  refine ⟨A.trans c, hA.trans hc, ?_⟩
  intro b z
  change (c (A (ab3 b z)) : E) = _
  rw [hAv]
  exact hq b z
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem acgn {r : ℝ → ℝ × ℝ}
    (hr : fF r (Icc 0 1)) :
    {k : ℤ | ∃ t ∈ Icc (0 : ℝ) 1, (r t).1 = 32 * (k : ℝ)}.Finite := by
  have hcont : Qg (fun t => (r t).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn hr.continuousOn
  have hc := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨lo, hlo⟩ := hc.bddBelow
  obtain ⟨hi, hhi⟩ := hc.bddAbove
  apply (finite_Icc (⌊lo / 32⌋ : ℤ) (⌈hi / 32⌉ : ℤ)).subset
  rintro k ⟨t, ht, htk⟩
  have hl := hlo (mem_image_of_mem (fun t => (r t).1) ht)
  have hu := hhi (mem_image_of_mem (fun t => (r t).1) ht)
  rw [htk] at hl hu
  have hl' := Int.floor_le (lo / 32)
  have hu' := Int.le_ceil (hi / 32)
  constructor
  · have h : ((⌊lo / 32⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  · have h : (k : ℝ) ≤ ((⌈hi / 32⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast h
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem aceJ {r : ℝ → P2}
    (hr : fF r (Icc 0 1))
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1) :
    fF
      (fun t => aen 8 (by norm_num) (((r t).1 : Circle), (r t).2))
      (Icc 0 1) := by
  apply (gce (L := 8) (d := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)).afH hr
  intro t ht
  have h := ju ⟨t, ht⟩
  exact ⟨mem_univ _, by dsimp at h ⊢; constructor <;> linarith [h.1, h.2]⟩
theorem rvp
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma) {r : ℝ → P2}
    (r8 : ∀ t : I, aen 8 (by norm_num)
      (((r t).1 : Circle), (r t).2) = gamma t) :
    ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0 := by
  intro s t hs ht k heq
  have hp : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr
      ⟨k, by simp [zsmul_eq_mul]; ring⟩
  have kN : gamma ⟨s, hs⟩ = gamma ⟨t, ht⟩ := by
    apply Subtype.ext
    rw [← r8 ⟨s, hs⟩, ← r8 ⟨t, ht⟩]
    change aen 8 _ (((r s).1 : Circle), (r s).2) =
      aen 8 _ (((r t).1 : Circle), (r t).2)
    rw [heq]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, AddCircle.coe_add, hp]
  have hst : s = t := congrArg Subtype.val (hinj kN)
  refine ⟨hst, ?_⟩
  subst s
  have ha := congrArg Prod.fst heq
  have hk : (k : ℝ) = 0 := by dsimp at ha; linarith
  exact_mod_cast hk
theorem rvo
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma) {r : ℝ → P2}
    (r8 : ∀ t : I, aen 8 (by norm_num)
      (((r t).1 : Circle), (r t).2) = gamma t) :
    InjOn r (Icc (0 : ℝ) 1) := by
  intro s hs t ht heq
  exact (rvp gamma hinj r8 s t hs ht 0
    (by simpa only [Int.cast_zero, mul_zero, ← Prod.zero_eq_mk, add_zero] using heq)).1
theorem aceF
    (gamma : C(I, Ann)) {r : ℝ → P2}
    (r8 : ∀ t : I, aen 8 (by norm_num)
      (((r t).1 : Circle), (r t).2) = gamma t)
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1)) :
    gamma 0 = ab3 false 0 ∧ gamma 1 = ab3 true 0 := by
  constructor
  · apply Subtype.ext
    rw [← r8 0]
    change aen 8 _ (((r 0).1 : Circle), (r 0).2) = _
    rw [hr0]
    rfl
  · apply Subtype.ext
    rw [← r8 1]
    change aen 8 _ (((r 1).1 : Circle), (r 1).2) = _
    rw [hr1]
    rfl
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "p₀" => ((-1, 0) : P2)
local notation "p₁" => ((1, 0) : P2)
private theorem acgw :
    c8 ℝ (segment ℝ p₀ p₁) {p₀, p₁} := by
  have h := bNe zero_lt_one
    (ContinuousAffineMap.lineMap p₀ p₁)
    (AffineMap.lineMap_injective ℝ (show p₀ ≠ p₁ by
      intro h
      have := congrArg Prod.fst h
      norm_num at this)).injOn
  simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
theorem acfm
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (hfix : ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → G x = x)
    (hmem : ∀ x : Ann, x ∈ range (fun t : I => axd (t, 0)) ↔
      G x ∈ range (fun t : I => axd (t, 0))) :
    ∃ (H : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      H 0 = Homeomorph.refl Ann ∧
      (∀ t : I, ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → H t x = x) ∧
      Qi (fun z : I × Ann => H z.1 z.2) ∧
      Qi (fun z : I × Ann => (H z.1).symm z.2) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F ((t : ℝ), x) = (H t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi ((t : ℝ), x) = ((H t).symm x : P2)) ∧
      ∀ t : I, H 1 (G (axd (t, 0))) = axd (t, 0) := by
  have aa9 : segment ℝ p₀ p₁ ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset (by norm_num) (by norm_num)
  have mJ : ∀ x ∈ segment ℝ p₀ p₁, x.2 = 0 := by
    intro x hx
    exact (((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_singleton (0 : ℝ))).segment_subset
      (show p₀ ∈ (univ ×ˢ ({0} : Set ℝ)) by simp)
      (show p₁ ∈ (univ ×ˢ ({0} : Set ℝ)) by simp) hx).2
  have kZ : segment ℝ p₀ p₁ \ {p₀, p₁} ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ := by
    intro x hx
    refine ⟨⟨lt_of_le_of_ne (aa9 hx.1).1.1 ?_,
      lt_of_le_of_ne (aa9 hx.1).1.2 ?_⟩, mem_univ _⟩
    · intro h
      exact hx.2 (Or.inl (Prod.ext h.symm (mJ x hx.1)))
    · intro h
      exact hx.2 (Or.inr (Prod.ext h (mJ x hx.1)))
  obtain ⟨S, hS, d0t, hp₀, hp₁, hpne, hR, _, nc4, _, bNk⟩ :=
    rvV acgw
      (by norm_num : (1 : ℝ) - -1 < 32) aa9 kZ
  let R := bjU '' segment ℝ p₀ p₁
  have hRS : R ⊆ S := by
    intro x hx
    by_cases he : x ∈ ({bjU p₀, bjU p₁} : Set P2)
    · rcases he with rfl | rfl
      · exact hS.1 hp₀
      · exact hS.1 hp₁
    · exact (nc4 ⟨hx, he⟩).1
  have gdP : R ⊆ Ann := hRS.trans d0t
  have hrange (x : Ann) : (x : P2) ∈ R ↔
      x ∈ range (fun t : I => axd (t, 0)) := by
    rw [show R = range (fun t : I => (axd (t, 0) : P2)) from
      rvY]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩
    · rintro ⟨t, rfl⟩
      exact mem_range_self t
  have rv4 (x : Ann) : (x : P2) ∈ R ↔ (G.symm x : P2) ∈ R := by
    rw [hrange, hrange]
    have h := hmem (G.symm x)
    rw [G.apply_symm_apply] at h
    exact h.symm
  let q : R ≃ₜ R := G.symm.aqz gdP gdP rv4
  have acgx := hR
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := acgx
  have hq : q.f8 := hG.symm.aqz gdP gdP rv4 K hK hKs
  have abR (x : R) : (q x : P2) = (G.symm ⟨x, gdP x.property⟩ : P2) := rfl
  have eoJ (x : R)
      (hx : (x : P2) ∈ ({bjU p₀, bjU p₁} : Set P2)) :
      (q x : P2) = x := by
    have hd : depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 := by
      rcases hx with hx | hx
      · rw [hx]
        left
        exact bpu (by norm_num) (by norm_num) _
      · rw [hx]
        right
        exact bpu (by norm_num) (by norm_num) _
    have hg : G.symm ⟨x, gdP x.property⟩ = ⟨x, gdP x.property⟩ := by
      apply G.injective
      rw [G.apply_symm_apply, hfix _ hd]
    exact (abR x).trans (congrArg Subtype.val hg)
  obtain ⟨e, he, _, a4o, aas, _⟩ :=
    ncv hS hR hR hp₀ hp₁ hpne
      nc4 nc4 q hq eoJ
  obtain ⟨H, F, Fi, hzero, nT, _, hc, hci, hF, hFi, hFv, b3O, hHe⟩ :=
    rvZ hS d0t bNk e he a4o
  refine ⟨H, F, Fi, hzero, nT, hc, hci, hF, hFi, hFv, b3O, ?_⟩
  intro t
  let x := G (axd (t, 0))
  have hxR : (x : P2) ∈ R := (hrange x).mpr ((hmem _).mp (mem_range_self t))
  apply Subtype.ext
  exact (congrArg (fun y : Ann => (y : P2)) (hHe ⟨x, hRS hxR⟩)).trans
    ((aas ⟨x, hxR⟩ (hRS hxR)).trans
      ((abR ⟨x, hxR⟩).trans (congrArg Subtype.val (G.symm_apply_apply _))))
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X (Fin 3 → ℝ)}
  {R Ω A B a7o a7p : Set X}
namespace arQ
omit [T2Space X] in
theorem acbn (lower : arQ e a7o A)
    (upper : arQ e a7p B) (cW : frontier R = A ∪ B) :
    (⋃ i : Fin lower.count ⊕ Fin upper.count,
      Sum.elim lower.components upper.components i) = frontier R := by
  simpa only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, lower.cover, upper.cover] using cW.symm
end arQ
theorem alo.kpQ
    (hΩ : alo e Ω) (hR : j3 e R) (hRΩ : R ⊆ Ω)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (cW : frontier R = A ∪ B)
    (lower : arQ e a7o A)
    (upper : arQ e a7p B)
    (b8c : ∀ i (x : lower.components i),
      Nontrivial (Qf (lower.components i) x))
    (b8d : ∀ i (x : upper.components i),
      Nontrivial (Qf (upper.components i) x))
    (hinj : ∀ x : frontier R, Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier R, X)) x)) :
    alo e R := by
  let M : Fin lower.count ⊕ Fin upper.count → Set X :=
    Sum.elim lower.components upper.components
  have hcover : (⋃ i, M i) = frontier R := lower.acbn upper cW
  have a3u (i) : M i ⊆ frontier R := by
    rw [← hcover]
    exact subset_iUnion M i
  have bNd (i) : IsPreconnected (M i) := by
    cases i with
    | inl i => exact (lower.component i).2.1.isPreconnected
    | inr i => exact (upper.component i).2.1.isPreconnected
  have bUb (i) (x : M i) : Nontrivial (Qf (M i) x) := by
    cases i with
    | inl i => exact b8c i x
    | inr i => exact b8d i x
  have aEL (i) (x : M i) : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M i, X)) x) := by
    cases i with
    | inl i =>
      exact FundamentalGroup.rud hA hB hAB cW
        (lower.component i).2.2.1 (lower.component i).2.2.2 hinj x
    | inr i =>
      exact FundamentalGroup.rud hB hA hAB.symm
        (cW.trans (union_comm A B))
        (upper.component i).2.2.1 (upper.component i).2.2.2 hinj x
  refine hΩ.rnU hR hRΩ M a3u ?_ bNd ?_
  · intro x hx _
    rw [← hcover] at hx
    exact mem_iUnion.mp hx
  · intro i x
    refine ⟨bUb i x, ?_⟩
    let hMΩ := (a3u i).trans (hR.closed.frontier_subset.trans hRΩ)
    let incl : C(M i, Ω) := ContinuousMap.inclusion hMΩ
    have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(M i, X)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(Ω, X)).comp incl := rfl
    have hi := aEL i x
    rw [heq, FundamentalGroup.map_comp] at hi
    exact Function.Injective.of_comp hi
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem j3.rqG
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N B F S : Set X}
    (he : j3 e N) (hN : Qe N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hS : IsConnected S) (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, _root_.connectedComponentIn F x = S)
    (iXN : ¬ Nonempty (oG e S)) :
    IsPathConnected S ∧ (∀ x : S, Nontrivial (Qf S x)) ∧
      ∃ (v : V2 → X) (gamma : C(Q, S)),
        Topology.IsEmbedding gamma ∧ e5 e v Q ∧
        (∀ z : Q, (gamma z : X) = v z) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (dO.acZ.map gamma.continuous)) ≠ 1 := by
  obtain ⟨s, phi, K, A, H, g, HB, n, pick, C,
    _, _, hK, hAK, _, _, _, _, _, _, hg, abw, _, _, _, _,
    hpure, k9, abz, _, _, hcover, _, aqt, _⟩ :=
    he.gbK hN bg0 hB hF hBF cW
      (hS.nonempty.mono hSF)
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover.symm ▸ hSF hx)
  have hCS : C j = S := ((aqt j).2.2.2.1 x hxj).symm.trans (xO x hx)
  obtain ⟨HC, hHC⟩ := (aqt j).2.2.2.2.2
  let HS : (A.abX (pick j)).space ≃ₜ S :=
    HC.trans (Homeomorph.setCongr hCS)
  have hHS (z) : (HS z : X) = g z := hHC z
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have h : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective h)
  obtain aaW | ⟨m, P, a, d, gamma, _, _, _, _, _, _, _, _,
    kN, _, hemb, hd, hnontrivial⟩ :=
    re5 e K A hK hAK (pick j)
      hpure k9 abz (Subset.refl S)
      (fun x hx => hS.isPreconnected.connectedComponentIn hx)
      HS (fun z => (g z : X)) hHS abw hgi
  · exact (iXN aaW).elim
  let : PathConnectedSpace (A.abX (pick j)).space :=
    isPathConnected_iff_pathConnectedSpace.mp (A.bD4 (pick j))
  let : PathConnectedSpace S := HS.surjective.pathConnectedSpace HS.continuous
  have hnontriv : Nontrivial (Qf S (gamma dO.ajf)) :=
    ⟨⟨_, 1, hnontrivial⟩⟩
  refine ⟨isPathConnected_iff_pathConnectedSpace.mpr inferInstance, ?_,
    fun z => g (d z), gamma, hemb, hd, kN, hnontrivial⟩
  intro y
  let : Nontrivial (Qf S (gamma dO.ajf)) := hnontriv
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (gamma dO.ajf) y).injective.nontrivial
end PoincareMT.aY
end
section
open Set
namespace amA
variable {B X : Type*} [MetricSpace B] [CompactSpace B] [Nonempty B] [MetricSpace X]
theorem e3L
    (i : B → X) (hi : Function.Injective i)
    (hlocal : ∀ b : B,
      ∃ c : Qa (B × Ico (0 : ℝ) 1) X,
        aeM b ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = i a) :
    ∃ U : Set X, IsOpen U ∧ range i ⊆ U ∧
      ∃ c : (B × Ico (0 : ℝ) 1) ≃ₜ U, ∀ b, (c (aeM b) : X) = i b := by
  classical
  choose c hpoint hbase using hlocal
  have csB : Qi (aeM : B → B × Ico (0 : ℝ) 1) :=
    continuous_id.prodMk continuous_const
  have dpR (b : B) : ∃ K : Set B, Qe K ∧ b ∈ interior K ∧
      K ⊆ aeM ⁻¹' (c b).source := by
    obtain ⟨K, hK, hbK, hKW⟩ := exists_compact_between
      (isCompact_singleton : Qe ({b} : Set B))
      ((c b).open_source.preimage csB) (singleton_subset_iff.mpr (hpoint b))
    exact ⟨K, hK, hbK (mem_singleton b), hKW⟩
  choose K hK abrD dqt using dpR
  obtain ⟨s, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun b => interior (K b)) (fun _ => isOpen_interior)
    (fun b _ => mem_iUnion.mpr ⟨b, abrD b⟩)
  have hfinite (t : Finset B) :
      ∃ p : Qa (B × Ico (0 : ℝ) 1) X,
        (∀ b ∈ ⋃ a ∈ t, K a, aeM b ∈ p.source) ∧
          ∀ b, aeM b ∈ p.source → p (aeM b) = i b := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨c (Classical.arbitrary B), ?_, hbase (Classical.arbitrary B)⟩
      intro b hb
      simp at hb
    | @insert a t _hat ih =>
      obtain ⟨p, cTv, m0d⟩ := ih
      obtain ⟨q, abrE, abrF⟩ := abrG p (c a) i hi
        (t.isCompact_biUnion (fun b _ => hK b)) (hK a) cTv
        (fun b hb => dqt a hb) m0d (hbase a)
      refine ⟨q, ?_, abrF⟩
      intro b hb
      apply abrE b
      obtain ⟨j, hj⟩ := mem_iUnion.mp hb
      obtain ⟨hjt, hbK⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hjt with hja | hjt
      · exact Or.inr (hja ▸ hbK)
      · exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjt, hbK⟩⟩)
  obtain ⟨p, cTv, m0d⟩ := hfinite s
  have hsource (b : B) : aeM b ∈ p.source := by
    apply cTv b
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover (mem_univ b))
    obtain ⟨has, hbK⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨has, interior_subset hbK⟩⟩
  exact abrm p i hsource
    (fun b => m0d b (hsource b))
end amA
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abIp
    (hdim : Module.finrank ℝ E = 3)
    {S C T : Set E} (a3t : Convex ℝ C) (hSC : S ⊆ interior C)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) {c r tau : ℝ}
    (P : Polygon E (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P) (adi : P.boundary ℝ = S ∩ {x | A x = c})
    (hr : 0 < r) (kB : 0 < tau)
    (G : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
      Set (E × (ℝ × ℝ))) ≃ₜ T) (hG : G.f8)
    (bgb : ∀ p, A (G p) = c + (p : E × (ℝ × ℝ)).2.1)
    (e4h : ∀ p, (G p : E) ∈ S ↔ (p : E × (ℝ × ℝ)).2.2 = 0)
    (cUC : ∀ p : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
      Set (E × (ℝ × ℝ))), (p : E × (ℝ × ℝ)).2 = 0 → (G p : E) = (p : E × (ℝ × ℝ)).1)
    (sW : S ∩ {x | |A x - c| ≤ tau} ⊆ T)
    (disks : ℝ → Set E)
    (a5d : ∀ t ∈ Icc (-tau) tau,
      c8 (ℝ × ℝ) (disks (c + t)) (S ∩ {y | A y = c + t}) ∧
        disks (c + t) ⊆ {y | A y = c + t}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < tau ∧
      ∀ a b : ℝ, |a - c| ≤ δ → |b - c| ≤ δ → a ≤ b →
        bHe S C (disks a) A a →
          bHe S C (disks b) A b := by
  obtain ⟨h, hh, l7m⟩ := gWz (E := ℝ × ℝ) A hA
    (by simp [Module.finrank_prod, hdim]) c
  let pi : E →ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp
      h.symm.toContinuousAffineMap
  have hzero : (0 : ℝ) ∈ Icc (-tau) tau := ⟨neg_nonpos.mpr kB.le, kB.le⟩
  have hd0 := a5d 0 hzero
  simp only [add_zero] at hd0
  have m4E (y : E) (hy : A y = c) : h (pi y, 0) = y := by
    have hy0 : (h.symm y).2 = 0 := by rw [l7m, hy, sub_self]
    have hp : (pi y, (0 : ℝ)) = h.symm y := Prod.ext rfl hy0.symm
    rw [hp, h.apply_symm_apply]
  have abIq : InjOn pi {y | A y = c} := by
    intro x hx y hy hxy
    rw [← m4E x hx, ← m4E y hy, hxy]
  let d : Set (ℝ × ℝ) := pi '' disks c
  let q : Set (ℝ × ℝ) := pi '' P.boundary ℝ
  have hd : c8 (ℝ × ℝ) d q := by
    have hh := hd0.1.affine_image pi (abIq.mono hd0.2)
    rwa [← adi] at hh
  let B := A - AffineMap.const ℝ E c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  have hdP : c8 (ℝ × ℝ) (disks c) (P.boundary ℝ) := by
    simpa only [adi] using hd0.1
  have aiW : disks c ⊆ {y | B y = 0} := by
    intro y hy
    change A y - c = 0
    exact sub_eq_zero.mpr (hd0.2 hy)
  have hdC : disks c ⊆ interior C :=
    hdP.iYq P hP bOZ B hB hdim
      aiW a3t.interior (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact hSC ((adi.subset (P.aWK i)).1))
  have abIr : ∀ x ∈ d, h (x, (0 : ℝ)) ∈ interior C := by
    rintro _ ⟨y, hy, rfl⟩
    rw [m4E y (hd0.2 hy)]
    exact hdC hy
  obtain ⟨epsilon, hepsilon, K, hK, dXD, hdK, _, e, he, a5D,
      iYK, abIs, abIt⟩ :=
    abIn P hP bOZ
      (by simp [Module.finrank_prod]) hr kB A h hh G hG bgb e4h
      cUC sW hd.isCompact
  have m4F : epsilon < tau := hepsilon.2.trans_le (min_le_right _ _)
  have m4D : S ∩ {y | A y - c ∈ Icc (-epsilon) epsilon} ⊆
      h '' (K.space ×ˢ Icc (-epsilon) epsilon) := by
    intro y hy
    refine ⟨h.symm y, abIt ⟨?_, ?_⟩, h.apply_symm_apply y⟩
    · change h (h.symm y) ∈ S
      simpa only [h.apply_symm_apply] using hy.1
    · change (h.symm y).2 ∈ Icc (-epsilon) epsilon
      rw [l7m]
      exact hy.2
  have abIu : ∀ t ∈ Icc (-epsilon) epsilon,
      c8 (ℝ × ℝ) (disks (c + t)) (S ∩ {y | A y = c + t}) ∧
        disks (c + t) ⊆ {y | A y = c + t} := by
    intro t ht
    apply a5d t
    exact ⟨(neg_le_neg m4F.le).trans ht.1, ht.2.trans m4F.le⟩
  obtain ⟨δ, hδ, hδε, hstep⟩ := abIv
    K hK dXD hepsilon.1 e he a5D iYK h A hA hdim hh hd hdK
      abIr abIs m4D disks abIu
  exact ⟨δ, hδ, hδε.trans m4F, hstep⟩
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace PoincareMT.aY.afP
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def atW : Set W :=
  Icc (-1) 1 ×ˢ ((norm : (ℝ × ℝ) → ℝ) ⁻¹' Icc (3 / 2) 2)
private noncomputable def abGu : W ≃ₗ[ℝ] V3 where
  toFun p := ![p.1, p.2.1, 4 * p.2.2]
  invFun x := (x 0, (x 1, x 2 / 4))
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · dsimp
        ring
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change 4 * (x 2 / 4) = x 2
      ring
  map_add' p q := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change 4 * (p.2.2 + q.2.2) = 4 * p.2.2 + 4 * q.2.2
      ring
  map_smul' a p := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change 4 * (a * p.2.2) = a * (4 * p.2.2)
      ring
theorem abGv {x : W}
    (hx : x ∈ frontier atW) :
    ∃ d q : Set W, c8 (ℝ × ℝ) d q ∧ d ⊆ frontier atW ∧
      x ∈ d \ q ∧ IsOpen ((Subtype.val : frontier atW → W) ⁻¹' (d \ q)) := by
  have hclosed : IsClosed atW :=
    isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)
  have hxS := hclosed.frontier_subset hx
  obtain ⟨P, hxP, bpB, hnorm⟩ := abGw hxS.2
  let B := (OpenPartialHomeomorph.refl ℝ).prod P
  let c := abGu.toContinuousLinearEquiv.toContinuousAffineEquiv
  let Q := B.symm.trans c.toHomeomorph.toOpenPartialHomeomorph
  have aXD : k7 B B.source :=
    (adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ).prodMap bpB.1
  have mJ4 : k7 Q.symm Q.target :=
    aXD.comp (adV c.symm.toContinuousAffineMap isOpen_univ)
  have hxQ : x ∈ Q.source := ⟨⟨mem_univ _, hxP⟩, mem_univ _⟩
  let J : Finset (Fin 3) := {0, 2}
  have himage : Q.IsImage atW (ap1 J) := by
    intro y hy
    have hyP : y.2 ∈ P.target := hy.1.2
    have hn := hnorm (P.symm y.2) (P.map_target hyP)
    rw [P.right_inv hyP] at hn
    constructor
    · intro aAA
      have hs : |y.1| ≤ 1 := aAA 0 (by simp [J])
      have ht : |4 * (P.symm y.2).2| ≤ 1 := aAA 2 (by simp [J])
      have hs' := abs_le.mp hs
      have ht' := abs_le.mp ht
      refine ⟨hs', ?_⟩
      change ‖y.2‖ ∈ Icc (3 / 2 : ℝ) 2
      constructor <;> linarith [ht'.1, ht'.2]
    · intro hyS i hi
      have hi' : i = 0 ∨ i = 2 := by simpa only [J, Finset.mem_insert,
        Finset.mem_singleton] using hi
      rcases hi' with rfl | rfl
      · change |y.1| ≤ 1
        exact abs_le.mpr hyS.1
      · change |4 * (P.symm y.2).2| ≤ 1
        apply abs_le.mpr
        have hb : ‖y.2‖ ∈ Icc (3 / 2 : ℝ) 2 := hyS.2
        constructor <;> linarith [hb.1, hb.2]
  have ag8 : Q x ∈ frontier (ap1 J) :=
    (himage.frontier.apply_mem_iff hxQ).mpr hx
  obtain ⟨ell, w, H, hw, hxH, _, _, apQ, kF⟩ :=
    knl J ag8
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have hw' : ell.toAffineMap.linear w = 1 := hw
    rw [hz] at hw'
    norm_num at hw'
  obtain ⟨f, _, hfinv⟩ := a3B.gWz
    (E := ℝ × ℝ) ell.toAffineMap hell (by simp) 0
  let D := (Q.trans H).trans f.symm.toHomeomorph.toOpenPartialHomeomorph
  have hxD : x ∈ D.source := ⟨⟨hxQ, hxH⟩, mem_univ _⟩
  have abGx : k7 D.symm D.target :=
    (mJ4.comp apQ.2).comp
      (adV f.toContinuousAffineMap isOpen_univ)
  have cW : ∀ y ∈ D.source, y ∈ frontier atW ↔ (D y).2 = 0 := by
    intro y hy
    have hDy : (D y).2 = ell (H (Q y)) := by
      change (f.symm (H (Q y))).2 = ell (H (Q y))
      simpa only [sub_zero, ContinuousAffineMap.coe_toAffineMap] using hfinv (H (Q y))
    rw [hDy]
    exact (himage.frontier.apply_mem_iff hy.1.1).symm.trans
      ((H.aN7 ell hell kF).apply_mem_iff hy.1.2).symm
  exact abGo D abGx cW hx hxD
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
  {C : cdk T c}
theorem dZV.f7X
    (P : dZV T C)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p : T.disk.vertices) : Nonempty (knk P p) := by
  classical
  let q := T.ak6 {(p : E)} ∩ D
  let Q := T.ak6 {(p : E)}
  let A := T.aV1 p ∩ frontier R
  let J := {s : Finset E // s ∈ T.disk.faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}
  have f7Y : {s : Finset E | s ∈ T.disk.faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}.Finite :=
    (T.finite.subset T.aQa).subset (fun _ hs => hs.1)
  let : Finite J := f7Y.to_subtype
  let K := J ⊕ PLift ((p : E) ∈ frontier R)
  let G : ((p : E) ∈ frontier R) → rhR P p :=
    fun hp => Classical.choice (P.iWF kZ p hp)
  let S : K → Set E := fun i => match i with
    | .inl s => T.apH s
    | .inr _ => A
  let f : K → E × ℝ → E := fun i => match i with
    | .inl s => P.map s
    | .inr h => (G h.down).map
  have hqB : q ⊆ T.aV1 p := (T.duV p).1
  have hAQ : A ⊆ q := by
    change A ⊆ T.ak6 {(p : E)} ∩ D
    rw [T.cWy]
    exact subset_union_right
  have hstrict (s : J) : {(p : E)} ⊂ (s : Finset E) := by
    apply (Finset.singleton_subset_iff.mpr s.property.2.2).ssubset_of_ne
    intro he
    have hc := s.property.2.1
    rw [← he, Finset.card_singleton] at hc
    omega
  have htarget (s : J) : T.ad3 s ⊆ Q :=
    T.eiS p.property s.property.1 (hstrict s)
  have hSq (i : K) : S i ⊆ q := by
    rcases i with s | h
    · exact fun _ hx => ⟨htarget s hx.1, hx.2⟩
    · exact hAQ
  have ezR {x : E} (hxN : x ∈ (T.aiQ p).space)
      (hxF : x ∈ frontier R) : (p : E) ∈ frontier R := by
    by_contra hn
    exact hxF.2 (T.m3I p hn hxN)
  have hcover : (⋃ i : K, S i) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hSq i hi
    · intro x hx
      rw [show q = T.ak6 {(p : E)} ∩ D from rfl,
        T.iXd] at hx
      rcases hx with hx | hx
      · simp only [mem_iUnion] at hx
        obtain ⟨s, hs, hc, hp, hx⟩ := hx
        exact mem_iUnion.mpr ⟨Sum.inl ⟨s, hs, by omega, hp⟩, hx⟩
      · have hp := ezR ((T.eEd p).subset hx.1).1 hx.2
        exact mem_iUnion.mpr ⟨Sum.inr ⟨hp⟩, hx⟩
  have bNq : (⋃ i : K, S i ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  have iXe (s : J) {x : E} (hx : x ∈ T.apH s)
      (hxF : x ∈ frontier R) :
      (s : Finset E) ∈ T.boundary.faces ∧ (s : Finset E).card = 2 ∧
        x = (s : Finset E).centroid ℝ id := by
    have hsF : (s : Finset E) ∈ T.boundary.faces := by
      by_contra hn
      exact (T.iW3 s.property.1 hn).subset ⟨hx, hxF⟩
    have hle := T.cE2 s.property.1
    have hlo := s.property.2.1
    have hne : (s : Finset E).card ≠ 3 :=
      fun hc => T.ei5 kZ s.property.1 hc hsF
    have hc : (s : Finset E).card = 2 := by omega
    exact ⟨hsF, hc, (T.duT kZ s.property.1 hc hsF).subset
      ⟨hx, hxF⟩⟩
  have eiT (s : J) (h : PLift ((p : E) ∈ frontier R))
      (x : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : x ∈ S (.inr h) ×ˢ I) :
      f (.inl s) x = f (.inr h) x := by
    obtain ⟨hsF, hc, hcenter⟩ := iXe s hx.1 hy.1.2
    have he : x = ((s : Finset E).centroid ℝ id, x.2) := Prod.ext hcenter rfl
    change P.map s x = (G h.down).map x
    rw [he]
    exact ((G h.down).dYB s s.property.1 hsF s.property.2.2 hc x.2 hx.2).symm
  have hagree (i j : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) (hy : x ∈ S j ×ˢ I) :
      f i x = f j x := by
    rcases i with s | h <;> rcases j with t | k
    · exact P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1
        x ⟨⟨hx.1, hy.1⟩, hx.2⟩
    · exact eiT s k x hx hy
    · exact (eiT t h x hy hx).symm
    · rfl
  have cV6 (i : K) : fF (f i) (S i ×ˢ I) := by
    rcases i with s | h
    · exact P.afd s s.property.1 s.property.2.1
    · exact (G h.down).afd
  have iXf (i : K) : MapsTo (f i) (S i ×ˢ I) Q := by
    rcases i with s | h
    · intro x hx
      exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩)
    · intro x hx
      have hF := (G h.down).image_eq.subset ⟨x, hx, rfl⟩
      exact Or.inr hF
  have iXg (i : K) (x : E) (hx : x ∈ S i) : f i (x, 0) = x := by
    rcases i with s | h
    · exact P.central s s.property.1 s.property.2.1 x hx
    · exact (G h.down).central x hx
  have iXh (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      0 ≤ C.labels.height p (f i x) ↔ 0 ≤ x.2 := by
    rcases i with s | h
    · exact P.positive s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).positive x hx
  have iXi (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      C.labels.height p (f i x) ≤ 0 ↔ x.2 ≤ 0 := by
    rcases i with s | h
    · exact P.negative s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).negative x hx
  have fw1 (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      f i x ∈ frontier R ↔ x.1 ∈ frontier R := by
    rcases i with s | h
    · exact P.proper s s.property.1 s.property.2.1 x hx
    · exact iff_of_true ((G h.down).image_eq.subset ⟨x, hx, rfl⟩).2 hx.1.2
  have fw2 (s : J) (h : PLift ((p : E) ∈ frontier R))
      (x y : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : y ∈ S (.inr h) ×ˢ I)
      (he : f (.inl s) x = f (.inr h) y) : x = y := by
    have hyF : f (.inr h) y ∈ frontier R :=
      ((G h.down).image_eq.subset ⟨y, hy, rfl⟩).2
    have hxF : x.1 ∈ frontier R := (fw1 (.inl s) x hx).mp (he.symm ▸ hyF)
    have hx' : x ∈ S (.inr h) ×ˢ I := ⟨⟨hqB (hSq (.inl s) hx.1), hxF⟩, hx.2⟩
    exact (G h.down).injective hx' hy ((eiT s h x hx hx').symm.trans he)
  have iXj (i j : K) (x y : E × ℝ)
      (hx : x ∈ S i ×ˢ I) (hy : y ∈ S j ×ˢ I) (he : f i x = f j y) : x = y := by
    rcases i with s | h <;> rcases j with t | k
    · change P.map s x = P.map t y at he
      have hy0 : P.map s x ∈ T.ad3 s :=
        (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
      have hy1 : P.map s x ∈ T.ad3 t := he.symm ▸
        (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzx⟩ :=
        (P.cEu s s.property.1 s.property.2.1
          t t.property.1 t.property.2.1).symm.subset ⟨hy0, hy1⟩
      have bcz : z = x := P.injective s s.property.1 s.property.2.1
        ⟨hz.1.1, hz.2⟩ hx hzx
      subst z
      exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
        ((P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1 x hz).symm.trans he)
    · exact fw2 s k x y hx hy he
    · exact (fw2 t h y x hy hx he.symm).symm
    · exact (G h.down).injective hx hy he
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ i : K, S i ×ˢ I then
    f (mem_iUnion.mp hx).choose x else 0
  have hvalue (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) : g x = f i x := by
    have hu : x ∈ ⋃ i : K, S i ×ˢ I := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact hagree _ i x (mem_iUnion.mp hu).choose_spec hx
  have abw : fF g (q ×ˢ I) := by
    rw [← bNq]
    exact fF.iUnion fun i =>
      (cV6 i).congr (fun x hx => (hvalue i x hx).symm)
  refine ⟨{
    map := g
    afd := abw
    injective := ?_
    inside := ?_
    central := ?_
    positive := ?_
    negative := ?_
    proper := ?_
    fwX := ?_
    fwY := ?_ }⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (bNq.symm.subset hy)
    exact iXj i j x y hi hj
      ((hvalue i x hi).symm.trans (he.trans (hvalue j y hj)))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXf i hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue i (x, 0) ⟨hi, by norm_num⟩).trans (iXg i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXh i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXi i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact fw1 i x hi
  · intro s hs hc hp x hx
    exact hvalue (.inl ⟨s, hs, hc, hp⟩) x hx
  · intro x hx
    have hp := ezR hx.1 hx.2
    obtain ⟨y, hy, hyx⟩ := (G hp).image_eq.symm.subset hx
    exact ⟨y, ⟨hAQ hy.1, hy.2⟩, (hvalue (.inr ⟨hp⟩) y hy).trans hyx⟩
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E F : Type*}
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem abEF
    {S : Set E} {T : Set F} {e : S ≃ₜ frontier T} (he : e.f8)
    (hT : Qe T) (bun : Convex ℝ T) (bqc : (interior T).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (a3t : Convex ℝ C)
    (hKC : K.space = C) (hSC : S ⊆ interior C)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpA : A p = 0) (hqA : 0 < A q)
    (hmin : ∀ x ∈ S, 0 ≤ A x) (hmax : ∀ x ∈ S, A x ≤ A q)
    (hzero : S ∩ {x | A x = 0} = {p})
    (iX8 : S ∩ {x | A x = A q} = {q})
    (d : ℝ → Set E)
    (hd : ∀ c ∈ Ioo (0 : ℝ) (A q),
      c8 (ℝ × ℝ) (d c) (S ∩ {x | A x = c}))
    (aiW : ∀ c ∈ Ioo (0 : ℝ) (A q), d c ⊆ {x | A x = c})
    (hlocal : ∀ c ∈ Ioo (0 : ℝ) (A q), ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : ℝ, u ∈ Ioo (0 : ℝ) (A q) → v ∈ Ioo (0 : ℝ) (A q) →
        |u - c| ≤ ε → |v - c| ≤ ε → u ≤ v →
        bHe S C (d u) A u → bHe S C (d v) A v) :
    bY7 S C := by
  have oT : 0 < A q / 3 := by positivity
  obtain ⟨a, ha, d₀, hd₀, abEG, _, hB, _, j8q, _, hBC, hBE⟩ :=
    he.rhJ hT bun bqc ci4 ciK
      K hK hC a3t hKC (hSC hp) hp A hA hpA hmin hzero oT
  have ha' : a ∈ Ioo (0 : ℝ) (A q) := ⟨ha.1, by linarith [ha.2]⟩
  have m3p : d₀ = d a := hd₀.m3q (hd a ha')
    A hA ciK (fun x hx => abEG x hx) (aiW a ha')
  rw [m3p] at hB j8q hBC hBE
  have hstart : bHe S C (d a) A a := by
    refine ⟨convexJoin ℝ {p} (d a), hB, hBC, ?_, hBE⟩
    intro x hx
    exact (j8q hx).2
  obtain ⟨b, hb, d₁, hd₁, abEH, rhK, hU, _, gS0,
      rhL, _, _, hUC, hUE⟩ :=
    he.abEI hT bun bqc ci4 ciK
      K hK hC a3t hKC (hSC hq) hq A hA hmax iX8 oT
  have hb' : b ∈ Ioo (0 : ℝ) (A q) := ⟨by linarith [hb.1], hb.2⟩
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have m3r : d₁ = d b := hd₁.m3q (hd b hb')
    A hA ciK (fun x hx => abEH x hx) (aiW b hb')
  rw [m3r] at rhK hU gS0 rhL hUC hUE
  have ahM : Icc a b ⊆ Ioo (0 : ℝ) (A q) := by
    intro c hc
    exact ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩
  have bPs : ∀ c ∈ Icc a b, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
        |u - c| ≤ ε → |v - c| ≤ ε → u ≤ v →
        bHe S C (d u) A u → bHe S C (d v) A v := by
    intro c hc
    obtain ⟨ε, hε, hstep⟩ := hlocal c (ahM hc)
    exact ⟨ε, hε, fun u v hu hv => hstep u v (ahM hu) (ahM hv)⟩
  have jG : (S ∩ {x | A x < b}).Nonempty :=
    ⟨p, hp, by change A p < b; simpa only [hpA] using hb'.1⟩
  have j4 : (S ∩ {x | b < A x}).Nonempty := ⟨q, hq, hb.2⟩
  exact abEt A d hab bPs hstart ciK
    hU hUE (hd b hb') (aiW b hb') rhK
    (fun _ hx => (gS0 hx).1) rhL jG j4 hUC
    K hK hC a3t ⟨p, hSC hp⟩ hKC
end PoincareMT.aY.a3B
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rjt (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] V3, ∀ x, a x 0 = ell x := by
  obtain ⟨f, _, hfinv⟩ := a3B.gWz
    (E := Fin 2 → ℝ) ell.toAffineMap hell (by simp) 0
  let q : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] V3 :=
    (ContinuousLinearEquiv.prodComm ℝ (Fin 2 → ℝ) ℝ).trans
      (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ))
  refine ⟨f.symm.trans q.toContinuousAffineEquiv, ?_⟩
  intro x
  change (f.symm x).2 = ell x
  have hx := hfinv x
  change (f.symm x).2 = ell x - 0 at hx
  simpa only [sub_zero] using hx
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem abJX (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] (ℝ × V2), ∀ x, (a x).1 = ell x := by
  obtain ⟨f, _, hfinv⟩ := a3B.gWz
    (E := V2) ell.toAffineMap hell (by simp) 0
  let q := (ContinuousLinearEquiv.prodComm ℝ V2 ℝ).toContinuousAffineEquiv
  refine ⟨f.symm.trans q, ?_⟩
  intro x
  change (f.symm x).2 = ell x
  have hx := hfinv x
  change (f.symm x).2 = ell x - 0 at hx
  simpa only [sub_zero] using hx
variable {X E : Type*} [Qb X]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem abJY {V : Set (ℝ × E)} (hV : IsOpen V)
    {z : E} (hz : (0, z) ∈ V) {eps : ℝ} (oQ : 0 < eps) :
    ∃ (r : ℝ) (O : Set E), 0 < r ∧ r ≤ eps ∧ IsOpen O ∧ z ∈ O ∧
      Set.prod (Ioo (-r) r) O ⊆ V := by
  obtain ⟨J, O, hJ, h0J, hO, hzO, hJO⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds hz)
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hJ 0 h0J
  let r := min r0 eps
  have hr : 0 < r := lt_min hr0 oQ
  refine ⟨r, O, hr, min_le_right _ _, hO, hzO, ?_⟩
  intro p hp
  apply hJO
  refine ⟨hball ?_, hp.2⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  constructor
  · linarith [hp.1.1, min_le_left r0 eps]
  · exact hp.1.2.trans_le (min_le_left _ _)
end PoincareMT.aY
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
theorem abIf
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (M : SimplicialComplex ℝ E) (hM : M.faces.Finite) (hMK : M.space = K.space)
    (hpure : ∀ s ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ M.faces, s.card = 2 →
      {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abPT : (0 : E) ∈ M.vertices)
    (hconn : (M.link 0).lJ.pZ.Connected)
    (hdim : Module.finrank ℝ E = 3) (A : E →ₗ[ℝ] ℝ)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < A x}))
    (hneg : (0 : E) ∈ closure (K.space ∩ {x | A x < 0}))
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = 0})
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (agu : P (finRotate (n + 3) i) = 0)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (M.link 0).space)
    (hlocal : M.space ∩ C = (M.jZ 0).space ∩ C)
    (dZ7 : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ C).Nonempty →
      (0 : E) ∈ convexHull ℝ (s : Set E))
    {ι : Type*} [Finite ι] [Nonempty ι] (Z : ι → E →ₗ[ℝ] ℝ)
    (hZ : ∀ j, Z j ≠ 0) (hrep : C = {x | ∀ j, Z j x ≤ 1})
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJC : J.space = frontier C)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ K.faces) (hcard : ∀ j, (s j).card = 3)
    (ha : ∀ j, P.atc t (if j then finRotate (n + 3) i else i) ∈
      intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (haC : ∀ j : Bool, P.atc t (if j then finRotate (n + 3) i else i) ∈ interior C)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hfzero : ∀ j, f j 0 = P.atc t (if j then finRotate (n + 3) i else i))
    {R : ℝ} (hR : 0 < R)
    (afn : ∀ j x, x ∈ box R →
      (f j x ∈ P.aT2 t (if j then finRotate (n + 3) i else i) ↔
        x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2))
    (bJQ : ∀ j x, A (f j x) = x.1.1)
    (awY : ∀ j x, x ∈ box R → (f j x ∈ K.space ↔ x.2 = 0))
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (as2 : ∀ j x, x ∈ box R → x.1.1 = 0 → (f j x ∈ d ↔ 0 ≤ x.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (H : Qa E ((ℝ × ℝ) × ℝ))
      (F : ((ℝ × ℝ) × ℝ) → E) (k : Bool → ℝ),
      δ ∈ Ioo 0 ε ∧ δ < R ∧ (∀ j, 0 < k j) ∧ H.source = interior C ∧
      F = H.symm ∘ aYr δ (-1) 1 ∧
      F '' box δ ⊆ H.source ∧
      fF F (box δ) ∧ InjOn F (box δ) ∧
      c8 ((ℝ × ℝ) × ℝ) (F '' box δ) (F '' cpZ δ) ∧
      (∀ x ∈ box δ, A (F x) = x.1.1) ∧
      (∀ x ∈ box δ, F x ∈ K.space ↔ x.2 = 0) ∧
      (∀ j u z, u ∈ Icc (-δ) δ → z ∈ Icc (-δ) δ →
        F ((u, if j then δ else -δ), z) = f j ((u, 0), z)) ∧
      (∀ j, f j '' box δ ⊆ H.source) ∧
      (∀ j x, x ∈ box δ →
        H (f j x) = ((x.1.1, (if j then 1 else -1) + k j * x.1.2), x.2)) ∧
      (∀ x ∈ box δ, H (F x) = aYr δ (-1) 1 x) ∧
      F '' (({0} ×ˢ Icc (-δ) δ) ×ˢ {0}) = P.aT2 t i := by
  classical
  letI := Fintype.ofFinite ι
  let a (j : Bool) : E := P.atc t (if j then finRotate (n + 3) i else i)
  let σ (j : Bool) : ℝ := if j then 1 else -1
  have bKs : σ false < 0 := by norm_num [σ]
  have a6u : 0 < σ true := by norm_num [σ]
  have dPy (j : Bool) : σ j ≠ 0 := by cases j <;> norm_num [σ]
  obtain ⟨k, L, _, hL⟩ :=
    P.abPU hP hinj t ht i agu
      f hfzero hR afn A bJQ σ bKs a6u
  simp only [forall_and] at hL
  rcases hL with ⟨hk, _, _, iX2, kL, _, cow, ahi⟩
  have hLa (j : Bool) : L j (a j) = ((0, σ j), 0) := by
    change L j (P.atc t (if j then finRotate (n + 3) i else i)) = _
    rw [← hfzero j]
    exact iX2 j
  have bRR (j : Bool) (x : (ℝ × ℝ) × ℝ) : (L j (f j x)).2 = x.2 := by
    have h := congrArg Prod.snd (kL j x)
    exact h
  have hA : A ≠ 0 := by
    intro hz
    have hh := bJQ false ((1, 0), 0)
    rw [hz, LinearMap.zero_apply] at hh
    norm_num at hh
  have hdir : NormedSpace.normalize (a false) ≠ NormedSpace.normalize (a true) :=
    P.abPV hP hinj t ht i agu
  have abPW : P.boundary ℝ = M.space ∩ {x | A x = 0} := by
    rw [hMK]
    exact adi
  have gpK : (0 : E) ∈ closure (M.space ∩ {x | 0 < A x}) := by
    rw [hMK]
    exact hpos
  have abPX : (0 : E) ∈ closure (M.space ∩ {x | A x < 0}) := by
    rw [hMK]
    exact hneg
  obtain ⟨_, knu, gW7, gW8⟩ :=
    M.abPY hM abPT A P hP hinj
      abPW t ht i agu gpK abPX
  have haM (j : Bool) : a j ∈ M.space := by
    rw [hMK]
    exact mem_space_iff.mpr ⟨s j, hs j, intrinsicInterior_subset (ha j)⟩
  obtain ⟨B, m, Q, p, ρ, hB, hBC, hQ, hQi, hQS, hcone, hp, hpne,
    hQzero, bog, a3W⟩ :=
    M.abG8 hM hpure k9 hconn A knu gW7 gW8
      hC hcv hzero hdisj hlocal Z hZ hrep J hJ hJC a haM haC hdir
      L cow σ dPy hLa
  have hpK (j : Bool) : p j ∈ K.space := by
    rw [← hMK]
    exact zV (show M.jZ 0 ≤ M from fun _ ht => ht.1) (hp j).2.1
  have abPZ (j : Bool) :
      p j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)) :=
    (K.abP0 hK hbound
      (hs j) (hcard j) (ha j) (hpK j) (hC.isClosed.frontier_subset (hp j).1)
      dZ7 (hp j).2.2.1.le (hp j).2.2.2).2
  have hQSK : Q.boundary ℝ = frontier C ∩ K.space := by
    rw [← hMK]
    exact hQS
  have c5R : C ∩ K.space = convexJoin ℝ {0} (Q.boundary ℝ) := by
    rw [← hMK]
    exact hcone
  let Z0 : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.image Z
  have hZ0 : C = {x | ∀ Q ∈ Z0, Q x ≤ 1} := by
    rw [hrep]
    ext x
    constructor
    · intro hx Q hQ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      exact hx j
    · intro hx j
      exact hx (Z j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  obtain ⟨δ, H, F, hδ, hδR, hsource, hF, bLS, akw, awv, hball,
    iZg, abP2, abP3, e4p, gb8, yI, lP⟩ :=
    K.abHg hK hbound s hs hcard a p ha abPZ
      f hfzero hR awY L bRR A hA hdim cow bJQ hd aiW as2
      B hB hC hcv hBC hzero Z0 hZ0 (fun j => (hp j).1) hpne Q hQ hQi hQSK
      hQzero bog a3W c5R ρ (fun j => (hp j).2.2.1)
      (fun j => (hp j).2.2.2) σ bKs a6u ahi hε
  refine ⟨δ, H, F, k, hδ, hδR, hk, hsource, hF, ?_, akw, awv, hball,
    iZg, abP2, abP3, e4p, ?_, yI, ?_⟩
  · rw [hsource]
    exact bLS
  · intro j x hx
    exact (gb8 j x hx).trans (kL j x)
  · rw [lP, P.gca t (fun j => ⟨(ht j).1.le, (ht j).2.le⟩) i,
      agu, segment_symm ℝ (P.atc t i) 0]
    rfl
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qc E] [Qd ℝ E]
  [DecidableEq E] {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
structure fxA
    (C : cdk T c) where
  map : Finset E → ℝ → E
  afd : ∀ s ∈ T.disk.faces, s.card = 3 → fF (map s) I
  injective : ∀ s ∈ T.disk.faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ T.disk.faces, s.card = 3 → map s '' I = T.ad3 s
  central : ∀ s ∈ T.disk.faces, s.card = 3 → map s 0 = s.centroid ℝ id
  rim : ∀ s ∈ T.disk.faces, s.card = 3 → ∀ t ∈ I,
    map s t ∈ T.ak6 s ↔ t ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ T.disk.faces, s.card = 3 →
    ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
      0 ≤ C.labels.height p (map s t) ↔ 0 ≤ t
  negative : ∀ s ∈ T.disk.faces, s.card = 3 →
    ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
      C.labels.height p (map s t) ≤ 0 ↔ t ≤ 0
structure knn
    (C : cdk T c) (s : Finset E) where
  map : E × ℝ → E
  afd : fF map (T.apH s ×ˢ I)
  injective : InjOn map (T.apH s ×ˢ I)
  image_eq : map '' (T.apH s ×ˢ I) = T.ad3 s
  central : ∀ x ∈ T.apH s, map (x, 0) = x
  proper : ∀ x ∈ T.apH s ×ˢ I, map x ∈ frontier R ↔ x.1 ∈ frontier R
  rim : ∀ x ∈ T.apH s ×ˢ I,
    map x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ D ∨
      x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
    0 ≤ C.labels.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
    C.labels.height p (map x) ≤ 0 ↔ x.2 ≤ 0
variable [FiniteDimensional ℝ E]
theorem cdk.iWt
    (C : cdk T c) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1) :
    Nonempty (fxA C) := by
  classical
  let S := {s : Finset E // s ∈ T.disk.faces ∧ s.card = 3}
  choose F hF hi him h0 lW hpos hneg using
    fun s : S => C.iWu h3 kZ s.property.1 s.property.2
  let f : Finset E → ℝ → E := fun s =>
    if h : s ∈ T.disk.faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact lW ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hpos ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hneg ⟨s, hs, hc⟩
theorem fxA.iWz
    {C : cdk T c} (F : fxA C)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 3) :
    ∃ P : knn C s, ∀ x, P.map x = F.map s x.2 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hbase := T.duR hs hcard
  have lU : T.ad3 s ⊆ interior R :=
    inter_subset_left.trans
      (T.e4m hs (T.ei5 kZ hs hcard))
  have hF := F.afd s hs hcard
  obtain ⟨K, hK, hKs, _⟩ := hF
  let j : ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (s.centroid ℝ id)).prod (ContinuousAffineMap.id ℝ ℝ)
  have hj : InjOn j K.space := by
    intro x _ y _ h
    exact congrArg (fun z : E × ℝ => z.2) h
  let L := (K.wY j).afc hj
  have hL : L.faces.Finite := (K.wY j).apx hj hK
  have hLs : L.space = T.apH s ×ˢ I := by
    rw [(K.wY j).akX hj, hKs, hbase]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨x.2, ht, Prod.ext hx.symm rfl⟩
  have r8 : fF (Prod.snd : E × ℝ → ℝ)
      (T.apH s ×ˢ I) :=
    ⟨L, hL, hLs, L.wY
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap⟩
  let g : E × ℝ → E := fun x => F.map s x.2
  have hg : fF g (T.apH s ×ˢ I) :=
    (F.afd s hs hcard).comp r8 (fun _ hx => hx.2)
  have hi : InjOn g (T.apH s ×ˢ I) := by
    intro x hx y hy he
    apply Prod.ext
    · exact (hbase.subset hx.1).trans (hbase.subset hy.1).symm
    · exact F.injective s hs hcard hx.2 hy.2 he
  have him : g '' (T.apH s ×ˢ I) = T.ad3 s := by
    rw [← F.image_eq s hs hcard]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(s.centroid ℝ id, t), ⟨hbase.symm.subset rfl, ht⟩, rfl⟩
  have agO : ∀ x ∈ T.apH s, g (x, 0) = x := by
    intro x hx
    exact (F.central s hs hcard).trans (hbase.subset hx).symm
  have fwL : s.centroid ℝ id ∉ T.ak6 s := by
    intro hx
    have ht := (F.rim s hs hcard 0 (by norm_num)).mp
      ((F.central s hs hcard).symm ▸ hx)
    norm_num at ht
  refine ⟨⟨g, hg, hi, him, agO, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    exact iff_of_false (fun hf => hf.2 (lU (him.subset (mem_image_of_mem g hx))))
      (fun hf => hf.2 (lU hx.1.1))
  · intro x hx
    have hn : x.1 ∉ T.ak6 s ∩ D := by
      intro h
      exact fwL ((hbase.subset hx.1) ▸ h.1)
    simpa only [g, hn, false_or] using F.rim s hs hcard x.2 hx.2
  · intro p hp x hx
    exact F.positive s hs hcard p hp x.2 hx.2
  · intro p hp x hx
    exact F.negative s hs hcard p hp x.2 hx.2
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A D : l5.{u}} {U : Set A.carrier} {V : Set D.carrier}
  (B : ahm A) (E : ak4 A D U V)
  (hU : IsOpen U) (hV : IsOpen V) (hBU : B.map '' Metric.ball 0 2 ⊆ U)
noncomputable def f4K : ahm D where
  map := E.map ∘ B.map
  inverse := B.inverse ∘ E.inverse
  agA := E.agA.comp B.agA (fun x hx => hBU ⟨x, hx, rfl⟩)
  yF := by
    apply B.yF.comp (E.yF.mono ?_) ?_
    · rintro y ⟨x, hx, rfl⟩
      exact E.aoi.subset (Set.mem_image_of_mem _ (hBU ⟨x, hx, rfl⟩))
    · rintro y ⟨x, hx, rfl⟩
      change E.inverse (E.map (B.map x)) ∈ B.map '' Metric.ball 0 2
      rw [E.tA (hBU ⟨x, hx, rfl⟩)]
      exact ⟨x, hx, rfl⟩
  tA := by
    intro x hx
    change B.inverse (E.inverse (E.map (B.map x))) = x
    rw [E.tA (hBU ⟨x, hx, rfl⟩), B.tA hx]
  z7 := by
    rintro y ⟨x, hx, rfl⟩
    change E.map (B.map (B.inverse (E.inverse (E.map (B.map x))))) = E.map (B.map x)
    rw [E.tA (hBU ⟨x, hx, rfl⟩), B.tA hx]
  open_embedding := by
    let f : Metric.ball (0 : cZ) 2 → U :=
      fun x => ⟨B.map x.val, hBU ⟨x.val, x.property, rfl⟩⟩
    have hf : IsOpenEmbedding f := by
      apply IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
      exact B.open_embedding
    let e := (bM7 E hU hV).toOpenPartialHomeomorph.toHomeomorphSourceTarget
    exact hV.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hf)
theorem ka0 :
    (f4K B E hU hV hBU).closedBall = E.map '' B.closedBall := by
  change (E.map ∘ B.map) '' Metric.closedBall 0 1 = E.map '' (B.map '' Metric.closedBall 0 1)
  exact Set.image_comp _ _ _
include hBU in
theorem myA : B.closedBall ⊆ U :=
  (cwb B).trans hBU
theorem qH2 :
    E.map '' (U \ B.closedBall) = V \ (f4K B E hU hV hBU).closedBall := by
  rw [ka0]
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨E.aoi.subset ⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    have heq : z = x := E.tA.injOn
      (myA B hBU hz) hx.1 hzx
    exact hx.2 (heq ▸ hz)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := E.aoi.symm ▸ hy.1
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    intro hxb
    exact hy.2 ⟨x, hxb, hxy⟩
variable (B₀ B₁ : ahm A)
  (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2))
include hdisjoint in
theorem qH0 : B₁.map '' Metric.ball 0 2 ⊆ B₀.closedBallᶜ := by
  intro x hx hxb
  exact Set.disjoint_left.mp hdisjoint (cwb B₀ hxb) hx
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (B : ahm A)
  (U : TopologicalSpace.Opens A.carrier)
  (hBU : B.map '' Metric.ball (0 : cZ) 2 ⊆ U)
noncomputable def iKA : U :=
  ⟨B.map 0, hBU ⟨0, by simp, rfl⟩⟩
noncomputable def efE : ahm (bcU A U) := by
  let E := c4e A U (iKA B U hBU)
  have hmap (z : cZ) (hz : z ∈ Metric.ball (0 : cZ) 2) :
      E.map (E.inverse (B.map z)) = B.map z := E.z7 (hBU ⟨z, hz, rfl⟩)
  refine {
    map := E.inverse ∘ B.map
    inverse := B.inverse ∘ E.map
    agA := E.yF.comp B.agA (fun z hz => hBU ⟨z, hz, rfl⟩)
    yF := ?_
    tA := ?_
    z7 := ?_
    open_embedding := ?_ }
  · apply B.yF.comp (E.agA.mono (Set.subset_univ _))
    rintro y ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hmap z hz).symm⟩
  · intro z hz
    change B.inverse (E.map (E.inverse (B.map z))) = z
    rw [hmap z hz]
    exact B.tA hz
  · rintro y ⟨z, hz, rfl⟩
    change E.inverse (B.map (B.inverse (E.map (E.inverse (B.map z))))) = E.inverse (B.map z)
    rw [hmap z hz, B.tA hz]
  · apply Topology.IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
    have hfun : E.map ∘
        (fun z : Metric.ball (0 : cZ) 2 => (E.inverse ∘ B.map) z.val) =
          (fun z : Metric.ball (0 : cZ) 2 => B.map z.val) := by
      funext z
      exact hmap z.val z.property
    change Topology.IsOpenEmbedding (E.map ∘
      (fun z : Metric.ball (0 : cZ) 2 => (E.inverse ∘ B.map) z.val))
    rw [hfun]
    exact B.open_embedding
theorem mzX {z : cZ}
    (hz : z ∈ Metric.ball (0 : cZ) 2) :
    ((efE B U hBU).map z).val = B.map z :=
  (c4e A U (iKA B U hBU)).z7 (hBU ⟨z, hz, rfl⟩)
theorem z8t :
    Subtype.val '' (efE B U hBU).closedBall = B.closedBall := by
  change Subtype.val '' ((efE B U hBU).map '' Metric.closedBall (0 : cZ) 1) =
    B.map '' Metric.closedBall (0 : cZ) 1
  rw [← Set.image_comp]
  apply Set.image_congr
  intro z hz
  exact mzX B U hBU
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz)
theorem qFl (y : (bcU A U).carrier) :
    y ∈ (efE B U hBU).closedBall ↔ y.val ∈ B.closedBall := by
  rw [← z8t B U hBU]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (Subtype.ext he : z = y) ▸ hz
theorem qFm :
    Subtype.val '' (efE B U hBU).closedBallᶜ =
      (U : Set A.carrier) ∩ B.closedBallᶜ := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨z.property, fun h => hz ((qFl B U hBU z).mpr h)⟩
  · intro y hy
    exact ⟨⟨y, hy.1⟩, fun h => hy.2 ((qFl B U hBU _).mp h), rfl⟩
noncomputable def z8u :
    ak4 (bcU A U) A (efE B U hBU).closedBallᶜ
      ((U : Set A.carrier) ∩ B.closedBallᶜ) := by
  let E := c4e A U (iKA B U hBU)
  refine {
    map := E.map
    inverse := E.inverse
    aoi := qFm B U hBU
    axZ := ?_
    tA := E.tA.mono (Set.subset_univ _)
    z7 := E.z7.mono Set.inter_subset_left
    agA := E.agA.mono (Set.subset_univ _)
    yF := E.yF.mono Set.inter_subset_left }
  rw [← qFm B U hBU]
  exact E.tA.image_image' (Set.subset_univ _)
def kai (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) (hU : IsClosed (U : Set A.carrier)) :
    TopologicalSpace.Opens A.carrier := ⟨(U : Set A.carrier)ᶜ, hU.isOpen_compl⟩
noncomputable def z8v (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) (hU : IsClosed (U : Set A.carrier))
    (x : U) (y : kai A U hU) :
    aAF ![bcU A U, bcU A (kai A U hU)] A := by
  refine {
    region := ![(U : Set A.carrier), (U : Set A.carrier)ᶜ]
    aKS := ?_
    by2 := ?_
    identify := fun j => Fin.cases (c4e A U x)
      (fun k => Fin.cases (c4e A (kai A U hU) y)
        (fun l => Fin.elim0 l) k) j
    pairwise_disjoint := ?_
    cover := ?_ }
  · intro j
    fin_cases j
    · exact U.isOpen
    · exact hU.isOpen_compl
  · intro j
    fin_cases j
    · exact hU
    · exact U.isOpen.isClosed_compl
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hjk rfl).elim
  · apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z ∈ U
    · exact Set.mem_iUnion.mpr ⟨0, hz⟩
    · exact Set.mem_iUnion.mpr ⟨1, hz⟩
theorem z8w {A : l5.{u}}
    (B₀ B₁ : ahm A)
    (hsep : ConnectedComponents.mk (B₀.map 0) ≠ ConnectedComponents.mk (B₁.map 0)) :
    B₁.map '' Metric.ball (0 : cZ) 2 ⊆ (connectedComponent (B₀.map 0))ᶜ := by
  intro y hy hy₀
  have hy₁ := iKB B₁ hy
  apply hsep
  exact ConnectedComponents.coe_eq_coe.mpr
    ((connectedComponent_eq hy₀).trans (connectedComponent_eq hy₁).symm)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
def dsJ : Type u :=
  ConnectedComponents (bQD F T hT) ⊕
    ConnectedComponents (azS F T hT)
noncomputable def f5s :
    Graph (dsJ F T hT) (Fin (F.event T hT).w6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink i x y :=
    (x = Sum.inl (ConnectedComponents.mk (P i).cDI) ∧
      y = Sum.inr (ConnectedComponents.mk (P i).bDM)) ∨
    (x = Sum.inr (ConnectedComponents.mk (P i).bDM) ∧
      y = Sum.inl (ConnectedComponents.mk (P i).cDI))
  isLink_symm := by
    intro i _
    refine ⟨fun x y h => ?_⟩
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  eq_or_eq_of_isLink_of_isLink := by
    intro i x y v w h h'
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases h' with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl (hx.trans hv.symm)
    · exact Or.inr (hx.trans hw.symm)
    · exact Or.inr (hx.trans hw.symm)
    · exact Or.inl (hx.trans hv.symm)
  edge_mem_iff_exists_isLink := fun i =>
    ⟨fun _ => ⟨Sum.inl (ConnectedComponents.mk (P i).cDI),
      Sum.inr (ConnectedComponents.mk (P i).bDM), Or.inl ⟨rfl, rfl⟩⟩,
      fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by
    intro i x y h
    exact Set.mem_univ _
theorem qJZ (i : Fin (F.event T hT).w6) :
    (f5s F T hT P).IsLink i
      (Sum.inl (ConnectedComponents.mk (P i).cDI))
      (Sum.inr (ConnectedComponents.mk (P i).bDM)) := Or.inl ⟨rfl, rfl⟩
theorem aahi : (f5s F T hT P).Loopless := by
  refine ⟨?_⟩
  intro e x h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Sum.inl_ne_inr (hx.symm.trans hy)
  · exact Sum.inr_ne_inl (hx.symm.trans hy)
namespace auV
end auV
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def fsp (j : ciE F T hT) :
    a9x F T hT j → by9 F T hT P Set.univ :=
  match j with
  | .inl y => aNk F T hT P Set.univ ∘
      dsT F T hT P ∘ a8g F T hT P (.inl y)
  | .inr i => a5Z F T hT P Set.univ
      (.inr (⟨i, Set.mem_univ i⟩, true))
theorem qKy (j : ciE F T hT) :
    IsOpenEmbedding (fsp F T hT P j) := by
  cases j with
  | inl y =>
      exact (dHr F T hT P Set.univ).comp
        ((mCh F T hT P).comp
          (f5j F T hT P y))
  | inr i => exact f4Z F T hT P Set.univ _
theorem qKz (y : azS F T hT)
    (i : Fin (F.event T hT).w6) (x : auW) :
    aNk F T hT P Set.univ (dsT F T hT P y) =
      a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, true)) x ↔
        azT F T hT P y = bue F T hT P (.inr i) x := by
  rw [f5m, aaiI]
  apply and_congr_right
  intro hx
  rw [qKs F T hT P i x hx]
  exact (mCh F T hT P).injective.eq_iff
theorem aaiY (j k : ciE F T hT)
    (x : a9x F T hT j) (y : a9x F T hT k) :
    fsp F T hT P j x = fsp F T hT P k y ↔
      bue F T hT P j x = bue F T hT P k y := by
  cases j with
  | inl a =>
      cases k with
      | inl b =>
          rw [← dHC F T hT P a x,
            ← dHC F T hT P b y]
          change aNk F T hT P Set.univ
            (dsT F T hT P (a8g F T hT P (.inl a) x)) =
              aNk F T hT P Set.univ
                (dsT F T hT P (a8g F T hT P (.inl b) y)) ↔ _
          rw [(dHr F T hT P Set.univ).injective.eq_iff,
            (mCh F T hT P).injective.eq_iff,
            (f5b F T hT P).injective.eq_iff]
      | inr b =>
          rw [← dHC F T hT P a x]
          exact qKz F T hT P
            (a8g F T hT P (.inl a) x) b y
  | inr a =>
      cases k with
      | inl b =>
          rw [eq_comm, ← dHC F T hT P b y]
          exact (qKz F T hT P
            (a8g F T hT P (.inl b) y) a x).trans eq_comm
      | inr b =>
          by_cases hab : a = b
          · subst b
            exact (qKy F T hT P (.inr a)).injective.eq_iff.trans
              (gQg F T hT P (.inr a)).injective.eq_iff.symm
          · constructor
            · intro h
              exfalso
              exact Set.disjoint_left.mp (f41 F T hT P Set.univ
                (⟨a, Set.mem_univ a⟩, true) (⟨b, Set.mem_univ b⟩, true)
                (fun he => hab (congrArg (fun z => z.1.val) he)))
                  (Set.mem_range_self x) ⟨y, h.symm⟩
            · intro h
              exfalso
              exact Set.disjoint_left.mp (qHm F T hT P a b hab)
                (Set.mem_range_self x) (h.symm ▸ Set.mem_range_self y)
theorem aaiZ :
    (⋃ j, Set.range (bue F T hT P j)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      exact Set.mem_iUnion.mpr ⟨j, x, rfl⟩
theorem mCi :
    ∃ f : bDO F T hT P → by9 F T hT P Set.univ,
      IsOpenEmbedding f ∧ ∀ j x,
        f (bue F T hT P j x) = fsp F T hT P j x := by
  obtain ⟨G, hG, hGq⟩ := Poincare.Gluing.gJ3
    (q := bue F T hT P) (gQg F T hT P)
    (f := fsp F T hT P) (qKy F T hT P)
    (aaiY F T hT P)
  let H : bDO F T hT P ≃ₜ
      (⋃ j, Set.range (bue F T hT P j)) :=
    (Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (aaiZ F T hT P).symm)
  refine ⟨G ∘ H, hG.comp H.isOpenEmbedding, ?_⟩
  intro j x
  have hH : H (bue F T hT P j x) =
      ⟨bue F T hT P j x, Set.mem_iUnion.mpr ⟨j, Set.mem_range_self x⟩⟩ :=
    Subtype.ext rfl
  rw [Function.comp_apply, hH]
  exact hGq j x
noncomputable def dsS :
    bDO F T hT P → by9 F T hT P Set.univ :=
  Classical.choose (mCi F T hT P)
theorem aaiG :
    IsOpenEmbedding (dsS F T hT P) :=
  (Classical.choose_spec (mCi F T hT P)).1
theorem kbq (j : ciE F T hT)
    (x : a9x F T hT j) :
    dsS F T hT P (bue F T hT P j x) =
      fsp F T hT P j x :=
  (Classical.choose_spec (mCi F T hT P)).2 j x
theorem aaiD (y : azS F T hT) :
    dsS F T hT P (azT F T hT P y) =
      aNk F T hT P Set.univ (dsT F T hT P y) := by
  let z : a9x F T hT (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have h := kbq F T hT P (.inl y) z
  rw [← dHC F T hT P y z] at h
  change dsS F T hT P
    (azT F T hT P (a8g F T hT P (.inl y) z)) =
      aNk F T hT P Set.univ
        (dsT F T hT P (a8g F T hT P (.inl y) z)) at h
  rwa [eBg] at h
theorem qKq (i : Fin (F.event T hT).w6) (x : auW) :
    dsS F T hT P (bue F T hT P (.inr i) x) =
      a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, true)) x :=
  kbq F T hT P (.inr i) x
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def eBi (i : Fin (F.event T hT).w6) :
    auW ≃ₜ dHD F T hT P (some i) :=
  (P i).ball.open_embedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    change Set.range ((P i).ball.map ∘
      (Subtype.val : auW → cZ)) =
        (P i).ball.map '' Metric.ball (0 : cZ) 2
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩))
@[simp] theorem kbr (i : Fin (F.event T hT).w6)
    (x : auW) :
    (eBi F T hT P i x).val = (P i).ball.map x.val := rfl
noncomputable def eZY (j : Option (Fin (F.event T hT).w6)) :
    dHD F T hT P j → by9 F T hT P Set.univ :=
  match j with
  | none => aNk F T hT P Set.univ ∘ c4l F T hT P
  | some i => a5Z F T hT P Set.univ
      (.inr (⟨i, Set.mem_univ i⟩, false)) ∘ (eBi F T hT P i).symm
theorem qKt (y : cwf F T hT) :
    eZY F T hT P none y =
      aNk F T hT P Set.univ (c4l F T hT P y) := rfl
theorem iLM (i : Fin (F.event T hT).w6) (x : auW) :
    eZY F T hT P (some i) (eBi F T hT P i x) =
      a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, false)) x := by
  simp only [eZY, Function.comp_apply, Homeomorph.symm_apply_apply]
theorem mCf (j : Option (Fin (F.event T hT).w6)) :
    IsOpenEmbedding (eZY F T hT P j) := by
  cases j with
  | none =>
      exact (dHr F T hT P Set.univ).comp
        (qKu F T hT P)
  | some i =>
      exact (f4Z F T hT P Set.univ _).comp
        (eBi F T hT P i).symm.isOpenEmbedding
theorem qKv (y : cwf F T hT)
    (i : Fin (F.event T hT).w6) (x : auW) :
    aNk F T hT P Set.univ (c4l F T hT P y) =
      a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, false)) x ↔
        y.val = (P i).ball.map x.val := by
  rw [f5m]
  constructor
  · rintro ⟨hx, heq⟩
    rw [mCe F T hT P i x hx] at heq
    exact congrArg Subtype.val ((qKu F T hT P).injective heq)
  · intro heq
    have hx : 1 < ‖x.val‖ := ((P i).iLz x.property).mp
      (heq ▸ y.property)
    refine ⟨hx, ?_⟩
    rw [mCe F T hT P i x hx]
    exact congrArg (c4l F T hT P) (Subtype.ext heq)
theorem aaiJ (j k : Option (Fin (F.event T hT).w6))
    (x : dHD F T hT P j) (y : dHD F T hT P k) :
    eZY F T hT P j x = eZY F T hT P k y ↔ x.val = y.val := by
  cases j with
  | none =>
      cases k with
      | none =>
          exact (mCf F T hT P none).injective.eq_iff.trans
            Subtype.ext_iff
      | some i =>
          obtain ⟨z, rfl⟩ := (eBi F T hT P i).surjective y
          rw [qKt, iLM, kbr]
          exact qKv F T hT P x i z
  | some i =>
      cases k with
      | none =>
          obtain ⟨z, rfl⟩ := (eBi F T hT P i).surjective x
          rw [iLM, qKt, kbr,
            eq_comm, qKv]
          exact eq_comm
      | some k =>
          by_cases hik : i = k
          · subst k
            exact (mCf F T hT P (some i)).injective.eq_iff.trans
              Subtype.ext_iff
          · obtain ⟨a, rfl⟩ := (eBi F T hT P i).surjective x
            obtain ⟨b, rfl⟩ := (eBi F T hT P k).surjective y
            rw [iLM, iLM,
              kbr, kbr]
            constructor
            · intro h
              exfalso
              exact Set.disjoint_left.mp (f41 F T hT P Set.univ
                (⟨i, Set.mem_univ i⟩, false) (⟨k, Set.mem_univ k⟩, false)
                (fun he => hik (congrArg (fun z => z.1.val) he)))
                  (Set.mem_range_self a) (h.symm ▸ Set.mem_range_self b)
            · intro h
              exfalso
              exact Set.disjoint_left.mp (aahh F T hT P i k hik)
                ⟨a.val, a.property, rfl⟩ ⟨b.val, b.property, h.symm⟩
theorem aaiK :
    (⋃ j, Set.range (Subtype.val : dHD F T hT P j → (F.slice T).carrier)) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := mBI F T hT P x
  exact Set.mem_iUnion.mpr ⟨j, ⟨x, mem_of_mem_nhds hj⟩, rfl⟩
theorem mCg :
    ∃ f : (F.slice T).carrier → by9 F T hT P Set.univ,
      IsOpenEmbedding f ∧ ∀ j (x : dHD F T hT P j),
        f x.val = eZY F T hT P j x := by
  let q := fun j => (Subtype.val : dHD F T hT P j → (F.slice T).carrier)
  obtain ⟨G, hG, hGq⟩ := Poincare.Gluing.gJ3
    (q := q) (fun j => (dHD F T hT P j).isOpen.isOpenEmbedding_subtypeVal)
    (f := eZY F T hT P) (mCf F T hT P)
    (aaiJ F T hT P)
  let H : (F.slice T).carrier ≃ₜ (⋃ j, Set.range (q j)) :=
    (Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (aaiK F T hT P).symm)
  refine ⟨G ∘ H, hG.comp H.isOpenEmbedding, ?_⟩
  intro j x
  have hH : H (q j x) = ⟨q j x, Set.mem_iUnion.mpr ⟨j, Set.mem_range_self x⟩⟩ :=
    Subtype.ext rfl
  rw [Function.comp_apply, hH]
  exact hGq j x
noncomputable def c4k :
    (F.slice T).carrier → by9 F T hT P Set.univ :=
  Classical.choose (mCg F T hT P)
theorem aaiF : IsOpenEmbedding (c4k F T hT P) :=
  (Classical.choose_spec (mCg F T hT P)).1
theorem qKw (j : Option (Fin (F.event T hT).w6))
    (x : dHD F T hT P j) :
    c4k F T hT P x.val = eZY F T hT P j x :=
  (Classical.choose_spec (mCg F T hT P)).2 j x
theorem mCb (y : cwf F T hT) :
    c4k F T hT P y.val =
      aNk F T hT P Set.univ (c4l F T hT P y) :=
  qKw F T hT P none y
theorem mCc (i : Fin (F.event T hT).w6) (x : auW) :
    c4k F T hT P ((P i).ball.map x.val) =
      a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, false)) x :=
  (qKw F T hT P (some i)
    (eBi F T hT P i x)).trans (iLM F T hT P i x)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance afxc :
    ChartedSpace cZ (bDO F T hT P) :=
  f5a F T hT P
local instance afxd :
    IsManifold (𝓡 3) ∞ (bDO F T hT P) :=
  mAO F T hT P
noncomputable def dHs : l5.{u} :=
  bcU (F.slice (F.event T hT).kQ) (azS F T hT)
theorem aabX (i j : Fin (F.event T hT).w6) (hij : i ≠ j) :
    Disjoint ((cUQ F T hT P i).map '' Metric.ball 0 2)
      ((cUQ F T hT P j).map '' Metric.ball 0 2) := by
  apply (qHm F T hT P i j hij).mono
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (gP0 F T hT P i ⟨z, hz⟩).symm⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (gP0 F T hT P j ⟨z, hz⟩).symm⟩
variable (x : azS F T hT)
def b2U :=
  {i : Fin (F.event T hT).w6 //
    ConnectedComponents.mk (P i).bDM = ConnectedComponents.mk x}
instance afxe : Finite (b2U F T hT P x) :=
  inferInstanceAs (Finite {i : Fin (F.event T hT).w6 //
    ConnectedComponents.mk (P i).bDM = ConnectedComponents.mk x})
theorem qHn (i : Fin (F.event T hT).w6)
    {z : cZ} (hz : z ∈ Metric.ball 0 2) :
    (cUQ F T hT P i).map z ∈
        connectedComponent (azT F T hT P x) ↔
      ConnectedComponents.mk (P i).bDM = ConnectedComponents.mk x := by
  rw [gP0 F T hT P i ⟨z, hz⟩]
  let H := gPS F T hT P
  have amm := mAP F T hT P i ⟨z, hz⟩
  constructor
  · intro h
    apply H.injective
    rw [kaK, kaK]
    exact amm.symm.trans (ConnectedComponents.coe_eq_coe'.mpr h)
  · intro h
    apply ConnectedComponents.coe_eq_coe'.mp
    exact amm.trans (by
      rw [← kaK, ← kaK]
      exact congrArg H h)
theorem aabY (i : b2U F T hT P x) :
    (cUQ F T hT P i.val).map 0 ∈
      connectedComponent (azT F T hT P x) :=
  (qHn F T hT P x i.val (by simp)).mpr i.property
noncomputable def dW8 (i : b2U F T hT P x) :
    ahm (av7 (aN6 F T hT P)
      (azT F T hT P x)) :=
  gPX (cUQ F T hT P i.val) (azT F T hT P x)
    (aabY F T hT P x i)
theorem iK9 (i : b2U F T hT P x)
    {z : cZ} (hz : z ∈ Metric.ball 0 2) :
    ((dW8 F T hT P x i).map z).val = (cUQ F T hT P i.val).map z :=
  aaby _ _ _ hz
theorem z9j (i j : b2U F T hT P x) (hij : i ≠ j) :
    Disjoint ((dW8 F T hT P x i).map '' Metric.ball 0 2)
      ((dW8 F T hT P x j).map '' Metric.ball 0 2) := by
  apply disjoint_left.mpr
  rintro y ⟨z, hz, rfl⟩ ⟨w, hw, hwy⟩
  have heq := congrArg Subtype.val hwy
  rw [iK9 F T hT P x j hw,
    iK9 F T hT P x i hz] at heq
  exact disjoint_left.mp (aabX F T hT P i.val j.val
    (fun h => hij (Subtype.ext h))) ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
theorem iLa
    (q : (av7 (aN6 F T hT P)
      (azT F T hT P x)).carrier) :
    q ∈ ⋃ i, (dW8 F T hT P x i).closedBall ↔
      q.val ∈ ⋃ i, (cUQ F T hT P i).closedBall := by
  constructor
  · intro hq
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨i.val, z, hz,
      (iK9 F T hT P x i
        (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz)).symm⟩
  · intro hq
    obtain ⟨i, z, hz, hzq⟩ := mem_iUnion.mp hq
    have hz2 := Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz
    have hi := (qHn F T hT P x i hz2).mp
      (hzq.symm ▸ q.property)
    refine mem_iUnion.mpr ⟨⟨i, hi⟩, z, hz, ?_⟩
    apply Subtype.ext
    exact (iK9 F T hT P x ⟨i, hi⟩ hz2).trans hzq
theorem mAQ
    (q : (av7 (aN6 F T hT P)
      (azT F T hT P x)).carrier)
    (hq : q ∈ (⋃ i, (dW8 F T hT P x i).closedBall)ᶜ) :
    dfM F T hT P q.val ∈ connectedComponent x := by
  have d6A : q.val ∈ range (azT F T hT P) := by
    rw [eZM]
    exact fun h => hq ((iLa F T hT P x q).mpr h)
  have xO : azT F T hT P
      (dfM F T hT P q.val) ∈
        connectedComponent (azT F T hT P x) := by
    rw [gP1 F T hT P d6A]
    exact q.property
  rw [← qHo F T hT P x]
  exact xO
noncomputable def fr7
    (y : (av7 (dHs F T hT) x).carrier) :
    (av7 (aN6 F T hT P)
      (azT F T hT P x)).carrier :=
  ⟨azT F T hT P y.val,
    (f5b F T hT P).continuous.image_connectedComponent_subset x
      (mem_image_of_mem _ y.property)⟩
theorem qHp :
    range (fr7 F T hT P x) =
      (⋃ i, (dW8 F T hT P x i).closedBall)ᶜ := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩ hcap
    have eVe := (iLa F T hT P x _).mp hcap
    have hold : azT F T hT P y.val ∈
        (⋃ i, (cUQ F T hT P i).closedBall)ᶜ := by
      rw [← eZM]
      exact mem_range_self _
    change azT F T hT P y.val ∈
      ⋃ i, (cUQ F T hT P i).closedBall at eVe
    exact hold eVe
  · intro hq
    refine ⟨⟨dfM F T hT P q.val,
      mAQ F T hT P x q hq⟩, ?_⟩
    apply Subtype.ext
    change azT F T hT P
      (dfM F T hT P q.val) = q.val
    apply gP1
    rw [eZM]
    exact fun h => hq ((iLa F T hT P x q).mpr h)
noncomputable def iKJ :
    ak4
      (av7 (dHs F T hT) x)
      (av7 (aN6 F T hT P)
        (azT F T hT P x)) univ
      (⋃ i, (dW8 F T hT P x i).closedBall)ᶜ := by
  let E := eA0 (dHs F T hT) x
  let inverse := fun q : (av7 (aN6 F T hT P)
      (azT F T hT P x)).carrier =>
    E.inverse (dfM F T hT P q.val)
  have hleft (y : (av7 (dHs F T hT) x).carrier) :
      inverse (fr7 F T hT P x y) = y := by
    dsimp only [inverse, fr7]
    rw [gP2]
    exact E.tA (mem_univ _)
  have hright (q : (av7 (aN6 F T hT P)
      (azT F T hT P x)).carrier)
      (hq : q ∈ (⋃ i, (dW8 F T hT P x i).closedBall)ᶜ) :
      fr7 F T hT P x (inverse q) = q := by
    apply Subtype.ext
    change azT F T hT P
      (E.map (E.inverse (dfM F T hT P q.val))) = q.val
    rw [E.z7 (mAQ F T hT P x q hq)]
    apply gP1
    rw [eZM]
    exact fun h => hq ((iLa F T hT P x q).mpr h)
  refine {
    map := fr7 F T hT P x
    inverse := inverse
    aoi := by rw [image_univ, qHp]
    axZ := ?_
    tA := fun y _ => hleft y
    z7 := hright
    agA := ?_
    yF := ?_ }
  · rw [← qHp]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨fr7 F T hT P x y, mem_range_self _, hleft y⟩
  · apply ContMDiff.contMDiffOn
    apply (ContMDiff.subtypeVal_comp_iff
      (bDL (aN6 F T hT P)
        (azT F T hT P x)) _).mp
    exact (mAR F T hT P).comp
      (contMDiff_subtype_val (U := bDL (dHs F T hT) x))
  · change ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (E.inverse ∘ fun q : (av7 (aN6 F T hT P)
        (azT F T hT P x)).carrier =>
        dfM F T hT P q.val) _
    apply E.yF.comp ?_
      (fun q hq => mAQ F T hT P x q hq)
    apply (aabZ F T hT P).yF.comp
      (contMDiff_subtype_val (U := bDL (aN6 F T hT P)
        (azT F T hT P x))).contMDiffOn
    intro q hq
    exact fun h => hq ((iLa F T hT P x q).mpr h)
noncomputable def mAa (i : b2U F T hT P x)
    (z : auW) (hz : 1 < ‖z.val‖) :
      (av7 (dHs F T hT) x).carrier := by
  have bWP : z ∈ (P i.val).aL8.source := by
    rw [(P i.val).eZN]
    exact hz
  exact ⟨(P i.val).aL8 z, ConnectedComponents.coe_eq_coe'.mp
    (((P i.val).kaG ((P i.val).aL8.map_source bWP)).trans
      i.property)⟩
theorem z9k (i : b2U F T hT P x)
    (z : auW) (hz : 1 < ‖z.val‖) :
    (iKJ F T hT P x).map
        (mAa F T hT P x i z hz) =
      (dW8 F T hT P x i).map z.val := by
  apply Subtype.ext
  rw [iK9 F T hT P x i z.property,
    aab0 F T hT P i.val z hz]
  rfl
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aaev
    {A : l5.{u}} {p : akp} {U : Set A.carrier}
    (C : aRl .bcw p U) (hU : IsOpen U) :
    Nonempty (ata A.carrier p U) := by
  let := C.az6
  let := C.aEV
  let := C.aKT
  obtain ⟨S⟩ := C.aZO
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) C.model A.carrier ∞ := {
    toFun := C.inverse
    invFun := C.forward
    source := univ
    target := U
    map_source' := fun y _ => C.auh y
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun y _ => C.z7 y
    right_inv' := fun x hx => C.tA x hx
    open_source := isOpen_univ
    open_target := hU
    contMDiffOn_toFun := C.yF
    contMDiffOn_invFun := C.aa6 }
  have hinj : Function.Injective C.inverse := Function.LeftInverse.injective C.z7
  refine ⟨{
    cover := C.inverse ∘ S.cover
    image_eq := ?_
    fibers := fun x y hx hy => hinj.eq_iff.trans (S.fibers x y hx hy)
    aHq := fun x => (S.aHq x).comp (𝓡 3) A.carrier
      (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (mem_univ _)) }⟩
  rw [image_comp, S.image_eq]
  apply Subset.antisymm
  · rintro _ ⟨y, _, rfl⟩
    exact C.auh y
  · intro x hx
    exact ⟨C.forward x, mem_univ _, C.tA x hx⟩
noncomputable def qID
    (A : l5.{u}) {g : RiemannianMetric 3 A.carrier}
    (C : nJ g) (ayi : C.aqJ = .bcw) :
    ak4 A aTR.{u} C.carrier {ULift.up C.puncture}ᶜ := by
  have D : aRl .bcw C.puncture C.carrier :=
    ayi ▸ C.aIN
  exact bYu (dXf A
    (Classical.choice (aaev D C.rO)))
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem aaeI
    {Q : Type*} [Qb Q] [ChartedSpace cZ Q]
    (C : bhy Q) :
    interior (closure C.ayh) = C.ayh ∧
      interior (closure C.aGn) = C.aGn := by
  have fO : closure C.ayh = C.aGnᶜ :=
    (gQc C).1.trans (ka5 C).1
  have kJ : closure C.aGn = C.ayhᶜ :=
    (gQc C).2.trans (ka5 C).2
  constructor
  · rw [fO, interior_compl, kJ, compl_compl]
  · rw [kJ, interior_compl, fO, compl_compl]
theorem aaeE
    (A : l5.{u}) (C : bhy A.carrier)
    {O : Set aTR.{u}.carrier} (hO : IsOpen O)
    (hp : ULift.up C.cI9 ∈ O) :
    let E := dXf A C.cJa
    ∃ (e : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞)
      (H : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞)
      (K : Set aTR.{u}.carrier),
      StrictMono e ∧ e 0 ∈ Ioo (-1 : ℝ) 0 ∧
      (∀ (z : aZ) (s : ℝ), s ∈ Ioo (-1 : ℝ) 1 →
        H (C.collar (z, s)) = C.collar (z, e s)) ∧
      H '' closure C.ayh ⊆ C.ayh ∧
      IsCompact K ∧ K ⊆ O ∧ closure (interior K) = K ∧
      ULift.up C.cI9 ∈ interior K ∧
      Kᶜ = E.inverse '' (H '' C.ayh) ∧
      frontier K = E.inverse '' (H '' C.sphere) := by
  classical
  let E := dXf A C.cJa
  let f := (bM7 E isClosed_singleton.isOpen_compl
    C.bC6).toOpenPartialHomeomorph
  have hOs : Oᶜ ⊆ f.source := by
    intro x hx hxp
    exact hx (hxp ▸ hp)
  let core := f '' Oᶜ
  let : CompactSpace aTR.{u}.carrier :=
    isCompact_univ_iff.mp eBc.compact
  have lP : IsCompact core :=
    hO.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn.mono hOs)
  have fWw : core ⊆ C.ayh := by
    rintro _ ⟨x, hx, rfl⟩
    exact f.map_source (hOs hx)
  have hS : C.sphere ⊆ coreᶜ := by
    intro x hx hc
    exact disjoint_left.mp C.bTw hx (Or.inl (fWw hc))
  obtain ⟨e, H, he, he0, hH, hHU, hfix⟩ :=
    aad6 C lP.isClosed.isOpen_compl hS
  let D := H '' C.ayh
  have hD : IsOpen D := H.toHomeomorph.isOpenMap _ C.bC6
  have mBo : closure D = H '' closure C.ayh :=
    (H.toHomeomorph.image_closure _).symm
  have hDc : IsCompact (closure D) := by
    rw [mBo]
    exact (aaeJ C).1.image H.contMDiff.continuous
  have hDs : closure D ⊆ f.target := mBo ▸ hHU
  have aaeK : interior (closure D) = D := by
    rw [mBo]
    change interior (H.toHomeomorph '' closure C.ayh) =
      H.toHomeomorph '' C.ayh
    rw [← H.toHomeomorph.image_interior,
      (aaeI C).1]
  let L := f.symm '' D
  obtain ⟨hL, hLc, dXg, dGN⟩ :=
    f.symm.fqD hD hDc hDs
  have hLs : closure L ⊆ f.source := by
    rw [dXg]
    rintro _ ⟨x, hx, rfl⟩
    exact f.map_target (hDs hx)
  have drQ : interior (closure L) = L := by
    have h := (f.symm.dUd
      (subset_closure.trans hDs)).closure.interior.image_eq
    simp only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] at h
    rw [aaeK, inter_eq_right.mpr (subset_closure.trans hDs),
      inter_eq_right.mpr (interior_subset.trans hLs)] at h
    exact h.symm
  let K := Lᶜ
  have hKO : K ⊆ O := by
    intro x hx
    by_contra hxo
    have hxs : x ∈ f.source := hOs hxo
    have hfx : f x ∈ core := mem_image_of_mem f hxo
    have nT : H (f x) = f x := hfix _ (by simpa using hfx)
    apply hx
    exact ⟨f x, ⟨f x, f.map_source hxs, nT⟩, f.left_inv hxs⟩
  have hpK : ULift.up C.cI9 ∈ interior K := by
    rw [show K = Lᶜ from rfl, interior_compl]
    exact fun h => hLs h rfl
  refine ⟨e, H, K, he, he0, hH, hHU, hL.isClosed_compl.isCompact, hKO, ?_,
    hpK, by simp only [K, compl_compl]; rfl, ?_⟩
  · rw [show K = Lᶜ from rfl, interior_compl, closure_compl, drQ]
  · rw [show K = Lᶜ from rfl, frontier_compl, dGN]
    have bhB : frontier D = H '' C.sphere := by
      change frontier (H.toHomeomorph '' C.ayh) = H.toHomeomorph '' C.sphere
      rw [← H.toHomeomorph.image_frontier, (aaeL C).1]
    rw [bhB]
    rfl
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aajb (r : ℝ) (hr : 0 < r) :
    IsConnected (Metric.ball (0 : cZ) r \ {0}) := by
  let e := OpenPartialHomeomorph.univBall (0 : cZ) r
  have hsource : e.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have htarget : e.target = Metric.ball (0 : cZ) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have hzero : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have himage : e '' ({0} : Set cZ)ᶜ = Metric.ball 0 r \ {0} := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hxs : x ∈ e.source := hsource.symm ▸ Set.mem_univ x
      have hzs : (0 : cZ) ∈ e.source := hsource.symm ▸ Set.mem_univ 0
      refine ⟨htarget ▸ e.map_source hxs, ?_⟩
      intro hy
      have heq : e x = e 0 := (show e x = 0 from hy).trans hzero.symm
      exact hx (e.injOn hxs hzs heq)
    · intro y hy
      have hyt : y ∈ e.target := htarget.symm ▸ hy.1
      refine ⟨e.symm y, ?_, e.right_inv hyt⟩
      intro hz
      have hz0 : e.symm y = 0 := hz
      apply hy.2
      calc
        y = e (e.symm y) := (e.right_inv hyt).symm
        _ = e 0 := congrArg e hz0
        _ = 0 := hzero
  rw [← himage]
  exact (isConnected_compl_singleton_of_one_lt_rank (E := cZ)
    (Module.one_lt_rank_of_one_lt_finrank (by simp [cZ])) (0 : cZ)).image e
      (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn
variable {A : l5.{u}} (B : ahm A)
theorem aajc :
    B.map '' (Metric.ball (0 : cZ) 2 \ {0}) =
      (B.map '' Metric.ball (0 : cZ) 2) \ {B.map 0} := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    intro heq
    have hz0 : z = 0 := by
      calc
        z = B.inverse (B.map z) := (B.tA hz.1).symm
        _ = B.inverse (B.map 0) := congrArg B.inverse (show B.map z = B.map 0 from heq)
        _ = 0 := B.tA (by simp)
    exact hz.2 hz0
  · rintro y ⟨⟨z, hz, hzy⟩, hy⟩
    refine ⟨z, ⟨hz, ?_⟩, hzy⟩
    intro hz0
    exact hy (hzy.symm.trans (congrArg B.map (show z = 0 from hz0)))
theorem aajd :
    IsConnected ((B.map '' Metric.ball (0 : cZ) 2) \ {B.map 0}) := by
  rw [← aajc B]
  exact (aajb 2 (by norm_num)).image B.map
    (B.agA.continuousOn.mono Set.diff_subset)
theorem aaje
    {X : Type*} [Qb X] [T1Space X]
    {C W : Set X} {p : X} (hC : IsPreconnected C) (hpC : p ∈ C)
    (hW : IsOpen W) (hpW : p ∈ W) (hWC : W ⊆ C)
    (bHC : IsPreconnected (W \ {p})) : IsPreconnected (C \ {p}) := by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro u v hu hv hcover hdisjoint
  have mBX : W \ {p} ⊆ u ∪ v :=
    fun x hx => hcover ⟨hWC hx.1, hx.2⟩
  have mBY : (W \ {p}) ∩ (u ∩ v) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hbad : x ∈ (C \ {p}) ∩ (u ∩ v) := ⟨⟨hWC hx.1.1, hx.1.2⟩, hx.2⟩
    simpa only [hdisjoint, Set.mem_empty_iff_false] using hbad
  have kH (a b : Set X) (ha : IsOpen a) (hb : IsOpen b)
      (asK : C \ {p} ⊆ a ∪ b) (iLN : (C \ {p}) ∩ (a ∩ b) = ∅)
      (hWa : W \ {p} ⊆ a) : C \ {p} ⊆ a := by
    have mBZ : C ⊆ (a ∪ W) ∪ (b \ {p}) := by
      intro x hx
      by_cases hxp : x = p
      · exact Or.inl (Or.inr (hxp.symm ▸ hpW))
      · rcases asK ⟨hx, hxp⟩ with hxa | hxb
        · exact Or.inl (Or.inl hxa)
        · exact Or.inr ⟨hxb, hxp⟩
    have mB0 : C ∩ ((a ∪ W) ∩ (b \ {p})) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxC, hxa, hxb, hxp⟩
      have f5u : x ∈ a := hxa.elim id (fun hxW => hWa ⟨hxW, hxp⟩)
      have hbad : x ∈ (C \ {p}) ∩ (a ∩ b) := ⟨⟨hxC, hxp⟩, f5u, hxb⟩
      simpa only [iLN, Set.mem_empty_iff_false] using hbad
    rcases isPreconnected_iff_subset_of_disjoint.mp hC (a ∪ W) (b \ {p})
        (ha.union hW) (hb.inter isOpen_compl_singleton) mBZ mB0 with hall | hall
    · intro x hx
      exact (hall hx.1).elim id (fun hxW => hWa ⟨hxW, hx.2⟩)
    · exact ((hall hpC).2 (Set.mem_singleton p)).elim
  rcases isPreconnected_iff_subset_of_disjoint.mp bHC u v hu hv
      mBX mBY with hlocal | hlocal
  · exact Or.inl (kH u v hu hv hcover hdisjoint hlocal)
  · exact Or.inr (kH v u hv hu (by rwa [Set.union_comm])
      (by rw [Set.inter_comm v u]; exact hdisjoint) hlocal)
theorem aajf (A : l5.{u}) (p : A.carrier) :
    IsConnected (connectedComponent p \ {p}) := by
  obtain ⟨B, hcenter, hsub, _⟩ := qIV A p
    (bDL A p).isOpen mem_connectedComponent
  let W : Set A.carrier := B.map '' Metric.ball (0 : cZ) 2
  have bHC : IsConnected (W \ {p}) := by
    simpa only [hcenter] using aajd B
  have hpW : p ∈ W := ⟨0, by simp, hcenter⟩
  have hWC : W ⊆ connectedComponent p := hsub
  exact ⟨bHC.nonempty.mono (fun x hx => ⟨hWC hx.1, hx.2⟩),
    aaje isConnected_connectedComponent.isPreconnected
      mem_connectedComponent (c4i B) hpW hWC bHC.isPreconnected⟩
theorem aafa (A : l5.{u}) (p : A.carrier) :
    IsPreconnected (connectedComponent p \ {p}) :=
  (aajf A p).isPreconnected
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
theorem qJk
    (A : l5.{u}) (U : TopologicalSpace.Opens A.carrier)
    {X : Type v} [Qb X] [ChartedSpace cZ X]
    (f : X → U) (x : X)
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f) x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := by
  let e := c4e A U (f x)
  let d := bM7 e isOpen_univ U.isOpen
  have hi : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d.symm (f x).val :=
    ⟨d.symm, (f x).property, fun _ _ => rfl⟩
  have hc := h.comp (𝓡 3) U hi
  apply hc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun y => (e.tA (Set.mem_univ (f y))).symm)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S R : Set (Fin (F.event T hT).w6)) (hSR : S ⊆ R)
abbrev efJ := aEE F T hT P R ⊕ (S × Bool)
def gQl : efJ F T hT P S R → cLl F T hT P R
  | .inl y => .inl y
  | .inr a => .inr (dfK F T hT S R hSR a)
noncomputable def efL (j : efJ F T hT P S R) :
    TopologicalSpace.Opens cZ :=
  blE F T hT P R (gQl F T hT P S R hSR j)
noncomputable def dXi (j : efJ F T hT P S R) :
    efL F T hT P S R hSR j → by9 F T hT P R :=
  a5Z F T hT P R (gQl F T hT P S R hSR j)
noncomputable def eZT (j : efJ F T hT P S R) :
    efL F T hT P S R hSR j → by9 F T hT P S :=
  match j with
  | .inl y => aNk F T hT P S ∘ dfJ F T hT P S R hSR ∘
      a9w F T hT P R (.inl y)
  | .inr a => a5Z F T hT P S (.inr a)
theorem mBE (j : efJ F T hT P S R) :
    IsOpenEmbedding (dXi F T hT P S R hSR j) :=
  f4Z F T hT P R (gQl F T hT P S R hSR j)
theorem qJl (j : efJ F T hT P S R) :
    IsOpenEmbedding (eZT F T hT P S R hSR j) := by
  cases j with
  | inl y =>
      exact (dHr F T hT P S).comp
        ((mAu F T hT P S R hSR).comp
          (f40 F T hT P R y))
  | inr a => exact f4Z F T hT P S (.inr a)
theorem qJm (y : aEE F T hT P R) (a : S × Bool)
    (x : auW) :
    aNk F T hT P S (dfJ F T hT P S R hSR y) =
        a5Z F T hT P S (.inr a) x ↔
      aNk F T hT P R y = a5Z F T hT P R
        (.inr (dfK F T hT S R hSR a)) x := by
  rw [f5m, f5m]
  apply and_congr_right
  intro hx
  rw [← qGm F T hT P S R hSR a x hx]
  exact (mAu F T hT P S R hSR).injective.eq_iff
theorem aafU (j k : efJ F T hT P S R)
    (x : efL F T hT P S R hSR j) (y : efL F T hT P S R hSR k) :
    eZT F T hT P S R hSR j x = eZT F T hT P S R hSR k y ↔
      dXi F T hT P S R hSR j x = dXi F T hT P S R hSR k y := by
  cases j with
  | inl a =>
      cases k with
      | inl b =>
          change aNk F T hT P S
              (dfJ F T hT P S R hSR (a9w F T hT P R (.inl a) x)) =
            aNk F T hT P S
              (dfJ F T hT P S R hSR (a9w F T hT P R (.inl b) y)) ↔
            a5Z F T hT P R (.inl a) x =
              a5Z F T hT P R (.inl b) y
          rw [← cLk, ← cLk]
          exact (dHr F T hT P S).injective.eq_iff.trans
            ((mAu F T hT P S R hSR).injective.eq_iff.trans
              (dHr F T hT P R).injective.eq_iff.symm)
      | inr b =>
          change aNk F T hT P S
              (dfJ F T hT P S R hSR (a9w F T hT P R (.inl a) x)) =
            a5Z F T hT P S (.inr b) y ↔
            a5Z F T hT P R (.inl a) x =
              a5Z F T hT P R (.inr (dfK F T hT S R hSR b)) y
          rw [← cLk]
          exact qJm F T hT P S R hSR _ b y
  | inr a =>
      cases k with
      | inl b =>
          change a5Z F T hT P S (.inr a) x =
            aNk F T hT P S
              (dfJ F T hT P S R hSR (a9w F T hT P R (.inl b) y)) ↔
            a5Z F T hT P R (.inr (dfK F T hT S R hSR a)) x =
              a5Z F T hT P R (.inl b) y
          rw [← cLk]
          exact (eq_comm.trans (qJm F T hT P S R hSR _ a x)).trans eq_comm
      | inr b =>
          by_cases hab : a = b
          · subst b
            exact (qJl F T hT P S R hSR (.inr a)).injective.eq_iff.trans
              (mBE F T hT P S R hSR (.inr a)).injective.eq_iff.symm
          · constructor
            · intro h
              exact (Set.disjoint_left.mp (f41 F T hT P S a b hab)
                (Set.mem_range_self x) ⟨y, h.symm⟩).elim
            · intro h
              exact (Set.disjoint_left.mp (f41 F T hT P R
                (dfK F T hT S R hSR a) (dfK F T hT S R hSR b)
                (fun he => hab (aaat F T hT S R hSR he)))
                  (Set.mem_range_self x) ⟨y, h.symm⟩).elim
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
variable {A : l5.{u}} {U : Set A.carrier}
noncomputable def aaax
    (C : bvX .bFK U) :
    ak4 A aqG.{u} U univ := by
  letI := C.az6
  letI := C.aEV
  letI := C.aKT
  let d := C.aZO.some
  exact {
    map := fun x => ULift.up (d (C.inverse x))
    inverse := fun y => C.forward (d.symm y.down)
    aoi := by
      apply subset_antisymm (subset_univ _)
      intro y _
      exact ⟨C.forward (d.symm y.down), C.cBp _, by
        simp only [C.z7, d.apply_symm_apply]
        rfl⟩
    axZ := by
      apply subset_antisymm
      · rintro _ ⟨y, _, rfl⟩
        exact C.cBp _
      · intro x hx
        exact ⟨ULift.up (d (C.inverse x)), mem_univ _, by
          simp only [d.symm_apply_apply, C.tA x hx]⟩
    tA := by
      intro x hx
      simp only [d.symm_apply_apply, C.tA x hx]
    z7 := by
      intro y _
      simp only [C.z7, d.apply_symm_apply]
      rfl
    agA := (dfF vG).comp_contMDiffOn
      (d.contMDiff.comp_contMDiffOn C.yF)
    yF := (C.aa6.comp
      (d.symm.contMDiff.comp (dfG vG))).contMDiffOn }
noncomputable def qGo {p : akp}
    (C : aRl .euclidean p U) :
    ak4 A aQM.{u} U univ := by
  letI := C.az6
  letI := C.aEV
  letI := C.aKT
  let d := C.aZO.some
  exact {
    map := fun x => ULift.up (d (C.forward x))
    inverse := fun y => C.inverse (d.symm y.down)
    aoi := by
      apply subset_antisymm (subset_univ _)
      intro y _
      exact ⟨C.inverse (d.symm y.down), C.auh _, by
        simp only [C.z7, d.apply_symm_apply]
        rfl⟩
    axZ := by
      apply subset_antisymm
      · rintro _ ⟨y, _, rfl⟩
        exact C.auh _
      · intro x hx
        exact ⟨ULift.up (d (C.forward x)), mem_univ _, by
          simp only [d.symm_apply_apply, C.tA x hx]⟩
    tA := by
      intro x hx
      simp only [d.symm_apply_apply, C.tA x hx]
    z7 := by
      intro y _
      simp only [C.z7, d.apply_symm_apply]
      rfl
    agA := (dfF cZ).comp_contMDiffOn
      (d.contMDiff.comp_contMDiffOn C.aa6)
    yF := (contMDiffOn_univ.mp C.yF).comp_contMDiffOn
      (d.symm.contMDiff.comp (dfG cZ)).contMDiffOn }
noncomputable def aaay (C : ae2 U) :
    ak4 A aQM.{u} U {y | 1 < ‖y.down‖} := by
  let D := qGh (show (0 : ℝ) < 1 from zero_lt_one)
  exact {
    map := fun x => ULift.up (D.coordinate (C.inverse x))
    inverse := fun y => C.coordinate (D.inverse y.down)
    aoi := by
      apply subset_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact iKx zero_lt_one (C.auh x hx)
      · intro y hy
        refine ⟨C.coordinate (D.inverse y.down), ?_, ?_⟩
        · exact iKp C (D.auh y.down hy)
        · simp only [C.tA (D.auh y.down hy), D.z7 hy]
          rfl
    axZ := by
      apply subset_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact iKp C (D.auh y.down hy)
      · intro x hx
        refine ⟨ULift.up (D.coordinate (C.inverse x)), ?_, ?_⟩
        · exact iKx zero_lt_one (C.auh x hx)
        · simp only [D.tA (C.auh x hx), C.z7 hx]
    tA := by
      intro x hx
      simp only [D.tA (C.auh x hx), C.z7 hx]
    z7 := by
      intro y hy
      simp only [C.tA (D.auh y.down hy), D.z7 hy]
      rfl
    agA := (dfF cZ).comp_contMDiffOn
      (D.av5.comp C.yF C.auh)
    yF := C.av5.comp
      (D.yF.comp (dfG cZ).contMDiffOn
        (fun _ hy => hy)) (fun y hy => D.auh y.down hy) }
theorem kax {V : Set aQM.{u}.carrier}
    (E : ak4 A aQM.{u} U V)
    (hU : IsOpen U) (hV : IsOpen V) :
    ∃ e : Qa A.carrier aqG.{u}.carrier,
      e.source = U ∧ Ql (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Ql (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  let p : aqG.{u}.carrier := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let d := bM7 E hU hV
  let s := bM7 (qGp p)
    isClosed_singleton.isOpen_compl isOpen_univ
  let e := d.trans s.symm
  refine ⟨e.toOpenPartialHomeomorph, ?_, e.contMDiffOn_toFun, e.contMDiffOn_invFun⟩
  change U ∩ E.map ⁻¹' univ = U
  simp
end PoincareMT.M38
end
