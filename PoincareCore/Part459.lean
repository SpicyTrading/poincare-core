/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import PoincareCore.Part458
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContDiff
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => LinearIndependent
local notation:max "Qk" => IsManifold
local notation:max "Ql" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qe (Qc ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
theorem ugR
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ r : ℝ, 0 < r ∧ ∃ aie ajd : aZI,
      ∃ A : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map),
        ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map
          {p : aW | p 1 ∈ Icc (0 : ℝ) 1} ∧
        ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.map
          {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} ∧
        ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
        A.area = aMt (Q.flow.metric time) c0 c1 ∧
        ∀ᵐ p ∂volume.restrict pJ,
          r * xZ (Q.flow.metric time) A.map p 0 0 =
            r⁻¹ * xZ (Q.flow.metric time) A.map p 1 1 ∧
          xZ (Q.flow.metric time) A.map p 0 1 = 0 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
  let c1 := anB Q (Q.circle.quotient delta) ∘ agM
  let g := Q.flow.metric time
  obtain ⟨m, e, R, T, H0, H1, degree, B, he, hei, yA, hR, -, -, hH0, hH1,
      dyF, eMO, hB, hpos, hsymm, hdiag, r, hr, L, hL, aeW, ai4⟩ :=
    ugS P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku A0 hdelta cQ
  have he1 : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e := he.of_le (by simp)
  obtain ⟨C, hC, atg⟩ := ovw g e he1 B hdiag
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨bound, hbound⟩ := hbounded.exists_norm_le
  have hb : ∀ q, ‖B q‖ ≤ bound := fun q => hbound _ (mem_range_self q)
  obtain ⟨U, hU, hUL, ajN, hU0, hU1⟩ :=
    ugT P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku (Q.circle.quotient 0) (Q.circle.quotient delta)
      he hei yA hR L hL.continuousOn hH0 hH1 dyF eMO g (Q.flow.connection time)
      B hB hb hsymm hpos hC atg hdiag hr ai4
  have hp0' : Function.Periodic c0 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient 0)) (hp0 x)
  have hp1' : Function.Periodic c1 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient delta)) (hp1 x)
  have hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 c0 ∧
      ∀ x, jV (n := (n + 1) + 1) c0 x ≠ 0 := by
    have heq : (fun s => anB Q (Q.circle.quotient 0)
        (ad9 (s + 0))) = c0 := by
      funext s
      simp only [c0, Function.comp_apply, add_zero]
    have h := juJ P Q time ad9 axj a5p
      (Q.circle.quotient 0) 0
    rw [heq] at h
    exact h
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 c1 ∧
      ∀ x, jV (n := (n + 1) + 1) c1 x ≠ 0 := by
    have heq : (fun s => anB Q (Q.circle.quotient delta)
        (agM (s + 0))) = c1 := by
      funext s
      simp only [c1, Function.comp_apply, add_zero]
    have h := juJ P Q time agM aTx bku
      (Q.circle.quotient delta) 0
    rw [heq] at h
    exact h
  have cxW := L.cQq hH0 hH1
  obtain ⟨aie, bb1⟩ := ouz he yA
    (hc0.1.of_le (by norm_num)) hc0.2 cxW.1 L.c9X L.cQr hU
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hU0
  obtain ⟨ajd, bCk⟩ := ouz he yA
    (hc1.1.of_le (by norm_num)) hc1.2 cxW.2 L.c9Y L.cQs hU
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hU1
  obtain ⟨A, ovx, hAL, -⟩ :=
    L.ugU g hp0' hp1' U hU hUL ajN hU0 hU1
  have cQa : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.map S := hL.congr hAL
  obtain ⟨V, hV, dxw, -, -, hVi⟩ :=
    ovy P Q time ad9 agM axj
      aTx hp0 hp1 a5p bku (Q.circle.quotient 0) (Q.circle.quotient delta)
      he hei yA hR L hH0 hH1 dyF eMO g (Q.flow.connection time) B hB hb hsymm
      hpos hC atg hdiag hr ai4
  have hLA : L.annulus.map =ᵐ[volume.restrict S] A.map :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => (hAL hp).symm
  have alH : L.annulus.map ∘ a6B =ᵐ[volume.restrict S]
      A.map ∘ a6B :=
    eq5.quasiMeasurePreserving.ae hLA
  have aa9 := ugV A ovx cQa hV hVi
    (dxw.trans alH)
  have clw := oux he yA
    (hc0.1.of_le (by norm_num)) hc0.2 cxW.1 aa9.1
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num) A.bFl
  have cP1 := oux he yA
    (hc1.1.of_le (by norm_num)) hc1.2 cxW.2 aa9.1
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) A.bLx
  have hdegree := k7M P.circle (fun x => (ad9 x).2)
    (fun x => congrArg Prod.snd (hp0 x)) H0 hH0 dyF
  have abP := ovz P Q e he1 hei yA R hR L
    (he.continuous.comp hc0.1.continuous) (he.continuous.comp hc1.1.continuous)
    hp0' hp1' hH0 hH1 hdegree g B hB hb hpos hdiag hr ai4 hL.continuousOn
  have zQ : A.area = L.annulus.anI B r :=
    L.annulus.ugW A he1 B hdiag hAL
      (ovx.mono interior_subset) hr abP
  have aeF := k62 hc0.1.continuous hp0'
    (fJ5 g (hc0.1.of_le (by norm_num)) hp0')
    hc1.1.continuous hp1'
    (fJ5 g (hc1.1.of_le (by norm_num)) hp1')
  have nT : ∃ D : agw g c0 c1, D.area = A.area := by
    have h := aeF aie ajd
    rw [bb1, bCk] at h
    exact h A
  obtain ⟨D, hD⟩ := nT
  have asM : A.area = aMt g c0 c1 := le_antisymm
    (zQ.trans_le aeW) ((fJ2 D).trans_eq hD)
  refine ⟨r, hr, aie, ajd, ?_⟩
  rw [bb1, bCk]
  exact ⟨A, aa9.1, aa9.2, clw, cP1, asM,
    ovA g hAL abP⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem lc2
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qb d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Ql (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Ql (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6)
    (q : Euler.ali F b)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap q.1) (hzero : phi q.1 = 0)
    (positive : Bool)
    (wD : ∀ᶠ z in 𝓝 q.1, z ∈ ⋃ i, (face i).carrier ↔
      if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
      else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0) :
    avo g F b q.1 =
      if positive then g.agT q.1 (L.symm (1, 0)) (L.symm (0, 1))
      else 2 * Real.pi - g.agT q.1 (L.symm (1, 0)) (L.symm (0, 1)) := by
  classical
  let J := {i : I // q.1 ∈ (face i).carrier}
  have aij (i : J) : ∃! k : Fin 3, F i.1 (b i.1 k) = q.1 :=
    (jlq face F b hsource o7 fq hinj hinter q i.1).mp i.2
  choose k hk ibe using aij
  let c (i : J) := (b i.1).reindex (Equiv.swap 0 (k i))
  have hrange (i : J) : range (c i) = range (b i.1) :=
    (Equiv.swap 0 (k i)).symm.surjective.range_comp (b i.1)
  have agu (i : J) : F i.1 (c i 0) = q.1 := by
    simpa only [c, AffineBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hk i
  have iJ : ∀ᶠ z in 𝓝 q.1, ∀ i, z ∈ (face i).carrier → q.1 ∈ (face i).carrier := by
    rw [eventually_all]
    intro i
    by_cases hi : q.1 ∈ (face i).carrier
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(face i).fF9.isClosed.isOpen_compl.mem_nhds hi] with z hz
      exact fun hm => False.elim (hz hm)
  have ab8 : ∀ᶠ z in 𝓝 q.1,
      z ∈ ⋃ i : J, F i.1 '' convexHull ℝ (range (c i)) ↔
        if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
        else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0 := by
    filter_upwards [wD, iJ] with z hz dm9
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      apply hz.mp
      refine mem_iUnion.mpr ⟨i.1, ?_⟩
      rwa [hrange, ← o7] at hi
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.mpr h)
      refine mem_iUnion.mpr ⟨⟨i, dm9 i hi⟩, ?_⟩
      rwa [hrange, ← o7]
  have hsum := uD9 g
    (fun i : J => F i.1) c (fun i => hF i.1) (fun i => hFi i.1)
    (fun i => by rw [hrange]; exact hsource i.1)
    (fun i j hij => by
      rw [hrange, hrange, ← o7, ← o7]
      exact cW i.1 j.1 (fun heq => hij (Subtype.ext heq)))
    q.1 agu L jw hzero positive ab8
  let term (i : I) := ∑ v : Fin 3,
    if F i (b i v) = q.1 then au8 g (F i) (b i) v else 0
  have hterm (i : J) : term i.1 = au8 g (F i.1) (c i) 0 := by
    dsimp only [term]
    rw [Finset.sum_eq_single (k i)]
    · rw [if_pos (hk i)]
      simp only [c, jlY, Equiv.symm_swap, Equiv.swap_apply_left]
    · intro v _ hv
      exact if_neg (fun heq => hv (ibe i v heq))
    · simp
  have lg5 (i : {i : I // ¬ q.1 ∈ (face i).carrier}) : term i.1 = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    apply if_neg
    intro heq
    apply i.2
    rw [o7]
    exact ⟨b i.1 v, subset_convexHull ℝ _ (mem_range_self v), heq⟩
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : I => q.1 ∈ (face i).carrier) term
  have hs0 : (∑ i : {i : I // ¬ q.1 ∈ (face i).carrier}, term i.1) = 0 :=
    Finset.sum_eq_zero (fun i _ => lg5 i)
  rw [hs0, add_zero] at hsplit
  have ae8 : avo g F b q.1 = ∑ i, term i := by
    unfold avo
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl
  exact ae8.trans (hsplit.symm.trans (by simpa only [hterm] using hsum))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uQG
    {I : Type*} [Fintype I] (g : RiemannianMetric 2 d6)
    (F : I → Qb d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6) (q : d6) :
    0 ≤ avo g F b q := by
  unfold avo
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact Real.arccos_nonneg _
  · exact le_rfl
open Classical in
theorem uMQ
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qb d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Ql (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Ql (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {g : RiemannianMetric 2 d6} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i)))
    {gamma : ℝ → d6} (hg : Qf ℝ ∞ gamma) {T : ℝ}
    (hT : 0 < T) (j6 : gamma 0 = gamma T) (hginj : InjOn gamma (Ico 0 T))
    (l7 : ∀ p ∈ Ioo (0 : ℝ) T, deriv gamma p ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (hcover : (⋃ i, (face i).carrier) = closure U) :
    2 * Real.pi * ((Nat.card (Euler.ali F b) : ℝ) -
        Nat.card (aSA face) + Nat.card I) - Real.pi ≤
      (∫ x in closure U, D.aF x / 2 ∂g.e6) +
        ∑ p : I × Fin 3, if ∀ q : I × Fin 3,
            au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
          a31 D (F p.1) (b p.1) (Q p.1)
            (p.2 + 1) ((p.2 + 1) + 1)
          else 0 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let defect (v : Euler.ali F b) :=
    (if v.1 ∈ gamma '' Icc 0 T then Real.pi else 2 * Real.pi) -
      avo g F b v.1
  have htrace : frontier (⋃ i, (face i).carrier) = gamma '' Icc 0 T := by
    rw [hcover, (caC hU hV hdisj (hfU.trans hfV.symm)).2, hfU]
  have hzero (v : Euler.ali F b) (hv : v.1 ≠ gamma 0) : defect v = 0 := by
    by_cases lhb : v.1 ∈ gamma '' Icc 0 T
    · obtain ⟨p, hp, hpq⟩ := lhb
      have hp0 : 0 < p := lt_of_le_of_ne hp.1 (by
        intro h
        apply hv
        simpa only [← h] using hpq.symm)
      have hpT : p < T := lt_of_le_of_ne hp.2 (by
        intro h
        apply hv
        exact hpq.symm.trans ((congrArg gamma h).trans j6.symm))
      have ayv := uO2 face F b hF hFi hsource
        o7 fq hinj hinter cW g hg j6 hginj ⟨hp0, hpT⟩
        (l7 p ⟨hp0, hpT⟩) hU hV hdisj hfU hfV hcover v hpq.symm
      have hmem : v.1 ∈ gamma '' Icc 0 T := ⟨p, hp, hpq⟩
      simp only [defect, if_pos hmem, ayv, sub_self]
    · have eN0 : v.1 ∈ ⋃ i, (face i).carrier := by
        obtain ⟨⟨i, k⟩, hik⟩ := v.2
        apply mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [o7]
        exact ⟨b i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
      have hvint : v.1 ∈ interior (⋃ i, (face i).carrier) := by
        by_contra h
        exact lhb (htrace ▸ ⟨subset_closure eN0, h⟩)
      have ayv := h9r face F b hF hFi hsource
        o7 fq hinj hinter cW g v hvint
      simp only [defect, if_neg lhb, ayv, sub_self]
  have aDz : (∑ v, defect v) ≤ Real.pi := by
    by_cases hex : ∃ v : Euler.ali F b, v.1 = gamma 0
    · obtain ⟨v, hv⟩ := hex
      rw [Finset.sum_eq_single v]
      · have hmem : v.1 ∈ gamma '' Icc 0 T := ⟨0, ⟨le_rfl, hT.le⟩, hv.symm⟩
        dsimp only [defect]
        rw [if_pos hmem]
        linarith [uQG g F b v.1]
      · intro w _ hw
        apply hzero
        exact fun heq => hw (Subtype.ext (heq.trans hv.symm))
      · simp
    · have ibf : (∑ v, defect v) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        exact hzero v (fun hv => hex ⟨v, hv⟩)
      rw [ibf]
      exact Real.pi_pos.le
  have hgb := h9n face F b hF hFi hsource
    o7 fq hinter cW hT hg.continuous.continuousOn j6 hginj htrace D Q
  change _ + 2 * _ + 2 * (∑ v, defect v) = _ at hgb
  rw [hcover] at hgb
  rw [integral_div]
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT.bWM
theorem d7h
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
    {C : bFA gamma sigma T S U}
    (D : bWM C b)
    (hU : IsOpen U) (hcompact : Qd (closure U))
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∃ R : bLO (closure U),
      ∃ v0 vj v1 : Euler.ali R.coordinates R.basis,
        v0.1 = gamma false 0 ∧ vj.1 = gamma false (T false) ∧ v1.1 = gamma true (T true) := by
  classical
  obtain ⟨_, F, basis, hF, hFi, hsource, aXV, hcover⟩ :=
    D.lfD hU hcompact cW
  let marks : Finset d6 :=
    {gamma false 0, gamma false (T false), gamma true (T true)}
  have hT (e : Bool) : 0 < T e := (D.joined.aJb e).1.trans (D.joined.aJb e).2
  have hmarks : (marks : Set d6) ⊆ closure U := by
    intro p hp
    apply frontier_subset_closure
    rw [cW]
    simp only [marks, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨0, ⟨le_rfl, (hT false).le⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨T false, ⟨(hT false).le, le_rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨T true, ⟨(hT true).le, le_rfl⟩, rfl⟩)
  obtain ⟨R, aeu⟩ := oGB
    F basis hF hFi hsource aXV hcover marks hmarks
  obtain ⟨v0, hv0⟩ := aeu (gamma false 0) (by simp [marks])
  obtain ⟨vj, hvj⟩ := aeu (gamma false (T false)) (by simp [marks])
  obtain ⟨v1, hv1⟩ := aeu (gamma true (T true)) (by simp [marks])
  exact ⟨R, v0, vj, v1, hv0, hvj, hv1⟩
end PoincareMT.bWM
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
namespace b0U
theorem d7h
    {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
    {C : dQC base alpha beta D A B U} (P : b0U C)
    (hU : IsOpen U) (hcompact : Qd (closure U))
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∃ R : bLO (closure U),
      ∃ v0 v1 vT : Euler.ali R.coordinates R.basis,
        v0.1 = base 0 ∧ v1.1 = base D ∧ vT.1 = alpha A := by
  classical
  obtain ⟨_, F, basis, hF, hFi, hsource, aXV, hcover⟩ :=
    P.lfD hU hcompact cW
  let marks : Finset d6 := {base 0, base D, alpha A}
  have hD : 0 < D := (C.radius_pos 0).trans (C.fMa 0)
  have hA : 0 < A := (C.radius_pos 0).trans (C.fMb 0)
  have hmarks : (marks : Set d6) ⊆ closure U := by
    intro p hp
    apply frontier_subset_closure
    rw [cW]
    simp only [marks, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl ⟨0, ⟨le_rfl, hD.le⟩, rfl⟩
    · exact Or.inl ⟨D, ⟨hD.le, le_rfl⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨A, ⟨hA.le, le_rfl⟩, rfl⟩)
  obtain ⟨R, aeu⟩ := oGB
    F basis hF hFi hsource aXV hcover marks hmarks
  obtain ⟨v0, hv0⟩ := aeu (base 0) (by simp [marks])
  obtain ⟨v1, hv1⟩ := aeu (base D) (by simp [marks])
  obtain ⟨vT, hvT⟩ := aeu (alpha A) (by simp [marks])
  exact ⟨R, v0, v1, vT, hv0, hv1, hvT⟩
end b0U
theorem uNB
    {base alpha beta : ℝ → d6}
    (hc : Qf ℝ ∞ base) (ha : Qf ℝ ∞ alpha) (hb : Qf ℝ ∞ beta)
    {D A B : ℝ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (daq : Qj ℝ
      (![deriv base 0, deriv alpha 0] : Fin 2 → d6))
    (dar : Qj ℝ
      (![-deriv base D, deriv beta 0] : Fin 2 → d6))
    (dQk : Qj ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U) (hcompact : Qd (closure U)) :
    ∃ R : bLO (closure U),
      ∃ v0 v1 vT : Euler.ali R.coordinates R.basis,
        v0.1 = base 0 ∧ v1.1 = base D ∧ vT.1 = alpha A := by
  obtain ⟨C⟩ := uNE hc ha hb hD hA hB hci hai hbi
    bqE bqF nZ aM6 aO8 daq dar dQk hU hV hUV cW hfV
  obtain ⟨P⟩ := uNr hc ha hb hci hai hbi cHR bfC bi5
    aM6 aO8 ao6 hU hV hUV cW hfV C
  exact P.d7h hU hcompact cW
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem oEp
    {alpha beta : ℝ → d6} (ha : Qf ℝ ∞ alpha)
    (hb : Qf ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo (0 : ℝ) A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo (0 : ℝ) B, deriv beta t ≠ 0)
    (hinter : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆ {alpha 0, alpha A})
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (bAl : Qj ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : Qj ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) (hcompact : Qd (closure U)) :
    ∃ (m : ℕ) (face : Fin m → auq d6)
      (C : Fin m → Qb Plane d6)
      (b : Fin m → AffineBasis (Fin 3) ℝ Plane),
      (∀ p, Ql (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Ql (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (b p)) ⊆ (C p).source) ∧
      (∀ p, (face p).carrier = C p '' convexHull ℝ (range (b p))) ∧
      (∀ p k, ((face p).boundary k).map = C p ∘
        adz (b p (k.succAbove 0)) (b p (k.succAbove 1))) ∧
      (∀ p q, p ≠ q → (face p).carrier ∩ (face q).carrier ⊆ frontier (face p).carrier) ∧
      (∀ p q, p ≠ q →
        (∃ k l : Fin 3, (face p).carrier ∩ (face q).carrier =
          ((face p).boundary k).map '' Icc (0 : ℝ) 1 ∧
          ((face p).boundary k).map '' Icc (0 : ℝ) 1 =
            ((face q).boundary l).map '' Icc (0 : ℝ) 1) ∨
        ∃ v : Fin 3, (face p).carrier ∩ (face q).carrier ⊆ {C p (b p v)}) ∧
      (⋃ p, (face p).carrier) = closure U ∧
      ∃ v0 v1 : Euler.ali C b, v0.1 = alpha 0 ∧ v1.1 = alpha A := by
  classical
  obtain ⟨n, F, d, p0, p1, hF, hFi, hsource, aXV, wD, hp0, hp1⟩ :=
    uLT ha hb hA hB hai hbi bfC bi5
      hinter hbase j6 bAl bAk hU hV hdisj hfU hfV hcompact
  obtain ⟨marks, R, lV, hcover⟩ :=
    lfl F d hF hFi hsource aXV
  obtain ⟨q0, hq0⟩ := lfd F d R p0 0
  obtain ⟨q1, hq1⟩ := lfd F d R p1 0
  let Child := (i : Fin n) × (R i).mesh.Triangle
  let _ := Fintype.ofFinite Child
  let index := Fintype.equivFin Child
  let face (p : Fin (Fintype.card Child)) := (R (index.symm p).1).face (index.symm p).2
  let C (p : Fin (Fintype.card Child)) := F (index.symm p).1
  let b (p : Fin (Fintype.card Child)) :=
    acE (R (index.symm p).1).mesh (index.symm p).2
  have agu (q : Euler.ali (fun s : Child => F s.1)
      (fun s => acE (R s.1).mesh s.2)) :
      ∃ v : Euler.ali C b, v.1 = q.1 := by
    obtain ⟨⟨s, k⟩, hsk⟩ := q.property
    refine ⟨Euler.crz C b (index s) k, ?_⟩
    change F (index.symm (index s)).1
      (acE (R (index.symm (index s)).1).mesh
        (index.symm (index s)).2 k) = q.1
    rw [index.symm_apply_apply]
    exact hsk
  obtain ⟨v0, hv0⟩ := agu q0
  obtain ⟨v1, hv1⟩ := agu q1
  refine ⟨Fintype.card Child, face, C, b, fun p => hF _, fun p => hFi _,
    fun p => (R (index.symm p).1).ayI (index.symm p).2,
    fun p => (R (index.symm p).1).aCZ (index.symm p).2,
    fun p k => (R (index.symm p).1).amf (index.symm p).2 k, ?_, ?_, ?_,
    v0, v1, hv0.trans (hq0.trans hp0), hv1.trans (hq1.trans hp1)⟩
  · intro p q hpq
    exact (lV (index.symm p) (index.symm q)
      (fun h => hpq (index.symm.injective h))).2
  · intro p q hpq
    exact (lV (index.symm p) (index.symm q)
      (fun h => hpq (index.symm.injective h))).1
  · rw [← wD, ← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨index p, ?_⟩
      change x ∈ ((R (index.symm (index p)).1).face (index.symm (index p)).2).carrier
      rw [index.symm_apply_apply]
      exact hp
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wdp
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qa M]
            [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
            [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            Qd (univ : Set M) → ¬ aWx K →
            aRm K → ∀ b : ℝ,
            ∃ t : ℝ, t < min b 0 ∧ ∃ p : M,
              ∃ A : aFS K p t,
                ∃ kind : bay,
                  Nonempty (aDp kind (univ : Set M)) ∧
                  ∃ T : cgx (A.target.flow.metric 0),
                    T.carrier = univ ∧ T.as9.epsilon = epsilon ∧
                    T.azi.epsilon = epsilon ∧ T.iG.epsilon = epsilon ∧
                    T.as9.aan ≤ C ∧ T.azi.aan ≤ C := by
  obtain ⟨bL6, hA, cQ, aya⟩ :=
    wdh P
  obtain ⟨baE, hG, _, ahv⟩ := pdV P
  refine ⟨min bL6 baE, lt_min hA hG,
    (min_le_left _ _).trans cQ, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C, hC, cbC⟩ := aya epsilon hepsilon (hε.trans (min_le_left _ _))
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K hcompact aLq hno b
  obtain ⟨t, ht, p, A, _, htwo, hcover⟩ := cbC K hcompact aLq hno b
  obtain ⟨kind, model, ⟨shape⟩⟩ := ahv A.target hepsilon
    (hε.trans (min_le_right _ _)) hC hcompact hcover
  exact ⟨t, ht, p, A, kind, model, shape.wdr htwo⟩
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem wds
    (P : aJL.{u})
    (K : oz 3 M) (hcompact : Qd (univ : Set M))
    (aLq : ¬ aWx K)
    (hno : aRm K) :
    ∃ kind : bay,
      Nonempty (aDp kind (univ : Set M)) := by
  obtain ⟨l8, hε₀, _, acg⟩ :=
    wdp P
  obtain ⟨_, _, cbC⟩ := acg l8 hε₀ le_rfl
  obtain ⟨_, _, _, _, kind, model, _⟩ := cbC K hcompact aLq hno 0
  exact ⟨kind, model⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wgi
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
          ∀ {M : Type u} [Qa M]
            [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
            [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ aWx K → Qd (univ : Set M) →
            aRm K →
            (∀ x : M, au4 (K.flow.metric 0) univ <
              D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) ∨
            (∀ p : M,
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              cbF K epsilon C p) := by
  classical
  obtain ⟨l8, hε₀, cQ, eSo⟩ :=
    wgm P
  obtain ⟨kappa, aaS, hnc⟩ := P.boU
  refine ⟨l8, hε₀, cQ, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C, D, hC, hD, abo⟩ := eSo epsilon hepsilon hε kappa aaS
  obtain ⟨B, hB, hbound⟩ := peW P hD.le
  refine ⟨C, B, hC, hB, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact hno
  by_cases fj8 : ∃ p : M,
      Real.sqrt ((K.flow.connection 0).aF p) *
        au4 (K.flow.metric 0) univ ≤ D
  · obtain ⟨p, hp⟩ := fj8
    exact Or.inl (hbound K p aLq hcompact hp)
  · exact Or.inr (fun p => abo K p (hnc K aLq) hcompact hno
      (lt_of_not_ge (fun hp => fj8 ⟨p, hp⟩)))
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
noncomputable def pcV
    (K : oz 3 M) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) (hC : 0 < C)
    (hcover : ∀ p : M,
      (∃ N : amh K 0 epsilon, N.center = p) ∨
      cbF K epsilon C p) :
    avV (K.flow.metric 0) where
  epsilon := epsilon
  epsilon_pos := hepsilon
  bIU := 1 / 200
  cgC := by norm_num
  ca8 := le_rfl
  aBZ := cQ
  aan := C
  axN := hC
  X := univ
  bho := isConnected_univ
  vP := range (fun N : amh K 0 epsilon => N.adU)
  caps := {A | A.epsilon = epsilon ∧ A.aan ≤ C ∧
    ∀ x ∈ A.carrier, x ∉ A.core →
      ∃ N : amh K 0 epsilon, N.center = x}
  cAT := by
    intro p _
    rcases hcover p with ⟨N, hN⟩ | ⟨A, hA, hAC, hp, ad6⟩
    · exact Or.inl ⟨N.adU, mem_range_self N, N.bhz.trans hN⟩
    · exact Or.inr ⟨A, ⟨hA, hAC, ad6⟩, hp⟩
  aR8 := by
    rintro N ⟨E, rfl⟩
    exact E.aZU
  aPS := fun _ hA => hA.1
  bFU := fun _ hA => hA.2.1
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wef
    (P : aJL.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
        [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) {epsilon : ℝ},
        0 < epsilon → epsilon ≤ atS → Qd (univ : Set M) →
        ∃ p : M, ¬ ∃ N : amh K 0 epsilon, N.center = p := by
  classical
  obtain ⟨atS, hP5, cQ, hclosed⟩ :=
    pdV P
  refine ⟨atS, hP5, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon hepsilon hε hcompact
  by_contra hnone
  have awx : ∀ p : M, ∃ N : amh K 0 epsilon, N.center = p := by
    intro p
    by_contra hp
    exact hnone ⟨p, hp⟩
  obtain ⟨_, _, ⟨shape⟩⟩ := hclosed K hepsilon hε (by norm_num : (0 : ℝ) < 1)
    hcompact (fun p => Or.inl (awx p))
  cases shape with
  | cRN A B _ _ _ hA _ => exact not_le_of_gt A.gCC hA
  | cRO T _ _ _ _ hA _ => exact not_le_of_gt T.as9.gCC hA
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv.bL7
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  {H : adv E} {T : ∀ k, aqf (H.segment k)}
  {A1 : ℝ} {hA1 : 0 < A1} {phi : ℕ → ℕ}
  {G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))}
  {q : G.f9.carrier} {a : ℝ}
  (D : bL7 H T A1 hA1 phi G q a)
def bfP (k : ℕ) : ℕ := phi (G.subsequence (k + D.offset))
def domain : Set (Qc ℝ (Fin 3)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact ball (extChartAt (𝓡 3) q q) (2 * D.radius)
theorem aHN : IsOpen D.domain := isOpen_ball
instance ae3d : Nonempty D.domain := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact ⟨⟨extChartAt (𝓡 3) q q, mem_ball_self (by linarith [D.radius_pos])⟩⟩
def af8 (k : ℕ) : D.domain → H.aJJ T A1 (D.bfP k) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact fun x => G.embedding (k + D.offset) ((extChartAt (𝓡 3) q).symm x.val)
theorem oUf (k : ℕ) :
    letI := D.aHN.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (D.af8 k) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  apply G.oPB q (k + D.offset) D.domain D.aHN
  · exact ball_subset_closedBall.trans D.target
  · exact (image_mono ball_subset_closedBall).trans (D.exhaustion k)
theorem oUe (k : ℕ) (x : D.domain) :
    (D.af8 k x).val.val ∈
      ((E (D.bfP k + H.shift)).flow.metric
        (E (D.bfP k + H.shift)).time).ball
        (D.b9 k).center ((D.b9 k).scale * (epsilon⁻¹ / 16)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact D.capture k x.val (ball_subset_closedBall x.property)
theorem jDf (k : ℕ) (x : D.domain) :
    (D.af8 k x).val.val ∈ (D.b9 k).carrier := by
  let N := bPt (D.b9 k) D.gyM
  have hball := D.oUe k x
  have aao : (D.b9 k).scale * (epsilon⁻¹ / 16) ≤ N.scale * N.epsilon⁻¹ / 8 := by
    change (D.b9 k).scale * (epsilon⁻¹ / 16) ≤ (D.b9 k).scale * epsilon⁻¹ / 8
    have hpos := mul_pos (D.b9 k).iO (inv_pos.mpr (D.b9 k).epsilon_pos)
    linarith
  exact (N.fOC N.aay
    (hball.trans_le (ENNReal.ofReal_le_ofReal aao))).1
def fOZ (k : ℕ) : D.domain → ak9 (D.b9 k) :=
  zS.fOH (D.b9 k) D.domain
    (fun x => (D.af8 k x).val.val) (D.jDf k)
theorem lpU (k : ℕ) :
    letI := D.aHN.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (D.fOZ k) :=
  zS.ifz (D.b9 k)
    D.domain D.aHN (fun x => (D.af8 k x).val.val)
    (H.jDc T A1 (D.bfP k)
      D.domain D.aHN (D.af8 k) (D.oUf k))
    (D.jDf k)
def parametrization (k : ℕ) : Qc ℝ (Fin 3) → ak9 (D.b9 k) :=
  aeT (fun _ : Unit => D.domain) (fun _ => D.aHN)
    (i := ()) (D.fOZ k)
@[simp] theorem oUd (k : ℕ) (x : D.domain) :
    D.parametrization k x = D.fOZ k x :=
  a6H (fun _ : Unit => D.domain) (fun _ => D.aHN) _ x
theorem da6 (k : ℕ) :
    Ql (𝓡 3) (𝓡 3) ∞ (D.parametrization k) D.domain := by
  let := D.aHN.isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact caY (fun _ : Unit => D.domain) (fun _ => D.aHN)
    (D.lpU k).contMDiff
set_option maxHeartbeats 1000000 in
theorem idH (k : ℕ) {x : Qc ℝ (Fin 3)}
    (hx : x ∈ D.domain) : (mfderiv (𝓡 3) (𝓡 3) (D.parametrization k) x).IsInvertible := by
  let := D.aHN.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hd := cRn (fun _ : Unit => D.domain)
    (fun _ => D.aHN) (i := ()) ⟨x, hx⟩
      ((D.lpU k).contMDiff ⟨x, hx⟩)
  rw [show mfderiv (𝓡 3) (𝓡 3) (D.parametrization k) x =
    mfderiv (𝓡 3) (𝓡 3) (D.fOZ k) ⟨x, hx⟩ from hd]
  exact ⟨(D.lpU k ⟨x, hx⟩).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩
theorem fOY (k : ℕ) :
    a / 8 ≤ (E (D.bfP k + H.shift)).flow.scalar
      ⟨(E (D.bfP k + H.shift)).time,
        (E (D.bfP k + H.shift)).basepoint⟩ * (D.b9 k).scale ^ 2 / 4 := by
  have h := D.lpT k
  change a / 2 ≤ (E (D.bfP k + H.shift)).flow.scalar
    ⟨(E (D.bfP k + H.shift)).time,
      (E (D.bfP k + H.shift)).basepoint⟩ * (D.b9 k).scale ^ 2 at h
  linarith
def bhu (k : ℕ) : bY 3 (ak9 (D.b9 k)) (Icc (-(a / 8)) 0) :=
  zS.bye (D.b9 k) (D.raw k)
    ((E (D.bfP k + H.shift)).flow.scalar
      ⟨(E (D.bfP k + H.shift)).time, (E (D.bfP k + H.shift)).basepoint⟩)
    (H.aez (D.bfP k)) (a / 8) (by linarith [D.iO])
    (D.fOY k)
set_option maxHeartbeats 1800000 in
theorem gyN :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ k, EqOn (((D.bhu k).metric 0).c7 (D.parametrization k))
      ((H.apK T A1 (D.bfP k)).c7
        (G.embedding (k + D.offset) ∘ (extChartAt (𝓡 3) q).symm)) D.domain := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro k z hz
  have ht := H.vk8 T A1 (D.bfP k)
    D.domain D.aHN (D.af8 k) (D.oUf k)
    (D.b9 k) (D.raw k) (D.jDf k) (a / 8)
    (by linarith [D.iO]) (D.fOY k) hz
  apply ht.trans
  have iJ : aeT (fun _ : Unit => D.domain) (fun _ => D.aHN)
      (i := ()) (D.af8 k) =ᶠ[𝓝 z]
        G.embedding (k + D.offset) ∘ (extChartAt (𝓡 3) q).symm := by
    filter_upwards [D.aHN.mem_nhds hz] with y hy
    exact a6H (fun _ : Unit => D.domain)
      (fun _ => D.aHN) (D.af8 k) ⟨y, hy⟩
  ext v w
  change (H.apK T A1 (D.bfP k)).inner
    (aeT (fun _ : Unit => D.domain) (fun _ => D.aHN)
      (i := ()) (D.af8 k) z)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => D.domain) (fun _ => D.aHN)
        (i := ()) (D.af8 k)) z v)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => D.domain) (fun _ => D.aHN)
        (i := ()) (D.af8 k)) z w) = _
  rw [iJ.self_of_nhds, iJ.mfderiv_eq]
  rfl
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
theorem oT6 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∀ W : baH H,
          (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ ≤ W.radius := by
  obtain ⟨l8, hpos, cQ, hbound⟩ :=
    vkt.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W
  by_contra hnot
  have hAr : W.radius < (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ :=
    lt_of_not_ge hnot
  have vkM : ∀ᶠ j : ℕ in atTop,
      W.radius + 1 / ((j : ℝ) + 1) <
        (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ := by
    have ht : Tendsto (fun j : ℕ => W.radius + 1 / ((j : ℝ) + 1))
        atTop (𝓝 W.radius) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := W.radius)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ht.eventually (gt_mem_nhds hAr)
  have abo : ∀ᶠ j : ℕ in atTop, 64 * (max C 2) ^ 2 < (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨j, hbj, hs, hd⟩ :=
    ((W.eP1.tendsto_atTop.eventually (hbound H W.iG hepsilon)).and
      (vkM.and abo)).exists
  have hrpos : 0 < (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ :=
    W.radius_pos.trans hAr
  have hball : W.cmg j ∈ (H.aAj W.iG (W.ac2 j)).ball
      (H.aGj W.iG (W.ac2 j))
      ((7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) := by
    change (H.aAj W.iG (W.ac2 j)).edist
      (H.aGj W.iG (W.ac2 j)) (W.cmg j) < _
    have he := (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr
      ((W.jDa j).trans hs)
    simpa only [ENNReal.ofReal_toReal
      (H.ePX W.iG (W.ac2 j) _ _)] using he
  exact (not_lt_of_ge (hbj (W.cmg j) hball)) (hd.trans (W.jDb j))
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
theorem vms
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ {A1 : ℝ} (hA1 : 0 < A1),
          (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 ≤ A1 →
          (∀ r < A1, iG.cAR
            (fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal)
            (fun k x => (H.bCP T k).aF x) r) →
          ∀ phi : ℕ → ℕ, StrictMono phi →
            Nonempty (asG
              (fun k => H.apK T A1 (phi k))
              (fun k => H.aAk T A1 hA1 (phi k))) := by
  classical
  obtain ⟨bg9, hCpos, cz5, kq⟩ :=
    vk3 P
  obtain ⟨b1j, kappa, aF8, _hNsmall, aaS, ark⟩ :=
    vke P
  refine ⟨min bg9 b1j, lt_min hCpos aF8,
    (min_le_left _ _).trans cz5, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 hbase aqb phi jw
  let (k : ℕ) : PreconnectedSpace (H.aJJ T A1 k) :=
    (H.oTU T A1 hA1 k).toPreconnectedSpace
  let (k : ℕ) : MetricSpace (H.aJJ T A1 k) := by
    let g := H.apK T A1 k
    letI : Bundle.RiemannianBundle
        (Qg (𝓡 3) : H.aJJ T A1 k → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (Qc ℝ (Fin 3))
        (Qg (𝓡 3) : H.aJJ T A1 k → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    letI : EMetricSpace (H.aJJ T A1 k) :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) (H.aJJ T A1 k)
    exact EMetricSpace.toMetricSpace (fun x y => g.edist_ne_top x y)
  let D : ∀ k, aO (H.apK T A1 k) :=
    fun k => Classical.choice (ctC (H.apK T A1 k))
  have oQ : 0 < epsilon := by
    rw [← (T 0).aaX]
    exact (T 0).iG.epsilon_pos
  have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have l7 : 0 < ((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) / 2 := by positivity
  obtain ⟨V, hV, z9⟩ := H.oTX T A1
  apply u8T
    (fun k => H.apK T A1 (phi k)) (fun k => D (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))
    (by norm_num) (fun _ _ _ => rfl) l7 (by norm_num : (0 : ℝ) < 1)
    aaS hV.le
  · exact Eventually.of_forall (fun k =>
      H.vj5 T A1 hA1 hbase (phi k))
  · exact Eventually.of_forall (fun k => z9 (phi k))
  · exact Eventually.of_forall (fun k => ark H T A1 hA1
      (hepsilon.trans (min_le_right _ _)) (phi k) (D (phi k)))
  · intro delta hdelta l
    obtain ⟨B, hB, hbound⟩ := kq H T
      (hepsilon.trans (min_le_left _ _)) hA1 D aqb delta hdelta l
    exact ⟨B, hB, jw.tendsto_atTop.eventually hbound⟩
set_option maxHeartbeats 800000 in
theorem u7e
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∃ W : baH H,
          ∃ G : asG
            (fun k => H.apK W.iG W.radius (W.ac2 k))
            (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k)),
            sSup {r : ℝ | iG.cAR
              (fun k x => ((H.aAj W.iG (W.ac2 (G.subsequence k))).edist
                (H.aGj W.iG (W.ac2 (G.subsequence k))) x).toReal)
              (fun k x => (H.bCP W.iG
                (W.ac2 (G.subsequence k))).aF x) r} = W.radius := by
  obtain ⟨fO5, bx1, _hWsmall, eP3⟩ :=
    vmt P
  obtain ⟨baE, bbN, c9O, apj⟩ :=
    vms P
  refine ⟨min fO5 baE, lt_min bx1 bbN,
    (min_le_right _ _).trans c9O, ?_⟩
  intro epsilon C A E H hepsilon
  obtain ⟨W⟩ := eP3 H (hepsilon.trans (min_le_left _ _))
  obtain ⟨G⟩ := apj H W.iG (hepsilon.trans (min_le_right _ _))
    W.radius_pos W.oUH W.cHP W.ac2 W.eP1
  refine ⟨W, G, ?_⟩
  exact iG.vmu
    (fun k x => ((H.aAj W.iG k).edist (H.aGj W.iG k) x).toReal)
    (fun k x => (H.bCP W.iG k).aF x)
    (φ := W.ac2) (ψ := G.subsequence) W.radius_pos
    W.cHP W.eP1 W.cmg
    (fun j => ⟨W.jDa j, W.jDb j⟩) G.ahP
end PoincareMT.nF.adv
namespace PoincareMT.nF
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
theorem oVh :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (W : baH H) (B : ℝ),
        ∀ᶠ k in atTop, ∀ N : d9
          ((E (W.ac2 k + H.shift)).flow.metric
            (E (W.ac2 k + H.shift)).time),
          N.epsilon ≤ oB → (W.cmg k).val ∈ N.carrier →
          ∀ x ∈ N.carrier,
            B < (H.bCQ (W.ac2 k)).aF x := by
  obtain ⟨oB, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W B
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * B))]
    with k hk
  intro N oQ hp x hx
  have z8 := hratio _ _
    ((E (W.ac2 k + H.shift)).flow.connection
      (E (W.ac2 k + H.shift)).time) N oQ (W.cmg k).val hp x hx
  have aiA :
      (H.bCQ (W.ac2 k)).aF
        (W.cmg k).val ≤
      2 * (H.bCQ (W.ac2 k)).aF x := by
    rw [H.b57, H.b57, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right z8 (H.aez (W.ac2 k)).le
  have tW := W.jDb k
  rw [H.etH] at tW
  linarith only [hk, tW, aiA]
set_option maxHeartbeats 1600000 in
theorem vlF :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (W : baH H)
        (G : asG
          (fun k => H.apK W.iG W.radius (W.ac2 k))
          (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
        letI := G.f9.topologicalSpace
        letI := G.f9.chartedSpace
        letI := G.f9.isManifold
        ∀ (_D0 : aO G.adP) (K : Set G.f9.carrier),
          IsCompact K → ∀ (sigma : ℕ → ℕ), StrictMono sigma →
          ∀ᶠ k in atTop, ∀ N : d9
            ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
              (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time),
            N.epsilon ≤ oB →
            (W.cmg (G.subsequence (sigma k))).val ∈ N.carrier →
            Disjoint N.carrier ((fun x => (G.embedding (sigma k) x).val.val) '' K) := by
  obtain ⟨oB, hpos, cQ, tW⟩ := oVh.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 K hK sigma oO
  obtain ⟨B, _, hB⟩ := H.jDg
    W.iG W.radius W.radius_pos W.ac2 G D0 K hK
  have lqN := G.ahP.comp oO
  filter_upwards [oO.tendsto_atTop.eventually hB,
    lqN.tendsto_atTop.eventually (tW H W B)] with k hk igj
  intro N oQ hp
  apply disjoint_left.mpr
  rintro x hx ⟨y, hy, rfl⟩
  exact (not_lt_of_ge ((le_abs_self _).trans (hk y hy))) (igj N oQ hp _ hx)
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem x9B
    (P : eyc.{u}) : l6I.{u} := by
  classical
  refine ⟨P.dpz, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T I G H L N bridge
  by_cases hempty : I.bjz = ∅
  · exact bridge.x9C hempty
  · have lP : I.bjz.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    by_cases cQ : H.constant ≤ 99
    · exact bridge.x9D P lP cQ
    · apply bridge.pUU P lP
      intro K hK e
      have jD : I.rho < H.r₀ := bridge.l6J.symm ▸ I.fZB
      have hconstant : 8 ≤ H.constant := by linarith
      have nW : ∃ x ∈ K.component, N.limit.arD x ≤ I.rho⁻¹ ^ 2 := hK
      rcases N.limit.x9E
        bridge.cKf bridge.eV3 K e I.rho I.rho_pos jD
        (by linarith) nW with cTB | eae
      · obtain ⟨horn, xO, htail, hdisjoint, aj7, fq⟩ := cTB
        refine ⟨horn, fq, ?_, xO, ?_, htail⟩
        · intro x hx
          rw [← N.limit.bcI]
          have hpos : 0 < H.constant * I.rho⁻¹ ^ 2 :=
            mul_pos H.an2 (sq_pos_of_pos (inv_pos.mpr I.rho_pos))
          nlinarith [aj7 x hx]
        · simpa only [N.limit.bcI] using hdisjoint
      · obtain ⟨n, X, Y, hX, hconnected, xO, htail, amp,
          hbound, cka, cW, afk0, hXY, l6K, l6L, daI, nZ⟩ := eae
        have kZ : ∀ D : Set ℝ, Qd D →
            Qd ((N.limit.extension.extended.connection T).aF ⁻¹' D) := by
          simpa only [N.limit.bcI] using N.limit.fYN
        have hY := e.x9F kZ Y hX cW hXY n htail
        by_cases pUV : ∃ p ∈ Y.iG.carrier,
            N.limit.arD p ≤ I.rho⁻¹ ^ 2
        · obtain ⟨p, hp, dAR⟩ := pUV
          have hpK : p ∈ K.component := hY ▸ Y.iG_subset hp
          obtain ⟨horn, iz5, iz6, iz7, aj7, fq⟩ :=
            N.limit.x9G
              bridge.cKf bridge.eV3 K e Y hX cW hXY n htail
              I.rho I.rho_pos jD hconstant hp hpK dAR
          refine ⟨horn, fq, ?_, iz5, ?_, iz6⟩
          · simpa only [N.limit.bcI] using aj7
          · simpa only [N.limit.bcI] using iz7
        · have x9H : ∀ x ∈ Y.iG.carrier,
              I.rho⁻¹ ^ 2 < N.limit.arD x := by
            intro x hx
            exact lt_of_not_ge (fun h => pUV ⟨x, hx, h⟩)
          obtain ⟨p, hpK, dAR⟩ := nW
          have edf : p ∈ Y.cap.carrier := by
            have hpY : p ∈ Y.carrier := hY.symm ▸ hpK
            rw [Y.aCZ_union] at hpY
            exact hpY.resolve_right (fun hp => (x9H p hp).not_ge dAR)
          have hq : H.r₀⁻¹ ^ 2 < I.rho⁻¹ ^ 2 := by
            have hi := (inv_lt_inv₀ H.cnQ I.rho_pos).mpr jD
            nlinarith [inv_pos.mpr H.cnQ, inv_pos.mpr I.rho_pos]
          have awx : ∀ x ∈ K.component,
              2 * H.constant * I.rho⁻¹ ^ 2 ≤ N.limit.arD x →
              ∃ S : aIR N.limit.extension (anJ * H.epsilon), S.center = x := by
            intro x hx cfY
            apply N.limit.x9I K e Y hY
              l6K daI (I.rho⁻¹ ^ 2) edf dAR hx ?_ cfY
            have hqpos : 0 < I.rho⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr I.rho_pos)
            nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
          obtain ⟨horn, iz5, iz6, iz7, aj7, fq⟩ :=
            N.limit.x9J
              bridge.cKf bridge.eV3 K e I.rho I.rho_pos
              (by linarith) hK awx
          refine ⟨horn, fq, ?_, iz5, ?_, iz6⟩
          · intro x hx
            rw [← N.limit.bcI]
            have hpos : 0 < H.constant * I.rho⁻¹ ^ 2 :=
              mul_pos H.an2 (sq_pos_of_pos (inv_pos.mpr I.rho_pos))
            nlinarith [aj7 x hx]
          · simpa only [N.limit.bcI] using iz7
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
@[instance_reducible] private noncomputable def lS2 :
    Qi (V →L[ℝ] ℝ) := inferInstance
attribute [local instance] lS2
@[instance_reducible] private noncomputable def c1t :
    Qi (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
attribute [local instance] c1t
theorem xdI
    {g : RiemannianMetric 3 V} (D : aO g) (x : V) :
    D.aah 1 x =
      cqX
        (Matrix.of (fun i j : Fin 3 => g.inner x
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        (fun a : Fin 5 → Fin 3 => D.j7 D.wX x
          (fun r => EuclideanSpace.basisFun (Fin 3) ℝ (a r))) := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : V → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b : Module.Basis (Fin 3) ℝ (Qg (𝓡 3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨A, hA⟩ := (D.bdw
    D.enb 1).1 x
  have h := ocW A b (g.orthonormalBasis x)
  simp_rw [← hA] at h
  exact h.symm
theorem xaI
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → V) (p : V)
    (nQ : ∀ m ≤ 3, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => (aiq k).aah 1 (adQ k)) atTop
      (𝓝 (D.aah 1 p)) := by
  have hzero : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V
      (V →L[ℝ] V →L[ℝ] ℝ)).continuous.tendsto _).comp (nQ 0 (by omega))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have d7 (i j : Fin 3) : Tendsto (fun k => (aa1 k).inner (adQ k)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
      atTop (𝓝 (g.inner p (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin 3) ℝ j)).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ)
        (EuclideanSpace.basisFun (Fin 3) ℝ i)).continuous.tendsto _).comp hzero)
  have aqt (a : Fin 5 → Fin 3) : Tendsto
      (fun k => (aiq k).j7 (aiq k).wX (adQ k)
        (fun r => EuclideanSpace.basisFun (Fin 3) ℝ (a r))) atTop
      (𝓝 (D.j7 D.wX p
        (fun r => EuclideanSpace.basisFun (Fin 3) ℝ (a r)))) := by
    have heq : (fun r => EuclideanSpace.basisFun (Fin 3) ℝ (a r)) =
        ![EuclideanSpace.basisFun (Fin 3) ℝ (a 0),
          EuclideanSpace.basisFun (Fin 3) ℝ (a 1),
          EuclideanSpace.basisFun (Fin 3) ℝ (a 2),
          EuclideanSpace.basisFun (Fin 3) ℝ (a 3),
          EuclideanSpace.basisFun (Fin 3) ℝ (a 4)] := by
      funext r
      fin_cases r <;> rfl
    rw [heq]
    exact xaa aiq D adQ p _ _ _ _ _ nQ
  have hdet : (Matrix.of (fun i j : Fin 3 => g.inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j))).det ≠ 0 := by
    let : Bundle.RiemannianBundle (Qg (𝓡 3) : V → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let b : Module.Basis (Fin 3) ℝ (Qg (𝓡 3) p) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    change (Matrix.gram ℝ b).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  simp_rw [xdI]
  exact g7M d7 aqt hdet
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w93
    (g : ℕ → RiemannianMetric 3 cZ)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (g k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (g k).inner x u v)
    (hcomplete : ∀ k, mC (g k)) (D : ∀ k, aO (g k))
    (hsec : ∀ k, (D k).ahW)
    (a b : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hcenter : Tendsto (fun k =>
      avv (g k) (nY k) (hcomplete k) (a k) ^ 2) atTop (𝓝 2))
    {L : ℝ} (hL : 0 ≤ L) (ad6 : ∀ᶠ k in atTop, |b k - a k| ≤ L) :
    Tendsto (fun k => avv (g k) (nY k) (hcomplete k) (b k) ^ 2)
      atTop (𝓝 2) := by
  let f k := avv (g k) (nY k) (hcomplete k)
  have hroot : Tendsto (fun k => f k (a k)) atTop (𝓝 (Real.sqrt 2)) := by
    have h := (Real.continuous_sqrt.tendsto 2).comp hcenter
    apply h.congr'
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with k hk
    exact Real.sqrt_sq (cTg (g k) (nY k) (hcomplete k) hk).le
  have hratio : Tendsto (fun k => f k (a k) / a k) atTop (𝓝 0) := hroot.div_atTop ha
  have hbound : ∀ᶠ k in atTop, |f k (b k) - f k (a k)| ≤ f k (a k) / a k * L := by
    filter_upwards [ha.eventually (eventually_gt_atTop (L + 1)), ad6] with k hk hc
    have hak : 0 < a k := lt_trans (by positivity : (0 : ℝ) < L + 1) hk
    have hbk : 0 < b k := by linarith [(abs_le.mp hc).1]
    exact (w9u (g k) (nY k) (hcomplete k)
      (D k) (hsec k) hak hbk).trans (mul_le_mul_of_nonneg_left hc
        (div_nonneg (cTg (g k) (nY k) (hcomplete k) hak).le hak.le))
  have hdiff : Tendsto (fun k => f k (b k) - f k (a k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound)
    simpa only [zero_mul] using hratio.mul_const L
  have hf : Tendsto (fun k => f k (b k)) atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hroot
  simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hf.pow 2
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w9Z (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ {g₀ : k5}
      (E : agj g₀)
      (NC : cSS E.flow)
      (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (_htone : Tendsto t atTop (𝓝 1))
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
      (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)) (kappa : ℝ)
      (A : bPZ L.limit kappa),
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ (epsilon C : ℝ) (N : d93 A.solution 0 L.limit.base epsilon C),
      epsilon ≤ delta → ∀ j : ℕ, closure N.cap.carrier ⊆ L.exhaustion.space j →
      ∀ᶠ k in atTop, aRg
        (F := aNe E.flow.base.flow) (t (L.subsequence k))
        ((ase (ht (L.subsequence k))).symm (x (L.subsequence k)))
        epsilon (8 * C + 16 / NC.kappa) := by
  obtain ⟨delta, hdelta, aE3⟩ := w90 P
  refine ⟨delta, hdelta, ?_⟩
  intro g₀ E NC t x ht htone hR L kappa A
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro epsilon C N he j agz
  obtain ⟨N', hepsilon, hconstant, aeS, o7, lP, _⟩ :=
    N.cap.gCW (A.ahN 0 le_rfl) (L.limit.flow.connection 0)
  have hc : IsCompact (closure N'.carrier) := by
    rw [o7]
    exact N.cap.isCompact_closure (A.solution.complete 0 le_rfl)
  have w91 : closure N'.carrier ⊆ L.exhaustion.space j := by
    rwa [o7]
  have lS0 := aE3 E NC t x ht htone hR L j N'
    (by rw [hepsilon, N.aaX]; exact he) aeS hc w91
  filter_upwards [lS0] with k hk
  obtain ⟨K, hKe, hKC, hKD, _hKU, ebZ, _⟩ := hk
  have hbase : ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ L.limit.base).val =
        x (L.subsequence k) := by
    exact congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val)
      (L.ay7 k _)
  have hx : x (L.subsequence k) ∈ K.core := by
    rw [ebZ]
    exact ⟨L.limit.base, lP.symm ▸ N.contains, hbase⟩
  apply K.lSt P E.flow (ht (L.subsequence k))
    (hKe.trans (hepsilon.trans N.aaX)) _ hKD hx
  rw [hKC, hconstant]
  linarith [N.eOI]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem xdd
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => aCS g s / arC g s)
      (-aUO g r * (a0W g r / ai8 g r +
        (aCS g r / arC g r) ^ 2)) r := by
  have h := (fme g hr).div (ewC g hr)
    (cnw g hr).ne'
  convert! h using 1
  unfold bGi
  field_simp [(cnw g hr).ne', (az8 g r).ne']
  ring
theorem xde
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (w : cZ) :
    g.inner x (azz g x) w =
      aUO g ‖x‖ / ‖x‖ * inner ℝ x w := by
  simp only [azz, map_smul, smul_apply, smul_eq_mul]
  rw [lTx g nY hx]
  unfold aUO
  field_simp [norm_ne_zero_iff.mpr hx,
    (Real.sqrt_pos.mpr (az8 g ‖x‖)).ne']
  rw [Real.sq_sqrt (az8 g ‖x‖).le]
private theorem gGL {x : cZ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : cZ => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  convert! h using 1
  ext w
  simp [smul_eq_mul]
  ring
theorem xbm
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) :
    HasFDerivAt (fun y => aCS g ‖y‖ / arC g ‖y‖)
      (-(a0W g ‖x‖ / ai8 g ‖x‖ +
        (aCS g ‖x‖ / arC g ‖x‖) ^ 2) •
          g.jd x (azz g x)) x := by
  have h := (xdd g (norm_pos_iff.mpr hx)).comp_hasFDerivAt x
    (gGL hx)
  convert! h using 1
  ext w
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  change -(a0W g ‖x‖ / ai8 g ‖x‖ +
      (aCS g ‖x‖ / arC g ‖x‖) ^ 2) *
        g.inner x (azz g x) w = _
  rw [xde g nY hx]
  ring
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
private theorem xej
    {M : Type*} [Qa M]
    [Qe (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (heq : g = h)
    (D : aO g) (D' : aO h) (z : M) :
    D.aF z = D'.aF z := by
  subst h
  exact D.aMm D' z
theorem xei
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    {kappa : ℝ} (A : bPZ L.limit kappa)
    {r : ℝ} (hr : 0 < r) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let g := E.flow.metric (t (L.subsequence k))
      let D := E.flow.connection (t (L.subsequence k))
      let G : RiemannianMetric 3 cZ := M13.ado g Q hQ
      ∀ y ∈ G.ball (x (L.subsequence k)) r,
        m * Q ≤ D.aF y ∧ D.aF y ≤ M * Q ∧
        aje g D y ≤ M * (Q * Real.sqrt Q) ∧
        |D.laplacian D.aF y + 2 * D.z6 y| ≤ M * Q ^ 2 := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  let g := L.limit.flow.metric 0
  let D := L.limit.flow.connection 0
  let R := D.aF
  let V := fun z => D.laplacian D.aF z + 2 * D.z6 z
  have hpos (z : L.limit.rS.carrier) : 0 < R z :=
    (A.solution.ahx P.curvature (lGO P.curvature)
      0 le_rfl z).trans_eq
        (xej (A.ahN 0 le_rfl) (A.solution.flow.connection 0) D z)
  let K : Set L.limit.rS.carrier := closure (g.ball L.limit.base (3 * r))
  have hK : IsCompact K := Proofs.M09.bri g
    (L.limit.complete 0 L.limit.zero_mem) L.limit.base (3 * r)
  obtain ⟨j, hj⟩ := hK.elim_directed_cover L.exhaustion.space L.exhaustion.ak0
    (fun z _ => by rw [L.exhaustion.bDj]; exact mem_univ z)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  have hscalar : Continuous R :=
    (Proofs.M09.b1D P.curvature D).continuous
  have hinv : Continuous (fun z => (R z)⁻¹) :=
    hscalar.inv₀ (fun z => (hpos z).ne')
  have oR := lR9 D
    (Proofs.M09.b1D P.curvature D)
  have aoC : Continuous V := lSa P L.limit.flow L.limit.zero_mem
  obtain ⟨Br, hBr⟩ := hK.exists_bound_of_continuousOn hscalar.continuousOn
  obtain ⟨Bi, hBi⟩ := hK.exists_bound_of_continuousOn hinv.continuousOn
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn oR.continuousOn
  obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn aoC.continuousOn
  let B := |Br| + |Bi| + |Bg| + |Bv| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hrB : Br ≤ B := by
    dsimp only [B]
    linarith only [le_abs_self Br, abs_nonneg Bi, abs_nonneg Bg, abs_nonneg Bv]
  have hiB : Bi ≤ B := by
    dsimp only [B]
    linarith only [le_abs_self Bi, abs_nonneg Br, abs_nonneg Bg, abs_nonneg Bv]
  have hgB : Bg ≤ B := by
    dsimp only [B]
    linarith only [le_abs_self Bg, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bv]
  have hvB : Bv ≤ B := by
    dsimp only [B]
    linarith only [le_abs_self Bv, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bg]
  have hfloor (z) (hz : z ∈ K) : B⁻¹ ≤ R z := by
    have hi : (R z)⁻¹ ≤ B := (le_abs_self _).trans ((hBi z hz).trans hiB)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hpos z)) hi
  let eta := B⁻¹ / 2
  have jh : 0 < eta := div_pos (inv_pos.mpr hB) (by norm_num)
  obtain ⟨Ns, _, hs⟩ := itU
    P E t x ht hR L j K hK hj eta jh
  obtain ⟨No, _, ho⟩ := py6
    P E t x ht hR L j K hK hj 1 zero_lt_one
  refine ⟨eta, B + eta + 1, jh, by positivity, ?_⟩
  filter_upwards [pAR P E t x ht hR L hr,
    eventually_ge_atTop Ns, eventually_ge_atTop No] with k hk hks hko
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let gk := E.flow.metric (t (L.subsequence k))
  let Dk := E.flow.connection (t (L.subsequence k))
  let phi (z : L.limit.rS.carrier) := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  dsimp only
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hk hy
  have hzK : z ∈ K := subset_closure (hz.trans_le
    (ENNReal.ofReal_le_ofReal (by linarith only [hr] : 2 * r ≤ 3 * r)))
  have heq : phi z = y := hzy
  rw [← heq]
  have zL : |Dk.aF (phi z) / Q - R z| < eta := hs k hks z hzK
  have it9 := ho k hko z hzK
  have hgr : |aje gk Dk (phi z) / (Q * Real.sqrt Q) -
      aje g D z| < 1 := it9.1
  have hev : |(Dk.laplacian Dk.aF (phi z) + 2 * Dk.z6 (phi z)) /
      Q ^ 2 - V z| < 1 := it9.2
  have ifa : eta ≤ Dk.aF (phi z) / Q := by
    have hf := hfloor z hzK
    have hl := (abs_lt.mp zL).1
    dsimp only [eta] at hl ⊢
    linarith
  have dBQ : Dk.aF (phi z) / Q ≤ B + eta + 1 := by
    have hc := (le_abs_self (R z)).trans ((hBr z hzK).trans hrB)
    have hu := (abs_lt.mp zL).2
    linarith
  have iuq : aje gk Dk (phi z) / (Q * Real.sqrt Q) ≤
      B + eta + 1 := by
    have hc := (le_abs_self (aje g D z)).trans ((hBg z hzK).trans hgB)
    have hu := (abs_lt.mp hgr).2
    linarith
  have xek : |Dk.laplacian Dk.aF (phi z) +
      2 * Dk.z6 (phi z)| / Q ^ 2 ≤ B + eta + 1 := by
    have hc : |V z| ≤ B := (hBv z hzK).trans hvB
    have hb := abs_add_le
      ((Dk.laplacian Dk.aF (phi z) + 2 * Dk.z6 (phi z)) /
        Q ^ 2 - V z) (V z)
    rw [sub_add_cancel, abs_div, abs_of_pos (sq_pos_of_pos hQ)] at hb
    linarith
  exact ⟨(le_div_iff₀ hQ).mp ifa, (div_le_iff₀ hQ).mp dBQ,
    (div_le_iff₀ (mul_pos hQ (Real.sqrt_pos.mpr hQ))).mp iuq,
    (div_le_iff₀ (sq_pos_of_pos hQ)).mp xek⟩
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def ewF : (m : ℕ) → Fin (4 + m) → ℝ → cZ
  | 0 => ![fml g nY hcomplete, ebS g nY hcomplete,
      fml g nY hcomplete, ebS g nY hcomplete]
  | m + 1 => Fin.cons (ebS g nY hcomplete)
      (ewF m)
theorem pys (m : ℕ) (i : Fin (4 + m)) :
    Qf ℝ ∞ (ewF g nY hcomplete m i) := by
  induction m with
  | zero =>
      fin_cases i <;> first
        | exact w4p g nY hcomplete
        | exact pyj g nY hcomplete
  | succ m ih =>
      refine Fin.cases (pyj g nY hcomplete) ih i
theorem w4z (m : ℕ) (i : Fin (4 + m)) (s : ℝ) :
    g.cV (cny g nY hcomplete s)
      (ewF g nY hcomplete m i s) = 1 := by
  induction m with
  | zero =>
      fin_cases i <;> first
        | exact w4q g nY hcomplete s
        | exact pyk g nY hcomplete s
  | succ m ih =>
      refine Fin.cases (pyk g nY hcomplete s) ih i
variable (D : aO g)
include D in
theorem w4A (m : ℕ) (i : Fin (4 + m))
    {s : ℝ} (hs : 0 < s) :
    ah8.afs g (cny g nY hcomplete)
      (ewF g nY hcomplete m i) 1 s = 0 := by
  induction m with
  | zero =>
      fin_cases i <;> first
        | exact w4r g nY hcomplete D hs
        | exact pyo g nY hcomplete D hs
  | succ m ih =>
      refine Fin.cases (pyo g nY hcomplete D hs) ih i
noncomputable def chD (m : ℕ) (s : ℝ) : ℝ :=
  D.aaC D.wX m
    (cny g nY hcomplete s)
    (fun i => ewF g nY hcomplete m i s)
theorem jQ6 (m : ℕ) :
    Qf ℝ ∞ (chD g nY hcomplete D m) := by
  let hC := D.bdw
    D.cYF m
  have hS : Qf ℝ ∞ (aO.c75 hC
      (0 : cZ)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using
      aO.dx8 hC
        (0 : cZ) (z := x) (by simp)
  have hV : Qf ℝ ∞ (fun s => fun i =>
      ewF g nY hcomplete m i s) :=
    contDiff_pi.mpr (pys g nY hcomplete m)
  have he := (aei.eJm
    (E := cZ) (k := 4 + m)).analyticOnNhd_uncurry_of_multilinear
    (s := Set.univ) |>.contDiff (n := ∞)
  change ContDiff ℝ ∞ (fun s => D.aaC D.wX m
    (cny g nY hcomplete s)
    (fun i => ewF g nY hcomplete m i s))
  simpa only [Function.comp_def,
    aei.fE9, aO.cYG,
    aO.dNm] using
    he.comp ((hS.comp (pyi g nY hcomplete)).prodMk hV)
theorem w4B (m : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (chD g nY hcomplete D m)
      (chD g nY hcomplete D (m + 1) s) s := by
  have h := D.nYM m
    ((pyi g nY hcomplete).differentiable (by simp) s)
    (fun i => (pys g nY hcomplete m i).differentiable
      (by simp) s) (1 : ℝ)
  simp_rw [w4A g nY hcomplete D m _ hs] at h
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 (cny g nY hcomplete s)
  simp only [hA, MultilinearMap.map_update_zero, Finset.sum_const_zero, add_zero] at h
  change deriv (chD g nY hcomplete D m) s = _ at h
  have aak := (lRz g nY hcomplete s).deriv
  change (fderiv ℝ (cny g nY hcomplete) s) 1 = _ at aak
  rw [aak] at h
  have c9l : (Fin.cons (ebS g nY hcomplete s)
      (fun i => ewF g nY hcomplete m i s) :
        Fin (4 + m + 1) → Qg (𝓡 3) (cny g nY hcomplete s)) =
      fun i => ewF g nY hcomplete (m + 1) i s := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hfinal : deriv (chD g nY hcomplete D m) s =
      chD g nY hcomplete D (m + 1) s :=
    h.trans (congrArg (fun slots : Fin (4 + m + 1) →
      Qg (𝓡 3) (cny g nY hcomplete s) =>
      D.aaC D.wX (m + 1)
        (cny g nY hcomplete s) slots) c9l)
  exact ((jQ6 g nY hcomplete D m).differentiable
    (by simp) s).hasDerivAt.congr_deriv hfinal
theorem w4v (m : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv m (chD g nY hcomplete D 0) s =
      chD g nY hcomplete D m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (chD g nY hcomplete D 0)
          =ᶠ[𝓝 s] chD g nY hcomplete D m := by
        filter_upwards [eventually_gt_nhds hs] with a ha
        exact ih ha
      rw [heq.deriv_eq, (w4B g nY hcomplete D m hs).deriv]
theorem w4w (m : ℕ) (s : ℝ) :
    |chD g nY hcomplete D m s| ≤
      D.aah m (cny g nY hcomplete s) := by
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 (cny g nY hcomplete s)
  have h := bSa g _ _ A hA
    (fun i => ewF g nY hcomplete m i s)
  simpa only [chD, w4z,
    Finset.prod_const_one, mul_one, aO.aah] using h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open fmd
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def ddb (s : ℝ) : ℝ :=
  byQ (aAl g nY hcomplete).symm s
theorem pyq :
    Qf ℝ ∞ (ddb g nY hcomplete) :=
  itw (ebT g nY hcomplete)
theorem pyr :
    Function.Even (ddb g nY hcomplete) :=
  itx (ebT g nY hcomplete)
    (lRA g nY hcomplete)
theorem lRn (s : ℝ) :
    s * ddb g nY hcomplete s =
      (aAl g nY hcomplete).symm s := by
  rw [ddb,
    fWc (ebT g nY hcomplete),
    ddc, sub_zero]
theorem w4y : ddb g nY hcomplete 0 =
    (Real.sqrt (ai8 g 0))⁻¹ := by
  rw [ddb, pxF,
    (eUo g nY hcomplete 0).deriv,
    ddc]
theorem w3F {s : ℝ} (hs : 0 < s) :
    0 < ddb g nY hcomplete s := by
  have h := chC g nY hcomplete hs
  rw [← lRn g nY hcomplete] at h
  exact (mul_pos_iff_of_pos_left hs).mp h
theorem w3G (s : ℝ) :
    ddb g nY hcomplete s + s ^ 2 *
      byQ (deriv (ddb g nY hcomplete)) s =
    (Real.sqrt (ai8 g
      ((aAl g nY hcomplete).symm s)))⁻¹ := by
  let k := ddb g nY hcomplete
  have hk : Qf ℝ ∞ k := pyq g nY hcomplete
  have he : Function.Even k := pyr g nY hcomplete
  have heq : (fun r => r * k r) =
      ((aAl g nY hcomplete).symm : ℝ → ℝ) :=
    funext (lRn g nY hcomplete)
  have hd : HasDerivAt (fun r => r * k r) (k s + s * deriv k s) s := by
    have hh := (hasDerivAt_id s).mul (hk.differentiable (by simp) s).hasDerivAt
    change HasDerivAt (fun r => r * k r) (1 * k s + s * deriv k s) s at hh
    simpa only [one_mul] using hh
  rw [heq] at hd
  have hu := hd.unique (eUo g nY hcomplete s)
  have hs := pxI hk he s
  change k s + s ^ 2 * byQ (deriv k) s = _
  calc
    _ = k s + s * deriv k s := by rw [← hs]; ring
    _ = _ := hu
theorem lRo (x v : cZ) :
    fderiv ℝ (a9i g nY hcomplete) x v =
      ddb g nY hcomplete ‖x‖ • v +
        (byQ (deriv (ddb g nY hcomplete)) ‖x‖ *
          inner ℝ x v) • x := by
  let k := ddb g nY hcomplete
  have hd := (lRb
    (pyq g nY hcomplete)
    (pyr g nY hcomplete) x).smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y => k ‖y‖ • y) _ x at hd
  change fderiv ℝ (fun y => k ‖y‖ • y) x v = _
  rw [hd.fderiv]
  rfl
theorem px2 (v : cZ) :
    fderiv ℝ (a9i g nY hcomplete) 0 v =
      (Real.sqrt (ai8 g 0))⁻¹ • v := by
  rw [lRo, norm_zero, w4y]
  simp only [inner_zero_left, mul_zero, zero_smul, add_zero]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem advJ
    {M : Type u} [Qa M] [Qh M] [BorelSpace M]
    [Qe (Qc ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [SimplyConnectedSpace M]
    {N : aPs (M := M)}
    (G : b5S N)
    (L : bIG G.certificate.flow)
    (E : fM7 G.certificate.flow) :
    ∃ I : ntt N, I.global = G := by
  let I := z4c G L E isConnected_univ
  exact ⟨{ global := G, reduction := z41 I }, rfl⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem aaAW
    {X : Type u} {ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Qd R) (aZc : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) (hRc : IsConnected R) :
    ∃ N : ℕ, ∀ (E : Type u) [Qi E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (κ : Type u) [Fintype κ] (f : X → E),
      (∀ j, k7 (f ∘ (e j).symm) (e j).target) → InjOn f R →
      ∀ (S : κ → Set X), (∀ i, oG e (S i)) →
      (∀ i, S i ⊆ interior R) → Pairwise (fun i j => Disjoint (S i) (S j)) →
      ∀ (O : κ → Set X) (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i)),
      Qd (R \ ⋃ i, O i) → j3 e (R \ ⋃ i, O i) →
      (∀ i, IsOpen (O i)) → (∀ i, closure (O i) ⊆ interior R) →
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) →
      (∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) →
      (∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2) →
      (∀ i, S i ⊆ closure (O i)) →
      ∀ (B : κ × Bool → Set X), (∀ j, oG e (B j)) →
      Pairwise (fun j k => Disjoint (B j) (B k)) →
      (∀ j, B j ⊆ closure (O j.1)) →
      frontier (R \ ⋃ i, O i) = frontier R ∪ ⋃ j, B j →
      ank e f (R \ ⋃ i, O i) →
      Fintype.card κ + 1 ≤ N := by
  classical
  obtain ⟨v, phi, K, J, H, g, _, jw, hK, hJ, hKs, hBs, _, _, hH, _, hg,
      abw, hpure, ac6⟩ := mDR hR aZc hDR b
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hEq : H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ :=
      Subtype.ext ((hg ⟨x,hx⟩).symm.trans (hxy.trans (hg ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hEq)
  have hmark (z : v → ℝ × V3) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier R ↔ z ∈ (J 0).space := by
    rw [hBs]
    exact bUK H phi g hH hg aZc.closed.frontier_subset ⟨z,hz⟩
  have f6T : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ (fun z => (g z : X))) := by
    intro p hp
    obtain ⟨B,hmap,lV,n8,_⟩ := ac6 p hp
    exact ⟨B,hmap,lV,n8⟩
  obtain ⟨Q,A,hQ,hmap,hA⟩ := aayH K
    (fun z => (g z : X)) f6T
  have hreal (x : X) (hx : x ∈ R) :
      phi x ∈ K.space ∧ (g (phi x) : X) = x := by
    have hp : phi x ∈ K.space := hKs.symm.subset ⟨x,hx,rfl⟩
    refine ⟨hp,?_⟩
    have hHx : H ⟨x,hx⟩ = ⟨phi x,hp⟩ := Subtype.ext (hH ⟨x,hx⟩)
    rw [hg ⟨phi x,hp⟩,←hHx,H.symm_apply_apply]
  refine ⟨Module.finrank (ZMod 2) (a3x.homology R 1) +
    4 * Nat.card (K.acf 3) + (J 0).vertices.ncard, ?_⟩
  intro E _ _ _ κ _ f hf hfi S sS hSR hdis O W e0v e0w hO hCR hCC
    hopen hcenter hSC B sB avM hBsub cW hno
  have aaAX := hno.mGU hf hfi inter_subset_left K
    (fun z => (g z : X)) abw phi hreal
  exact aaAX.aaAr K hK (fun z => (g z : X)) abw hgi
    Q hQ A hmap hA hR aZc
    (by rintro _ ⟨z,_,rfl⟩; exact (g z).property) jw hreal S sS hSR hdis
    O W e0v e0w hO hCR hCC hopen hcenter hSC B sB avM hBsub cW
    (J 0) (hJ 0).1 hpure hmark hRc f6T
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aes.aaIS
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {D T : Set X} {x : X} {b : Bool}
    (B : aes e D T x b) :
    ∃ C : aes e D T x b,
      C.chart = B.chart ∧ Convex ℝ C.coordinates.target ∧
      C.coordinates.source ⊆ B.coordinates.source ∧
      (∀ z, C.coordinates z = B.coordinates z) := by
  obtain ⟨G,hxG,hG0,hcv,hGB,hGt,_,hval,hinv⟩ :=
    B.coordinates.eBu B.bnt B.center_zero
      isClosed_empty (notMem_empty _)
  let C : aes e D T x b := {
    chart := B.chart
    coordinates := G
    compatible := B.compatible
    a3y := B.a3y
    bnt := hxG
    center_zero := hG0
    ayI := hGB.trans B.ayI
    bwO := (B.bwO.mono G.open_source hGB).congr (fun z _ => (hval z).symm)
    bQR := (B.bQR.mono G.open_target hGt).congr (fun z _ => (hinv z).symm)
    bnu := fun z hz => by rw [hval]; exact B.bnu z (hGB hz)
    bpz := fun z hz => by rw [hval]; exact B.bpz z (hGB hz) }
  exact ⟨C,rfl,hcv,hGB,hval⟩
theorem aes.aaIT
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {D E W : Set X} {x : X}
    (hW : j3 e W)
    (B : aes e D (frontier W ∩ E) x true)
    (hE : ∀ z ∈ B.coordinates.source,
      B.chart.symm z ∈ E ↔ 0 ≤ (B.coordinates z).1.2)
    (hEF : ∀ z ∈ B.coordinates.source,
      B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0) :
    ∃ (C : aes e D (frontier W ∩ E) x true) (ε : ℝ),
      (ε = -1 ∨ ε = 1) ∧
      (∀ z ∈ C.coordinates.source,
        C.chart.symm z ∈ frontier E ↔ (C.coordinates z).1.2 = 0) ∧
      ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier (E ∩ W) ↔
        ((C.coordinates z).1.2 = 0 ∧ 0 ≤ ε * (C.coordinates z).1.1) ∨
          ((C.coordinates z).1.1 = 0 ∧ 0 ≤ (C.coordinates z).1.2) := by
  obtain ⟨C,lC,hcv,hsource,hval⟩ := B.aaIS
  let H := C.chart.trans C.coordinates
  have hHt : H.target = C.coordinates.target := by
    change C.coordinates.target ∩ C.coordinates.symm ⁻¹' C.chart.target = C.coordinates.target
    exact inter_eq_left.mpr (fun _ hz => C.ayI (C.coordinates.map_target hz))
  have hHE (y : X) (hy : y ∈ H.source) : y ∈ E ↔ 0 ≤ (H y).1.2 := by
    have hh := hE (C.chart y) (hsource hy.2)
    rw [←lC, C.chart.left_inv hy.1] at hh
    change y ∈ E ↔ 0 ≤ (C.coordinates (C.chart y)).1.2
    rw [hval]
    exact hh
  have hHW (y : X) (hy : y ∈ H.source) : y ∈ frontier W ∩ E ↔
      (H y).1.1 = 0 ∧ 0 ≤ (H y).1.2 := by
    have hh := C.bpz (C.chart y) hy.2
    simpa only [H,OpenPartialHomeomorph.trans_apply,C.chart.left_inv hy.1,forall_const] using hh
  obtain ⟨ε,hε,_,cW⟩ := aaHj hW.closed hW.aJn
    H (hHt.symm ▸ hcv) ⟨C.a3y,C.bnt⟩ C.center_zero hHE hHW
  refine ⟨C,ε,hε.symm,?_,?_⟩
  · intro z hz
    rw [hval,lC]
    exact hEF z (hsource hz)
  · intro z hz
    have hzC := C.ayI hz
    have hys : C.chart.symm z ∈ H.source :=
      ⟨C.chart.map_target hzC,by
        change C.chart (C.chart.symm z) ∈ C.coordinates.source
        rwa [C.chart.right_inv hzC]⟩
    have hh := cW (C.chart.symm z) hys
    simpa only [H,OpenPartialHomeomorph.trans_apply,C.chart.right_inv hzC] using hh
theorem aaIU
    {X : Type*} [Qa X] {E W : Set X}
    (hE : IsClosed E) (hW : IsClosed W) :
    frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ frontier W) := by
  rw [frontier, (hE.inter hW).closure_eq, interior_inter,
    frontier, hE.closure_eq, frontier, hW.closure_eq]
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_union]
  tauto
theorem aaIV
    {X F : Type*} [Qa X]
    [Qi F] [NormedSpace ℝ F]
    {d U C : Set F} {a b : F}
    (hd : c8 (ℝ × ℝ) d (U ∪ C))
    (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    (H : Disk ≃ₜ d)
    (aRy : ∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    {j : V2 → X} {S T : Set X}
    (hjS : ∀ z : Disk, j z ∈ S ↔ (H z : F) ∈ U)
    (hjT : ∀ z : Disk, j z ∈ T ↔ (H z : F) ∈ C) :
    ∃ (ends : Bool → V2) (rP : ∀ i, ends i ∈ Rim),
      ends false ≠ ends true ∧
      (∀ z ∈ Rim, j z ∈ S ∩ T ↔ ∃ i : Bool, z = ends i) ∧
      (H ⟨ends false, sphere_subset_closedBall (rP false)⟩ : F) = a ∧
      (H ⟨ends true, sphere_subset_closedBall (rP true)⟩ : F) = b := by
  have haU : a ∈ U := (hUC.symm.subset (by simp)).1
  have hbU : b ∈ U := (hUC.symm.subset (by simp)).1
  let ea : Disk := H.symm ⟨a,hd.1 (Or.inl haU)⟩
  let eb : Disk := H.symm ⟨b,hd.1 (Or.inl hbU)⟩
  have hea : (H ea : F) = a := congrArg Subtype.val (H.apply_symm_apply _)
  have heb : (H eb : F) = b := congrArg Subtype.val (H.apply_symm_apply _)
  have heai : (ea : V2) ∈ Rim := (aRy ea).mpr (hea.symm ▸ Or.inl haU)
  have hebi : (eb : V2) ∈ Rim := (aRy eb).mpr (heb.symm ▸ Or.inl hbU)
  let ends : Bool → V2 := fun i => if i then eb else ea
  have rP : ∀ i, ends i ∈ Rim := by intro i; cases i <;> assumption
  refine ⟨ends,rP,?_,?_,hea,heb⟩
  · intro h
    exact hab (hea.symm.trans ((congrArg (fun z : Disk => (H z : F))
      (Subtype.ext h)).trans heb))
  · intro z hz
    have hmem : j z ∈ S ∩ T ↔ (H ⟨z,sphere_subset_closedBall hz⟩ : F) ∈ ({a,b} : Set F) := by
      rw [←hUC]
      exact and_congr (hjS ⟨z,sphere_subset_closedBall hz⟩) (hjT ⟨z,sphere_subset_closedBall hz⟩)
    rw [hmem]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨false,congrArg Subtype.val (H.injective (Subtype.ext (h.trans hea.symm)))⟩
      · exact ⟨true,congrArg Subtype.val (H.injective (Subtype.ext (h.trans heb.symm)))⟩
    · rintro ⟨i,rfl⟩
      cases i
      · exact Or.inl hea
      · exact Or.inr heb
theorem uY.aaFZ
    {X ι F : Type*} [Qa X] [T2Space X]
    [Qi F] [NormedSpace ℝ F]
    {e : ι → Qb X V3} {E W D : Set X} {j : V2 → X}
    (P : uY e (E ∩ W) j)
    (heN : j3 e (E ∩ W)) (hE : IsClosed E) (hW : j3 e W)
    (hopen : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(E ∩ W) → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-v) v))) ∧
      IsOpen ((Subtype.val : frontier (E ∩ W) → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-v) v))))
    {d U C : Set F} {a b : F}
    (hd : c8 (ℝ × ℝ) d (U ∪ C)) (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    (H : Disk ≃ₜ d)
    (aRy : ∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    (hjF : ∀ z : Disk, j z ∈ frontier E ↔ (H z : F) ∈ U)
    (hjW : ∀ z : Disk, j z ∈ frontier W ↔ (H z : F) ∈ C)
    (hjD : j '' Disk ⊆ D)
    (fq : ∀ x ∈ frontier W ∩ frontier E, x ∈ D →
      ∃ B : aes e D (frontier W ∩ E) x true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ E ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0) :
    ∃ P' : uY e (E ∩ W) j,
      P'.map '' (Disk ×ˢ Icc (-1 : ℝ) 1) ⊆ P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ z ∈ Rim, ∀ t ∈ Icc (-1 : ℝ) 1,
        (P'.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
        (P'.map (z,t) ∈ frontier W ↔ j z ∈ frontier W)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(E ∩ W) → X) ⁻¹' (P'.map '' (Disk ×ˢ Ioo (-v) v))) := by
  obtain ⟨ends,rP,hne,ajN,_,_⟩ :=
    aaIV hd hab hUC H aRy hjF hjW
  have hjE (z : V2) (hz : z ∈ Disk) : j z ∈ E := by
    rw [←P.central z hz]
    exact (P.inside ⟨hz,by norm_num⟩).1
  have aaIW (i : Bool) : j (ends i) ∈ frontier W ∩ frontier E := by
    have h := (ajN (ends i) (rP i)).mpr ⟨i,rfl⟩
    exact ⟨h.2,h.1⟩
  have aCa (i : Bool) :
      ∃ (B : aes e D (frontier W ∩ E) (j (ends i)) true) (ε : ℝ),
        (ε = -1 ∨ ε = 1) ∧
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier (E ∩ W) ↔
          ((B.coordinates z).1.2 = 0 ∧ 0 ≤ ε * (B.coordinates z).1.1) ∨
            ((B.coordinates z).1.1 = 0 ∧ 0 ≤ (B.coordinates z).1.2) := by
    obtain ⟨B,hBE,hBF⟩ := fq (j (ends i)) (aaIW i)
      (hjD ⟨ends i,sphere_subset_closedBall (rP i),rfl⟩)
    exact B.aaIT hW hBE hBF
  choose B ε hε aaIX hBN using aCa
  have hcover : frontier (E ∩ W) ⊆ frontier E ∪ (frontier W ∩ E) := by
    rw [aaIU hE hW.closed]
    rintro x ⟨hx,hxf | hxw⟩
    · exact Or.inl hxf
    · exact Or.inr ⟨hxw,hx.1⟩
  have fKu (z : V2) (hz : z ∈ Rim) :
      j z ∈ frontier E ∩ (frontier W ∩ E) ↔ ∃ i : Bool, z = ends i := by
    rw [←ajN z hz]
    exact and_congr_right (fun _ => and_iff_left (hjE z (sphere_subset_closedBall hz)))
  obtain ⟨P',hsub,hmarks,hopen'⟩ := P.aaIY
    heN hopen isClosed_frontier (isClosed_frontier.inter hE) hcover ends rP hne fKu
    hjD B ε hε aaIX hBN
  refine ⟨P',hsub,?_,hopen'⟩
  intro z hz t ht
  have hleft := (P'.inside (x := (z,t)) ⟨sphere_subset_closedBall hz,ht⟩).1
  have hright := hjE z (sphere_subset_closedBall hz)
  exact ⟨(hmarks z hz t ht).1,
    (and_iff_left hleft).symm.trans ((hmarks z hz t ht).2.trans (and_iff_left hright))⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1600000
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem ab2A {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    (∃ f : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 f) ∧
      Nonempty (phi.HomotopyRel ⟨f, f.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨f, f.continuous⟩ B0)) ∨
    ∃ n, (∀ m, dKf e d phi m → n ≤ m) ∧
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let q := rG psi
        let R := q ⁻¹' AddCircle.nV p a b
        j3 e R ∧ frontier R = q ⁻¹' {(a : C0), (b : C0)} ∧
        alo e R ∧ alo e (interior R)ᶜ ∧
        (∀ x : frontier R, Function.Injective
          (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) ∧
        (∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)), ∀ x : T,
          Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x)) ∧
        (∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
          ∀ x : q ⁻¹' {theta}, Function.Injective (FundamentalGroup.map
            (VanKampen.inclusion (q ⁻¹' {theta})) x)) ∧
        (∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (q ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (q ⁻¹' {(b : C0)})),
          lower.count + upper.count = n ∧
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))) ∧
        ∃ (s : Finset R) (r : ℝ), 0 < r ∧
          ∃ (J : Bool → SimplicialComplex ℝ (s → ℝ × V3))
            (c : Bool → (s → ℝ × V3) × ℝ → X0)
            (H : ∀ t : Bool, (J t).space ≃ₜ
              (q ⁻¹' {if t then (b : C0) else (a : C0)} : Set X0))
            (g : ∀ t, C((J t).space, C0 × C0)),
            (∀ t, (J t).faces.Finite) ∧
            (∀ t, e5 e (c t) ((J t).space ×ˢ Icc (-r) r)) ∧
            (∀ t, IsEmbedding (fun z : (J t).space ×ˢ Icc (-r) r => c t z)) ∧
            (∀ t (x : (J t).space), c t (x, 0) = H t x) ∧
            (∀ t eps, 0 < eps → eps ≤ r →
              IsOpen (c t '' ((J t).space ×ˢ Ioo (-eps) eps))) ∧
            (∀ t, IsCoveringMap (g t)) ∧
            Disjoint (c false '' ((J false).space ×ˢ Icc (-r) r))
              (c true '' ((J true).space ×ˢ Icc (-r) r)) ∧
            (∀ t (x : (J t).space) u, u ∈ Icc (-r) r →
              Q0 (q5 psi (c t (x, u))) =
                (g t x, (if t then (b : C0) else (a : C0)) +
                  (((if t then -1 else 1) * u : ℝ) : C0))) ∧
            (∀ t, IsLocalHomeomorphOn (q5 psi)
              (c t '' ((J t).space ×ˢ Ioo (-r) r))) ∧
            ∃ side : Bool, c5Z e
              (q ⁻¹' AddCircle.nV p
                (if side then b else a) (if side then a + p else b)) psi := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  obtain ⟨n, hmin, a, ha, b, hb, psi, aad, ⟨aXE⟩, ⟨auY⟩,
    he, cW, hIR, hIS, gdg, ao6, aQt, residual,
    s, rho, jD, bJL⟩ :=
    ab2u e d hI hd phi jw F
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hcomp := ejM p (rG psi)
    ha0 hab hbp cW
  have kH (t : Bool) : rG psi ⁻¹'
      AddCircle.nV p (if t then b else a) (if t then a + p else b) =
      (if t then (interior (rG psi ⁻¹'
        AddCircle.nV p a b))ᶜ
      else rG psi ⁻¹' AddCircle.nV p a b) := by
    cases t
    · rfl
    · exact hcomp.symm
  have ab2B (t : Bool) : alo e (rG psi ⁻¹'
      AddCircle.nV p (if t then b else a) (if t then a + p else b)) := by
    rw [kH]
    cases t
    · exact hIR
    · exact hIS
  have ab2C (t : Bool) : ∀ x : (rG psi ⁻¹'
      AddCircle.nV p (if t then b else a) (if t then a + p else b)),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x) := by
    rw [kH]
    cases t <;> exact ao6 _ (by simp)
  have ab2D (t : Bool) := bJL (if t then b else a) (by cases t <;> simp)
  choose J H c hJ hc hi hzero hopen ad7 u hu using ab2D
  let η (t : Bool) := (J t).lJ.pZ.ConnectedComponent
  have hfinite (t : Bool) : Finite (η t) := by
    let : Finite (J t).vertices := ((J t).asy (hJ t)).to_subtype
    dsimp [η]
    infer_instance
  let : ∀ t, Finite (η t) := hfinite
  let K (t : Bool) (D : η t) := (J t).abX D
  have hcover (t : Bool) : (⋃ D, (K t D).space) = (J t).space :=
    (J t).eCq
  have hK (t : Bool) (D : η t) : (K t D).faces.Finite :=
    (hJ t).subset ((J t).aqj D)
  have hdis (t : Bool) : Pairwise fun D D' => Disjoint (K t D).space (K t D').space :=
    (J t).c4W
  let H' (t : Bool) : (J t).space ≃ₜ
      (rG psi ⁻¹' {if t then (b : C0) else (a : C0)} : Set X0) :=
    (H t).trans (Homeomorph.setCongr (by cases t <;> rfl))
  have hzero' (t : Bool) (x : (J t).space) : c t (x, 0) = H' t x := by
    exact hzero t x
  have i0w (t : Bool) :
      ∀ x : rG psi ⁻¹' {if t then (b : C0) else (a : C0)},
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x) :=
    aQt _ (by cases t <;> simp)
  have gYd (t : Bool) (x : (J t).space) (v : ℝ) (hv : v ∈ Icc (-rho) rho) :
      Q0 (q5 psi (c t (x, v))) =
        ((Q0 (q5 psi (c t (x, 0)))).1,
          (if t then (b : C0) else (a : C0)) +
            (((if t then -1 else 1) * v : ℝ) : C0)) := by
    rw [hzero]
    have hne : b ≠ a := hab.ne.symm
    cases t <;> simpa only [Bool.false_eq_true, if_false, if_true, ite_self, hne] using
      ad7 _ x v hv
  have alternative := ab2E
    e d hd psi aad auY ha0 hab hbp he cW ab2B ab2C J hJ jD c hc hi
    hopen H' hzero' i0w gYd K hcover hK hdis u
    (fun t D => by simpa only [show p = (64 : ℝ) by norm_num] using (hu t D).1)
    (fun t D => by simpa only [show p = (64 : ℝ) by norm_num] using (hu t D).2.1)
    (fun t D => by
      have abD (q : ℝ) (hq : q = 64) : ∀ z w : aqa.Square q,
          u t D (z.1, z.2) = u t D (w.1, w.2) ↔
            aqa.projection q z = aqa.projection q w := by
        subst q
        exact (hu t D).2.2
      exact abD p (by norm_num))
  rcases alternative with ⟨f, hf, ⟨Hf⟩, Ff⟩ |
    ⟨r, hr, a2A, g, psi', gux, ⟨ab2G⟩, ab2H, hnormal,
      hg, hc', hi', aKY, ab2I, hlocal, failure⟩
  · exact Or.inl ⟨f, hf, ⟨aXE.trans Hf⟩, Ff⟩
  · right
    refine ⟨n, hmin, a, ha, b, hb, psi', gux, ⟨aXE.trans ab2G⟩, ab2H, ?_⟩
    dsimp only
    rw [hnormal]
    refine ⟨he, cW, hIR, hIS, gdg, ao6, aQt, residual,
      s, r, hr, J, c, H', g, hJ, hc', hi', hzero', ?_, hg, aKY, ab2I,
      hlocal, ?_⟩
    · exact fun t eps oQ hle => hopen t eps oQ (hle.trans a2A)
    · simpa only [hnormal] using failure
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ackA
    {X ι : Type} [Qa X] [T2Space X]
    (O : aqA X)
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (hR : Qd R) (he : j3 e R)
    (U : af0 e R W S T C D f₀ f₁)
    (K : Bool → SimplicialComplex ℝ P2) (hK : ∀ side, (K side).faces.Finite)
    (hKs : ∀ side, (K side).space = if side then T else S)
    (hf : ∀ side, e5 e (if side then f₁ else f₀) (K side).space)
    (hi : ∀ side, IsEmbedding (fun z : (K side).space => (if side then f₁ else f₀) z))
    (kZ : ∀ side, ∀ z ∈ (K side).space,
      (if side then f₁ else f₀) z ∈ frontier R ↔ z ∈ frontier (K side).space)
    {r w : ℝ} (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    {j : Bool → V2 → X}
    (P : ∀ side, uY e (R \ U.map '' akT r) (j side))
    (himage : ∀ side, j side '' Disk =
      (if side then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ) (o : Bool → Bool → Bool)
    (hρ : ∀ side, 0 < ρ side) (hwρ : ∀ side, w / ρ side ≤ 1)
    (hmark : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      (P side).map (z, s) = F side (z, (w / ρ side) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t, s) =
        aIW U r (ρ side) 0 1 side b (sign (o side b) * s, t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P side).map '' (Disk ×ˢ Ioo (-v) v)))) :
    ∃ (P' : ∀ side, uY e (R \ U.map '' akT r) (j side))
      (F' : Bool → V2 × ℝ → X),
      (∀ side, (P' side).map = (P side).map ∘ bzp (sign (o side false))) ∧
      (∀ side, F' side = F side ∘ bzp (sign (o side false))) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        (P' side).map (z, s) = F' side (z, (w / ρ side) * s)) ∧
      (∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
        F' side (aCo b t, s) = aIW U r (ρ side) 0 1 side b (s, t)) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        F' side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) ∧
      Disjoint ((P' false).map '' (Disk ×ˢ J)) ((P' true).map '' (Disk ×ˢ J)) ∧
      (∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
          ((P' side).map '' (Disk ×ˢ Ioo (-v) v)))) ∧
      (∀ side a, (P' side).map '' (Disk ×ˢ Icc (-a) a) =
        (P side).map '' (Disk ×ˢ Icc (-a) a)) ∧
      ∀ side a, (P' side).map '' (Disk ×ˢ Ioo (-a) a) =
        (P side).map '' (Disk ×ˢ Ioo (-a) a) := by
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have hQ : IsClosed (R \ U.map '' akT r) :=
    (aht.af0.dKq U hR he hr hr1.le).isClosed
  have i13 (side : Bool) : o side false = o side true :=
    ackB O he U side (K side) (hK side) (hKs side)
      (hf side) (hi side) (kZ side) hr hr1 (hρ side) hw (hwρ side)
      (P side) hQ sdiff_subset (himage side) (F side) (o side) (hmark side) (amI side)
  exact acjN U P F ρ o hmark amI ahi hdis hopen i13
end PoincareMT.aY.dO.Annuli.aqN
end
