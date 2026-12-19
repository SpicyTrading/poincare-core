/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import PoincareCore.Part413
import PoincareCore.Part412
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => IsManifold
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qe E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qh (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem pOD
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (N : d9 (G.limit.flow.metric 0))
    (aeS : N.connection = G.limit.flow.connection 0)
    {K : Set G.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      K ⊆ G.exhaustion.space k ∧ ∃ cTn : d9 g,
        cTn.epsilon = N.epsilon ∧ cTn.center = f N.center ∧ cTn.connection = D ∧
        cTn.carrier = f '' N.carrier ∧ cTn.lK = f '' N.lK ∧
        cTn.cO = f ∘ N.cO ∧
        cTn.dD = N.dD ∘ f.symm ∧
        ∀ a b : ℝ, -N.epsilon⁻¹ ≤ a → b ≤ N.epsilon⁻¹ →
          cTn.region a b = f '' N.region a b := by
  filter_upwards [xQC
    G P F R N aeS hK hNK] with k hk
  dsimp only
  refine ⟨hk.1, lXv N
    (M13.aol
      ((F (G.subsequence k)).connection
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k)))
    (bll G F R k) ?_ hk.2.1 hk.2.2⟩
  rw [bll, ddH]
  exact hNK.trans hk.1
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem l1w
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {g0 : ℝ} (hg0 : 0 < g0) :
    ∃ k : ℝ, 0 < k ∧ ∀ (F : kW.{u}) (O : adG F),
      apF p F O → ai7 F →
      aIo F (abg O) →
      ∀ (T a0 : ℝ), T ≤ O.H → T ≤ wO (p.i + 1) →
        g0 ≤ -a0 → T + a0 ≤ wO p.i - g0 →
        ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
          Qc (U : Set (F.slice T).carrier) → IsConnected (U : Set (F.slice T).carrier) →
          ∀ (e : rJ F (F.slice T) T 1 (Icc a0 0) U),
            (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
            ∀ G : bY 3 U (Icc (T + a0) T),
              (∀ s (hs : s ∈ Icc a0 0) (y : U) (v w : Qj (𝓡 3) y),
                (F.metric (T + s / 1)).inner (e.forward s hs y.val)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                    (G.metric (T + s / 1)).inner y v w) →
              (∀ s (hs : s ∈ Icc a0 0) (y : U),
                (G.connection (T + s / 1)).aF y =
                  (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
              (∀ s (hs : s ∈ Icc a0 0) (y : U),
                (G.connection (T + s / 1)).iQ y =
                  (F.connection (T + s / 1)).iQ (e.forward s hs y.val)) →
              (∀ t ∈ Icc (T + a0) T, ∀ y : U, ∀ v w : Qj (𝓡 3) y,
                0 ≤ (G.connection t).jW y v w v w) →
              (∀ (ha0 : a0 ∈ Icc a0 0) (q : U), T + a0 / 1 = 0 ∨
                ¬ auT F (T + a0 / 1) (e.forward a0 ha0 q.val) ∨
                ∃ hT : T + a0 / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + a0 / 1)).carrier],
                    ∃ i : Fin (F.event (T + a0 / 1) hT).w6,
                      (connectedComponent (e.forward a0 ha0 q.val) ∩
                        ((F.event (T + a0 / 1) hT).caps i).carrier).Nonempty) →
              ∀ (x : U) (r : ℝ), 0 < r → r ≤ p.setup.epsilon →
                ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                  ((F.metric T).ball x.val r),
                  (∀ hs y, y ∈ (F.metric T).ball x.val r → HEq (test.forward 0 hs y) y) →
                  (∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x.val r,
                    (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤
                      r⁻¹ ^ 2) →
                  ENNReal.ofReal (k * r ^ 3) ≤
                    m7 (F.metric T) ((F.metric T).ball x.val r) := by
  obtain ⟨A, hA, _hCA, aVy⟩ := pM7 P S p compatible
  let C := S.setup.C
  let rho := p.r (Fin.last p.i)
  have hC : 1 ≤ C := S.setup.eca
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have agt : 0 < A := zero_lt_one.trans_le hA
  have jD : 0 < rho := p.r_pos _
  let sigma := min (g0 / 2) (rho ^ 2 / (64 * A))
  let c := 1 / (64 * A * C)
  let a := sigma * Real.exp (-5 / c)
  let eta := a / 2
  let R := Real.sqrt a / (4 * A * 1)
  let L0 := max (rho⁻¹ ^ 2) (C * c / a)
  have oO : 0 < sigma := by dsimp only [sigma]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha : 0 < a := mul_pos oO (Real.exp_pos _)
  have jh : 0 < eta := half_pos ha
  have c2P : eta < a := half_lt_self ha
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL0 : 0 < L0 := (sq_pos_of_pos (inv_pos.mpr jD)).trans_le (le_max_left _ _)
  obtain ⟨V, hV, z9⟩ := xKX P S p compatible
    (show 0 < 2 * L0 by positivity)
    (show (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ 2 * L0 from
      (le_max_left _ _).trans (by linarith only [hL0])) hR
  let auO := wO (p.i + 1)
  let age := 3 * g0 / 4
  have aoM : 0 < age := by dsimp only [age]; positivity
  obtain ⟨Q⟩ := P.m15.uniform auO 2 (V / 8)
    (by dsimp only [auO, wO]; positivity) (by norm_num) (by positivity)
  refine ⟨Q.kappa * ew7 p.setup.epsilon age ^ 3,
    xxO p.setup.epsilon_pos aoM Q.aqS, ?_⟩
  intro F O old ab5 a5O T a0 hTH fYq kY4 xKY U hcompact hconnected
    e based G metric scalar norm hsec ahL x r hr byH test fYr l1G
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconnected
  let b := T + a0
  let d := T - b
  have ha0 : a0 < 0 := by linarith only [kY4, hg0]
  have hbT : b < T := by dsimp only [b]; linarith only [ha0]
  have hd : 0 < d := sub_pos.mpr hbT
  have hdg : g0 ≤ d := by dsimp only [d, b]; linarith only [kY4]
  have hb0 : 0 ≤ b := by
    have ht := e.afN (mem_image_of_mem (fun s : ℝ => T + s / 1)
      (show a0 ∈ Icc a0 0 from ⟨le_rfl, ha0.le⟩))
    simpa only [div_one, mem_Ici, b] using F.ao7 ht
  have aKe : ∀ s ∈ Icc b T, ∀ y : U, 0 ≤ (G.connection s).aF y :=
    fun s hs y => M04.ffU (G.connection s) y (hsec s hs y)
  have gIs : sigma ≤ (T - b) / 2 := (min_le_left _ _).trans
    (by change g0 / 2 ≤ d / 2; linarith only [hdg])
  obtain ⟨hL, path, hstart, hmin, afT, v, hv, fnF, _hvBound, _hred⟩ :=
    je.l1o P.ordinary hbT hc oO gIs rfl jh c2P G aKe x
  let q := path.curve (d - v)
  have alA : 0 < v := ha.trans_le hv.1
  have l1H : v ≤ sigma := hv.2
  have hvd : v ≤ d / 2 := l1H.trans gIs
  have cbM : v ≤ rho ^ 2 / (64 * A) := l1H.trans (min_le_right _ _)
  let L := max (rho⁻¹ ^ 2) (C * c / v)
  obtain ⟨alq, aed⟩ := je.l1p agt hCpos jD alA
    (show c ≤ 1 / (64 * A * C) from le_rfl) cbM
  have dFi : L ≤ L0 := max_le_max le_rfl
    (div_le_div_of_nonneg_left (mul_nonneg hCpos.le hc.le) ha hv.1)
  have hbv : b + v ∈ Icc b T := ⟨by linarith only [alA],
    by dsimp only [d] at hvd; linarith only [hvd, hbT]⟩
  have yP := je.l1q (rho := rho) hC alA
    (aKe _ hbv q) fnF
  have aBW : Icc b (b + v) ⊆ Icc b T := Icc_subset_Icc le_rfl hbv.2
  have aFd : Icc b (b + v) ⊆ abg O ∩ cu7 p := by
    intro s hs
    have hvg : v ≤ g0 / 2 := l1H.trans (min_le_left _ _)
    have cva : s < wO p.i := by
      dsimp only [b] at hs
      linarith only [hs.2, hvg, xKY, hg0]
    have hsT : s < T := by
      dsimp only [d] at hvd
      linarith only [hs.2, hvd, hbT]
    exact ⟨⟨hb0.trans hs.1, hsT.trans_le hTH⟩, hb0.trans hs.1, cva⟩
  let PS : cnA.{u} := {
    acO := fun M _ _ _ => P.m04.acO 3 M
    azp := fun M _ _ _ => P.m04.azp 3 M
    ay4 := fun M _ _ _ => P.m04.ay4 3 M }
  have tW (s : ℝ) (hs : s ∈ Icc b (b + v)) (z : U)
      (hz : L < (G.connection s).aF z) :
      bhI (G.metric s) (G.connection s) z A := by
    have hp : s - T ∈ Icc a0 0 := by
      have hsI := aBW hs
      dsimp only [b] at hsI
      constructor <;> linarith only [hsI.1, hsI.2]
    have lB : T + (s - T) / 1 = s := by simp
    have hJ : Icc (T + (s - T) / 1) (b + v) ⊆ Icc b T := by
      rw [lB]
      exact Icc_subset_Icc hs.1 hbv.2
    have h := aVy F O old (F.slice T) T 1 (Icc a0 0) (Icc b T)
      U hcompact hconnected e (s - T) hp (by simpa only [lB] using aFd hs)
      G (b + v) L (by simpa only [lB] using hs.2) hJ
      (metric (s - T) hp) (scalar (s - T) hp)
      ((congrArg (fun t => ∀ y : U, 0 ≤ (G.connection t).aF y)
        lB).mpr (aKe s (aBW hs)))
      q z yP.2 (le_max_left _ _)
      ((congrArg (fun t => L < (G.connection t).aF z) lB).mpr hz)
    exact (congrArg (fun t => bhI
      (G.metric t) (G.connection t) z A) lB).mp h
  have bMD := je.l1r PS G q hbv.1 aBW
    agt.le alq yP.1
    (fun s hs hz => (tW s (Ioo_subset_Icc_self hs) q hz).2.2)
    (by simpa only [add_sub_cancel_left] using
      aed.trans (by norm_num : (1 : ℝ) / 64 ≤ 1 / 4))
  have a2H := je.l1s hA (le_rfl (a := (1 : ℝ)))
    alq ha hv.1 aed
  have dqO := je.l1t (G.metric b)
    (G.connection b) agt alq q a2H.2
    (by linarith only [bMD b ⟨le_rfl, hbv.1⟩, alq])
    (fun z hz => (tW b ⟨le_rfl, hbv.1⟩ z (by linarith only [hz, alq])).2.1)
  have dqP := je.l1u PS G q alA.le aBW agt.le
    alq dqO (fun z _hz s hs hz =>
      (tW s (Ioo_subset_Icc_self hs) z (by linarith only [hz, alq])).2.2) aed
  have jU3 : a0 ∈ Icc a0 0 := ⟨le_rfl, ha0.le⟩
  have pM9 : T + a0 / 1 = b := by simp only [div_one, b]
  have l0U : T + a0 / 1 ∈ abg O ∩ cu7 p := by
    simpa only [div_one] using aFd (show b ∈ Icc b (b + v) from ⟨le_rfl, hbv.1⟩)
  have hvol := z9 F O old ab5 a5O (F.slice T) T 1 (Icc a0 0)
    U hcompact hconnected e a0 jU3 l0U
    (G.metric (T + a0 / 1)) (G.connection (T + a0 / 1))
    (fun y w z => (metric a0 jU3 y w z).symm) (scalar a0 jU3)
    ((congrArg (fun t => ∀ y : U, ∀ v w : Qj (𝓡 3) y,
      0 ≤ (G.connection t).jW y v w v w) pM9).mpr
        (hsec b ⟨le_rfl, hbT.le⟩)) q
    (by
      intro z hz
      have hz' : z ∈ closure ((G.metric b).ball q R) := by
        exact subset_closure (by simpa only [div_one] using hz)
      have h := dqO z hz'
      have hbound : (G.connection b).aF z ≤ 2 * (2 * L0) := by
        linarith only [h, dFi]
      exact (congrArg (fun t => (G.connection t).aF z ≤ 2 * (2 * L0))
        pM9).mpr hbound)
    (ahL jU3 q)
  have xKZ : ENNReal.ofReal V ≤
      m7 (G.metric b) ((G.metric b).ball q (R / 2)) := by
    simpa only [div_one] using hvol
  have xK0 := xK1 G q hR hA alq alA.le aBW
    (fun s hs => hsec s (aBW hs)) (fun z hz s hs => (dqP z hz s hs).le)
    aed xKZ
  have dqQ : T - d = b := by dsimp only [d]; ring
  have ko : Icc (T - d) T ⊆ Icc b T := by rw [dqQ]
  have cb4 := je.l1v P.m04 hd jh
    (c2P.trans_le hv.1) hvd hA (le_rfl (a := (1 : ℝ))) alq ha hv.1
    ko hL x path hstart hmin afT aKe
    (by simpa only [dqQ] using fun s hs => hsec s (aBW hs))
    (by simpa only [dqQ] using fun z hz s hs => (dqP z hz s hs).le) aed
  let seed := (G.metric (b + v / 2)).ball q (R / 2)
  have hopen : IsOpen seed := M04.bcl _ _ _
  have xK2 : ∀ y ∈ seed, aat G T x y (d - v / 2) ≤ 2 := by
    simpa only [dqQ] using cb4
  have xK3 : T - (d - v / 2) = b + v / 2 := by dsimp only [d]; ring
  apply je.xIL (tau := d - v / 2)
    P.m12 P.m13 P.m14 P.ordinary Q p.setup.epsilon_pos aoM
    ha0 U e based G metric norm x (by dsimp only [d, b]; linarith only [alA])
    (by dsimp only [auO, d]; linarith only [fYq, hb0, alA])
    (by dsimp only [age]; linarith only [hdg, hvd]) seed hopen xK2
    (by simpa only [xK3] using xK0) hr byH test fYr l1G
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
def bJz (F : kW.{u}) (base Q A : ℝ)
    (center : (F.slice base).carrier) : TopologicalSpace.Opens (F.slice base).carrier :=
  ⟨(F.metric base).ball center (A / Real.sqrt Q), M04.bcl _ _ _⟩
structure bGn
    (S : afB.{u}) (B : aG5.{u} S.setup.C)
    (p : afC S.constants) {F : kW.{u}}
    (O : adG F) {W : al9 F} (H : apc W)
    (base Q r A aGF tau K L a R rho : ℝ) (N : ℕ)
    (center : (F.slice base).carrier) where
  original : rJ F (F.slice base) base Q (Icc (-aGF) 0)
    (bJz F base Q A center)
  short : tau ≤ aGF
  rho_pos : 0 < rho
  point : bJz F base Q A center
  pF3 : point.val = center
  time : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval
  cylinder : abI H.generalized (F.slice base) base Q (Icc (-tau) 0)
    (bJz F base Q A center)
  flow : bY 3 (bJz F base Q A center) (Icc (-tau) 0)
  ew2 : ∀ s hs y, y ∈ bJz F base Q A center →
    H.history.forward (base + s / Q) (time s hs) (cylinder.forward s hs y) =
      original.forward s ⟨(neg_le_neg short).trans hs.1, hs.2⟩ y
  metric : ∀ s hs (z : bJz F base Q A center)
    (v w : Qj (𝓡 3) z),
    (flow.metric s).inner z v w = cylinder.abL s hs z.val
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : bJz F base Q A center → (F.slice base).carrier) z v)
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : bJz F base Q A center → (F.slice base).carrier) z w)
  scalar : ∀ s hs (z : bJz F base Q A center),
    (flow.connection s).aF z =
      (H.generalized.connection (base + s / Q)).aF (cylinder.forward s hs z.val) / Q
  norm : ∀ s hs (z : bJz F base Q A center),
    (flow.connection s).iQ z =
      (H.generalized.connection (base + s / Q)).iQ
        (cylinder.forward s hs z.val) / Q
  bound : ∀ s ∈ Icc (-tau) 0, ∀ z, (flow.connection s).iQ z ≤ K
  arD : ∀ z, (flow.connection 0).aF z =
    (F.connection base).aF z.val / Q
  pF9 : (flow.connection 0).aF point = 1
  terminal : ∀ h0 : (0 : ℝ) ∈ Icc (-tau) 0,
    let j := bXS (bJz F base Q A center)
      point (cu4 H _ time cylinder) h0
    j.source = univ ∧ j.target = bJz F base Q A center ∧
      ∀ z, j z = z.val
  cover : ewZ (flow.metric 0) point a R rho N
  quadratic : ∀ i, ∀ z ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
    (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (flow.metric 0).c7 (cover.chart i).chart z v v ∧
      (flow.metric 0).c7 (cover.chart i).chart z v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2
  maps : Fin (N + 1) → aYc rho →
    Poincare.atD E center
  projection : ∀ i z, (maps i z).val = ((cover.chart i).chart z.val).val
  zero : maps 0 (bDq rho_pos) = ⟨center, mem_connectedComponent⟩
  geometry : ∀ i, Topology.IsOpenEmbedding (maps i) ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (maps i)
  distances :
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q original.iO
    letI := bT2 h center
    ∀ i z z', (1 / 2 : ℝ) * dist z z' ≤ dist (maps i z) (maps i z') ∧
      dist (maps i z) (maps i z') ≤ (3 / 2 : ℝ) * dist z z'
  lWu :
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q original.iO
    letI := bT2 h center
    ∀ i z, dist (⟨center, mem_connectedComponent⟩ : Poincare.atD E center)
      (maps i z) ≤ a + R
  jTd :
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q original.iO
    ∀ i (z : aYc rho) (v w : Qj (𝓡 3) z),
      (h.aFF center).inner (maps i z)
        (mfderiv (𝓡 3) (𝓡 3) (maps i) z v) (mfderiv (𝓡 3) (𝓡 3) (maps i) z w) =
      (flow.metric 0).inner ((cover.chart i).chart z.val)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc rho => (cover.chart i).chart y.val) z v)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc rho => (cover.chart i).chart y.val) z w)
  cores :
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q original.iO
    letI := bT2 h center
    ∃ core : Set (aYc rho), Qc core ∧
      (∀ z, z ∈ core ↔ z.val ∈ Metric.closedBall (0 : E) (rho / 4)) ∧
      Metric.ball (⟨center, mem_connectedComponent⟩ : Poincare.atD E center) a ⊆
        ⋃ i, maps i '' core
  good : ∀ i, cCj S B p O H
    (bJz F base Q A center) cylinder flow
      (nO := r) (L := L) (eta := 1) (cover.chart i)
theorem xru
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    (F : ℕ → kW.{u}) (O : ∀ n, adG (F n))
    (W : ∀ n, al9 (F n)) (H : ∀ n, apc (W n))
    (base r delta : ℕ → ℝ) (ht : ∀ n, base n ∈ (H n).generalized.interval)
    (x : ∀ n, ((H n).generalized.slice (base n)).carrier)
    (old : ∀ n, apF p (F n) (O n))
    (hBase : ∀ n, base n ∈ Ico (wO p.i) (O n).H)
    (awX : ∀ n, ai7 (F n))
    (auz : ∀ n, apl (F n) (Ico 0 (base n)) (r n))
    (ecj : ∀ n, (r n)⁻¹ ^ 2 ≤ ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n)))
    (aGp : ∀ n t, t ∈ abg (O n) ∩
      Ico (wO (p.i - 1)) (O n).H → (F n).parameters.delta t ≤ delta n)
    (hdelta : Tendsto delta atTop (𝓝 0))
    (alf : Tendsto (fun n => ((F n).connection (base n)).aF
      ((H n).history.forward (base n) (ht n) (x n))) atTop atTop)
    (A aGF K : ℕ → ℝ) (hA : ∀ j, 0 < A j) (bSO : ∀ j, 0 < aGF j)
    (hK : ∀ j, 0 ≤ K j) (aV7 : ∀ R : ℝ, 0 < R → ∃ j, R ≤ A j)
    {eck ecl : ℝ} (gHw : 0 < eck) (gHx : 0 < ecl) :
    let Q : ℕ → ℝ := fun n => (H n).generalized.scalar ⟨base n, x n⟩
    let center := fun n => (H n).history.forward (base n) (ht n) (x n)
    let U := fun j n => bJz (F n) (base n) (Q n) (A j) (center n)
    (∀ᶠ n in atTop, ENNReal.ofReal (ecl / Real.sqrt (Q n) ^ 3) ≤
      m7 ((H n).generalized.metric (base n))
        (((H n).generalized.metric (base n)).ball (x n) (eck / Real.sqrt (Q n)))) →
    ∀ e : ∀ j (n : {k : ℕ // j ≤ k}),
      rJ (F n.val) ((F n.val).slice (base n.val)) (base n.val) (Q n.val)
        (Icc (-(aGF j)) 0) (U j n.val),
    (∀ (j : ℕ) (n : {k : ℕ // j ≤ k}) hs (z : ((F n.val).slice (base n.val)).carrier),
      z ∈ U j n.val → HEq ((e j n).forward 0 hs z) z) →
    (∀ (j : ℕ) (n : {k : ℕ // j ≤ k}) s hs (z : ((F n.val).slice (base n.val)).carrier),
      z ∈ U j n.val →
      ((F n.val).connection (base n.val + s / Q n.val)).iQ
        ((e j n).forward s hs z) ≤ K j * Q n.val) →
    let a := fun j : ℕ => (j : ℝ) + 1
    let byS := fun j => a j + eck + 1
    ∃ m : ℕ → ℕ, (∀ j, 6 * byS j ≤ A (m j)) ∧
      let L := fun j => max 1 (9 * K (m j))
      let tau := fun j => min (aGF (m j) / 2) (1 / (4 * aTJ S B * L j))
      let aZz := fun j => 13 * max (4 * L j / 3) 1
      let cnB := fun j => RiemannianMetric.bz2 3 (aZz j) (byS j) ecl
      ∃ rho : ℕ → ℝ,
        (∀ j, 0 < tau j ∧ tau j < aGF (m j) ∧ 0 < rho j ∧
          2 * rho j < cnB j ∧ cnB j < byS j) ∧
        (∀ j s, |s| ≤ 2 * rho j →
          ((aZz j) * s ^ 2) * Real.exp (max 1 ((aZz j) * s ^ 2)) ≤ 3) ∧
      let N := fun j => ⌈RiemannianMetric.akE 3 (aZz j) (3 * a j) /
        RiemannianMetric.akE 3 (aZz j) (min (a j / 2) (rho j / 4) / 2)⌉₊ + 1
      ∃ lambda : ℕ → ℕ, StrictMono lambda ∧
      ∃ available : ∀ k j, j ≤ k → m j ≤ lambda k,
      ∃ data : ∀ k j, j ≤ k → bGn S B p (O (lambda k)) (H (lambda k))
        (base (lambda k)) (Q (lambda k)) (r (lambda k)) (A (m j))
        (aGF (m j)) (tau j) (K (m j)) (L j) (a j) (cnB j) (rho j) (N j)
        (center (lambda k)),
        ∀ k j hjk, (data k j hjk).original = e (m j) ⟨lambda k, available k j hjk⟩ := by
  classical
  let Q : ℕ → ℝ := fun n => (H n).generalized.scalar ⟨base n, x n⟩
  let center := fun n => (H n).history.forward (base n) (ht n) (x n)
  let U := fun j n => bJz (F n) (base n) (Q n) (A j) (center n)
  dsimp only
  intro z9 e agZ hbound
  let a := fun j : ℕ => (j : ℝ) + 1
  let byS := fun j => a j + eck + 1
  have ha (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have fRj (j : ℕ) : 0 < byS j := by dsimp only [byS]; linarith [ha j]
  choose m hm using fun j => aV7 (6 * byS j) (mul_pos (by norm_num) (fRj j))
  let L := fun j => max 1 (9 * K (m j))
  let tau := fun j => min (aGF (m j) / 2) (1 / (4 * aTJ S B * L j))
  let aZz := fun j => 13 * max (4 * L j / 3) 1
  let cnB := fun j => RiemannianMetric.bz2 3 (aZz j) (byS j) ecl
  have hapos (j : ℕ) : a j ≤ byS j := by dsimp only [byS]; linarith
  have xrv (j : ℕ) : a j + eck ≤ byS j := by dsimp only [byS]; linarith
  choose rho jD atx cQ factory using fun j =>
    xrm (hK (m j)) (ha j) gHw gHx (hapos j) (xrv j) (hm j)
  have kB (j : ℕ) : 0 < tau j := by
    have hL : 0 < L j := zero_lt_one.trans_le (le_max_left _ _)
    exact lt_min (half_pos (bSO (m j))) (one_div_pos.mpr
      (mul_pos (mul_pos (by norm_num) (dqy S B)) hL))
  have tO (j : ℕ) : tau j < aGF (m j) :=
    (min_le_left _ _).trans_lt (half_lt_self (bSO (m j)))
  have lC (j : ℕ) : cnB j < byS j :=
    RiemannianMetric.dOe 3 (aZz j) (fRj j) ecl
  have sources := fun (j : ℕ) =>
    (xrq P S B p hp
      (Filter.comap (Subtype.val : {n : ℕ // m j ≤ n} → ℕ) atTop)
      (fun n => F n.val) (fun n => O n.val) (fun n => W n.val) (fun n => H n.val)
      (fun n => base n.val) (fun n => r n.val) (fun n => delta n.val)
      (fun n => ht n.val) (fun n => x n.val) (fun n => old n.val)
      (fun n => hBase n.val) (fun n => awX n.val) (fun n => auz n.val)
      (fun n => ecj n.val) (fun n => aGp n.val)
      (hdelta.comp tendsto_comap) (alf.comp tendsto_comap)
      (hA (m j)) (bSO (m j))).2.2.2
        (e (m j)) (agZ (m j)) (hbound (m j))
  choose points times cylinders flows d8T good using sources
  let N := fun j => ⌈RiemannianMetric.akE 3 (aZz j) (3 * a j) /
    RiemannianMetric.akE 3 (aZz j) (min (a j / 2) (rho j / 4) / 2)⌉₊ + 1
  have agz (j : ℕ) : ∀ᶠ n in atTop, ∃ hn : m j ≤ n,
      ∃ d : bGn S B p (O n) (H n) (base n) (Q n) (r n) (A (m j))
        (aGF (m j)) (tau j) (K (m j)) (L j) (a j) (cnB j) (rho j) (N j) (center n),
        d.original = e (m j) ⟨n, hn⟩ := by
    filter_upwards [eventually_ge_atTop (m j), z9, Filter.eventually_comap.mp (good j)]
      with n hn hv hg
    let k : {n : ℕ // m j ≤ n} := ⟨n, hn⟩
    rcases d8T j k with ⟨hp0, yI, hG, hnorm, hscalar, hone, _hterminal, hmap⟩
    let h0 : (0 : ℝ) ∈ Icc (-(tau j)) 0 := ⟨neg_nonpos.mpr (kB j).le, le_rfl⟩
    obtain ⟨cover, baf, d7, himage⟩ := factory j (H n) (base n)
      (aGF (m j)) (tau j) (ht n) (bSO (m j)) (kB j) (x n)
      (e (m j) k) (agZ (m j) k) hv (points j k) hp0
      (times j k) (cylinders j k) (flows j k)
      (fun z => (hG 0 h0 z).1) (fun z => (hG 0 h0 z).2.2)
      (hnorm 0 h0) hmap.2.2
    let ereal := cu4 (H n) (U (m j) n)
      (times j k) (cylinders j k)
    obtain ⟨maps, aAx, hzero, apj, hdist, lWx, xrw, bgX⟩ :=
      xq9 (U (m j) n) (points j k) ereal h0
        ((flows j k).metric 0) (center n) hp0 hmap.2.2 d7 cover
        (ha j) (hapos j) (lC j).le (jD j) (atx j) himage baf
    refine ⟨hn, {
      original := e (m j) k
      short := (tO j).le
      rho_pos := jD j
      point := points j k
      pF3 := hp0
      time := times j k
      cylinder := cylinders j k
      flow := flows j k
      ew2 := yI
      metric := fun s hs z => (hG s hs z).1
      scalar := fun s hs z => (hG s hs z).2.1
      norm := fun s hs z => (hG s hs z).2.2
      bound := hnorm
      arD := hscalar
      pF9 := hone
      terminal := fun _ => hmap
      cover := cover
      quadratic := baf
      maps := maps
      projection := fun i z => (aAx i z).trans (hmap.2.2 _)
      zero := hzero
      geometry := apj
      distances := hdist
      lWu := lWx
      jTd := xrw
      cores := bgX
      good := fun i => hg k rfl _ (cover.chart i) }, rfl⟩
  obtain ⟨lambda, aaY, selected⟩ := Poincare.dBC agz
  choose available data aap using selected
  exact ⟨m, hm, rho, fun j => ⟨kB j, tO j, jD j, atx j, lC j⟩,
    cQ, lambda, aaY, available, data, aap⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem ivp (j : ℕ)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {tau R L eta rho : ℝ} (kB : 0 < tau) (jD : 0 < rho)
    (atx : 2 * rho < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * rho →
      ((13 * max (4 * L / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L / 3) 1) * s ^ 2)) ≤ 3)
    (F0 : {k : ℕ // j ≤ k} → kW.{u})
    (O : ∀ a, adG (F0 a))
    (W : ∀ a, al9 (F0 a))
    (H : ∀ a, apc (W a))
    (C0 : {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : {k : ℕ // j ≤ k} → ℝ)
    (U : ∀ a, Opens (C0 a).carrier)
    (e : ∀ a, abI (H a).generalized (C0 a)
      (base a) (Q a) (Icc (-tau) 0) (U a : Set (C0 a).carrier))
    (F : ∀ a, bY 3 (U a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (aMv : ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (O a) (H a) (U a) (e a) (F a)
        (τ := tau) (base := base a) (Q := Q a) (nO := nO a)
        (R := R) (L := L) (eta := eta) (C a))
    (f0 : ℕ → E → V)
    (yA : ∀ a, EqOn (f0 a.val)
      (((F a).metric 0).c7 (C a).chart)
      (Metric.ball 0 (rho / 2))) :
    (∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Metric.ball (0 : E) (rho / 2),
        ‖iteratedFDeriv ℝ m (f0 k) x‖ ≤ D) ∧
      (∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Ioo (-(tau / 2)) 0, ∀ x ∈ Metric.closedBall (0 : E) rho,
          ‖iteratedFDeriv ℝ m
            (brn j (fun a => (U a : Type u)) F C f0 k)
            (t, x)‖ ≤ D) := by
  let l := Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop
  have z8 := lWN l S B p P kB
    F0 O W H C0 base Q nO U e F C aMv
  have kq : 0 < 13 * max (4 * L / 3) 1 :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have eKJ : Metric.ball (0 : E) (rho / 2) ⊆ Metric.closedBall 0 rho :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  constructor
  · intro m
    obtain ⟨D, hD, hbound⟩ :=
      pGu P.m04 kB kq jD atx cQ m
    have xsH := Filter.eventually_comap.mp z8
    refine ⟨D, hD, ?_⟩
    filter_upwards [xsH, eventually_ge_atTop j] with k hk hjk x hx
    let a : {k : ℕ // j ≤ k} := ⟨k, hjk⟩
    have nQ := pGv
      (fun _ => aYc rho) (i := 0) (yA a) m hx
    rw [nQ]
    exact hbound (F a) (C a) (hk a rfl) 0 ⟨by linarith, le_rfl⟩
      x (eKJ hx) m le_rfl
  · intro m
    obtain ⟨D, hD, hbound⟩ := xsI l S B p P
      kB jD atx cQ F0 O W H C0 base Q nO U e F C aMv
      (fun a q => ((F a).metric q.1).c7 (C a).chart q.2)
      (Filter.Eventually.of_forall (fun _ _ _ => rfl))
      (K := Metric.closedBall 0 rho) (Subset.refl _) m
    have xsJ := Filter.eventually_comap.mp hbound
    refine ⟨D, hD, ?_⟩
    filter_upwards [xsJ, eventually_ge_atTop j] with k hk hjk t ht x hx
    rw [xsK j (fun a => (U a : Type u))
      F C f0 hjk]
    exact hk ⟨k, hjk⟩ rfl t ht x hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B
theorem pYe
    (D : Set (F.slice I.akS.start).carrier) (hD : IsOpen D)
    (lP : I.bjz ⊆ D) (r : Ico I.akS.start T)
    (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, r.1 < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice r.1).carrier,
        x ∉ I.akS.identify r '' D →
          a < ((I.akS.brr r).connection t).aF x := by
  obtain ⟨s, hs, hsT, htail⟩ := B.ybw D hD lP a ha
  obtain ⟨b, hb, hbT⟩ := exists_between (max_lt r.2.2 hsT)
  refine ⟨b, (le_max_left _ _).trans_lt hb, hbT, ?_⟩
  intro t ht x hx
  rw [I.akS.jXY]
  apply htail t ⟨((le_max_right _ _).trans_lt hb).le.trans ht.1, ht.2⟩
    ((I.akS.identify r).symm x)
  intro hin
  exact hx ⟨(I.akS.identify r).symm x, hin, (I.akS.identify r).apply_symm_apply x⟩
theorem yhb
    (D : Set (F.slice I.akS.start).carrier) (hD : IsOpen D)
    (lP : I.bjz ⊆ D) (r : Ico I.akS.start T) :
    ∃ s : ℝ, r.1 < s ∧ s < T ∧
      ∀ t : Ico r.1 T, s ≤ t.1 → ∀ x : (F.slice r.1).carrier,
        x ∉ I.akS.identify r '' D →
          ajR F t.1 (I.akS.bX2 r t x)
            F.parameters.epsilon F.parameters.C := by
  have hrT : 0 < F.parameters.r T := F.parameters.r_pos T I.a6V.le
  have hinv : (F.parameters.r T)⁻¹ < I.rho⁻¹ :=
    (inv_lt_inv₀ hrT I.rho_pos).mpr I.iAa
  have oW : (F.parameters.r T)⁻¹ ^ 2 < I.rho⁻¹ ^ 2 := by
    have := inv_pos.mpr hrT
    nlinarith
  obtain ⟨s, hs, hsT, htail⟩ := B.pYe D hD lP r _ oW
  refine ⟨s, hs, hsT, ?_⟩
  intro t ht x hx
  have htmem := I.akS.afN ⟨r.2.1.trans t.2.1, t.2.2⟩
  have aBR : 0 ≤ t.1 := F.ao7 htmem
  have hr : F.parameters.r T ≤ F.parameters.r t.1 :=
    F.parameters.che aBR I.a6V.le t.2.2.le
  have fZ1 : (F.parameters.r t.1)⁻¹ ^ 2 ≤ (F.parameters.r T)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (F.parameters.r_pos t.1 aBR).le)
      ((inv_le_inv₀ (F.parameters.r_pos t.1 aBR) hrT).mpr hr) 2
  have hscalar := htail t.1 ⟨ht, t.2.2⟩ x hx
  have hident := ((I.akS.brr r).connection t.1).av9
    (F.connection t.1) isOpen_univ (I.akS.bX2 r t).contMDiff.contMDiffOn
    (fun y _ v w => (I.akS.iAL r t y v w).symm) (mem_univ x)
  rw [hident] at hscalar
  exact I.canonical t.1 htmem _ (fZ1.trans hscalar.le)
theorem yhc
    (D : Set (F.slice I.akS.start).carrier) (hD : IsOpen D)
    (lP : I.bjz ⊆ D) (r : Ico I.akS.start T) :
    ∃ s : ℝ, r.1 < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice r.1).carrier,
        x ∉ I.akS.identify r '' D →
          (∃ K : d9 ((I.akS.brr r).metric t),
            K.center = x ∧ K.epsilon = F.parameters.epsilon) ∨
          (∃ K : nJ ((I.akS.brr r).metric t),
            x ∈ K.core ∧ K.epsilon = F.parameters.epsilon ∧ K.aan ≤ F.parameters.C) ∨
          (∃ U : Set (F.slice r.1).carrier, x ∈ U ∧ U = connectedComponent x ∧
            ∀ y ∈ U, ∀ v w : Qj (𝓡 3) y,
              aO.afl ((I.akS.brr r).metric t) y v w →
                0 < ((I.akS.brr r).connection t).oH y v w) := by
  obtain ⟨s, hs, hsT, htail⟩ := B.yhb D hD lP r
  refine ⟨s, hs, hsT, ?_⟩
  intro t ht x hx
  let q : Ico r.1 T := ⟨t, hs.le.trans ht.1, ht.2⟩
  have he : ame ((I.akS.brr r).metric t) (F.metric t)
      (I.akS.bX2 r q) 1 := by
    intro y v w
    simpa only [one_mul] using I.akS.iAL r q y v w
  have hcover := ajR.pXA (F.slice r.1)
    ((I.akS.brr r).metric t) ((I.akS.brr r).connection t)
    (I.akS.bX2 r q) he x (htail q ht.1 x hx)
  rcases hcover with ach | hcap | mo | ⟨K, hx⟩
  · exact Or.inl ach
  · exact Or.inr (Or.inl hcap)
  · exact Or.inr (Or.inr mo)
  · refine Or.inr (Or.inr ⟨K.carrier, hx, ?_, ?_⟩)
    · rw [K.arX] at hx ⊢
      exact connectedComponent_eq hx
    · exact K.bPk ((I.akS.brr r).connection t)
        F.parameters.a3g
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  (hempty : I.bjz = ∅)
def bTM : aTG F.parameters F.slice F.metric T := by
  let r := I.jXP
  let s := Classical.choose (B.pXy hempty r)
  have hs := Classical.choose_spec (B.pXy hempty r)
  refine {
    kQ := r.1
    ayz := F.ao7 (I.akS.afN r.2)
    ag9 := r.2.2
    dTK := I.akS.ye7 r
    aiO := I.akS.brr r
    abr := I.akS.bX2 r
    clU := I.akS.pXz r
    bhk := I.akS.iAL r
    bJi := Classical.choose I.pXb
    dcG := (Classical.choose_spec I.pXb).2
    aRp := s
    bF7 := ⟨hs.1, hs.2.1⟩
    cm8 := ?_
    b14 := ?_ }
  · intro a ha
    exact B.ye8 hempty r a (I.fou ▸ ha)
  · intro t ht x
    let q : Ico r.1 T := ⟨t, hs.1.le.trans ht.1, ht.2⟩
    have he : ame ((I.akS.brr r).metric t) (F.metric t)
        (I.akS.bX2 r q) 1 := by
      intro y v w
      simpa only [one_mul] using I.akS.iAL r q y v w
    have hcover := ajR.pXA (F.slice r.1)
      ((I.akS.brr r).metric t) ((I.akS.brr r).connection t)
      (I.akS.bX2 r q) he x
      (hs.2.2 t ht (I.akS.bX2 r q x))
    rcases hcover with ach | hcap | mo | ⟨R, hx⟩
    · exact Or.inl ach
    · exact Or.inr (Or.inl hcap)
    · exact Or.inr (Or.inr mo)
    · refine Or.inr (Or.inr ⟨R.carrier, hx, ?_, ?_⟩)
      · rw [R.arX] at hx ⊢
        exact connectedComponent_eq hx
      · exact R.bPk ((I.akS.brr r).connection t)
          F.parameters.a3g
@[simp] theorem pm4 :
    (B.bTM hempty).kQ =
      I.gJW := rfl
theorem iAJ :
    let V := B.bTM hempty
    ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
      ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
        (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
          (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x :=
  I.akS.pXB I.jXP
theorem yeu :
    cSL
      (B.bTM hempty) := by
  intro x
  have h := B.ye9 hempty I.jXP x
  rw [I.fou] at h
  exact h
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
  (m13 : avd.{u} 3)
noncomputable def wCR
    (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty ((Q.c2s m13).slice T).carrier]
    [Nonempty (Q.aMG T).carrier]
    [Nonempty ((Q.flow (Q.aBG T)).slice T).carrier]
    (i : Fin (Q.bm2 T hT).w6)
    (W : bPS (Q.flow (Q.aBG T)) T
      (Q.cnc T hT) i) :
    bPS (Q.c2s m13) T hT i := by
  let A := Q.bm2 T hT
  let D := Q.fUk m13 (Q.aBG T)
  let d := D.c2r W.cylinder
  refine ⟨d, ?_, ?_⟩
  · intro s hs ht x hx
    change Q.a3h (Q.aBG T)
        (T + s / (A.vP i).b9.scale⁻¹ ^ 2)
        (W.cylinder.afN ⟨s, hs, rfl⟩) (W.cylinder.forward s hs x) =
      (Q.brc T hT).abr
        ⟨T + s / (A.vP i).b9.scale⁻¹ ^ 2, ht⟩
          ((Q.brc T hT).aaA.inverse x)
    rw [W.gEc s hs ht x hx, Q.jNs,
      Q.wCS, Diffeomorph.symm_apply_apply]
    rfl
  · have mK : aiP (F0.parameters.delta T)
        (Ioc (-1 : ℝ) 0)
        (fun s => if s = 0 then
          fun z v w => (A.vP i).b9.scale⁻¹ ^ 2 *
            oP A.ani (A.vP i).b9.cO z v w
          else azP W.cylinder (A.vP i).b9.cO s) := by
      have hdelta := congrArg (fun P : aEX => P.delta T)
        (Q.a1T (Q.aBG T))
      exact hdelta ▸ W.comparison
    apply aiP.congr (B' := fun s => if s = 0 then
        fun z v w => (A.vP i).b9.scale⁻¹ ^ 2 *
          oP A.ani (A.vP i).b9.cO z v w
        else azP W.cylinder (A.vP i).b9.cO s)
      ?_ mK
    intro s hs z hz v w
    by_cases hs0 : s = 0
    · simp only [hs0]
      rfl
    · have hs' : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_le_of_ne hs.2 hs0⟩
      have hz' : z.2 ∈ Ioo (-(A.vP i).b9.epsilon⁻¹)
          (A.vP i).b9.epsilon⁻¹ := by
        simpa only [A.bTL, Q.a1T] using hz
      have jU : (A.vP i).b9.cO z ∈ (A.vP i).b9.carrier := by
        have h := (A.vP i).b9.cO_eq (z.1, ⟨z.2, hz'⟩)
        exact h ▸ ((A.vP i).b9.coordinate (z.1, ⟨z.2, hz'⟩)).property
      simp only [if_neg hs0, azP, dif_pos hs']
      exact D.eaX W.cylinder
        (A.vP i).b9.rO s hs' _ jU _ _
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
noncomputable def ba6
    (G : wN 3 X time I) (T : ℝ) (x : G.Point)
    (barrier b : ℝ) : ℝ :=
  sInf (insert barrier {a | ∃ y : G.Point,
    ∃ p : zH G T 0 (b ^ 2) x y, ag5 G p = a})
theorem yov {barrier b : ℝ} {y : G.Point}
    (p : zH G T 0 (b ^ 2) x y)
    (hpB : ag5 G p ≤ barrier)
    (hmin : ∀ z : G.Point, ∀ q : zH G T 0 (b ^ 2) x z,
      ag5 G p ≤ ag5 G q) :
    ba6 G T x barrier b = ag5 G p := by
  apply IsLeast.csInf_eq
  refine ⟨Or.inr ⟨y, p, rfl⟩, ?_⟩
  intro a ha
  rcases ha with rfl | ⟨z, q, rfl⟩
  · exact hpB
  · exact hmin z q
theorem yow {barrier b : ℝ}
    (hmin : ∀ z : G.Point, ∀ q : zH G T 0 (b ^ 2) x z,
      barrier ≤ ag5 G q) :
    ba6 G T x barrier b = barrier := by
  apply IsLeast.csInf_eq
  refine ⟨Or.inl rfl, ?_⟩
  intro a ha
  rcases ha with rfl | ⟨z, q, rfl⟩
  · exact le_rfl
  · exact hmin z q
theorem drf
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    {b : ℝ} (hb : 0 < b) (bwl : b ^ 2 ≤ T - start) :
    ba6 G T x C.barrier b ≤ C.barrier ∧
      (∀ z : G.Point, ∀ q : zH G T 0 (b ^ 2) x z,
        ba6 G T x C.barrier b ≤ ag5 G q) ∧
      (ba6 G T x C.barrier b = C.barrier ∨
        ∃ y : G.Point, ∃ p : zH G T 0 (b ^ 2) x y,
          ajV p ∧
          ag5 G p = ba6 G T x C.barrier b ∧
          ag5 G p < C.barrier ∧
          ∀ z : G.Point, ∀ q : zH G T 0 (b ^ 2) x z,
            ag5 G p ≤ ag5 G q) := by
  classical
  by_cases hreach : ∃ y : G.Point, ∃ p : zH G T 0 (b ^ 2) x y,
      ag5 G p < C.barrier
  · obtain ⟨y0, p0, hp0⟩ := hreach
    obtain ⟨y, p, hp, fJF, hmin⟩ :=
      yox jo j5 LG E C hb bwl p0 hp0
    have hpB := fJF.trans_lt hp0
    have heq := yov p hpB.le hmin
    exact ⟨heq.le.trans hpB.le, fun z q => heq.le.trans (hmin z q),
      Or.inr ⟨y, p, hp, heq.symm, hpB, hmin⟩⟩
  · have hmin (z : G.Point) (q : zH G T 0 (b ^ 2) x z) :
        C.barrier ≤ ag5 G q :=
      le_of_not_gt (fun hq => hreach ⟨z, q, hq⟩)
    have heq := yow hmin
    exact ⟨heq.le, fun z q => heq.le.trans (hmin z q), Or.inl heq⟩
theorem mad
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    {b : ℝ} (hb : 0 < b) (bwl : b ^ 2 ≤ T - start)
    (hvalue : ba6 G T x C.barrier b < C.barrier) :
    ∃ Z : G.Horizontal x, ∃ hZ : (Z, b) ∈ E.domain,
      ajV (E.path Z b hZ hb) ∧
      E.action Z b = ba6 G T x C.barrier b := by
  obtain h | ⟨y, p, hp, afT, _, _⟩ :=
    (drf jo j5 LG E C hb bwl).2.2
  · exact False.elim ((ne_of_lt hvalue) h)
  obtain ⟨Z, dVo, htrace, _⟩ := gKe LG E p hp
  have hZ : (Z, b) ∈ E.domain := by simpa only [Real.sqrt_sq hb.le] using dVo
  obtain ⟨hact, aFM⟩ := jYA E hb p hZ htrace
  exact ⟨Z, hZ, aFM.mp hp, hact.trans afT⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  {t : ℝ} (ht : t ∈ Ico H.reference.kQ T) (x₀ : H.aej g9)
def eVV :
    Qa (F.slice t).carrier (H.aej g9) where
  toFun := aho.chX (H.aej g9) x₀ ∘
    H.reference.inverse t ht
  invFun := H.cnV g9 ht
  source := H.reference.inverse t ht ⁻¹' H.reference.anV
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => by
    change H.reference.inverse t ht (H.reference.forward t ht y) ∈
      H.reference.anV
    rw [H.reference.tA]
    exact y.property
  left_inv' := fun y hy => by
    change H.reference.forward t ht
      (aho.chX (H.aej g9) x₀
        (H.reference.inverse t ht y) : M) = y
    rw [aho.exY _ _ hy, H.reference.z7]
  right_inv' := fun y _ => by
    change aho.chX (H.aej g9) x₀
      (H.reference.inverse t ht (H.reference.forward t ht y)) = y
    rw [H.reference.tA, aho.gJj]
  open_source := (H.aej g9).isOpen.preimage
    (H.reference.yF t ht).continuous
  open_target := isOpen_univ
  continuousOn_toFun :=
    (aho.fZl (H.aej g9) x₀
      (H.reference.yF t ht).contMDiffOn (fun _ hy => hy)).continuousOn
  continuousOn_invFun := (H.eVW g9 ht).continuous.continuousOn
theorem pTk :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (H.eVV g9 ht x₀)
      (H.eVV g9 ht x₀).source :=
  aho.fZl (H.aej g9) x₀
    (H.reference.yF t ht).contMDiffOn (fun _ hy => hy)
theorem pTl :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (H.eVV g9 ht x₀).symm
      (H.eVV g9 ht x₀).target :=
  (H.eVW g9 ht).contMDiffOn
theorem l5H {S : Set (F.slice t).carrier}
    (hS : H.reference.inverse t ht '' S ⊆ H.reference.anV) :
    H.eVV g9 ht x₀ '' S =
      H.aWF g9 t ht S := by
  let e := H.eVV g9 ht x₀
  have hsource : S ⊆ e.source := fun y hy => hS ⟨y, hy, rfl⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e.symm (e y) ∈ S
    simpa only [e.left_inv (hsource hy)] using hy
  · intro hx
    refine ⟨e.symm x, hx, e.right_inv (mem_univ _)⟩
theorem x4t {S : Set (F.slice t).carrier} (hS : IsOpen S) :
    IsOpen (H.aWF g9 t ht S) :=
  hS.preimage (H.eVW g9 ht).continuous
include x₀
theorem x4u {S : Set (F.slice t).carrier}
    (hS : Qc S)
    (w7 : H.reference.inverse t ht '' S ⊆ H.reference.anV) :
    Qc (H.aWF g9 t ht S) := by
  rw [← H.l5H g9 ht x₀ w7]
  exact hS.image_of_continuousOn
    ((H.eVV g9 ht x₀).continuousOn.mono
      (fun y hy => w7 ⟨y, hy, rfl⟩))
omit x₀ in
theorem x4x (S : Set (F.slice t).carrier) :
    H.aWF g9 t ht (interior S) =
      interior (H.aWF g9 t ht S) :=
  ((H.reference.az5 t ht).comp
    (H.aej g9).isOpen.isOpenEmbedding_subtypeVal).isOpenMap
    |>.preimage_interior_eq_interior_preimage
      (H.eVW g9 ht).continuous S
omit x₀ in
theorem x4y (S : Set (F.slice t).carrier) :
    H.aWF g9 t ht (closure S) =
      closure (H.aWF g9 t ht S) :=
  ((H.reference.az5 t ht).comp
    (H.aej g9).isOpen.isOpenEmbedding_subtypeVal).isOpenMap
    |>.preimage_closure_eq_closure_preimage
      (H.eVW g9 ht).continuous S
omit x₀ in
theorem pTf (S : Set (F.slice t).carrier) :
    H.aWF g9 t ht (frontier S) =
      frontier (H.aWF g9 t ht S) :=
  ((H.reference.az5 t ht).comp
    (H.aej g9).isOpen.isOpenEmbedding_subtypeVal).isOpenMap
    |>.preimage_frontier_eq_frontier_preimage
      (H.eVW g9 ht).continuous S
def x4v {S : Set (F.slice t).carrier}
    (w7 : H.reference.inverse t ht '' S ⊆ H.reference.anV)
    {kind : bkU} {p : akp} (J : aRl kind p S) :
    aRl kind p (H.aWF g9 t ht S) := by
  let e := H.eVV g9 ht x₀
  have hS : S ⊆ e.source := fun y hy => w7 ⟨y, hy, rfl⟩
  rw [← H.l5H g9 ht x₀ w7]
  let : Qb J.model := J.az6
  let : Qe (Qd ℝ (Fin 3)) J.model := J.aEV
  let : Qh (𝓡 3) ∞ J.model := J.aKT
  refine
    { model := J.model
      az6 := J.az6
      aEV := J.aEV
      aKT := J.aKT
      aXi := J.aXi
      aZO := J.aZO
      forward := J.forward ∘ e.symm
      inverse := e ∘ J.inverse
      auh := fun y => mem_image_of_mem e (J.auh y)
      tA := ?_
      z7 := ?_
      aa6 := ?_
      yF := ?_ }
  · rintro _ ⟨y, hy, rfl⟩
    change e (J.inverse (J.forward (e.symm (e y)))) = e y
    simp only [e.left_inv (hS hy), J.tA y hy]
  · intro y
    simp only [Function.comp_apply, e.left_inv (hS (J.auh y)), J.z7]
  · apply J.aa6.comp
      ((H.pTl g9 ht x₀).mono
        ((image_mono hS).trans e.image_source_subset))
    rintro _ ⟨y, hy, rfl⟩
    change e.symm (e y) ∈ S
    simpa only [mem_preimage, e.left_inv (hS hy)] using hy
  · exact (H.pTk g9 ht x₀).comp J.yF
      (fun y _ => hS (J.auh y))
theorem x4w
    {U K B : Set (F.slice t).carrier} (hKU : K ⊆ U)
    (w7 : H.reference.inverse t ht '' U ⊆ H.reference.anV)
    (hlocal : ∀ y ∈ B, ∃ V : Set (F.slice t).carrier, ∃ f : (F.slice t).carrier → ℝ,
      IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
        (∀ z ∈ V, z ∈ K ↔ f z ≤ 0) ∧ f y = 0 ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V ∧
        ∃ d : Qj (𝓡 3) y, d ≠ 0 ∧ mvfderiv (𝓡 3) f y d ≠ 0) :
    ∀ y ∈ H.aWF g9 t ht B,
      ∃ V : Set (H.aej g9), ∃ f : H.aej g9 → ℝ,
      IsOpen V ∧ y ∈ V ∧ V ⊆ H.aWF g9 t ht U ∧
        (∀ z ∈ V, z ∈ H.aWF g9 t ht K ↔ f z ≤ 0) ∧ f y = 0 ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V ∧
        ∃ d : Qj (𝓡 3) y, d ≠ 0 ∧ mvfderiv (𝓡 3) f y d ≠ 0 := by
  let e := H.eVV g9 ht x₀
  have hUs : U ⊆ e.source := fun y hy => w7 ⟨y, hy, rfl⟩
  have hKs : K ⊆ e.source := hKU.trans hUs
  have he := H.pTk g9 ht x₀
  have hei := H.pTl g9 ht x₀
  have gDi : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨fun _ hz => (he _ hz).mdifferentiableWithinAt (by simp),
      fun _ hz => (hei _ hz).mdifferentiableWithinAt (by simp)⟩
  intro y hy
  obtain ⟨V, f, hV, hxV, hVU, oW, hfzero, hf, d, hd, hdf⟩ := hlocal (e.symm y) hy
  have hVs : V ⊆ e.source := hVU.trans hUs
  have hxs : e.symm y ∈ e.source := hVs hxV
  have hright : e (e.symm y) = y := e.right_inv (mem_univ _)
  refine ⟨e '' V, f ∘ e.symm, e.isOpen_image_of_subset_source hV hVs,
    hright ▸ mem_image_of_mem e hxV, ?_, ?_, hfzero, ?_, ?_⟩
  · rw [← H.l5H g9 ht x₀ w7]
    exact image_mono hVU
  · rintro _ ⟨z, hz, rfl⟩
    change e.symm (e z) ∈ K ↔ f (e.symm (e z)) ≤ 0
    simpa only [e.left_inv (hVs hz)] using oW z hz
  · apply hf.comp (hei.mono ((image_mono hVs).trans e.image_source_subset))
    rintro _ ⟨z, hz, rfl⟩
    change e.symm (e z) ∈ V
    simpa only [mem_preimage, e.left_inv (hVs hz)] using hz
  · have wL := congrArg (fun L => L d) (gDi.symm_comp_deriv hxs)
    change mfderiv (𝓡 3) (𝓡 3) e.symm (e (e.symm y))
      (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) d) = d at wL
    rw [hright] at wL
    let v : Qj (𝓡 3) y := mfderiv (𝓡 3) (𝓡 3) e (e.symm y) d
    refine ⟨v, ?_, ?_⟩
    · intro hv
      apply hd
      change mfderiv (𝓡 3) (𝓡 3) e.symm y v = d at wL
      simpa only [hv, map_zero] using wL.symm
    · have hfx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm y) :=
        ((hf _ hxV).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply y hfx (gDi.mdifferentiableAt_symm (mem_univ _))]
      exact wL ▸ hdf
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
theorem x3v
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {J : Set ℝ} (G : bY n M J)
    {T : ℝ} (hT : T ∈ J) {A : Set M} (hA : Qc A)
    {p : ℝ} (hp : 0 ≤ p) :
    TendstoUniformlyOn (fun t x => ((G.connection t).aF x) ^ p)
      (fun x => ((G.connection T).aF x) ^ p) (𝓝[J] T) A := by
  have afe : Qk
      (fun z : ℝ × M => ((G.connection z.1).aF z.2) ^ p) (J ×ˢ univ) :=
    G.bAa.continuousOn.rpow_const (fun _ _ => Or.inr hp)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨V, hV, hbound⟩ := hA.mem_uniformity_of_prod
    (f := fun t x => ((G.connection t).aF x) ^ p)
    (afe.mono (prod_mono subset_rfl (subset_univ A))) hT
    (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with t ht x hx
  have hb : dist (((G.connection t).aF x) ^ p)
      (((G.connection T).aF x) ^ p) < ε := hbound t ht x hx
  rwa [dist_comm] at hb
end PoincareMT.bY
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3w
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
      N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      H.reference.forward t ht x₀ ∈ N.core →
      ∃ b : ℝ, b < 2 * H.constant ∧
        ∀ x ∈ H.aWF g9 t ht N.carrier,
          aje (H.awp g9) (H.agV g9) x ≤
            b * ((H.agV g9).aF x) ^ (3 / 2 : ℝ) := by
  let G := H.am8 g9
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let a := m / (2 * H.constant)
  have ha : 0 < a := by dsimp [a]; positivity [H.an2]
  let δ := H.constant * a ^ (3 / 2 : ℝ) / (4 * (H.constant + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity [H.an2]
  have c0C : (H.constant + 1) * δ = H.constant * a ^ (3 / 2 : ℝ) / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt (add_pos H.an2 zero_lt_one)]
  have hfilter : 𝓝[<] T ≤ 𝓝[Ioc H.reference.kQ T] T :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT H.reference.ag9)
  have hscalar : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  have lZ := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) a ha
  have awQ := hfilter (Metric.tendstoUniformlyOn_iff.mp
    (G.x3u ⟨H.reference.ag9, le_rfl⟩ hA) δ hδ)
  have aoK := hfilter (Metric.tendstoUniformlyOn_iff.mp
    (G.x3v
      ⟨H.reference.ag9, le_rfl⟩ hA (by norm_num : 0 ≤ (3 / 2 : ℝ))) δ hδ)
  filter_upwards [hscalar, lZ, awQ, aoK] with t hscalar lZ awQ aoK
  intro ht N hconstant aeS w7 cb8
  refine ⟨3 * H.constant / 2, by nlinarith [H.an2], ?_⟩
  intro x hx
  have hxA := H.dq0 g9 t ht N.carrier w7 hx
  have hpos := N.ahx _ hx
  have hratio := N.cSp hx (N.aWy cb8)
  rw [aeS, H.reference.aBH, H.reference.aBH] at hratio
  rw [aeS, H.reference.aBH] at hpos
  have jG : m ≤ H.constant * H.reference.scalar t x :=
    hscalar.le.trans (hratio.le.trans (mul_le_mul_of_nonneg_right hconstant hpos.le))
  have yJ := lZ x hxA
  rw [Real.dist_eq] at yJ
  have hmul := mul_lt_mul_of_pos_left (abs_sub_lt_iff.mp yJ).2 H.an2
  have x3c : H.constant * a = m / 2 := by
    dsimp [a]
    field_simp [H.an2.ne']
  have ew4 : a ≤ (H.agV g9).aF x := by
    apply (mul_le_mul_iff_right₀ H.an2).mp
    nlinarith
  have l5o := Real.rpow_le_rpow ha.le ew4 (by norm_num : 0 ≤ (3 / 2 : ℝ))
  have oR := awQ x hxA
  rw [Real.dist_eq, H.x3r g9,
    H.x3q g9 t ht] at oR
  have hpow := aoK x hxA
  rw [Real.dist_eq, H.ec6 g9,
    H.dVb g9 ht.2.ne] at hpow
  obtain ⟨b, hb, hbound⟩ := N.aND
  have hold := (hbound _ hx).trans (mul_le_mul_of_nonneg_right
    (hb.le.trans hconstant) (Real.rpow_nonneg (N.ahx _ hx).le _))
  rw [aeS, H.reference.aBH] at hold
  change aje (F.metric t) (F.connection t)
      (H.reference.forward t ht x) ≤ H.constant * H.reference.scalar t x ^ (3 / 2 : ℝ) at hold
  have x3x := mul_lt_mul_of_pos_left (abs_sub_lt_iff.mp hpow).2 H.an2
  have aby := mul_le_mul_of_nonneg_left l5o H.an2.le
  have hnonneg := mul_nonneg H.an2.le (Real.rpow_nonneg (ha.le.trans ew4) (3 / 2 : ℝ))
  have ckC := (abs_sub_lt_iff.mp oR).1
  nlinarith only [hold, ckC, x3x, aby, c0C, hnonneg]
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem x2X (G : bY n M J)
    {T : ℝ} (hT : T ∈ J) {A : Set M} (hA : Qc A) :
    TendstoUniformlyOn
      (fun t x => (G.connection t).laplacian (G.connection t).aF x +
        2 * (G.connection t).z6 x)
      (fun x => (G.connection T).laplacian (G.connection T).aF x +
        2 * (G.connection T).z6 x) (𝓝[J] T) A := by
  have afe : Qk
      (fun p : ℝ × M => (G.connection p.1).laplacian (G.connection p.1).aF p.2 +
        2 * (G.connection p.1).z6 p.2) (J ×ˢ univ) :=
    (aaH.eOj G
      G.bAa).add
      (continuousOn_const.mul (aaH.dMY G))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨V, hV, hbound⟩ := hA.mem_uniformity_of_prod
    (f := fun t x => (G.connection t).laplacian (G.connection t).aF x +
      2 * (G.connection t).z6 x)
    (afe.mono (prod_mono subset_rfl (subset_univ A)))
    hT (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with t ht x hx
  have hb : dist ((G.connection t).laplacian (G.connection t).aF x +
      2 * (G.connection t).z6 x)
      ((G.connection T).laplacian (G.connection T).aF x +
        2 * (G.connection T).z6 x) < ε := hbound t ht x hx
  rwa [dist_comm] at hb
theorem x2Y (G : bY n M J)
    {T : ℝ} (hT : T ∈ J) {A : Set M} (hA : Qc A) :
    TendstoUniformlyOn (fun t x => ((G.connection t).aF x) ^ 2)
      (fun x => ((G.connection T).aF x) ^ 2) (𝓝[J] T) A := by
  have afe : Qk
      (fun p : ℝ × M => ((G.connection p.1).aF p.2) ^ 2) (J ×ˢ univ) :=
    G.bAa.continuousOn.pow 2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨V, hV, hbound⟩ := hA.mem_uniformity_of_prod
    (f := fun t x => ((G.connection t).aF x) ^ 2)
    (afe.mono
      (prod_mono subset_rfl (subset_univ A))) hT (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with t ht x hx
  have hb : dist (((G.connection t).aF x) ^ 2)
      (((G.connection T).aF x) ^ 2) < ε := hbound t ht x hx
  rwa [dist_comm] at hb
end PoincareMT.bY
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x2Z
    (H : zX F T M) (g9 : kD.{u})
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) (x : H.aej g9) :
    ((H.am8 g9).connection t).laplacian
        ((H.am8 g9).connection t).aF x +
        2 * ((H.am8 g9).connection t).z6 x =
      (F.connection t).laplacian (F.connection t).aF
          (H.reference.forward t ht x) +
        2 * (F.connection t).z6 (H.reference.forward t ht x) := by
  let f : H.aej g9 → (F.slice t).carrier :=
    fun x => H.reference.forward t ht x
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (H.reference.aa6 t ht).comp contMDiff_subtype_val
  have d7 : ∀ y ∈ (univ : Set (H.aej g9)),
      ∀ v w : Qj (𝓡 3) y,
      ((H.am8 g9).metric t).inner y v w =
        (F.metric t).inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
          (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    intro y _ v w
    have hd := mfderiv_comp y
      ((H.reference.aa6 t ht).mdifferentiable (by simp) y)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y)
    change mfderiv (𝓡 3) (𝓡 3) f y = _ at hd
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Poincare.Geometry.Manifold.ahV.a6g]
    change ((H.am8 g9).metric t).inner y v w =
      (F.metric t).inner (H.reference.forward t ht y)
        (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) y v)
        (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) y w)
    rw [H.reference.amg]
    exact H.dqZ g9 ht.2.ne y v w
  rw [aEd.l4p
    ((H.am8 g9).connection t) (F.connection t)
    isOpen_univ hf.contMDiffOn d7 (mem_univ x),
    aO.eQn
      ((H.am8 g9).connection t) (F.connection t)
      (g9.acO 3 _ _ _) isOpen_univ hf.contMDiffOn d7 (mem_univ x)]
theorem x3a
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) :
    ((H.am8 g9).connection T).laplacian
        ((H.am8 g9).connection T).aF x +
        2 * ((H.am8 g9).connection T).z6 x =
      (H.agV g9).laplacian (H.agV g9).aF x +
        2 * (H.agV g9).z6 x :=
  congrArg (fun g : RiemannianMetric 3 (H.aej g9) =>
    g.abj.laplacian g.abj.aF x +
      2 * g.abj.z6 x) (H.fZh g9)
theorem x3b
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
      N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      H.reference.forward t ht x₀ ∈ N.core →
      ∃ b : ℝ, b < 2 * H.constant ∧
        ∀ x ∈ H.aWF g9 t ht N.carrier,
          |(H.agV g9).laplacian (H.agV g9).aF x +
            2 * (H.agV g9).z6 x| ≤
              b * ((H.agV g9).aF x) ^ 2 := by
  let G := H.am8 g9
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let a := m / (2 * H.constant)
  have ha : 0 < a := by dsimp [a]; positivity [H.an2]
  let δ := H.constant * a ^ 2 / (4 * (H.constant + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity [H.an2]
  have c0C : (H.constant + 1) * δ = H.constant * a ^ 2 / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt (add_pos H.an2 zero_lt_one)]
  have hfilter : 𝓝[<] T ≤ 𝓝[Ioc H.reference.kQ T] T :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT H.reference.ag9)
  have hscalar : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  have lZ := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) a ha
  have ay2 := hfilter (Metric.tendstoUniformlyOn_iff.mp
    (G.x2X ⟨H.reference.ag9, le_rfl⟩ hA) δ hδ)
  have aek := hfilter (Metric.tendstoUniformlyOn_iff.mp
    (G.x2Y ⟨H.reference.ag9, le_rfl⟩ hA) δ hδ)
  filter_upwards [hscalar, lZ, ay2, aek] with t hscalar lZ ay2 aek
  intro ht N hconstant aeS w7 cb8
  refine ⟨3 * H.constant / 2, by nlinarith [H.an2], ?_⟩
  intro x hx
  have hxA := H.dq0 g9 t ht N.carrier w7 hx
  have hpos := N.ahx _ hx
  have hratio := N.cSp hx (N.aWy cb8)
  rw [aeS, H.reference.aBH, H.reference.aBH] at hratio
  rw [aeS, H.reference.aBH] at hpos
  have jG : m ≤ H.constant * H.reference.scalar t x :=
    hscalar.le.trans (hratio.le.trans (mul_le_mul_of_nonneg_right hconstant hpos.le))
  have yJ := lZ x hxA
  rw [Real.dist_eq] at yJ
  have hmul := mul_lt_mul_of_pos_left (abs_sub_lt_iff.mp yJ).2 H.an2
  have x3c : H.constant * a = m / 2 := by
    dsimp [a]
    field_simp [H.an2.ne']
  have ew4 : a ≤ (H.agV g9).aF x := by
    apply (mul_le_mul_iff_right₀ H.an2).mp
    nlinarith
  have l5o : a ^ 2 ≤ ((H.agV g9).aF x) ^ 2 :=
    pow_le_pow_left₀ ha.le ew4 2
  have hnum := ay2 x hxA
  rw [Real.dist_eq, H.x3a g9,
    H.x2Z g9 t ht] at hnum
  have hsq := aek x hxA
  rw [Real.dist_eq, H.ec6 g9,
    H.dVb g9 ht.2.ne] at hsq
  obtain ⟨b, hb, hbound⟩ := N.aUC
  have hold := (hbound _ hx).trans (mul_le_mul_of_nonneg_right
    (hb.le.trans hconstant) (sq_nonneg _))
  rw [aeS, H.reference.aBH] at hold
  change |(F.connection t).laplacian (F.connection t).aF
      (H.reference.forward t ht x) +
      2 * (F.connection t).z6 (H.reference.forward t ht x)| ≤
    H.constant * H.reference.scalar t x ^ 2 at hold
  have adp := abs_sub_abs_le_abs_sub
    ((H.agV g9).laplacian (H.agV g9).aF x +
      2 * (H.agV g9).z6 x)
    ((F.connection t).laplacian (F.connection t).aF
        (H.reference.forward t ht x) +
      2 * (F.connection t).z6 (H.reference.forward t ht x))
  have x3d := mul_lt_mul_of_pos_left (abs_sub_lt_iff.mp hsq).2 H.an2
  have aby := mul_le_mul_of_nonneg_left l5o H.an2.le
  have iuK := adp.trans_lt hnum
  have hnonneg := mul_nonneg H.an2.le
    (sq_nonneg ((H.agV g9).aF x))
  nlinarith only [hold, iuK, x3d, aby, c0C, hnonneg]
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4V
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
      N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      H.reference.forward t ht x₀ ∈ N.core →
      ∀ S : Set (H.aej g9), x₀ ∈ S →
        S ⊆ H.aWF g9 t ht N.carrier →
        m7 (H.awp g9) S <
          ENNReal.ofReal (2 * H.constant) * ENNReal.ofReal
            (aem (H.awp g9) (H.agV g9) S ^
              (-3 / 2 : ℝ)) := by
  filter_upwards [H.x2Q g9 hA x₀ hx₀]
    with t z9
  intro ht N hconstant aeS w7 aj8 S hxS hsub
  let U := H.aWF g9 t ht N.carrier
  have hUA : U ⊆ A := H.dq0 g9 t ht N.carrier w7
  have hbdd : BddAbove ((H.agV g9).aF '' U) :=
    (hA.image (H.agV g9).ayr).bddAbove.mono
      (image_mono hUA)
  have hpos : 0 < aem (H.awp g9) (H.agV g9) S := by
    apply hx₀.trans_le
    rw [aem, ← image_eq_range]
    exact le_csSup (hbdd.mono (image_mono hsub)) ⟨x₀, hxS, rfl⟩
  have hsup : aem (H.awp g9) (H.agV g9) S ≤
      aem (H.awp g9) (H.agV g9) U := by
    simp only [aem, ← image_eq_range]
    exact csSup_le_csSup hbdd (Nonempty.image _ ⟨x₀, hxS⟩) (image_mono hsub)
  have aoK := Real.rpow_le_rpow_of_nonpos hpos hsup (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  have aE4 : m7 (H.awp g9) S ≤
      m7 (H.awp g9) U := by
    simpa only [Generalized.asS.auP]
      using measure_mono hsub
  exact aE4.trans_lt ((z9 ht N hconstant aeS w7 aj8).trans_le
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal aoK)))
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x48
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ C : nJ (F.metric t), C.aan ≤ H.constant →
          C.connection = F.connection t →
          H.reference.inverse t ht '' C.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ C.core →
          ∀ N : d9 (F.metric t), N.carrier ⊆ C.carrier →
            l ≤ N.connection.aF N.center ∧
              N.connection.aF N.center ≤ u := by
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  have hbase : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  obtain ⟨u, hu, j4⟩ := H.pTp g9 hA
  refine ⟨m / H.constant, u, div_pos hm H.an2, hu, ?_⟩
  filter_upwards [hbase, j4] with t hbase j4
  intro ht C hconstant aeS w7 lP N hNC
  have hcenter := hNC (N.abQ N.aay)
  have hscalar := N.connection.aMm C.connection N.center
  have hpos := C.ahx N.center hcenter
  have hratio := C.cSp hcenter (C.aWy lP)
  have jxY : C.connection.aF (H.reference.forward t ht x₀) =
      H.reference.scalar t x₀ := by
    rw [aeS, H.reference.aBH]
    rfl
  rw [jxY] at hratio
  rw [hscalar]
  refine ⟨?_, (j4 ht C aeS w7).1 N.center hcenter⟩
  apply (div_le_iff₀ H.an2).mpr
  have hmul := mul_le_mul_of_nonneg_right hconstant hpos.le
  nlinarith
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qe E M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pTX
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A)
    {ε l u : ℝ} (hε : ε ≤ 1 / 200) (hl : 0 < l) (hu : 0 < u)
    (m : ℕ) (hm : m ≤ ⌊ε⁻¹⌋₊) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        N.connection.aF N.center ≤ u →
        0 < ((H.am8 g9).connection T).aF N.center ∧
        ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun p =>
            ((H.am8 g9).connection T).aF N.center •
                ((H.am8 g9).metric T).c7
                  (aku N z.1 z.2) p -
              N.connection.aF N.center •
                ((H.am8 g9).metric t).c7
                  (aku N z.1 z.2) p) 0‖ ≤ η := by
  obtain ⟨sJ, B, hsJ, izJ, hB, qO⟩ :=
    H.x6y g9 hA hε hl hu m hm
  obtain ⟨Z, hZ, oC⟩ := l5N.{u} m
  let Z₀ := Z / l
  have hZ₀ : 0 ≤ Z₀ := (div_pos hZ hl).le
  let δ := min 1 (min (l / 2) (η / (2 * (Z₀ + 1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have aBe : δ ≤ 1 := min_le_left _ _
  have hδl : δ ≤ l / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / (2 * (Z₀ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hscalar := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) δ hδ
  obtain ⟨sR, x6z, hscalar⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hscalar
  let a := η / (2 * ((u + 1) * B + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨s, hs, hsT⟩ := exists_between (max_lt izJ (max_lt x6z (sub_lt_self T ha)))
  have izK : sJ < s := (le_max_left _ _).trans_lt hs
  have x6A : sR < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have jBz : T - a < s := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  refine ⟨s, hsJ.trans izK, hsT, ?_⟩
  intro t ht N hNε hNA hql hqu
  let q := N.connection.aF N.center
  let Q := ((H.am8 g9).connection T).aF N.center
  have hq : 0 < q := N.aiy
  have eda := hNA (N.abQ N.aay)
  have hqeq : q = H.reference.scalar t N.center :=
    (N.connection.aMm ((H.am8 g9).connection t) N.center).trans
      (H.dVb g9 ht.2.ne N.center)
  have o8 : |Q - q| < δ := by
    have hh := hscalar ⟨x6A.trans_le ht.1, ht.2⟩ N.center eda
    simpa only [Real.dist_eq, ← H.ec6 g9 N.center, ← hqeq] using hh
  have hQ : 0 < Q := by
    have hh := (abs_lt.mp o8).1
    change l ≤ q at hql
    linarith
  have hQu : Q ≤ u + 1 := by
    have hh := (abs_lt.mp o8).2
    change q ≤ u at hqu
    linarith
  refine ⟨hQ, ?_⟩
  intro z hz j hj
  let f := aku N z.1 z.2
  let gT := ((H.am8 g9).metric T).c7 f
  let gt := ((H.am8 g9).metric t).c7 f
  have hf := a9g N z.1 z.2 (bmU N hz)
  have hgT : ContDiffAt ℝ ∞ gT 0 := ((H.am8 g9).metric T).aii hf
  have hgt : ContDiffAt ℝ ∞ gt 0 := ((H.am8 g9).metric t).aii hf
  have hi : ‖iteratedFDeriv ℝ j gt 0‖ ≤ Z₀ := by
    have hh := oC N (by rw [hNε]; linarith) (hNε ▸ hm) z hz j hj
    rw [pTW N z hz, norm_smul,
      Real.norm_eq_abs, abs_of_pos N.aiy] at hh
    apply (le_div_iff₀ hl).mpr
    have jg := mul_le_mul_of_nonneg_right hql (norm_nonneg (iteratedFDeriv ℝ j gt 0))
    nlinarith
  have htime := qO t ⟨izK.le.trans ht.1, ht.2⟩ N hNε hNA hql hqu
    z hz T ⟨ht.2.le, le_rfl⟩ j hj
  have heq : iteratedFDeriv ℝ j (fun p => Q • gT p - q • gt p) 0 =
      Q • (iteratedFDeriv ℝ j gT 0 - iteratedFDeriv ℝ j gt 0) +
        (Q - q) • iteratedFDeriv ℝ j gt 0 := by
    rw [fun_iteratedFDeriv_sub_apply
      ((hgT.const_smul Q).of_le (by exact_mod_cast le_top))
      ((hgt.const_smul q).of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_smul_apply' (hgT.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_smul_apply' (hgt.of_le (by exact_mod_cast le_top))]
    module
  rw [heq]
  have hn := norm_add_le (Q • (iteratedFDeriv ℝ j gT 0 - iteratedFDeriv ℝ j gt 0))
    ((Q - q) • iteratedFDeriv ℝ j gt 0)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hQ] at hn
  have a0p := mul_le_mul hQu htime (norm_nonneg _) (by positivity : 0 ≤ u + 1)
  have bj8 := mul_le_mul o8.le hi (norm_nonneg _) hδ.le
  have cO8 := (le_div_iff₀ (by positivity : 0 < 2 * (Z₀ + 1))).1 hδη
  have hdt : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
  have iJ : T - t < a := by linarith [ht.1]
  have htb := (lt_div_iff₀ (by positivity : 0 < 2 * ((u + 1) * B + 1))).1 iJ
  nlinarith
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
  (N : d9 (F.metric t)) (x₀ : H.aej g9)
  (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
def fod : d9 ((H.am8 g9).metric t) :=
  N.foj ((H.am8 g9).connection t)
    ((H.reference.az5 t ht).comp
      (H.aej g9).isOpen.isOpenEmbedding_subtypeVal)
    (H.eVW g9 ht)
    (aho.fZl (H.aej g9) x₀
      (H.reference.yF t ht).contMDiffOn w7)
    (by
      intro x
      change aho.chX (H.aej g9) x₀
        (H.reference.inverse t ht (H.reference.forward t ht x)) = x
      rw [H.reference.tA, aho.gJj])
    (by
      intro y hy
      change H.reference.forward t ht
        (aho.chX (H.aej g9) x₀
          (H.reference.inverse t ht y) : M) = y
      rw [aho.exY _ _ (w7 hy), H.reference.z7])
    (H.pTU g9 ht)
theorem x6B :
    (H.fod g9 ht N x₀ w7).epsilon = N.epsilon := rfl
theorem x6C :
    (H.fod g9 ht N x₀ w7).connection = (H.am8 g9).connection t := rfl
theorem pTY :
    ((H.fod g9 ht N x₀ w7).center : M) = H.reference.inverse t ht N.center :=
  aho.exY _ _
    (w7 (N.abQ N.aay))
theorem pTv :
    (H.fod g9 ht N x₀ w7).connection.aF
        (H.fod g9 ht N x₀ w7).center =
      N.connection.aF N.center := by
  rw [H.x6C, H.dVb g9 ht.2.ne]
  change (H.reference.flow.connection t).aF _ = _
  rw [H.pTY,
    ← H.reference.aBH t ht (H.reference.inverse t ht N.center),
    H.reference.z7]
  exact ((F.connection t).aMm N.connection N.center)
theorem x6D (a b : ℝ) :
    (H.fod g9 ht N x₀ w7).region a b =
      H.aWF g9 t ht (N.region a b) := rfl
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qe E M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5s
    (H : zX F T M) (g9 : kD.{u})
    {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t ε) (hε : ε < 1 / 2) (x₀ : H.aej g9)
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (j : ℕ) :
    iteratedFDeriv ℝ j ((aZW (N.atU hε)).c7
        (aku (N.atU hε) z.1 z.2)) 0 =
      (F.connection t).aF N.center •
        iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
          (H.cKd g9 ht N hε x₀ z)) 0 := by
  rw [H.x5t g9 ht N hε x₀ w7 z hz]
  have heq : (aZW (N.atU hε)).c7
      (aku (N.atU hε) z.1 z.2) =
      fun y => (F.connection t).aF N.center •
        (F.metric t).c7 (aku (N.atU hε) z.1 z.2) y := by
    funext y
    ext v w
    rfl
  rw [heq]
  apply iteratedFDeriv_const_smul_apply'
  exact ((F.metric t).aii
    (a9g (N.atU hε) z.1 z.2
      (bmU (N.atU hε) hz))).of_le
    (by exact_mod_cast le_top)
theorem x5u
    (H : zX F T M) (g9 : kD.{u})
    (hε : H.epsilon ≤ 1 / 200)
    (x₀ : H.aej g9) (hQ : 0 < (H.agV g9).aF x₀)
    {A : Set (H.aej g9)} (hA : Qc A)
    (m : ℕ) (hm : m ≤ ⌊H.epsilon⁻¹⌋₊) :
    ∃ s B : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 ≤ B ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
        ∀ N : zS F t H.epsilon,
          N.center = H.reference.forward t ht x₀ →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          ∀ z : e8, z.2 ∈ Ioo (-H.epsilon⁻¹) H.epsilon⁻¹ →
          ∀ r ∈ Icc t T, ∀ j ≤ m,
            ‖iteratedFDeriv ℝ j (((H.am8 g9).metric r).c7
                (H.cKd g9 ht N (by linarith) x₀ z)) 0 -
              iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
                (H.cKd g9 ht N (by linarith) x₀ z)) 0‖ ≤ B * (r - t) := by
  classical
  let Q := (H.agV g9).aF x₀
  let l := Q / 2
  let u := 2 * Q
  have hl : 0 < l := by dsimp [l, Q]; positivity
  have hu : 0 < u := by dsimp [u, Q]; positivity
  have jg : ∀ᶠ t in 𝓝[<] T,
      l < H.reference.scalar t x₀ ∧ H.reference.scalar t x₀ < u :=
    (H.cTE g9 x₀).eventually
      (Ioo_mem_nhds (by dsimp [l, Q]; linarith) (by dsimp [u, Q]; linarith))
  obtain ⟨a, haT, jg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp jg
  obtain ⟨sK, hsK, izx, kq⟩ := H.l45 g9 hA
  choose K hK kq using kq
  obtain ⟨sG, hsG, izy, d7⟩ := H.l46 g9 hA
  obtain ⟨Z, hZ, oC⟩ := l5N.{u} m
  obtain ⟨B, hB, htime⟩ := aaI.pTy
    3 m K (fun _ => Z / l) (fun j => (hK j).le)
    (a := 1 / (8 * u)) (b := 12 / l) (by positivity) (by positivity)
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt izx (max_lt izy (max_lt haT (by linarith : T - 1 < T))))
  have ec7 : sK < s := (le_max_left _ _).trans_lt hs
  have izz : sG < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have hsa : a < s := (le_max_left _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  have hsone : T - 1 < s := (le_max_right _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  refine ⟨s, B, hsK.trans ec7, hsT, hB, ?_⟩
  intro t ht hst N hcenter hNA z hz r hr j hj
  have kF : H.epsilon < 1 / 2 := by linarith
  let f := H.cKd g9 ht N kF x₀ z
  let U := aL0 (N.atU kF) z.2
  have hU : IsOpen U := bjo (N.atU kF) z.2
  have hzero : (0 : E) ∈ U := bmU (N.atU kF) hz
  have w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV := by
    intro y hy
    obtain ⟨w, _, hw⟩ := hNA (mem_image_of_mem _ hy)
    exact hw ▸ w.property
  have hf := H.jWO g9 ht N kF x₀ w7 z
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun _ hy => H.x5v g9 ht N kF x₀ w7 z hy
  have dSD : f 0 ∈ A := by
    obtain ⟨w, hw, heq⟩ := hNA (mem_image_of_mem _
      (chI (N.atU kF) z.1 z.2 hzero))
    have heq' : f 0 = w := Subtype.ext
      ((H.pTz g9 ht N kF x₀ w7 z hzero).trans heq.symm)
    exact heq'.symm ▸ hw
  let q := (F.connection t).aF N.center
  have hq : 0 < q := N.aiy
  have hqeq : q = H.reference.scalar t x₀ := by
    dsimp only [q]
    rw [hcenter, H.reference.aBH]
    rfl
  have hsc : l < q ∧ q < u := hqeq.symm ▸ jg ⟨hsa.trans_le hst, ht.2⟩
  have htG : t ∈ Ico sG T := ⟨izz.le.trans hst, ht.2⟩
  have hell : ∀ cnW ∈ Ico t T, ∀ v : E,
      (1 / (8 * u)) * ‖v‖ ^ 2 ≤
          ((H.am8 g9).metric cnW).c7 f 0 v v ∧
        ((H.am8 g9).metric cnW).c7 f 0 v v ≤
          (12 / l) * ‖v‖ ^ 2 := by
    intro cnW chM v
    have afR := pTA (N.atU kF) hε z hz v
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ q * (F.metric t).c7
        (aku (N.atU kF) z.1 z.2) 0 v v ∧
      q * (F.metric t).c7 (aku (N.atU kF) z.1 z.2)
        0 v v ≤ 3 * ‖v‖ ^ 2 at afR
    rw [← H.l5O g9 ht N kF x₀ w7 z hzero] at afR
    have hnonneg : 0 ≤ ((H.am8 g9).metric t).c7 f 0 v v := by
      nlinarith [sq_nonneg ‖v‖]
    have j4 := mul_le_mul_of_nonneg_right hsc.2.le hnonneg
    have jG := mul_le_mul_of_nonneg_right hsc.1.le hnonneg
    have hvG : cnW ∈ Ico sG T := ⟨htG.1.trans chM.1, chM.2⟩
    have htr := d7 t htG cnW hvG _ dSD (mfderiv (𝓡 3) (𝓡 3) f 0 v)
    have hrt := d7 cnW hvG t htG _ dSD (mfderiv (𝓡 3) (𝓡 3) f 0 v)
    change ((H.am8 g9).metric t).c7 f 0 v v ≤
      4 * ((H.am8 g9).metric cnW).c7 f 0 v v at htr
    change ((H.am8 g9).metric cnW).c7 f 0 v v ≤
      4 * ((H.am8 g9).metric t).c7 f 0 v v at hrt
    constructor
    · rw [one_div_mul_eq_div]
      apply (div_le_iff₀ (by positivity : 0 < 8 * u)).mpr
      nlinarith [mul_le_mul_of_nonneg_left htr hu.le]
    · rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hl).mpr
      nlinarith [mul_le_mul_of_nonneg_left hrt hl.le]
  have cRi : ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (((H.am8 g9).metric t).c7 f) 0‖ ≤ Z / l := by
    intro k hk
    have h := oC (N.atU kF) (by simpa using hε.trans (by norm_num)) hm z hz k hk
    rw [H.x5s g9 ht N kF x₀ w7 z hz,
      norm_smul, Real.norm_eq_abs, abs_of_pos N.aiy] at h
    apply (le_div_iff₀ hl).mpr
    have jg := mul_le_mul_of_nonneg_right hsc.1.le
      (norm_nonneg (iteratedFDeriv ℝ k (((H.am8 g9).metric t).c7 f) 0))
    nlinarith
  exact htime (H.am8 g9) hU hf hinv
    ((hsK.trans ec7).trans_le hst) ht.2 (by linarith) hzero hell
    (fun k _ cnW chM => kq k cnW
      ⟨ec7.le.trans (hst.trans chM.1), chM.2⟩ _ dSD) cRi r hr j hj
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.zX
open aho.byV
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1A
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28)
    (x : H.aej g9) (hpos : 0 < (H.agV g9).aF x)
    {A : Set (H.aej g9)} (hA : Qc A)
    (m : ℕ) (hm : m ≤ ⌊H.epsilon⁻¹⌋₊) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[<] T,
      ∀ N : amn ((H.am8 g9).metric t) H.epsilon,
        x ∈ N.carrier → N.carrier ⊆ A → ∀ y : N.model.carrier,
        (∑ j ∈ Finset.range (m + 1),
          (N.afY.acp (N.aCP.aaC (k := 2)
            (fun z v => (N.c27 (H.awp g9)).inner z (v 0) (v 1) -
              N.aOH.inner z (v 0) (v 1)) j) y) ^ 2) ≤ ρ := by
  obtain ⟨s, B, _, hsT, hB, hbound⟩ :=
    H.x1K g9 hepsilon x hpos hA m hm
  obtain ⟨C, hC, cHh⟩ := x1L.{u}
    b65.abj 0 m
  let u := 2 * (H.agV g9).aF x / 5
  have hu : 0 < u := by dsimp [u]; positivity
  have hlim : Tendsto (fun t : ℝ => C * (u * B * (T - t)) ^ 2) (𝓝[<] T) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C * (u * B * (T - t)) ^ 2) := by fun_prop
    simpa only [sub_self, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hc.tendsto                                 T).mono_left nhdsWithin_le_nhds
  filter_upwards [Ico_mem_nhdsLT hsT,
    H.pSO g9 hepsilon x hpos,
    hlim.eventually_lt_const hρ] with t ht jg cQ
  intro N hxN hNA y
  obtain ⟨U, f, hU, hzero, hfzero, hf, hinv, oq, nQ⟩ := hbound t ht N hxN hNA y
  have bvy : N.scale ≤ u := (jg N hxN).2.le
  have hdelta : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
  have qO : ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        ((N.c27 (H.awp g9)).c7 f -
          (N.c27 ((H.am8 g9).metric t)).c7 f) 0‖ ≤
        u * B * (T - t) := by
    intro j hj
    rw [N.x1F _ _ hU hf hzero j,
      norm_smul, Real.norm_eq_abs, abs_of_pos N.iO]
    calc
      _ ≤ N.scale * (B * (T - t)) := mul_le_mul_of_nonneg_left (nQ j hj) N.iO.le
      _ ≤ u * (B * (T - t)) := mul_le_mul_of_nonneg_right bvy (mul_nonneg hB hdelta)
      _ = u * B * (T - t) := by ring
  have h := cHh N.aCP hU hzero hf hinv oq
    (u * B * (T - t)) (by positivity) qO
  have h' := h.trans cQ.le
  simpa only [hfzero, amn.x1D] using h'
end PoincareMT.zX
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace nJ
variable {M : Type u} [Qb M]
  [Qe (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem fZb (N : nJ g)
    (D : aO g)
    (kZ : ∀ C : Set ℝ, Qc C → Qc (D.aF ⁻¹' C)) :
    Qc (closure N.carrier) := by
  obtain ⟨p, hp⟩ := N.aA1
  have hpN : p ∈ N.carrier := by
    rw [N.ar6] at hp
    have cvg := interior_subset hp
    rw [N.al8] at cvg
    exact cvg.1
  obtain ⟨b, _, hb⟩ := N.aKj
  let C := D.aF ⁻¹' Icc 0 (b * N.connection.aF p)
  have hC : Qc C := kZ _ isCompact_Icc
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro x hx
  change 0 ≤ D.aF x ∧ D.aF x ≤ _
  rw [← N.connection.aMm D x]
  exact ⟨(N.ahx x hx).le, hb p hpN x hx⟩
end nJ
namespace av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem izg (e : av6 K)
    {L : Set (E.extended.slice T).carrier} (hL : Qc L) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → Disjoint (Subtype.val '' e.tail m) L := by
  have hK : IsClosed K.component := by
    rw [K.arX]
    exact isClosed_connectedComponent
  have hpre := hK.isClosedEmbedding_subtypeVal.isCompact_preimage hL
  obtain ⟨n, hn⟩ := e.exhaustion.exists_superset_of_isCompact hpre
  refine ⟨n, fun m hnm => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxL
  exact e.pR1 m hx (e.exhaustion.subset hnm (hn hxL))
theorem jWp (e : av6 K)
    (kZ : ∀ C : Set ℝ, Qc C →
      Qc ((E.extended.connection T).aF ⁻¹' C))
    (N : nJ (E.extended.metric T)) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → Disjoint (Subtype.val '' e.tail m) N.carrier := by
  obtain ⟨n, hn⟩ := e.izg
    (N.fZb (E.extended.connection T) kZ)
  exact ⟨n, fun m hnm => (hn m hnm).mono_right subset_closure⟩
end av6
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
variable {X : Type*} [Qb X]
theorem pR2 {S : Set X}
    (hS : IsClosed S) (x : X) : IsClosed (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · rw [connectedComponentIn_eq_image hx]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty
theorem x0i [LocallyConnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (B : ℝ) (x : X) :
    frontier (connectedComponentIn {y | B ≤ f y} x) ⊆ {y | f y = B} := by
  have hclosed : IsClosed (connectedComponentIn {y | B ≤ f y} x) :=
    pR2
    (isClosed_le continuous_const hf) x
  intro y hy
  have hyX : y ∈ connectedComponentIn {z | B ≤ f z} x := by
    simpa only [hclosed.closure_eq] using frontier_subset_closure hy
  have hscalar := connectedComponentIn_subset {z | B ≤ f z} x hyX
  apply le_antisymm ?_ hscalar
  by_contra h
  have hstrict : B < f y := lt_of_not_ge h
  let V := connectedComponentIn {z | B < f z} y
  have hV : IsOpen V := (isOpen_lt continuous_const hf).connectedComponentIn
  have hyV : y ∈ V := mem_connectedComponentIn hstrict
  have hsub : V ⊆ connectedComponentIn {z | B ≤ f z} x := by
    rw [connectedComponentIn_eq hyX]
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hyV
    intro z hz
    exact le_of_lt (show B < f z from connectedComponentIn_subset {z | B < f z} y hz)
  exact hy.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hV.mem_nhds hyV) hsub))
end PoincareMT.aho
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem xZ5 (e : av6 K)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ D : Set ℝ, Qc D →
      Qc ((E.extended.connection T).aF ⁻¹' D)) (B : ℝ) :
    ∃ n : ℕ, ∃ X : Set (E.extended.slice T).carrier,
      IsClosed X ∧ IsConnected X ∧ Subtype.val '' e.tail n ⊆ X ∧
      X ⊆ K.component ∧ (∀ x ∈ X, B ≤ (E.extended.connection T).aF x) ∧
      frontier X ⊆ {x | (E.extended.connection T).aF x = B} ∧
      Qc (frontier X) := by
  let : LocallyConnectedSpace (E.extended.slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qd ℝ (Fin 3)) _
  let R := (E.extended.connection T).aF
  have hR : Continuous R := (E.extended.connection T).ayr
  obtain ⟨n, hn⟩ := e.izd jG kZ B
  obtain ⟨x, hx⟩ := (e.ec2 n).nonempty
  have htail : Subtype.val '' e.tail n ⊆ {z | B ≤ R z} := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hn n le_rfl z hz).le
  let X := connectedComponentIn {z | B ≤ R z} x
  have hxS : x ∈ {z | B ≤ R z} := htail hx
  have hxX : x ∈ X := mem_connectedComponentIn hxS
  have jWo : IsClosed X := aho.pR2
    (isClosed_le continuous_const hR) x
  have dbt : IsConnected X := isConnected_connectedComponentIn_iff.mpr hxS
  have hxK : x ∈ K.component := by obtain ⟨y, _, rfl⟩ := hx; exact y.property
  have xO : connectedComponent x = K.component := by
    rw [K.arX] at hxK ⊢
    exact (connectedComponent_eq hxK).symm
  have hXK : X ⊆ K.component := by
    rw [← xO]
    exact dbt.subset_connectedComponent hxX
  have cW : frontier X ⊆ {z | R z = B} :=
    aho.x0i hR B x
  refine ⟨n, X, jWo, dbt,
    (e.ec2 n).isPreconnected.subset_connectedComponentIn hx htail,
    hXK, fun z hz => connectedComponentIn_subset _ x hz, cW, ?_⟩
  exact (kZ {B} isCompact_singleton).of_isClosed_subset isClosed_frontier cW
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.adaQ
    {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C C' : nJ g) (D : aaz g C.epsilon)
    {a b : ℤ} (hshape : D.shape = ae6.finite a b)
    (hstart : D.b9 a = C.j9)
    (aG2 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
          (D.b9 (i + 1)).carrier ∧
        closure ((D.b9 (i + 1)).region
            (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier)
    (nZ : ((C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) ∩
      C'.aa4).Nonempty) :
    C'.aa4 ⊆ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∨
      ∃ z ∈ C'.tZ.lK,
        z ∈ frontier (C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) ∧
        z ∉ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
        z ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹) ∧
        z ∉ (D.b9 b).carrier := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let V : Set M := C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)
  have hopen : IsOpen V := C.rO.union
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)
  by_cases hsub : C'.aa4 ⊆ V
  · exact Or.inl hsub
  · apply Or.inr
    have hS : IsPreconnected C'.aa4 := by
      rw [C'.ar5]
      exact C'.tZ.e9t.isPreconnected
    have ddL : (C'.aa4 ∩ V).Nonempty := by
      obtain ⟨x, hxV, hxS⟩ := nZ
      exact ⟨x, hxS, hxV⟩
    have alQ : ¬ closure V ∩ C'.aa4 ⊆ V := by
      intro lZ
      exact hsub (hS.subset_of_closure_inter_subset hopen ddL lZ)
    obtain ⟨z, hz, byN⟩ := Set.not_subset.mp alQ
    have avH : z ∈ frontier V := by
      rw [hopen.frontier_eq]
      exact ⟨hz.1, byN⟩
    have aaD (i : ℤ) : i ∈ D.shape.active ↔ i ∈ Icc a b := by
      rw [hshape]
      rfl
    have hab : a ≤ b := by
      obtain ⟨i, hi⟩ := D.aBj
      have dsC := (aaD i).mp hi
      exact dsC.1.trans dsC.2
    have hb : b ∈ D.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
    refine ⟨z, ?_, avH, byN, ?_, ?_⟩
    · simpa only [C'.ar5] using hz.2
    · exact C.rOY
        D hshape hstart aG2 avH
    · intro i5I
      exact byN (Or.inr (mem_iUnion₂.mpr ⟨b, hb, i5I⟩))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.g0O
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C0 C1 : nJ g) (V : TopologicalSpace.Opens M)
    (d : V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M))
    (R : d9 g)
    (hR : R = C1.tZ ∨ R = C1.tZ.reverse)
    (lP : R.carrier ∩ C1.core = R.region (-C1.epsilon⁻¹) 0)
    (f : aZ → ℝ) (hf : Continuous f)
    (avs : ∀ q, f q ∈ Ico (0 : ℝ) C1.epsilon⁻¹)
    (N : d9 g) (s : ℝ)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (oW :
      range (fun q : aZ => R.cO (q, f q)) =
      range (fun q : aZ => N.cO (q, s)))
    (hSV : range (fun q : aZ =>
      R.cO (q, f q)) ⊆ (V : Set M))
    (y : M) (aMC : y ∈ C1.core)
    (a3k : y ∈ closure (V : Set M)) (aoF : y ∉ (V : Set M)) :
    let L := C1.epsilon⁻¹
    let q := (R.dD R.center).1
    let S := range (fun v : aZ => R.cO (v, f v))
    let a := R.cO (q, -L / 2)
    let b := R.cO (q, (f q + L) / 2)
    let A := connectedComponentIn Sᶜ a
    let B := connectedComponentIn Sᶜ b
    let W := (V : Set M) ∪ C1.carrier
    A ≠ B ∧ frontier A = S ∧ frontier B = S ∧
      IsCompact (closure A) ∧ closure A ⊆ C1.carrier ∧
      C1.vQ ⊆ closure A ∧ IsCompact (closure B) ∧
      closure B ⊆ (V : Set M) ∧ y ∈ A ∧ y ∉ closure B ∧
      W = closure A ∪ closure B ∧ IsCompact W ∧ IsClopen W ∧
      IsConnected W ∧ W = connectedComponent a := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := C1.epsilon⁻¹
  let q := (R.dD R.center).1
  let S := range (fun v : aZ => R.cO (v, f v))
  let a := R.cO (q, -L / 2)
  let b := R.cO (q, (f q + L) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  let W := (V : Set M) ∪ C1.carrier
  let V0 : TopologicalSpace.Opens M := ⟨C0.carrier, C0.rO⟩
  let b49 := A ∪ S ∪ B
  change A ≠ B ∧ frontier A = S ∧ frontier B = S ∧
    IsCompact (closure A) ∧ closure A ⊆ C1.carrier ∧
    C1.vQ ⊆ closure A ∧ IsCompact (closure B) ∧
    closure B ⊆ (V : Set M) ∧ y ∈ A ∧ y ∉ closure B ∧
    W = closure A ∪ closure B ∧ IsCompact W ∧ IsClopen W ∧
    IsConnected W ∧ W = connectedComponent a
  obtain ⟨hUA, _, hAcompact, aZD, rQm, haS, hbS, hne, bej, aCk⟩ :=
    C1.fzF R hR lP f hf avs
  change C1.core ∪ R.cO ''
    {z : e8 | -L < z.2 ∧ z.2 < f z.1} = A at hUA
  change IsCompact (closure A) at hAcompact
  change closure A ⊆ C1.carrier at aZD
  change C1.vQ ⊆ closure A at rQm
  change a ∉ S at haS
  change b ∉ S at hbS
  change A ≠ B at hne
  change frontier A = S at bej
  change frontier B = S at aCk
  have gfY : C1.core ⊆ A := by
    intro x hx
    rw [← hUA]
    exact Or.inl hx
  have hyA : y ∈ A := gfY aMC
  have aNE : IsClosed S := by
    rw [← bej]
    exact isClosed_frontier
  have hAopen : IsOpen A := aNE.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := aNE.isOpen_compl.connectedComponentIn
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm)
  have kwC : S ⊆ closure A := by
    intro x hx
    exact (show x ∈ frontier A from bej.symm ▸ hx).1
  have hScompact : IsCompact S :=
    hAcompact.of_isClosed_subset aNE kwC
  have hSne : S.Nonempty := ⟨R.cO (q, f q), ⟨q, rfl⟩⟩
  obtain ⟨p, hpS⟩ := hSne
  have a7r := N.rPl hs
  dsimp only at a7r
  rw [← oW] at a7r
  obtain ⟨_, _, g00, rQn, bQc⟩ :=
    a7r a b haS hbS hne
      (fun x hx => ⟨bej.symm ▸ hx, aCk.symm ▸ hx⟩)
  change IsClopen b49 at g00
  change IsConnected b49 at rQn
  change b49 = connectedComponent a at bQc
  have haA : a ∈ A := mem_connectedComponentIn haS
  have hC1K : C1.carrier ⊆ b49 := by
    apply C1.ekD.isPreconnected.subset_of_closure_inter_subset
      g00.isOpen
    · exact ⟨a, aZD (subset_closure haA), Or.inl (Or.inl haA)⟩
    · intro x hx
      exact g00.isClosed.closure_eq ▸ hx.1
  have m9w : IsConnected (V : Set M) := by
    apply isConnected_iff_connectedSpace.mpr
    exact d.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp C0.ekD)
  have hVK : (V : Set M) ⊆ b49 := by
    apply m9w.isPreconnected.subset_of_closure_inter_subset g00.isOpen
    · exact ⟨p, hSV hpS, Or.inl (Or.inr hpS)⟩
    · intro x hx
      exact g00.isClosed.closure_eq ▸ hx.1
  have hWK : W ⊆ b49 := by
    rintro x (hx | hx)
    · exact hVK hx
    · exact hC1K hx
  let SV : Set V := (Subtype.val : V → M) ⁻¹' S
  let Q0 : Set M := (fun v : V => (d v).val) '' SV
  have ihS : S ⊆ range (Subtype.val : V → M) := by
    intro x hx
    exact ⟨⟨x, hSV hx⟩, rfl⟩
  have adbk : IsCompact SV :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hScompact ihS
  have adbl : IsCompact Q0 :=
    adbk.image (continuous_subtype_val.comp d.continuous)
  have adbm : Q0 ⊆ C0.carrier := by
    rintro x ⟨v, _, rfl⟩
    exact (d v).property
  let L0 := C0.epsilon⁻¹
  let N0 := C0.j9
  have hL0 : 0 < L0 := inv_pos.mpr C0.epsilon_pos
  have hN0 : N0.epsilon = C0.epsilon := C0.afa
  obtain ⟨t, ht, hQt⟩ :=
    C0.rQe adbl adbm
      (d := (0 : ℝ)) ⟨neg_lt_zero.mpr hL0, hL0⟩
  let Kt := C0.carrier \ N0.region t L0
  change t ∈ Ioo (0 : ℝ) L0 at ht
  change Q0 ⊆ interior Kt at hQt
  have hret : t ∈ Ioo (-L0) L0 :=
    ⟨(neg_lt_zero.mpr hL0).trans ht.1, ht.2⟩
  have adbn : IsCompact Kt := C0.cFu hret
  let rQo : Set V0 := (Subtype.val : V0 → M) ⁻¹' Kt
  let G : V0 → M := fun w => (d.symm w).val
  let P := G '' rQo
  let T := (V : Set M) \ P
  have adbo : Kt ⊆ range (Subtype.val : V0 → M) := by
    intro x hx
    exact ⟨⟨x, hx.1⟩, rfl⟩
  have adbp : IsCompact rQo :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' adbn adbo
  have hG : Continuous G := continuous_subtype_val.comp d.symm.continuous
  have gxW : IsCompact P := adbp.image hG
  have hPV : P ⊆ (V : Set M) := by
    rintro x ⟨w, _, rfl⟩
    exact (d.symm w).property
  have a98 : IsClosed P := gxW.isClosed
  have hSP : S ⊆ P := by
    intro x hx
    let v : V := ⟨x, hSV hx⟩
    have hv : v ∈ SV := hx
    have hq : (d v).val ∈ Q0 := ⟨v, hv, rfl⟩
    refine ⟨d v, (show (d v).val ∈ Kt from interior_subset (hQt hq)), ?_⟩
    change (d.symm (d v)).val = x
    rw [d.symm_apply_apply]
  have a7G (w : V0) : G w ∈ P ↔ w.val ∈ Kt := by
    constructor
    · rintro ⟨w', hw', heq⟩
      change (d.symm w').val = (d.symm w).val at heq
      have hv : d.symm w' = d.symm w := Subtype.ext heq
      have hw : w' = w := d.symm.injective hv
      exact hw ▸ hw'
    · intro hw
      exact ⟨w, hw, rfl⟩
  let Z := aZ × Ioo t L0
  let : ConnectedSpace (Ioo t L0) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo ht.2)
  have kwQ (z : Z) :
      (z.1, (z.2 : ℝ)) ∈ N0.acG := by
    rw [d9.acG, hN0]
    exact ⟨mem_univ _,
      (neg_lt_zero.mpr hL0).trans (ht.1.trans z.2.property.1), z.2.property.2⟩
  let c : Z → V0 := fun z =>
    ⟨N0.cO (z.1, (z.2 : ℝ)),
      C0.aoh (N0.acj (kwQ z))⟩
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    exact N0.acz.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) kwQ
  have adbq (z : Z) : (c z).val ∈ N0.region t L0 := by
    refine ⟨N0.acj (kwQ z), ?_⟩
    change t < (N0.dD
      (N0.cO (z.1, (z.2 : ℝ)))).2 ∧
      (N0.dD (N0.cO (z.1, (z.2 : ℝ)))).2 < L0
    rw [N0.aib (kwQ z)]
    exact z.2.property
  let F : Z → M := fun z => G (c z)
  have hF : Continuous F := hG.comp hc
  have bL2 : range F = T := by
    apply Subset.antisymm
    · rintro x ⟨z, rfl⟩
      refine ⟨(d.symm (c z)).property, ?_⟩
      intro hzP
      have hzK : (c z).val ∈ Kt := (a7G (c z)).mp hzP
      exact hzK.2 (adbq z)
    · intro x hx
      let v : V := ⟨x, hx.1⟩
      let w : V0 := d v
      have exx : G w = x := by
        change (d.symm (d v)).val = x
        rw [d.symm_apply_apply]
      have cdc : w.val ∉ Kt := by
        intro hwK
        have hxP := (a7G w).mpr hwK
        rw [exx] at hxP
        exact hx.2 hxP
      have rQp : w.val ∈ N0.region t L0 := by
        by_contra hn
        exact cdc ⟨w.property, hn⟩
      let z : Z := ((N0.dD w.val).1,
        ⟨(N0.dD w.val).2, rQp.2⟩)
      have hwc : c z = w := by
        apply Subtype.ext
        change N0.cO (N0.dD w.val) = w.val
        exact N0.aif rQp.1
      refine ⟨z, ?_⟩
      change G (c z) = x
      rw [hwc]
      exact exx
  have gfM : IsConnected T := by
    rw [← bL2]
    simpa only [image_univ] using
      (isConnected_univ : IsConnected (univ : Set Z)).image F hF.continuousOn
  have i3p : T ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2 (hSP hxS)
  have hyP : y ∉ P := fun h => aoF (hPV h)
  obtain ⟨r, dXX, hrV⟩ := mem_closure_iff.mp a3k
    (A ∩ Pᶜ) (hAopen.inter a98.isOpen_compl) ⟨hyA, hyP⟩
  have hrT : r ∈ T := ⟨hrV, dXX.2⟩
  have hTA : T ⊆ A := by
    change T ⊆ connectedComponentIn Sᶜ a
    rw [connectedComponentIn_eq dXX.1]
    exact gfM.isPreconnected.subset_connectedComponentIn hrT i3p
  have rQq : B ∩ (V : Set M) ⊆ P := by
    rintro x ⟨hxB, hxV⟩
    by_contra hxP
    exact disjoint_left.mp hAB (hTA ⟨hxV, hxP⟩) hxB
  have adbr : (B ∩ (V : Set M)).Nonempty := by
    have adbs : p ∈ closure B :=
      (show p ∈ frontier B from aCk.symm ▸ hpS).1
    obtain ⟨r, hrV, hrB⟩ :=
      mem_closure_iff.mp adbs (V : Set M) V.isOpen (hSV hpS)
    exact ⟨r, hrB, hrV⟩
  have gf4 : closure (V : Set M) ∩ B ⊆ (V : Set M) := by
    intro x hx
    have hcl : x ∈ closure ((V : Set M) ∩ B) := hBopen.closure_inter hx
    have hsub : (V : Set M) ∩ B ⊆ P := fun _ h => rQq ⟨h.2, h.1⟩
    have hxP : x ∈ P := a98.closure_eq ▸ closure_mono hsub hcl
    exact hPV hxP
  have hBV : B ⊆ (V : Set M) :=
    (isPreconnected_connectedComponentIn : IsPreconnected B).subset_of_closure_inter_subset
      V.isOpen adbr gf4
  have hBP : B ⊆ P := fun _ hx => rQq ⟨hx, hBV hx⟩
  have rQr : closure B ⊆ P := closure_minimal hBP a98
  have hBcompact : IsCompact (closure B) :=
    gxW.of_isClosed_subset isClosed_closure rQr
  have noC : closure B ⊆ (V : Set M) := rQr.trans hPV
  have adbt : y ∉ closure B := fun h => aoF (noC h)
  have feR : closure A = A ∪ S := by
    rw [closure_eq_self_union_frontier, bej]
  have bLN : closure B = B ∪ S := by
    rw [closure_eq_self_union_frontier, aCk]
  have rQs : closure A ∪ closure B = b49 := by
    rw [feR, bLN]
    change (A ∪ S) ∪ (B ∪ S) = (A ∪ S) ∪ B
    ext x
    simp only [mem_union]
    tauto
  have adbu : closure A ∪ closure B ⊆ W := by
    rintro x (hx | hx)
    · exact Or.inr (aZD hx)
    · exact Or.inl (noC hx)
  have hKW : b49 ⊆ W := by
    rw [← rQs]
    exact adbu
  have aTi : W = b49 := Subset.antisymm hWK hKW
  have rQt : W = closure A ∪ closure B := aTi.trans rQs.symm
  have biE : IsCompact W := by
    rw [rQt]
    exact hAcompact.union hBcompact
  refine ⟨hne, bej, aCk, hAcompact, aZD, rQm, hBcompact, noC,
    hyA, adbt, rQt, biE, ?_, ?_, ?_⟩
  · rw [aTi]
    exact g00
  · rw [aTi]
    exact rQn
  · exact aTi.trans bQc
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.nn3
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    let L := C.epsilon⁻¹
    let N := C.j9
    let q := (N.dD N.center).1
    let S := range (fun v : aZ => N.cO (v, t))
    let A := connectedComponentIn Sᶜ
      (N.cO (q, (t - L) / 2))
    C.vQ ∪ N.region (-L) t = A ∧
      C.carrier \ N.region t L = closure A ∧
      IsCompact (closure A) ∧ frontier A = S := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let L := C.epsilon⁻¹
  let N := C.j9
  let q := (N.dD N.center).1
  let S := range (fun v : aZ => N.cO (v, t))
  let A := connectedComponentIn Sᶜ (N.cO (q, (t - L) / 2))
  let U := C.vQ ∪ N.region (-L) t
  let K := C.carrier \ N.region t L
  change U = A ∧ K = closure A ∧ IsCompact (closure A) ∧ frontier A = S
  have hN : N.epsilon = C.epsilon := C.afa
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [hN] using ht
  have hST : N.cO '' (univ ×ˢ ({t} : Set ℝ)) = S := by
    apply Subset.antisymm
    · rintro x ⟨⟨v, s⟩, ⟨_, hs⟩, rfl⟩
      have hst : s = t := hs
      subst s
      exact ⟨v, rfl⟩
    · rintro x ⟨v, rfl⟩
      exact ⟨(v, t), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨_, hUopen, drn, _, adbd, _, _⟩ :=
    C.bNQ ht
  have cLr : frontier U = S := adbd.trans hST
  have aNE : IsClosed S := by rw [← cLr]; exact isClosed_frontier
  have noB : Disjoint U S := by
    apply disjoint_left.mpr
    intro x hxU hxS
    rw [← cLr, hUopen.frontier_eq] at hxS
    exact hxS.2 hxU
  have hUsub : U ⊆ C.carrier := by
    intro x hx
    rcases hx with aj8 | hxN
    · rw [C.al8] at aj8
      exact aj8.1
    · exact C.aoh hxN.1
  have hcover : C.carrier ⊆ U ∪ N.carrier := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · exact Or.inr hxN
    · apply Or.inl
      apply Or.inl
      rw [C.al8]
      exact ⟨hx, hxN⟩
  have hUN : U ∩ N.carrier ⊆ N.region (-L) t := by
    intro x hx
    rcases hx.1 with aj8 | eVU
    · rw [C.al8] at aj8
      exact (aj8.2 hx.2).elim
    · exact eVU
  have rQk : (t - L) / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [hN]
    change -L < (t - L) / 2 ∧ (t - L) / 2 < L
    change -L < t ∧ t < L at ht
    constructor <;> linarith only [ht.1, ht.2, hL]
  have hpoint : N.cO (q, (t - L) / 2) ∈ N.region (-L) t := by
    refine ⟨N.acj ⟨mem_univ _, rQk⟩, ?_⟩
    rw [N.aon (q, (t - L) / 2) rQk]
    change -L < (t - L) / 2 ∧ (t - L) / 2 < t
    change -L < t ∧ t < L at ht
    constructor <;> linarith only [ht.1, ht.2, hL]
  obtain ⟨a, b, _, _, adbe, _, _, boM, _, _⟩ :=
    N.jBY C.kwn htN
  have rQl : N.region (-L) t ⊆ connectedComponentIn Sᶜ a := by
    simpa only [hN] using adbe
  have ae8 : connectedComponentIn Sᶜ a = A :=
    connectedComponentIn_eq (rQl hpoint)
  have abH : N.region (-L) t ⊆ A := by
    rw [← ae8]
    exact rQl
  have cW : frontier A = S := by
    rw [← ae8]
    exact boM
  have hAopen : IsOpen A := aNE.isOpen_compl.connectedComponentIn
  have i5G : IsPreconnected A := isPreconnected_connectedComponentIn
  have bj6 : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hAU : A ⊆ U := by
    apply i5G.subset_of_closure_inter_subset hUopen
      ⟨N.cO (q, (t - L) / 2), abH hpoint, Or.inr hpoint⟩
    intro x hx
    by_contra hxU
    have ag8 : x ∈ frontier U := by
      rw [hUopen.frontier_eq]
      exact ⟨hx.1, hxU⟩
    exact bj6 hx.2 (cLr ▸ ag8)
  let P := A ∪ N.carrier
  let Q := U ∩ (closure A)ᶜ
  have b0D : IsOpen P := hAopen.union N.rO
  have dWd : IsOpen Q := hUopen.inter isClosed_closure.isOpen_compl
  have noy : C.carrier ⊆ P ∪ Q := by
    intro x hx
    rcases hcover hx with hxU | hxN
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      · apply Or.inr
        refine ⟨hxU, ?_⟩
        intro cEr
        rw [closure_eq_self_union_frontier, cW] at cEr
        rcases cEr with ekq | hxS
        · exact hxA ekq
        · exact disjoint_left.mp noB hxU hxS
    · exact Or.inl (Or.inr hxN)
  have i5H : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hxP hxQ
    rcases hxP with hxA | hxN
    · exact hxQ.2 (subset_closure hxA)
    · exact hxQ.2 (subset_closure (abH (hUN ⟨hxQ.1, hxN⟩)))
  have hCP : C.carrier ⊆ P := by
    rcases C.ekD.isPreconnected.subset_or_subset
      b0D dWd i5H noy with hCP | hCQ
    · exact hCP
    · have hcN : N.center ∈ N.carrier :=
        N.abQ N.aay
      exact (disjoint_left.mp i5H (Or.inr hcN)
        (hCQ (C.aoh hcN))).elim
  have hUA : U ⊆ A := by
    intro x hx
    rcases hCP (hUsub hx) with hxA | hxN
    · exact hxA
    · exact abH (hUN ⟨hx, hxN⟩)
  have heq : U = A := Subset.antisymm hUA hAU
  have hK : K = closure A := by
    rw [← heq]
    exact drn.symm
  refine ⟨heq, hK, ?_, cW⟩
  rw [← hK]
  exact C.cFu ht
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ada4
    {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) (K : aKh g)
    (fO : K.cap.carrier ∩ K.iG.carrier = K.cap.j9.carrier)
    (hdisjoint : Disjoint K.cap.vQ C.carrier)
    (hcompact : Qc (K.carrier ∪ C.carrier)) :
    C.carrier ∩ K.carrier = C.carrier ∩ K.iG.carrier ∧
      C.carrier \ K.iG.carrier =
        (K.carrier ∪ C.carrier) \ K.carrier ∧
      Qc (C.carrier \ K.iG.carrier) ∧
      ∀ d ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        ∃ s ∈ Ioo (max d 0) C.epsilon⁻¹,
          C.carrier \ K.iG.carrier ⊆
            interior (C.carrier \ C.j9.region s C.epsilon⁻¹) ∧
          C.j9.region s C.epsilon⁻¹ ⊆ K.iG.carrier := by
  classical
  have lP : K.carrier \ K.iG.carrier = K.cap.vQ := by
    rw [K.cap.al8]
    ext x
    constructor
    · intro hx
      have aLX : x ∈ K.cap.carrier := by
        rcases K.aCZ_union ▸ hx.1 with aLX | bRQ
        · exact aLX
        · exact False.elim (hx.2 bRQ)
      refine ⟨aLX, ?_⟩
      intro arW
      have c9Z : x ∈ K.cap.carrier ∩ K.iG.carrier := fO.symm ▸ arW
      exact hx.2 c9Z.2
    · intro hx
      refine ⟨K.dbn hx.1, ?_⟩
      intro bRQ
      exact hx.2 (fO ▸
        (show x ∈ K.cap.carrier ∩ K.iG.carrier from ⟨hx.1, bRQ⟩))
  have aJy {x : M} (hxC : x ∈ C.carrier) (hxK : x ∈ K.carrier) :
      x ∈ K.iG.carrier := by
    by_contra atQ
    have aj8 : x ∈ K.cap.vQ :=
      lP ▸ (show x ∈ K.carrier \ K.iG.carrier from ⟨hxK, atQ⟩)
    exact disjoint_left.mp hdisjoint aj8 hxC
  have hinter : C.carrier ∩ K.carrier = C.carrier ∩ K.iG.carrier := by
    ext x
    exact ⟨fun hx => ⟨hx.1, aJy hx.1 hx.2⟩,
      fun hx => ⟨hx.1, K.iG_subset hx.2⟩⟩
  have hdiff : C.carrier \ K.iG.carrier =
      (K.carrier ∪ C.carrier) \ K.carrier := by
    ext x
    constructor
    · intro hx
      exact ⟨Or.inr hx.1, fun hxK => hx.2 (aJy hx.1 hxK)⟩
    · rintro ⟨hx, atQ⟩
      rcases hx with hxK | hxC
      · exact False.elim (atQ hxK)
      · exact ⟨hxC, fun bRQ => atQ (K.iG_subset bRQ)⟩
  have hKopen : IsOpen K.carrier := by
    rw [K.aCZ_union]
    exact K.cap.rO.union K.iG.rO
  have rQd : Qc (C.carrier \ K.iG.carrier) := by
    rw [hdiff]
    exact hcompact.diff hKopen
  refine ⟨hinter, hdiff, rQd, ?_⟩
  intro d hd
  have hL : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hmax : max d 0 ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ :=
    ⟨(neg_lt_zero.mpr hL).trans_le (le_max_right d 0), max_lt hd.2 hL⟩
  obtain ⟨s, hs, adr⟩ := C.rQe
    rQd sdiff_subset hmax
  refine ⟨s, hs, adr, ?_⟩
  intro x hx
  by_contra atQ
  exact (interior_subset (adr ⟨C.aoh hx.1, atQ⟩)).2 hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem avV.adbg :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qe (Qd ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qf M] [Qi M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (H : avV g),
      H.epsilon ≤ oB →
      ∀ (seed : nJ g), seed ∈ H.caps → ∀ (x : M), x ∈ seed.core →
      ∀ (C0 : nJ g), C0 ∈ H.caps → x ∈ C0.core →
      ¬ connectedComponent x ⊆ C0.carrier →
      ∀ (C1 : nJ g), C1 ∈ H.caps →
      (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆ C1.core) →
      (C0.j9.carrier ∩ C1.j9.carrier).Nonempty →
      C0.bBD x + ENNReal.ofReal
        ((9 / 10) * H.epsilon⁻¹ *
          (H.aan * seed.connection.aF x) ^ (-1 / 2 : ℝ)) ≤
        C1.bBD x := by
  obtain ⟨oB, hpos, hcap, jg⟩ :=
    d9.b1i.{u} (α := 1 / 10) (by norm_num)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hH seed _hseed x ekG C0 hC0 hx0 kZ C1 hC1 j8 hinter
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qd ℝ (Fin 3))
      (Qj (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let L := H.epsilon⁻¹
  let N0 := C0.j9
  let N1 := C1.j9
  let P0 := N0.region (L / 2) L
  let D0 := C0.carrier \ P0
  let ell := (7 / 10 : ℝ) * L * N0.scale
  let h0 := (H.aan * seed.connection.aF x) ^ (-1 / 2 : ℝ)
  let delta := (9 / 10 : ℝ) * L * h0
  let w1 := 2 * L * N1.scale * Real.sqrt (1 - H.epsilon)
  have oQ : H.epsilon ≤ 1 / 200 := hH.trans hcap
  have alq : 0 < L := inv_pos.mpr H.epsilon_pos
  have hL : 200 ≤ L := by
    have h : (200 : ℝ) ≤ 1 / H.epsilon :=
      (le_div_iff₀ H.epsilon_pos).mpr (by nlinarith)
    simpa only [one_div, L] using h
  have bfj : C0.epsilon = H.epsilon := H.aPS C0 hC0
  have cHe : C1.epsilon = H.epsilon := H.aPS C1 hC1
  have hN0 : N0.epsilon = H.epsilon := C0.afa.trans bfj
  have hN1 : N1.epsilon = H.epsilon := C1.afa.trans cHe
  have ht : L / 2 ∈ Ioo (-C0.epsilon⁻¹) C0.epsilon⁻¹ := by
    rw [bfj]
    change -L < L / 2 ∧ L / 2 < L
    constructor <;> linarith
  have bhY : Qc D0 := by
    simpa only [D0, P0, N0, L, bfj] using C0.cFu ht
  have htop := C0.bNQ ht
  dsimp only at htop
  have neZ : interior D0 = C0.vQ ∪ N0.region (-L) (L / 2) := by
    simpa only [D0, P0, N0, L, bfj] using htop.2.2.2.1
  have cW : frontier C0.carrier ⊆ closure P0 := by
    simpa only [P0, N0, L, bfj] using htop.2.2.2.2.2.2
  have hxD : x ∈ interior D0 := by
    rw [neZ]
    apply Or.inl
    rw [C0.ar6] at hx0
    exact interior_subset hx0
  have edD : (frontier C0.carrier).Nonempty := by
    by_contra h
    have hclopen : IsClopen C0.carrier :=
      isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    exact kZ (hclopen.connectedComponent_subset (C0.cdJ hx0))
  obtain ⟨p, hp⟩ := edD
  have hpP : p ∈ closure P0 := cW hp
  have aKQ : p ∉ C0.carrier := by
    rw [C0.rO.frontier_eq] at hp
    exact hp.2
  have yT : Real.sqrt (1 + H.epsilon) ≤ 11 / 10 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ 10 := by
    have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hp' : Real.pi + 1 ≤ 5 := by linarith [Real.pi_lt_four]
    have h := mul_le_mul hs hp' (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h ⊢
    exact h
  have bvc : (11 / 10 : ℝ) * (L / 2 + 10) ≤ (7 / 10) * L := by
    linarith
  have hdiam (y : M) (hy : y ∈ P0) (z : M) (hz : z ∈ P0) :
      g.edist y z ≤ ENNReal.ofReal ell := by
    have ju : |(N0.dD z).2 - (N0.dD y).2| ≤ L / 2 := by
      apply abs_le.mpr
      constructor <;> linarith [hy.2.1, hy.2.2, hz.2.1, hz.2.2]
    have h := N0.dnD hy.1 hz.1
    rw [hN0] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hu := (mul_le_mul yT (add_le_add ju aaW)
      (by positivity) (by norm_num : (0 : ℝ) ≤ 11 / 10)).trans bvc
    calc
      N0.scale * Real.sqrt (1 + H.epsilon) *
          (|(N0.dD z).2 - (N0.dD y).2| +
            Real.sqrt 2 * (Real.pi + 1)) =
          N0.scale * (Real.sqrt (1 + H.epsilon) *
            (|(N0.dD z).2 - (N0.dD y).2| +
              Real.sqrt 2 * (Real.pi + 1))) := mul_assoc _ _ _
      _ ≤ N0.scale * ((7 / 10) * L) := mul_le_mul_of_nonneg_left hu N0.iO.le
      _ = ell := by dsimp only [ell]; ring
  have htail (y : M) (hy : y ∈ P0) : C0.bBD y ≤ ENNReal.ofReal ell := by
    have hclosed : IsClosed {z | g.edist y z ≤ ENNReal.ofReal ell} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    have hdist : g.edist y p ≤ ENNReal.ofReal ell :=
      closure_minimal (hdiam y hy) hclosed hpP
    exact (iInf₂_le p aKQ).trans hdist
  have bdl : C0.bBD x ≤
      (⨅ y ∈ D0ᶜ, g.edist x y) + ENNReal.ofReal ell := by
    simp only [ENNReal.iInf_add, le_iInf_iff]
    intro y hy
    by_cases hyU : y ∈ C0.carrier
    · have hyP : y ∈ P0 := by
        by_contra hnot
        exact hy ⟨hyU, hnot⟩
      have adp : C0.bBD x ≤ g.edist x y + C0.bBD y :=
        Metric.infEDist_le_edist_add_infEDist
      exact adp.trans (add_le_add le_rfl (htail y hyP))
    · have hmem : C0.bBD x ≤ g.edist x y := iInf₂_le y hyU
      exact hmem.trans (le_add_of_nonneg_right (by positivity))
  have hx1 : x ∈ C1.core := j8 (interior_subset hxD)
  have cAD : closure D0 ⊆ C1.vQ := by
    rw [bhY.isClosed.closure_eq]
    apply j8.trans
    rw [C1.ar6]
    exact interior_subset
  have oT := C1.rPL hxD cAD
  rw [cHe] at oT
  change (⨅ y ∈ D0ᶜ, g.edist x y) + ENNReal.ofReal w1 ≤ C1.bBD x at oT
  have hscalar : C1.connection.aF x = seed.connection.aF x := by
    unfold aO.aF aO.e4
    simp_rw [C1.connection.eO5 seed.connection x]
  have b5Z := C1.rP0 (C1.cdJ hx1)
    (H.bFU C1 hC1)
  rw [hscalar] at b5Z
  change h0 ≤ N1.scale at b5Z
  have hh0 : 0 < h0 := Real.rpow_pos_of_pos
    (mul_pos H.axN (seed.ahx x (seed.cdJ ekG))) _
  have hdelta : 0 ≤ delta := by dsimp only [delta]; positivity
  have hell : 0 ≤ ell :=
    mul_nonneg (mul_nonneg (by norm_num) alq.le) N0.iO.le
  have lZ := (jg N1 N0 (by rw [hN1]; exact hH)
    (by rw [hN0]; exact hH) (by simpa only [inter_comm] using hinter)).2
  have hratio : N0.scale ≤ (11 / 10) * N1.scale := by
    have hdiv : N0.scale / N1.scale < 11 / 10 := by linarith [(abs_lt.mp lZ).2]
    exact ((div_lt_iff₀ N1.iO).mp hdiv).le
  have adbA : ell ≤ (77 / 100) * L * N1.scale := by
    calc
      ell ≤ ((7 / 10) * L) * ((11 / 10) * N1.scale) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (77 / 100) * L * N1.scale := by ring
  have lYs : delta ≤ (9 / 10) * L * N1.scale :=
    mul_le_mul_of_nonneg_left b5Z (by positivity)
  have fg0 : (9 / 10 : ℝ) ≤ Real.sqrt (1 - H.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have adbB : (9 / 5 : ℝ) * L * N1.scale ≤ w1 := by
    calc
      (9 / 5 : ℝ) * L * N1.scale = (2 * L * N1.scale) * (9 / 10) := by ring
      _ ≤ w1 := mul_le_mul_of_nonneg_left fg0
        (mul_nonneg (mul_nonneg (by norm_num) alq.le) N1.iO.le)
  have aed : ell + delta ≤ w1 := by
    calc
      ell + delta ≤ (77 / 100) * L * N1.scale + (9 / 10) * L * N1.scale :=
        add_le_add adbA lYs
      _ = (167 / 100) * L * N1.scale := by ring
      _ ≤ (9 / 5) * L * N1.scale := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (167 / 100 : ℝ) ≤ 9 / 5) alq.le)
        N1.iO.le
      _ ≤ w1 := adbB
  change C0.bBD x + ENNReal.ofReal delta ≤ C1.bBD x
  calc
    C0.bBD x + ENNReal.ofReal delta ≤
        ((⨅ y ∈ D0ᶜ, g.edist x y) + ENNReal.ofReal ell) + ENNReal.ofReal delta :=
      add_le_add bdl le_rfl
    _ = (⨅ y ∈ D0ᶜ, g.edist x y) + ENNReal.ofReal (ell + delta) := by
      rw [ENNReal.ofReal_add hell hdelta, add_assoc]
    _ ≤ (⨅ y ∈ D0ᶜ, g.edist x y) + ENNReal.ofReal w1 :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal aed)
    _ ≤ C1.bBD x := oT
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ae2.rOT
    {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [T2Space M]
    {U A : Set M} (T : ae2 U)
    (hA : IsOpen A) (cW : Qc (frontier A))
    (a6F : frontier A ⊆ U)
    (y : M) (hyA : y ∈ A) (a3k : y ∈ closure U) (aoF : y ∉ U) :
    ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1, T.tail side a ⊆ A := by
  classical
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let h : M → ℝ := fun x => (T.inverse x).2
  have hcont : Qk h U := T.yF.continuousOn.snd
  have hmap {z : e8} (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      T.coordinate z ∈ U := by
    have hm := (T.homeomorph (z.1, ⟨z.2, hz.2⟩)).property
    rwa [T.aLn] at hm
  have htail (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x : M) :
      x ∈ T.tail side r ↔ x ∈ U ∧ (if side then r < h x else h x < r) := by
    cases side
    · simp only [ae2.tail, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨mem_univ _, hz.2.1, hz.2.2.trans hr.2⟩
        refine ⟨hmap hzs, ?_⟩
        change (T.inverse (T.coordinate z)).2 < r
        rw [T.tA hzs]
        exact hz.2.2
      · rintro ⟨hx, hxr⟩
        exact ⟨T.inverse x, ⟨mem_univ _, (T.auh x hx).2.1, hxr⟩,
          T.z7 hx⟩
    · simp only [ae2.tail, if_true]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨mem_univ _, hr.1.trans hz.2.1, hz.2.2⟩
        refine ⟨hmap hzs, ?_⟩
        change r < (T.inverse (T.coordinate z)).2
        rw [T.tA hzs]
        exact hz.2.1
      · rintro ⟨hx, hrx⟩
        exact ⟨T.inverse x, ⟨mem_univ _, hrx, (T.auh x hx).2.2⟩,
          T.z7 hx⟩
  have i5f {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p < q) :
      IsConnected (T.coordinate '' (univ ×ˢ Ioo p q)) := by
    apply (isConnected_univ.prod (isConnected_Ioo hpq)).image
    exact T.av5.continuousOn.mono
      (fun _ hz => ⟨mem_univ _, hp.trans_lt hz.2.1, hz.2.2.trans_le hq⟩)
  have nm0 (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      IsConnected (T.tail side r) := by
    cases side
    · exact i5f le_rfl hr.2.le hr.1
    · exact i5f hr.1.le le_rfl hr.2
  have rOU : Qk h (frontier A) := hcont.mono a6F
  obtain ⟨l, hl, ac61⟩ := cW.exists_forall_le' rOU
    (a := (0 : ℝ)) (fun x hx => (T.auh x (a6F hx)).2.1)
  obtain ⟨v, hv, klm⟩ := cW.exists_forall_le' rOU.neg
    (a := (-1 : ℝ)) (fun x hx => by
      have hx1 := (T.auh x (a6F hx)).2.2
      change -1 < -h x
      dsimp only [h]
      linarith)
  obtain ⟨a, ha, i5g⟩ :=
    exists_between (lt_min hl (by norm_num : (0 : ℝ) < 1 / 3))
  have hal : a < l := i5g.trans_le (min_le_left _ _)
  have ac62 : a < (1 / 3 : ℝ) := i5g.trans_le (min_le_right _ _)
  have hv1 : -v < (1 : ℝ) := by linarith
  obtain ⟨b, f0c, hb⟩ :=
    exists_between (max_lt hv1 (by norm_num : (2 / 3 : ℝ) < 1))
  have hvb : -v < b := (le_max_left _ _).trans_lt f0c
  have ac63 : (2 / 3 : ℝ) < b := (le_max_right _ _).trans_lt f0c
  have hab : a < b := by linarith
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have khc (x : M) (hx : x ∈ frontier A) : a < h x ∧ h x < b := by
    refine ⟨hal.trans_le (ac61 x hx), ?_⟩
    have fYR : v ≤ -(h x) := klm x hx
    have ac64 : h x ≤ -v := by linarith
    exact ac64.trans_lt hvb
  let J := T.coordinate '' (univ ×ˢ Icc a b)
  have hdom : (univ : Set aZ) ×ˢ Icc a b ⊆
      univ ×ˢ Ioo (0 : ℝ) 1 :=
    fun _ hz => ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hJ : Qc J :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (T.av5.continuousOn.mono hdom)
  have hJU : J ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact hmap (hdom hz)
  have hyJ : y ∉ J := fun hy => aoF (hJU hy)
  obtain ⟨x, ⟨hxA, hxJ⟩, hxU⟩ :=
    mem_closure_iff.mp a3k (A ∩ Jᶜ)
      (hA.inter hJ.isClosed.isOpen_compl) ⟨hyA, hyJ⟩
  have ax8 (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
      (bL9 : x ∈ T.tail side r)
      (kO : Disjoint (T.tail side r) (frontier A)) :
      ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1, T.tail side a ⊆ A := by
    have hcover : T.tail side r ⊆ A ∪ (closure A)ᶜ := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · refine Or.inr fun bxJ => ?_
        apply disjoint_left.mp kO hz
        rw [hA.frontier_eq]
        exact ⟨bxJ, hzA⟩
    rcases (nm0 side hr).isPreconnected.subset_or_subset hA
        isClosed_closure.isOpen_compl
        (disjoint_left.mpr (fun _ hzA byN => byN (subset_closure hzA)))
        hcover with hsub | hsub
    · exact ⟨side, r, hr, hsub⟩
    · exact False.elim (hsub bL9 (subset_closure hxA))
  by_cases hxa : h x < a
  · apply ax8 false ha01 ((htail false ha01 x).mpr ⟨hxU, hxa⟩)
    apply disjoint_left.mpr
    intro z hz eNX
    exact lt_asymm (khc z eNX).1 ((htail false ha01 z).mp hz).2
  · have hbx : b < h x := by
      by_contra hnot
      apply hxJ
      exact ⟨T.inverse x,
        ⟨mem_univ _, le_of_not_gt hxa, le_of_not_gt hnot⟩,
        T.z7 hxU⟩
    apply ax8 true hb01 ((htail true hb01 x).mpr ⟨hxU, hbx⟩)
    apply disjoint_left.mpr
    intro z hz eNX
    exact lt_asymm ((htail true hb01 z).mp hz).2 (khc z eNX).2
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
structure bnP
    {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
    [T3Space M] (g : RiemannianMetric 3 M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  carrier : Set M
  rO : IsOpen carrier
  puncture : akp
  aqJ : bkU
  aIN : aRl aqJ puncture carrier
  aB4 : Qa e8 M
  c6o :
    aB4.source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  b8n : aB4.target ⊆ carrier
  ggn :
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      aB4 aB4.source
  ggo :
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      aB4.symm aB4.target
  vQ : Set M
  aCB : Qc vQ
  al8 :
    vQ = carrier \ aB4.target
  i6k : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
    Qc (carrier \ aB4.aJZ epsilon⁻¹ s)
  kw0 : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
    let T := aB4.aJZ epsilon⁻¹ s
    let K := carrier \ T
    let V := vQ ∪ aB4 '' (univ ×ˢ Ioo (-epsilon⁻¹) s)
    let S := aB4 '' (univ ×ˢ ({s} : Set ℝ))
    K ⊆ carrier ∧ IsOpen V ∧ closure V = K ∧ interior K = V ∧
      frontier V = S ∧ frontier K = S ∧ frontier carrier ⊆ closure T
  core : Set M
  aA1 : core.Nonempty
  aUF : core ⊆ vQ
  fzJ : IsConnected carrier
noncomputable def bnP.kwy
    {M : Type u} [Qb M]
    [Qe (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [Qf M] [Qi M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) : bnP g := by
  let e : Qa e8 M :=
    C.j9.aMz
  let L := C.epsilon⁻¹
  have hsource : e.source = univ ×ˢ Ioo (-L) L := by
    change C.j9.acG = _
    simp only [L, d9.acG, C.afa]
  have htarget : e.target = C.j9.carrier := by
    rfl
  have wD (a b : ℝ) (ha : -L ≤ a) (hb : b ≤ L) (hab : a < b) :
      e '' (univ ×ˢ Ioo a b) = C.j9.region a b := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzs : z.2 ∈ Ioo (-L) L :=
        ⟨ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
      refine ⟨e.map_source (hsource.symm ▸ ⟨mem_univ _, hzs⟩), ?_⟩
      change (e.symm (e z)).2 ∈ Ioo a b
      rw [e.left_inv (hsource.symm ▸ ⟨mem_univ _, hzs⟩)]
      exact hz.2
    · intro hx
      have hxN : x ∈ e.target := htarget.symm ▸ hx.1
      refine ⟨e.symm x, ?_, e.right_inv hxN⟩
      refine ⟨mem_univ _, ?_⟩
      change a < (e.symm x).2 ∧ (e.symm x).2 < b
      simpa only [e, d9.lFU] using hx.2
  have htail (s : ℝ) (hs : s ∈ Ioo (-L) L) :
      e.aJZ L s = C.j9.region s L := by
    ext x
    rw [e.ggm hsource hs.1 x]
    constructor
    · rintro ⟨hx, ju⟩
      refine ⟨htarget ▸ hx, ?_⟩
      simpa only [e, d9.lFU,
        mem_Ioo] using ju
    · rintro ⟨hx, ju⟩
      refine ⟨htarget.symm ▸ hx, ?_⟩
      change (e.symm x).2 ∈ Ioo s L
      simpa only [e, d9.lFU,
        mem_Ioo] using ju
  exact
    { epsilon := C.epsilon
      epsilon_pos := C.epsilon_pos
      carrier := C.carrier
      rO := C.rO
      puncture := C.puncture
      aqJ := C.aqJ
      aIN := C.aIN
      aB4 := e
      c6o := by simpa only [L] using hsource
      b8n := by
        rw [htarget]
        exact C.aoh
      ggn := by
        change ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
          C.j9.cO e.source
        rw [hsource]
        simpa only [L, C.afa] using C.j9.acz
      ggo := by
        change ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
          C.j9.dD e.target
        rw [htarget]
        exact C.j9.afX
      vQ := C.vQ
      aCB := C.aCB
      al8 := by
        simpa only [htarget] using C.al8
      i6k := by
        intro s hs
        have hs' : s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by simpa only [L] using hs
        simpa only [htail s hs, L] using C.cFu hs'
      kw0 := by
        intro s hs
        have hs' : s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by simpa only [L] using hs
        have j8 := C.bNQ hs'
        have nW := wD (-L) s (le_rfl) hs.2.le hs.1
        have j4 := htail s hs
        have sO : e '' (univ ×ˢ ({s} : Set ℝ)) =
            C.j9.cO '' (univ ×ˢ ({s} : Set ℝ)) := by
          rfl
        simpa only [L, j4, nW, sO] using j8
      core := C.core
      aA1 := C.aA1
      aUF := by
        rw [C.ar6]
        exact interior_subset
      fzJ := by
        have lP : C.core ⊆ C.carrier := by
          rw [C.ar6]
          exact interior_subset.trans (by
            rw [C.al8]
            exact sdiff_subset)
        refine ⟨C.aA1.mono lP, isPreconnected_of_forall_pair ?_⟩
        intro x hx y hy
        have hle : adk g C.carrier x y ≤
            aog g C.carrier :=
          le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
        have hdist : adk g C.carrier x y < ⊤ :=
          hle.trans_lt (lt_trans C.aPT ENNReal.ofReal_lt_top)
        obtain ⟨L, ⟨γ, hγ, h0, h1, hsub, _⟩, _⟩ := sInf_lt_iff.mp hdist
        refine ⟨γ '' Icc (0 : ℝ) 1, hsub, ?_, ?_,
          isPreconnected_Icc.image γ hγ.continuousOn⟩
        · exact ⟨0, by norm_num, h0⟩
        · exact ⟨1, by norm_num, h1⟩ }
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.af4
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zMU
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    {P : amr (M.v : E3) (fun p => M.D (f p)) g}
    {p : S2} {e : Qa E2 S2}
    (data : ayn M P p e)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (K : Set E2) (χ : Real → Real)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (hK : Qc K)
    (hfix : ∀ t z x, x ∉ K → Φ t z x = x)
    (hχ : ContDiff Real ∞ χ)
    (awy : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
      data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∀ H₁ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, H₁ y = ayP Φ (χ (y 2)) y) →
      ∃ H₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        EqOn H₂ id data.toalJ.aqh ∧
        ∀ i, H₂ '' (H₁ '' data.toalJ.C i) =
          data.toalJ.awq i := by
  have cases := data.aqJ
  rcases cases with hk | hk | hk
  · exact qwJ M hg data (Or.inl hk) Φ K χ hzero hΦ hΦinv
      hK hfix hχ awy apm ae0
  · exact qwJ M hg data (Or.inr hk) Φ K χ hzero hΦ hΦinv
      hK hfix hχ awy apm ae0
  intro H₁ hH₁
  obtain ⟨R, hv, _, _, oC, dWn⟩ := M.j6I
  obtain ⟨Q, lP⟩ := zNm M P R hv oC
  obtain ⟨cK6, hI, hA, hB, hC, dHb, frr, eY0⟩ :=
    zNe M P (p := p) (e := e) data hk R hv Q lP oC
  have j52 : ∀ z ∈ cK6.toalJ.I,
      dWC Φ 1 z '' cK6.toalJ.A z =
        cK6.toalJ.B z := by
    intro z hz
    rw [hA, hB]
    exact apm (-z) ((hI z).mp hz)
  have mu1 : ∀ i, ahp.ayP (dWC Φ) 1 ''
      (cK6.toalJ.C i ∩ cK6.toalJ.aKX) =
      cK6.toalJ.awq i ∩ cK6.toalJ.aqh := by
    intro i
    rw [hC, frr, dHb, eY0, ← j7M]
    change ayP (dWC Φ) 1 ''
      (Rz '' (data.toalJ.C i ∩ data.toalJ.aKX)) = _
    rw [qwr, ae0, j7M]
  obtain ⟨F, arE, bxR⟩ := ahp.j7G R (dWn g hg)
    cK6 (dWC Φ) K (fun z => χ (-z))
    (fun z x => hzero (-z) x) (qwj Φ hΦ)
    (qwk Φ hΦinv) hK
    (fun t z x hx => hfix t (-z) x hx) (hχ.comp contDiff_neg)
    (fun z hz => awy (-z) ((hI z).mp hz)) j52 mu1
    ((Rz.trans H₁).trans Rz) (zNk Φ χ H₁ hH₁)
  apply zNl H₁ F data.toalJ.C
    data.toalJ.awq data.toalJ.aqh
  · rwa [eY0] at arE
  · intro i
    simpa only [hC, dHb] using bxR i
end Poincare.Manifold.kG.ahp.a8d.af4
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.ehe
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem mOp
    (L : Submodule ℤ V1) [DiscreteTopology L] {α : Type*}
    {e : α → Qa (lY (Fin 2) (Fin 1) L) V3}
    (T : dYE L e)
    (he : j3 e (p7 (Fin 2) (Fin 1) L))
    (h : Qa (V2 × V1) V3)
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source)
    {N : Set (V2 × V1)} (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    Nonempty (dgT (Fin 2) (Fin 1) L e (⋃ b, T.surface b)) := by
  obtain ⟨U, hU, hbounded, cW, iQy⟩ :=
    mOq L T retained he hsource N fq hPL
  have himage : awr (Fin 2) (Fin 1) L '' fuE L T =
      ⋃ b, T.surface b := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨b, hb⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, rfl⟩ := (T.inside b hb).1
      exact ⟨x, ⟨hx, mem_iUnion.mpr ⟨b, hb⟩⟩, rfl⟩
  obtain ⟨s⟩ := T.kg5 he h hsource N fq hPL retained
  have hs : oG e
      ((awr (Fin 2) (Fin 1) L '' fuE L T) ∪
        aCn (Fin 2) (Fin 1) L (3 / 2)) := himage.symm ▸ s
  have wD := q0h L e retained hU hbounded
    (aa0m L T retained hsource).isClosed
    (aa0n L T) (aa0o L T retained)
    (aa0p L T retained)
    (cW.trans (mOr L T retained))
    (iQy.trans cW.symm) hs
  rwa [himage] at wD
end PoincareMT.aY.dO.ehe
namespace PoincareMT.aY
theorem aaZT
    (L : Submodule ℤ (Fin 1 → ℝ)) [DiscreteTopology L] {α : Type*}
    (e : α → Qa (lY (Fin 2) (Fin 1) L) (Fin 3 → ℝ)) :
    kg6 L e := by
  intro he h hsource N _hN fq hPL ana
  obtain ⟨retained⟩ := ana
  obtain ⟨T, _, _⟩ := dO.ehe.aaZ2
    L e he h hsource fq hPL retained
  exact ⟨T, dO.ehe.mOp
    L T he h hsource fq hPL retained⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aaK2
    {X F α κ : Type*} [Qb X]
    {e : α → Qa X V3} {R C : Set X}
    (c : aA6 e R κ) (d : aA6 e R (Option κ))
    (hCd : C ⊆ d.carrier)
    (lU : closure (d.collar none) ⊆ interior c.carrier)
    (side : Bool) (aOl : d.ports (none,side) ⊆ C)
    (atY : Disjoint (d.ports (none,!side)) C)
    (phi : X → F) (bfy : InjOn phi c.carrier) (hCc : C ⊆ c.carrier)
    (caps : κ × Bool → Set F)
    (kS : ∀ j, caps j ∩ phi '' c.carrier = phi '' c.ports j) :
    (phi '' C ∪ ⋃ j : {j : κ × Bool // c.ports j ⊆ C}, caps j) ∩
        phi '' closure (d.collar none) = phi '' d.ports (none,side) := by
  have hclosed : closure (d.collar none) ⊆ c.carrier := lU.trans interior_subset
  have qUH : d.ports (none,side) ⊆ closure (d.collar none) := d.ciG _
  have e1D (j : κ × Bool) : Disjoint (caps j) (phi '' closure (d.collar none)) := by
    apply disjoint_left.mpr
    rintro y hy ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hwz⟩ := (kS j).subset ⟨hy,⟨z,hclosed hz,rfl⟩⟩
    have chA : w ∈ frontier c.carrier := by
      apply c.cLv.symm.subset
      exact Or.inr (mem_iUnion.mpr ⟨j,hw⟩)
    have hwc : w ∈ c.carrier := c.b2Y.closed.frontier_subset chA
    have hweq : w = z := bfy hwc (hclosed hz) hwz
    exact chA.2 (hweq.symm ▸ lU hz)
  have aar : C ∩ closure (d.collar none) = d.ports (none,side) := by
    apply Subset.antisymm
    · intro z hz
      have h := (d.dHH none).subset ⟨hz.2,hCd hz.1⟩
      cases side
      · exact h.resolve_right (fun ht => disjoint_left.mp atY ht hz.1)
      · exact h.resolve_left (fun hf => disjoint_left.mp atY hf hz.1)
    · exact fun z hz => ⟨aOl hz,qUH hz⟩
  apply Subset.antisymm
  · rintro y ⟨hyC | aaLr,hyN⟩
    · obtain ⟨z,hz,rfl⟩ := hyC
      obtain ⟨w,hw,hwz⟩ := hyN
      have e0q := bfy (hclosed hw) (hCc hz) hwz
      exact ⟨z,aar.subset ⟨hz,e0q ▸ hw⟩,rfl⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp aaLr
      exact False.elim (disjoint_left.mp (e1D j) hj hyN)
  · rintro y ⟨z,hz,rfl⟩
    exact ⟨Or.inl ⟨z,aOl hz,rfl⟩,⟨z,qUH hz,rfl⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
set_option maxHeartbeats 1800000 in
theorem aama
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qg E] [Ql ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qc R) (hRc : IsConnected R) (he : j3 e R)
    (hK : j3 e K) (hKc : IsConnected K) (hKR : K ⊆ interior R)
    (B : Bool → Set X) (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aHS : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (bjI : j3 e (K ∪ P.wR))
    (bbm : frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy)
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (owner : Bool) (k q : Bool → Set V3)
    (ayR : ∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner)
    (hk : ∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
      (sB owner).map '' q b = P.aw0 b ∧
      ((sB owner).map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q b)
    (hcomp : ∀ b, c8 P2 (Sphere \ (k b \ q b)) (q b))
    (hkdis : Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false))
    (hcover : (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = B owner)
    (F : V3 × ℝ → X) (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = (sB owner).map z)
    (acR : F '' (Sphere ×ˢ {(0 : ℝ)}) = B (!owner))
    (bJL : ∀ b, ∃ (N : Set X)
      (W : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X) ≃ₜ
        (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X),
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X)) ∧
      (∀ x : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X),
        (x : X) ∈ N ↔ (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      (∀ x : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X),
        (x : X) ∈ ((sB owner).map '' k (!b)) ∪ P.adB (!b) ↔
          (W x : P3 × ℝ).2 = if !b then (1 : ℝ) else 0) ∧
      frontier ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR) =
        N ∪ (((sB owner).map '' k (!b)) ∪ P.adB (!b)))
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ∀ x ∈ R ∩ (interior K)ᶜ,
      ¬ aE2 e f (connectedComponentIn (R ∩ (interior K)ᶜ) x)) :
    ∃ b, ∀ x ∈ P.vY ∪ F '' (k b ×ˢ I),
      ¬ aE2 e f
        (connectedComponentIn (P.vY ∪ F '' (k b ×ˢ I)) x) := by
  classical
  obtain ⟨_, aan2, hQ, akn, hQR, hQD, _, mDH, kb6⟩ :=
    P.qLP hR he bjI hKR rfl cQ bbm
  have aoW : P.vY = R ∩ (interior (K ∪ P.wR))ᶜ := aan2.symm
  rw [← aoW] at hQ akn hQR hQD mDH kb6
  let : LocallyPathConnectedSpace P.vY := akn.locallyPathConnectedSpace
  have sW := (ayR owner).mpr rfl
  obtain ⟨_, _, _, _, mDI, _, _, b64⟩ :=
    P.kbJ hR he hK hKR B sB avM aHS
      cQ a0V owner k q ayR hk hcomp hkdis hcover
  let port := fun b => ((sB owner).map '' k b) ∪ P.adB b
  let p : Fin 3 → Set X := ![B (!owner), port false, port true]
  have eth (i : Fin 3) : IsConnected (p i) := by
    fin_cases i
    · exact (sB (!owner)).isConnected
    · exact mDI false
    · exact mDI true
  have hunion : (B (!owner) ∪ port false) ∪ port true = ⋃ i, p i := by
    ext x
    simp only [p, Fin.exists_fin_succ, mem_iUnion,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.exists_fin_zero,
      or_false, mem_union]
    tauto
  have aan3 : P.vY ∩ (K ∪ P.wR) = ⋃ i, p i :=
    hQD.trans (b64.trans hunion)
  have qMp : IsConnected P.wR := by
    apply ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))).image P.map
    apply P.polyhedral.continuousOn.mono
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have nZ : (K ∩ P.wR).Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
    have hx : P.map (z, 0) ∈ P.map '' (Rim ×ˢ J) := ⟨(z, 0), ⟨hz, by norm_num⟩, rfl⟩
    exact ⟨_, (a0V.symm.subset hx).2, (a0V.symm.subset hx).1⟩
  obtain ⟨w, D, hw, hD, aJ2, _, _, _, _, _⟩ :=
    akn.aany hQ bjI.closed (hKc.union nZ qMp)
      (hQR.symm ▸ hRc) p eth aan3
  let u := w 0
  have hu : u ∈ P.vY := (hw 0).2.1
  have huB : u ∈ B (!owner) := (hw 0).1
  have hpQ (i : Fin 3) : p i ⊆ P.vY :=
    (hD i).2.2.2.2.trans (hD i).2.2.2.1
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (kb6.symm.subset ?_).1
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  choose a ha using fun b => (P.bYy b).nonempty
  have haQ (b : Bool) := byT b (ha b)
  have aan4 (b : Bool) : port b ⊆ P.vY := by
    cases b
    · exact hpQ 1
    · exact hpQ 2
  have mDJ (b : Bool) : port b ⊆ connectedComponentIn P.vY (a b) :=
    (mDI b).isPreconnected.subset_connectedComponentIn (Or.inr (ha b)) (aan4 b)
  have aan5 : P.vY = connectedComponentIn P.vY u ∪
      (connectedComponentIn P.vY (a false) ∪ connectedComponentIn P.vY (a true)) := by
    have h0 : D 0 = connectedComponentIn P.vY u := (hw 0).2.2
    have h1 : D 1 = connectedComponentIn P.vY (a false) :=
      ((hw 1).2.2).trans (connectedComponentIn_eq (mDJ false (hw 1).1)).symm
    have h2 : D 2 = connectedComponentIn P.vY (a true) :=
      ((hw 2).2.2).trans (connectedComponentIn_eq (mDJ true (hw 2).1)).symm
    have heq : (⋃ i, D i) = D 0 ∪ (D 1 ∪ D 2) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      · rintro (h0 | h1 | h2)
        · exact mem_iUnion.mpr ⟨0, h0⟩
        · exact mem_iUnion.mpr ⟨1, h1⟩
        · exact mem_iUnion.mpr ⟨2, h2⟩
    exact aJ2.trans (heq.trans (by rw [h0, h1, h2]))
  let H := fun b => F '' (k b ×ˢ I)
  let cap : Bool → Bool → Set X := fun b d => F '' (k b ×ˢ {if d then (1 : ℝ) else 0})
  choose z hz using fun b => (hk b).1.isConnected.nonempty
  let v : Bool → Bool → X := fun b d => F (z b, if d then (1 : ℝ) else 0)
  have df4 (b d : Bool) : v b d ∈ cap b d :=
    ⟨(z b, if d then (1 : ℝ) else 0), ⟨hz b, rfl⟩, rfl⟩
  have dXu : frontier K = B (!owner) ∪ B owner := by
    cases owner
    · exact aHS.trans (union_comm _ _)
    · exact aHS
  have kS (b : Bool) : P.vY ∩ H b = cap b false ∪ cap b true := by
    obtain ⟨_, _, _, _, h⟩ := P.mDg hK.closed
      (hKR.trans interior_subset) dXu (sB owner) F hF hFi hFK htop acR
      a0V sW (hk b).1 (hk b).2.1 (hk b).2.2.2 b (hk b).2.2.1
    exact h
  have hv (b d : Bool) : v b d ∈ P.vY ∩ H b := by
    apply (kS b).symm.subset
    cases d
    · exact Or.inl (df4 b false)
    · exact Or.inr (df4 b true)
  have hv0 (b : Bool) : connectedComponentIn P.vY (v b false) =
      connectedComponentIn P.vY u := by
    have hvB : v b false ∈ B (!owner) := acR.subset
      ⟨(z b, 0), ⟨(hk b).2.1 (hz b), rfl⟩, rfl⟩
    exact (connectedComponentIn_eq ((sB (!owner)).isConnected.isPreconnected.subset_connectedComponentIn
      huB (hpQ 0) hvB)).symm
  have hv1 (b : Bool) : connectedComponentIn P.vY (v b true) =
      connectedComponentIn P.vY (a b) := by
    have aan6 : v b true ∈ port b := Or.inl
      ⟨z b, hz b, (htop (z b) ((hk b).2.1 (hz b))).symm⟩
    exact (connectedComponentIn_eq (mDJ b aan6)).symm
  have hHc (b : Bool) : Qc (H b) :=
    ((hk b).1.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hF.continuousOn.mono (prod_mono (hk b).2.1 subset_rfl))
  have eZ7 (b : Bool) : IsConnected (H b) := ((hk b).1.isConnected.prod
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num))).image _
    (hF.continuousOn.mono (prod_mono (hk b).2.1 subset_rfl))
  have f5E (b d : Bool) : IsConnected (cap b d) := by
    apply ((hk b).1.isConnected.prod
      (isConnected_singleton (x := if d then (1 : ℝ) else 0))).image
    apply hF.continuousOn.mono
    apply prod_mono (hk b).2.1
    intro t ht
    rw [show t = (if d then (1 : ℝ) else 0) from ht]
    cases d <;> norm_num
  have kb2 (b : Bool) : P.vY ∩ H b ⊆
      connectedComponentIn P.vY (v b false) ∪ connectedComponentIn P.vY (v b true) := by
    have qMq (d : Bool) : cap b d ⊆ P.vY := by
      intro x hx
      apply ((kS b).symm.subset ?_).1
      cases d
      · exact Or.inl hx
      · exact Or.inr hx
    rw [kS b]
    exact union_subset_union
      ((f5E b false).isPreconnected.subset_connectedComponentIn (df4 b false) (qMq false))
      ((f5E b true).isPreconnected.subset_connectedComponentIn (df4 b true) (qMq true))
  have mDu : P.vY ∩ P.wR ⊆
      connectedComponentIn P.vY (a false) ∪ connectedComponentIn P.vY (a true) := by
    rw [kb6, P.aZb]
    exact union_subset_union
      ((P.bYy false).isPreconnected.subset_connectedComponentIn (ha false) (byT false))
      ((P.bYy true).isPreconnected.subset_connectedComponentIn (ha true) (byT true))
  apply Topology.aam9 (S := P.wR)
    (aE2 e f) hQ.isClosed
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed qMp
    a (fun b => ⟨haQ b, by
      apply (kb6.symm.subset ?_).2
      rw [P.aZb]
      cases b
      · exact Or.inl (ha false)
      · exact Or.inr (ha true)⟩) mDu u hu aan5 H
    (fun b => (hHc b).isClosed) eZ7 v hv hv0 hv1 kb2
  · intro x hx
    rw [mDH] at hx ⊢
    exact hno x hx
  · intro hdis hm0 hm1
    rw [mDH]
    exact (P.aamP hR he hK hKR B sB avM
      aHS cQ a0V owner k q ayR hk hcomp hkdis hcover hopen akn a ha
      f L g hg hgi (fun x hx => hreal x ((connectedComponentIn_subset _ _ hx).1))).mpr
        ⟨hdis, fun b => by cases b; exact hm0; exact hm1⟩
  · intro b hm
    obtain ⟨N, W, σ, hσ, aBp, hmark, f5D, cvq⟩ := bJL b
    have hHR : P.vY ∪ H b ⊆ R := by
      apply union_subset (aoW.subset.trans inter_subset_left)
      apply subset_trans _ (hKR.trans interior_subset)
      rw [← hFK]
      exact image_mono (prod_mono (hk b).2.1 subset_rfl)
    have ayf := P.aalY hR he hK hKR B sB
      avM aHS cQ a0V owner k q ayR hk hcomp hkdis hcover hopen akn aoW
      F hF hFi hFK htop acR b N W σ hσ aBp hmark f5D cvq
      (v b) (df4 b) L g hg hgi
      (fun x hx => hreal x (hHR (connectedComponentIn_subset _ _ hx))) hm
    exact ⟨hv0 b ▸ ayf false, hv1 b ▸ ayf true⟩
  · intro b heq
    have hs : v b true ∈ connectedComponentIn P.vY (v b false) := by
      rw [hv0 b, heq, ← hv1 b]
      exact mem_connectedComponentIn (hv b true).1
    exact (P.aamp hR hK.closed
      (hKR.trans interior_subset) dXu hopen akn (sB owner) F hF hFi hFK htop acR
      a0V sW (hk b).1 (hk b).2.1 (hk b).2.2.2 b (hk b).2.2.1
      (df4 b false) (df4 b true) hs).2
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
theorem oG.qTx
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R D S : Set X}
    (he : j3 e R) (hR : Qc R)
    (b : adW e D (frontier D)) (hDR : D ⊆ R)
    (hI : alo e (closure (R \ D)))
    (s : oG e S) (hSR : S ⊆ R)
    (hdis : Disjoint S (frontier D)) :
    ∃ B : Set X, B ⊆ R ∧ Nonempty (adW e B S) := by
  rcases e1f
    b.isCompact.isClosed s.isConnected.isPreconnected hdis with hin | hout
  · obtain ⟨B,hB,hball⟩ := s.mJ1 he.compatible b hin
    exact ⟨B,hB.trans (interior_subset.trans hDR),hball⟩
  · have hER : closure (R \ D) ⊆ R := closure_minimal sdiff_subset hR.isClosed
    obtain ⟨B,hB,hball⟩ := hI.qSB
      (hR.of_isClosed_subset isClosed_closure hER) s
      (fun x hx => subset_closure ⟨hSR hx,hout hx⟩)
    exact ⟨B,hB.trans hER,hball⟩
theorem aiV.qTz
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D)))
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬ ∃ B, B ⊆ p7 ι κ L ∧ Nonempty (adW e B S))
    (Q : Qa (lY ι κ L) V3)
    (hp : asa
      (Q '' (S ∩ frontier (closure (p7 ι κ L \ D))))) :
    0 < Nat.card (ConnectedComponents
      (Q '' (S ∩ frontier (closure (p7 ι κ L \ D))))) := by
  by_contra hnpos
  have hz := (qRF hp).mp (by omega)
  apply hn
  apply s.qTx he
    (bDR ι κ L) b.ball b.a0c hI
    (hSR.trans interior_subset)
  apply disjoint_left.mpr
  intro x hxS hxD
  have hxE := (b.dX0 he hdim hi (hSR hxS)).mpr hxD
  have hx : Q x ∈ Q '' (S ∩ frontier (closure (p7 ι κ L \ D))) :=
    ⟨x,⟨hxS,hxE⟩,rfl⟩
  simp only [hz,mem_empty_iff_false] at hx
theorem aiV.aaHH
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D)))
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬ ∃ B, B ⊆ p7 ι κ L ∧ Nonempty (adW e B S)) :
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∃ (T : Set (lY ι κ L))
      (Q : OpenPartialHomeomorph (lY ι κ L) V3)
      (G : SimplicialComplex ℝ V3),
      Nonempty (oG e T) ∧ T ⊆ interior R ∧
      (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B T)) ∧
      D ⊆ Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      T ∩ frontier E ⊆ Q.source ∧
      G.faces.Finite ∧ G.space = Q '' (T ∩ frontier E) ∧
      asa G.space ∧
      0 < Nat.card (ConnectedComponents G.space) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2) ∧
      ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ C : OpenPartialHomeomorph V3 C3,
          w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
          (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
          k7 C C.source ∧
          k7 C.symm C.target ∧
          (∀ x ∈ C.source, Q.symm x ∈ T ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0 := by
  classical
  dsimp only
  obtain ⟨Q,dQ,G,hDQ,hQ,hfix,aaV,bYB,⟨s'⟩,hSR',hCQ,hG,hGs,hGc,hdegree,mD⟩ :=
    b.aaFC he hdim hi s hSR
  have hn' : ¬ ∃ B, B ⊆ p7 ι κ L ∧
      Nonempty (adW e B (dQ '' S)) := by
    rintro ⟨B,hB,⟨b'⟩⟩
    exact hn (b'.mJ2 dQ hB interior_subset
      hfix he.cover bYB)
  let _ : Finite G.vertices := (G.asy hG).to_subtype
  have o7 := G.fsP hGc
    (fun v => Set.nonempty_of_ncard_ne_zero (by rw [hdegree v]; omega))
  obtain ⟨n,P,hP,hunion,hpair⟩ :=
    G.lJ.pZ.f6X
      ((↑) : G.vertices → V3) hdegree Subtype.val_injective
      (fun {_ _ _ _} hvw hab => G.ftf hvw hab)
  have hpres : asa G.space :=
    egz n P (fun i => ⟨(hP i).1,(hP i).2.1⟩)
      (o7.symm.trans hunion) hpair
  have hpos := b.qTz he hdim hi hI s' hSR' hn' Q
    (hGs ▸ hpres)
  rw [←hGs] at hpos
  exact ⟨dQ '' S,Q,G,⟨s'⟩,hSR',hn',hDQ,hQ,hCQ,hG,hGs,hpres,hpos,hGc,hdegree,mD⟩
open Classical in
theorem aiV.aaGV
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D)))
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬ ∃ B, B ⊆ p7 ι κ L ∧ Nonempty (adW e B S)) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    let positions : Set (Set X × OpenPartialHomeomorph X V3 × SimplicialComplex ℝ V3) :=
      {d | Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ i, (e i).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : OpenPartialHomeomorph V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0}
    ∃ d ∈ positions,
      0 < Nat.card (ConnectedComponents d.2.2.space) ∧
      (∀ d' ∈ positions, Nat.card (ConnectedComponents d.2.2.space) ≤
        Nat.card (ConnectedComponents d'.2.2.space)) ∧
      (∀ (A C : Set P2), c8 P2 A C → ∀ p : P2 → X,
        e5 e p A → InjOn p A →
        p '' A ⊆ frontier D → p '' A ⊆ interior R →
        p '' A ∩ d.1 = p '' C → IsCompact ((d.1 ∩ frontier D) \ p '' C) →
        ∀ pole ∈ frontier D, pole ∉ p '' A → False) ∧
      (∃ (p : P2 → X) (m : ℕ) (n : Fin m → ℕ)
        (P : ∀ i, Polygon P2 (n i + 3)),
        e5 e p (wZ.m9 8 1) ∧
        InjOn p (wZ.m9 8 1) ∧
        p '' (⋃ i, (P i).boundary ℝ) = d.1 ∩ frontier D ∧
        (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
        Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) ∧
        (∀ i x, x ∈ (P i).boundary ℝ →
          -1 < wZ.depth 8 x ∧ wZ.depth 8 x < 1) ∧
        p '' wZ.m9 8 1 ⊆ frontier D ∧
        frontier D ∩ interior R ⊆ p '' wZ.m9 8 1 ∧
        p '' {z | -1 < wZ.depth 8 z ∧ wZ.depth 8 z < 1}
          ⊆ interior R ∧
        (∀ z : wZ.m9 8 1,
          p z ∈ frontier R ↔ wZ.depth 8 (z : P2) = -1 ∨
            wZ.depth 8 (z : P2) = 1) ∧
        (∀ i, dO.aeD (8 : ℝ) 1 ⊆ (P i).inside) ∧
        ∀ i j, i ≠ j → closure (P i).inside ⊆ (P j).inside ∨
          closure (P j).inside ⊆ (P i).inside) ∧
      ∃ (K B : SimplicialComplex ℝ P2) (p : P2 → X),
        K.faces.Finite ∧ B ≤ K ∧
        e5 e p K.space ∧ InjOn p K.space ∧
        p '' K.space = d.1 ∩ E ∧ p '' B.space = d.1 ∩ frontier E ∧
        (∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space) ∧
        (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
        (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
        (∀ t ∈ B.faces, t.card ≤ 2) ∧
        (∀ t ∈ K.faces, t.card = 2 →
          {q : Finset P2 | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
            if t ∈ B.faces then 1 else 2) ∧
        (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
        asa B.space ∧
        Nat.card (ConnectedComponents B.space) = Nat.card (ConnectedComponents d.2.2.space) := by
  classical
  intro X R E positions
  have hex : ∃ n : ℕ, ∃ d ∈ positions,
      Nat.card (ConnectedComponents d.2.2.space) = n := by
    obtain ⟨T,Q,G,hs,hT,hnT,hDQ,hQ,hCQ,hG,hGs,hpres,hpos,hGc,hdegree,mD⟩ :=
      b.aaHH he hdim hi hI s hSR hn
    exact ⟨_,(T,Q,G),⟨hs,hT,hnT,hDQ,hQ,hCQ,hG,hGs,hpres,hGc,hdegree,mD⟩,rfl⟩
  obtain ⟨d,hd,hcount⟩ := Nat.find_spec hex
  have aag : ∀ (A C : Set P2), c8 P2 A C → ∀ p : P2 → X,
      e5 e p A → InjOn p A →
      p '' A ⊆ frontier D → p '' A ⊆ interior R →
      p '' A ∩ d.1 = p '' C → IsCompact ((d.1 ∩ frontier D) \ p '' C) →
      ∀ pole ∈ frontier D, pole ∉ p '' A → False := by
    intro A C hAC p hp hpi hpD hpR hpS awd pole bdt mJ3
    obtain ⟨⟨s'⟩,hSR',hn',hDQ,hQ,hCQ,hG,hGs,hpres,hGc,hdegree,mD⟩ := hd
    have keU : frontier D ⊆ d.2.1.source := b.ball.aoY.trans hDQ
    have axW (T : Set X) (hT : T ⊆ interior R) :
        T ∩ frontier E = T ∩ frontier D := by
      ext x
      exact and_congr_right (fun hx => b.dX0 he hdim hi (hT hx))
    have keV : d.2.2.space = d.2.1 '' (d.1 ∩ frontier D) := hGs.trans
      (congrArg (fun U => d.2.1 '' U) (axW d.1 hSR'))
    have mJv : ∀ w ∈ d.2.1 '' (d.1 ∩ frontier D),
        ∀ O : Set V3, IsOpen O → w ∈ O → ∃ C : OpenPartialHomeomorph V3 C3,
          w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧ C w = 0 ∧
          k7 C C.source ∧ k7 C.symm C.target ∧
          (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, d.2.1.symm x ∈ frontier D ↔ (C x).1.1 = 0 := by
      intro w hw O hO hwO
      obtain ⟨Q,hwQ,hQO,hQR,hQ0,akn,mJ4,hQS,hQE⟩ :=
        mD w (keV.symm.subset hw) O hO hwO
      exact ⟨Q,hwQ,hQO,hQ0,akn,mJ4,hQS,fun x hx =>
        (b.dX0 he hdim hi (hQR x hx)).symm.trans (hQE x hx)⟩
    obtain ⟨t⟩ := b.ball.dYb
    obtain ⟨N,sN,hNR,hnN,aaHI,hsub,hlt,V,hV,hNV,hagree,lme⟩ :=
      s'.aaHJ t (bDR ι κ L)
        he hSR' (b.ball.aoY.trans b.a0c) hn' d.2.1 hQ keU
        (keV ▸ hpres) mJv hAC p hp hpi hpD hpR hpS awd pole bdt mJ3
    obtain ⟨H,hHG,hH,hHs,mIS⟩ := aaGx
      s'.isCompact.isClosed sN.isCompact.isClosed isClosed_frontier d.2.1 keU
      d.2.2 hG keV hV hNV hagree
    have hHsE : H.space = d.2.1 '' (N ∩ frontier E) := hHs.trans
      (congrArg (fun U => d.2.1 '' U) (axW N hNR).symm)
    have hNQ : N ∩ frontier E ⊆ d.2.1.source := by
      rw [axW N hNR]
      exact inter_subset_right.trans keU
    have arx : (N,d.2.1,H) ∈ positions := by
      refine ⟨⟨sN⟩,hNR,hnN,hDQ,hQ,hNQ,hH,hHsE,hHs.symm ▸ aaHI,
        fun a ha => hGc a (hHG ha),fun v => (mIS v).trans (hdegree _),?_⟩
      intro w hw O hO hwO
      obtain ⟨x,hx,rfl⟩ := hHs.subset hw
      have hxQ := keU hx.2
      let W := O ∩ (d.2.1.target ∩ d.2.1.symm ⁻¹' interior R)
      have hW : IsOpen W := hO.inter (d.2.1.symm.isOpen_inter_preimage isOpen_interior)
      have hxW : d.2.1 x ∈ W := ⟨hwO,d.2.1.map_source hxQ,by
        change d.2.1.symm (d.2.1 x) ∈ interior R
        rw [d.2.1.left_inv hxQ]
        exact hNR hx.1⟩
      obtain ⟨C,hxC,hCW,hC0,hC,hCi,hCN,hCD⟩ :=
        lme (d.2.1 x) ⟨x,hx,rfl⟩ W hW hxW
      refine ⟨C,hxC,fun z hz => ⟨(hCW hz).1.1,(hCW hz).2⟩,
        fun z hz => (hCW hz).1.2.2,hC0,hC,hCi,hCN,?_⟩
      intro z hz
      exact (b.dX0 he hdim hi ((hCW hz).1.2.2)).trans (hCD z hz)
    have hle : Nat.card (ConnectedComponents d.2.2.space) ≤ Nat.card (ConnectedComponents H.space) :=
      hcount ▸ Nat.find_min' hex ⟨(N,d.2.1,H),arx,rfl⟩
    rw [keV,hHs] at hle
    exact (not_lt_of_ge hle) hlt
  refine ⟨d,hd,?_,?_,?_,?_,?_⟩
  · obtain ⟨hs,hT,hnT,hDQ,hQ,hCQ,hG,hGs,hpres,hGc,hdegree,mD⟩ := hd
    obtain ⟨s'⟩ := hs
    have hp := b.qTz he hdim hi hI s' hT hnT
      d.2.1 (hGs ▸ hpres)
    rwa [←hGs] at hp
  · intro d' hd'
    rw [hcount]
    exact Nat.find_min' hex ⟨d',hd',rfl⟩
  · exact aag
  · obtain ⟨_,hT,_,hDQ,hQ,_,_,hGs,hpres,_⟩ := hd
    have axW : d.1 ∩ frontier E = d.1 ∩ frontier D := by
      ext x
      exact and_congr_right (fun hx => b.dX0 he hdim hi (hT hx))
    have hpD : asa (d.2.1 '' (d.1 ∩ frontier D)) := by
      rw [←axW,←hGs]
      exact hpres
    obtain ⟨p,m,n,P,hp,hpi,hcover,hP,hdis,hstrict,cW,kL,hint,rP,halt⟩ :=
      b.aaHL he hdim hi d.2.1 hQ hDQ hT hpD
    rcases halt with ⟨i,aj9,hpd,hpid,hbody,kS,awd,pole,bdt,hout⟩ | aze
    · exact (aag _ _ aj9 p hpd hpid (hbody.trans inter_subset_left)
        (hbody.trans inter_subset_right) kS awd pole bdt.1 hout).elim
    · exact ⟨p,m,n,P,hp,hpi,hcover,hP,hdis,hstrict,cW,kL,hint,rP,aze⟩
  · obtain ⟨⟨s'⟩,hT,hnT,hDQ,hQ,hCQ,hG,hGs,hpres,hGc,hdegree,mD⟩ := hd
    have aar : ∀ w ∈ d.2.1 '' (d.1 ∩ frontier E),
        ∃ C : OpenPartialHomeomorph V3 C3,
          w ∈ C.source ∧ C w = 0 ∧ k7 C C.source ∧
          (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0 := by
      intro w hw
      obtain ⟨C,hwC,_,_,hC0,hC,_,hCS,hCE⟩ :=
        mD w (hGs.symm.subset hw) univ isOpen_univ (mem_univ w)
      exact ⟨C,hwC,hC0,hC,hCS,hCE⟩
    have oq := b.aaHM he hdim hi hI s' hT hnT
      d.2.1 hQ hCQ aar
    have hGs' : d.2.2.space = d.2.1 ''
        (d.1 ∩ frontier (closure (p7 ι κ L \ D))) := hGs
    dsimp only at oq
    rw [←hGs'] at oq
    exact oq
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaD3
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R T : Set X}
    (S : ℝ → Set X) (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    (L : V3 ≃L[ℝ] C3) {f : C3 → ℝ} {U : Set C3}
    (hf : k7 f U) (hU : U ⊆ L '' Q.target)
    (hR : ∀ z ∈ U,Q.symm (L.symm z) ∈ R ↔ 0 ≤ z.1.2)
    (hT : ∀ z ∈ U,Q.symm (L.symm z) ∈ T ↔ z.1.1 = 0 ∧ 0 ≤ z.1.2)
    (hS : ∀ t,∀ z ∈ U,Q.symm (L.symm z) ∈ S t ↔ f z = t ∧ 0 ≤ z.1.2)
    {x : C3} (hx : x ∈ U) :
    ∃ (V : Set C3) (W : Set ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ W.Finite ∧
      ∀ y ∈ Q.source,L (Q y) ∈ V → (L (Q y)).1 = 0 → f (L (Q y)) ∉ W →
        ∃ C : aes e (S (f (L (Q y)))) T y true,
          (∀ z ∈ C.coordinates.source,C.chart.symm z ∈ R ↔
            0 ≤ (C.coordinates z).1.2) ∧
          ∀ z ∈ C.coordinates.source,C.chart.symm z ∈ frontier R ↔
            (C.coordinates z).1.2 = 0 := by
  obtain ⟨V,W,hV,hxV,hVU,hW,abp⟩ :=
    SimplicialComplex.aaD4 hf hx
  refine ⟨V,W,hV,hxV,hVU,hW,?_⟩
  intro y hyQ hyV hyzero hyW
  obtain ⟨H,hyH,hHy,hHV,hH,fO,ju⟩ := abp (L (Q y)) hyV hyzero hyW
  let A := L.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hAs : A.source = L ⁻¹' H.source := by
    change univ ∩ L ⁻¹' H.source = L ⁻¹' H.source
    exact univ_inter _
  have hAU (z : V3) (hz : z ∈ A.source) : L z ∈ U :=
    hVU (hHV (hAs.subset hz))
  have bzP : A.source ⊆ Q.target := by
    intro z hz
    obtain ⟨w,hw,heq⟩ := hU (hAU z hz)
    exact L.injective heq ▸ hw
  have mIX (z : V3) (hz : z ∈ A.source) : (A z).1 = (L z).1 :=
    fO (L z) (hAs.subset hz)
  have b5H (z : V3) (hz : z ∈ A.source) :
      (A z).2 = f (L z)-f (L (Q y)) := ju (L z) (hAs.subset hz)
  have hAf : k7 A A.source := by
    exact hH.1.comp (adV
      L.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ)
  have hAi : k7 A.symm A.target := by
    exact (adV
      L.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ).comp hH.2
  let C : aes e (S (f (L (Q y)))) T y true := {
    chart := Q
    coordinates := A
    compatible := hQ
    a3y := hyQ
    bnt := hAs.symm.subset hyH
    center_zero := hHy
    ayI := bzP
    bwO := hAf
    bQR := hAi
    bnu := by
      intro z hz
      have hh := hS (f (L (Q y))) (L z) (hAU z hz)
      simpa only [L.symm_apply_apply,b5H z hz,mIX z hz,sub_eq_zero,
        true_implies] using hh
    bpz := by
      intro z hz
      have hh := hT (L z) (hAU z hz)
      simpa only [L.symm_apply_apply,mIX z hz,true_implies] using hh }
  have hCR : ∀ z ∈ C.coordinates.source,C.chart.symm z ∈ R ↔
      0 ≤ (C.coordinates z).1.2 := by
    intro z hz
    change Q.symm z ∈ R ↔ 0 ≤ (A z).1.2
    have hh := hR (L z) (hAU z hz)
    simpa only [L.symm_apply_apply,mIX z hz] using hh
  exact ⟨C,hCR,C.f60 hCR⟩
theorem uY.aaD5
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))))
    (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    (L : V3 ≃L[ℝ] C3)
    (hR : ∀ x ∈ Q.source,x ∈ R ↔ 0 ≤ (L (Q x)).1.2)
    (hS : ∀ x ∈ Q.source,x ∈ S ↔ (L (Q x)).1.1 = 0)
    (cW : ∀ x ∈ Q.source,x ∈ frontier R ↔ (L (Q x)).1.2 = 0)
    {z : (Fin 2 → ℝ) × ℝ}
    (hz : z ∈ closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (hzQ : P.map z ∈ Q.source) :
    ∃ (O : Set X) (W : Set ℝ),IsOpen O ∧ P.map z ∈ O ∧ W.Finite ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,∀ y ∈ O, y ∈ S ∩ frontier R →
        y ∈ (fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1 → t ∉ W →
        ∃ C : aes e
          ((fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1) (S ∩ R) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔
            0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
            (C.coordinates v).1.2 = 0 := by
  obtain ⟨f,U,O,hU,hf,hO,hzO,hOQ,hQU,ao2,ae5⟩ :=
    P.qR9 hopen Q hQ hz hzQ
  let V := L '' (Q '' O)
  have hQV : IsOpen (Q '' O) := Q.isOpen_image_of_subset_source hO hOQ
  have hV : IsOpen V := L.toHomeomorph.isOpenMap _ hQV
  have hVp (w : C3) (hw : w ∈ V) : Q.symm (L.symm w) ∈ O := by
    obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hw
    simpa only [L.symm_apply_apply,Q.left_inv (hOQ ha)] using ha
  have hVL (w : C3) (hw : w ∈ V) : L.symm w ∈ Q.target := by
    obtain ⟨_,⟨a,ha,rfl⟩,rfl⟩ := hw
    simpa only [L.symm_apply_apply] using Q.mapsTo (hOQ ha)
  have hVU : V ⊆ L.symm ⁻¹' U := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    simpa only [mem_preimage,L.symm_apply_apply] using hQU ⟨a,ha,rfl⟩
  have hfL : k7 (f ∘ L.symm) V := by
    have hh := hf.comp (adV
      L.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ)
    exact hh.mono hV (fun w hw => ⟨mem_univ _,hVU hw⟩)
  let slices (t : ℝ) := (fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1
  have aaD6 (t : ℝ) (w : C3) (hw : w ∈ V) :
      Q.symm (L.symm w) ∈ (if t ∈ Icc (-1 : ℝ) 1 then slices t else
        {a | a ∈ R ∧ f (Q a) = t}) ↔
        (f ∘ L.symm) w = t ∧ 0 ≤ w.1.2 := by
    have hp := hR _ (hOQ (hVp w hw))
    rw [Q.right_inv (hVL w hw),L.apply_symm_apply] at hp
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [if_pos ht,ao2 t ht _ (hVp w hw),hp,Q.right_inv (hVL w hw),and_comm]
      rfl
    · rw [if_neg ht]
      change (Q.symm (L.symm w) ∈ R ∧ f (Q (Q.symm (L.symm w))) = t) ↔ _
      rw [hp,Q.right_inv (hVL w hw),and_comm]
      rfl
  obtain ⟨V',W,hV',lwE,hV'V,hW,abp⟩ :=
    aaD3
      (T := S ∩ R)
      (fun t => if t ∈ Icc (-1 : ℝ) 1 then slices t else {a | a ∈ R ∧ f (Q a) = t})
      Q hQ L hfL (by rintro _ ⟨w,hw,rfl⟩; exact ⟨w,Q.image_source_eq_target ▸
        image_mono hOQ hw,rfl⟩)
      (by intro w hw; simpa only [Q.right_inv (hVL w hw),L.apply_symm_apply] using
        hR _ (hOQ (hVp w hw)))
      (by intro w hw; simpa only [mem_inter_iff,Q.right_inv (hVL w hw),L.apply_symm_apply] using
        and_congr (hS _ (hOQ (hVp w hw))) (hR _ (hOQ (hVp w hw))))
      aaD6 (show L (Q (P.map z)) ∈ V from ⟨_,⟨_,hzO,rfl⟩,rfl⟩)
  let N := Q.source ∩ Q ⁻¹' (L ⁻¹' V')
  have hN : IsOpen N := Q.isOpen_inter_preimage (hV'.preimage L.continuous)
  refine ⟨N,W,hN,⟨hzQ,lwE⟩,hW,?_⟩
  intro t ht y hy qSa hyt htW
  have hyO : y ∈ O := by
    have hh := hVp (L (Q y)) (hV'V hy.2)
    simpa only [L.symm_apply_apply,Q.left_inv hy.1] using hh
  have hfy : (f ∘ L.symm) (L (Q y)) = t := by
    simpa only [Function.comp_apply,L.symm_apply_apply] using
      ((ao2 t ht y hyO).mp hyt).2
  have irD : (L (Q y)).1 = 0 :=
    Prod.ext ((hS y hy.1).mp qSa.1) ((cW y hy.1).mp qSa.2)
  have hh := abp y hy.1 hy.2 irD (by simpa only [hfy] using htW)
  have hset : (if (f ∘ L.symm) (L (Q y)) ∈ Icc (-1 : ℝ) 1 then
      slices ((f ∘ L.symm) (L (Q y))) else
      {a | a ∈ R ∧ f (Q a) = (f ∘ L.symm) (L (Q y))}) = slices t := by
    rw [hfy,if_pos ht]
  exact Eq.mp (congrArg (fun A : Set X =>
    ∃ C : aes e A (S ∩ R) y true,
      (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
      ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
        (C.coordinates v).1.2 = 0) hset) hh
theorem uY.aaD7
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))))
    (hclosed : IsClosed S)
    (fq : ∀ x ∈ S ∩ frontier R,
      ∃ (Q : Qa X V3) (L : V3 ≃L[ℝ] C3),
        x ∈ Q.source ∧ (∀ i,(e i).symm.trans Q ∈ jz V3) ∧
        (∀ y ∈ Q.source,y ∈ R ↔ 0 ≤ (L (Q y)).1.2) ∧
        (∀ y ∈ Q.source,y ∈ S ↔ (L (Q y)).1.1 = 0) ∧
        ∀ y ∈ Q.source,y ∈ frontier R ↔ (L (Q y)).1.2 = 0)
    {a : ℝ} (ha : a < 1) :
    ∃ W : Set ℝ,W.Finite ∧
      ∀ t ∈ Icc (-a) a,t ∉ W → ∀ y,
        y ∈ (fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1 →
        y ∈ S ∩ frontier R →
        ∃ C : aes e
          ((fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1) (S ∩ R) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔
            0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
            (C.coordinates v).1.2 = 0 := by
  classical
  let K := (P.map '' (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Icc (-a) a)) ∩
    (S ∩ frontier R)
  have sW : Icc (-a) a ⊆ Ioo (-1 : ℝ) 1 :=
    fun t ht => ⟨lt_of_lt_of_le (neg_lt_neg ha) ht.1,lt_of_le_of_lt ht.2 ha⟩
  have hK : Qc K :=
    ((isCompact_closedBall (0 : Fin 2 → ℝ) 1).prod isCompact_Icc).image_of_continuousOn
      (P.polyhedral.continuousOn.mono (prod_mono subset_rfl (sW.trans Ioo_subset_Icc_self)))
      |>.inter_right (hclosed.inter isClosed_frontier)
  have hchoose (x : K) : ∃ (O : Set X) (W : Set ℝ),
      IsOpen O ∧ (x : X) ∈ O ∧ W.Finite ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,∀ y ∈ O,y ∈ S ∩ frontier R →
        y ∈ (fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1 → t ∉ W →
        ∃ C : aes e
          ((fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1) (S ∩ R) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔
            0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
            (C.coordinates v).1.2 = 0 := by
    obtain ⟨Q,L,hxQ,hQ,hR,hS,cW⟩ := fq x x.property.2
    obtain ⟨z,hz,hzx⟩ := x.property.1
    obtain ⟨O,W,hO,hzO,hW,abp⟩ := P.aaD5
      hopen Q hQ L hR hS cW ⟨hz.1,sW hz.2⟩ (by rwa [hzx])
    exact ⟨O,W,hO,hzx ▸ hzO,hW,abp⟩
  choose O W hO xQ hW abp using hchoose
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,xQ ⟨x,hx⟩⟩)
  refine ⟨⋃ x : s,W x.val,finite_iUnion (fun x => hW x.val),?_⟩
  intro t ht htW y hyt hyS
  have hyK : y ∈ K := by
    obtain ⟨u,hu,rfl⟩ := hyt
    exact ⟨⟨(u,t),⟨hu,ht⟩,rfl⟩,hyS⟩
  obtain ⟨x,hxs,hyO⟩ := mem_iUnion₂.mp (hs hyK)
  exact abp x t (Ioo_subset_Icc_self (sW ht)) y hyO hyS hyt
    (fun h => htW (mem_iUnion.mpr ⟨⟨x,hxs⟩,h⟩))
private noncomputable def qSb (positive : Bool) : V3 ≃L[ℝ] C3 :=
  let L : V3 ≃ₗ[ℝ] C3 := {
    toFun := fun x => ((x 1,if positive then x 0 else -x 0),x 2)
    invFun := fun z => ![if positive then z.1.2 else -z.1.2,z.1.1,z.2]
    left_inv := by intro x; cases positive <;> funext i <;> fin_cases i <;> simp
    right_inv := by intro z; cases positive <;> simp
    map_add' := by intro x y; cases positive <;> simp [add_comm]
    map_smul' := by intro r x; cases positive <;> simp }
  L.toContinuousLinearEquiv
theorem uY.aaD8
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))))
    (hclosed : IsClosed S)
    (fq : ∀ x ∈ S ∩ frontier R,∃ Q : Qa X V3,
      x ∈ Q.source ∧ (∀ i,(e i).symm.trans Q ∈ jz V3) ∧
      (∀ y ∈ Q.source,y ∈ S ↔ Q y 1 = 0) ∧
      (∀ y ∈ Q.source,y ∈ frontier R ↔ Q y 0 = 0) ∧
      ((∀ y ∈ Q.source,y ∈ R ↔ 0 ≤ Q y 0) ∨
        (∀ y ∈ Q.source,y ∈ R ↔ Q y 0 ≤ 0)))
    {a : ℝ} (ha : a < 1) :
    ∃ W : Set ℝ,W.Finite ∧
      ∀ t ∈ Icc (-a) a,t ∉ W → ∀ y,
        y ∈ (fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1 →
        y ∈ S ∩ frontier R →
        ∃ C : aes e
          ((fun u : Fin 2 → ℝ => P.map (u,t)) '' closedBall 0 1) (S ∩ R) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔
            0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
            (C.coordinates v).1.2 = 0 := by
  apply P.aaD7 hopen hclosed _ ha
  intro x hx
  obtain ⟨Q,hxQ,hQ,hS,cW,hpos | hneg⟩ := fq x hx
  · exact ⟨Q,qSb true,hxQ,hQ,hpos,hS,cW⟩
  · refine ⟨Q,qSb false,hxQ,hQ,?_,hS,?_⟩
    · intro y hy
      change (y ∈ R ↔ 0 ≤ -Q y 0)
      simpa only [neg_nonneg] using hneg y hy
    · intro y hy
      change (y ∈ frontier R ↔ -Q y 0 = 0)
      simpa only [neg_eq_zero] using cW y hy
theorem uY.aaD9
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e R j) (s : oG e S) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))))
    (fq : ∀ x ∈ S ∩ frontier R,∃ Q : Qa X V3,
      x ∈ Q.source ∧ Q x = 0 ∧
      (∀ i,(e i).symm.trans Q ∈ jz V3) ∧
      (∀ y ∈ Q.source,y ∈ S ↔ Q y 1 = 0) ∧
      ∀ y ∈ Q.source,y ∈ frontier R ↔ Q y 0 = 0) :
    ∃ W : Set ℝ,W.Finite ∧
      ∀ t ∈ Icc (-(1/2) : ℝ) (1/2),t ∉ W → ∀ y ∈ S ∩ frontier R,
        y ∈ P.slice t '' closedBall (0 : Fin 2 → ℝ) 1 →
        ∃ C : aes e (S ∩ R)
          (P.slice t '' closedBall (0 : Fin 2 → ℝ) 1) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔
            0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔
            (C.coordinates v).1.2 = 0 := by
  have bj3 : ∀ x ∈ S ∩ frontier R,∃ Q : Qa X V3,
      x ∈ Q.source ∧ (∀ i,(e i).symm.trans Q ∈ jz V3) ∧
      (∀ y ∈ Q.source,y ∈ S ↔ Q y 1 = 0) ∧
      (∀ y ∈ Q.source,y ∈ frontier R ↔ Q y 0 = 0) ∧
      ((∀ y ∈ Q.source,y ∈ R ↔ 0 ≤ Q y 0) ∨
        (∀ y ∈ Q.source,y ∈ R ↔ Q y 0 ≤ 0)) := by
    intro x hx
    obtain ⟨Q,hxQ,hQx,hQ,hS,cW⟩ := fq x hx
    obtain ⟨T,hxT,_,hT,hTS,hTF,hTR⟩ :=
      qSc he hx.2 Q hxQ hQx hQ hS cW
    exact ⟨T,hxT,hT,hTS,hTF,hTR⟩
  obtain ⟨W,hW,abp⟩ := P.aaD8
    hopen s.isCompact.isClosed bj3 (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨W,hW,?_⟩
  intro t ht htW y hy hyt
  obtain ⟨C,hCR,hCF⟩ := abp t ht htW y hyt hy
  exact C.ftG hCR hCF
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Rim" => sphere (0 : Fin 2 → ℝ) 1
theorem aaEX
    {X α V : Type*} [MetricSpace X]
    [Qg V] [Ql ℝ V] [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {S E : Set X}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E) (hKB : frontier K.space = K.space ∩ B)
    (iOA : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    {d q : Set V} (hd : c8 P2 d q) (j : V → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjE : MapsTo j d (interior E)) (kZ : ∀ z ∈ d,j z ∈ S ↔ z ∈ q) :
    ∃ n, ∃ L : Polygon P2 (n+3), L.vH ∧ Function.Injective L ∧
      L.boundary ℝ ⊆ interior K.space ∧ p '' L.boundary ℝ = j '' q := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hpe := (hp.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hh => Subtype.ext (hpi x.property y.property hh))).isEmbedding
  obtain ⟨k,hkc,hleft,hright,hkK⟩ := hpe.dth
  have hjK : j '' q ⊆ p '' K.space := by
    rw [hps]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(kZ z (hd.1 hz)).mpr hz,interior_subset (hjE (hd.1 hz))⟩
  obtain ⟨n,P,hPi,hP,hPb⟩ := hd.bIv
  let A := P.aSn hP
  have hA := P.bew hP
  have hAs : A.space = q := (P.a69 hP).trans hPb
  have hkj : fF (k ∘ j) q := by
    rw [←hAs]
    apply hp.a4T he hpi A hA
      (hkc.comp (hj.continuousOn.mono (hAs.subset.trans hd.1))
        (fun z hz => hjK ⟨z,hAs.subset hz,rfl⟩))
      (fun z hz => hkK (hjK ⟨z,hAs.subset hz,rfl⟩))
    exact (hj.restrict_finite A hA (hAs.subset.trans hd.1)).congr
      (fun z hz => (hright _ (hjK ⟨z,hAs.subset hz,rfl⟩)).symm)
  have hkji : InjOn (k ∘ j) q := by
    intro z hz w hw hzw
    exact hji (hd.1 hz) (hd.1 hw) ((hright _ (hjK ⟨z,hz,rfl⟩)).symm.trans
      ((congrArg p hzw).trans (hright _ (hjK ⟨w,hw,rfl⟩))))
  obtain ⟨m,L,hLi,hL,hLb⟩ := P.brO hP hPi hkj
    hPb.subset (hkji.mono hPb.subset)
  have e8Y : L.boundary ℝ = (k ∘ j) '' q := by rw [hLb,hPb]
  refine ⟨m,L,hL,hLi,?_,?_⟩
  · rw [e8Y]
    rintro _ ⟨z,hz,rfl⟩
    have hzK := hkK (hjK ⟨z,hz,rfl⟩)
    by_contra hnot
    have cW : k (j z) ∈ frontier K.space := ⟨subset_closure hzK,hnot⟩
    have hB := (hKB.subset cW).2
    have hF := (iOA _ hzK).mpr hB
    rw [hright _ (hjK ⟨z,hz,rfl⟩)] at hF
    exact hF.2 (hjE (hd.1 hz))
  · rw [e8Y,←image_comp]
    exact image_congr (fun z hz => hright _ (hjK ⟨z,hz,rfl⟩))
theorem aaEZ
    {X : Type*} [MetricSpace X] {A : Set X} {K : Set P2}
    (hK : Qc K) (p : P2 → X) (hp : Qk p K) (hpi : InjOn p K)
    (hps : p '' K = A) {n : ℕ} (L : Polygon P2 (n+3))
    (hL : L.vH) (hLi : Function.Injective L)
    (aAc : closure L.inside ⊆ K)
    (gamma : C(Rim,A)) (hrange : range (fun z => (gamma z : X)) ⊆ p '' L.boundary ℝ) :
    gamma.Nullhomotopic := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hpe := (hp.domRestrict.isClosedEmbedding
    (fun x y hh => Subtype.ext (hpi x.property y.property hh))).isEmbedding
  obtain ⟨k,hkc,hleft,hright,hkK⟩ := hpe.dth
  let D := closure L.inside
  have hD : c8 P2 D (L.boundary ℝ) := L.aK1 hL hLi
  have hg (z : Rim) : k (gamma z) ∈ D := by
    obtain ⟨x,hx,hxp⟩ := hrange (mem_range_self z)
    rw [←hxp,hleft x (aAc (hD.1 hx))]
    exact hD.1 hx
  let lift : C(Rim,D) := ⟨fun z => ⟨k (gamma z),hg z⟩,
    (hkc.comp_continuous (continuous_subtype_val.comp gamma.continuous)
      (fun z => hps.symm.subset (gamma z).property)).subtype_mk _⟩
  let out : C(D,A) := ⟨fun z => ⟨p z,hps.subset ⟨z,aAc z.property,rfl⟩⟩,
    ((hp.mono aAc).domRestrict).subtype_mk _⟩
  have ate : ContractibleSpace D := by
    obtain ⟨_,C,_,hcv,hne,H,_,_⟩ := hD
    let : Nonempty C := ⟨⟨hne.some,interior_subset hne.some_mem⟩⟩
    let : ContractibleSpace C := hcv.contractibleSpace (hne.mono interior_subset)
    exact H.contractibleSpace
  let := ate
  have heq : out.comp lift = gamma := by
    ext z
    exact hright _ (hps.symm.subset (gamma z).property)
  rw [←heq]
  exact ((id_nullhomotopic D).comp_right out).comp_left lift
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem oG.aaE0
    {X α V : Type*} [MetricSpace X]
    [Qg V] [Ql ℝ V] [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {R S E D : Set X}
    (s : oG e S) (he : j3 e R) (heE : j3 e E) (hR : Qc R)
    (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hE : IsClosed E) (hER : E ⊆ R)
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hDQ : D ⊆ Q.source)
    (hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ frontier E ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ frontier E))
    (hpres : asa G.space)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (mD : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (hmin : ∀ d : Set X × Qa X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : Qa V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2} (p : P2 → X)
    (hp : e5 e p K.space) (hpi : InjOn p K.space) (hps : p '' K.space = S ∩ E)
    (dH9 : ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B)
    {d q : Set V} (hd : c8 P2 d q) (j : V → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjE : MapsTo j d (interior E))
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q)
    (gamma : C(Rim,↥(S ∩ E)))
    (hrange : range (fun z => (gamma z : X)) ⊆ j '' q) :
    gamma.Nullhomotopic := by
  have dX1 : ∀ x ∈ S ∩ frontier E,∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0 := by
    intro x hx
    obtain ⟨C,hxC,_,_,hC0,hC,_,hCS,hCE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q hx)) univ isOpen_univ (mem_univ _)
    exact ftB Q hQ C hC (hCQ hx) hxC hC0 hCS hCE
  have iOA : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ K.space ∩ B :=
    fun z hz => (dH9 z hz).trans ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
  have cW := s.mI9 heE K hK inter_subset_left
    p hp hpi hps iOA dX1
  obtain ⟨n,L,hL,hLi,hLA,agL⟩ := aaEX
    he.compatible K hK p hp hpi hps cW dH9 hd j hj hji hjE kZ
  have aAc := s.qSy he hR hSR hn hE hER
    Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    (K.adC hK) p hp.continuousOn hpi hps dH9
    L hL hLi hLA hd j hj hji hjE kZ agL
  exact aaEZ (K.adC hK)
    p hp.continuousOn hpi hps L hL hLi (fun x hx => interior_subset (aAc hx).1)
    gamma (hrange.trans agL.symm.subset)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aiV.aaGF
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : ContinuousOn p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ {S : Set X} {A U C : Set P2} {f : P2 → X},
      p '' P.boundary ℝ ⊆ S →
      c8 P2 A (U ∪ C) →
      c8 ℝ U (U ∩ C) →
      ContinuousOn f A → InjOn f A →
      f '' A ∩ S = f '' C → f '' A ∩ frontier E = f '' U →
    ∃ W : (CY × J) ≃ₜ ↥(E ∩ D),
      (∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1) ∧
      (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0} = p '' P.boundary ℝ ∧
      ∃ a : Bool → sphere (0 : ι → ℝ) 1, Function.Bijective a ∧
        (∀ side y, (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) : X).1 = a side) ∧
        ∃ side : Bool,
        let B := (fun z => (W z : X)) ''
          {z : CY × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
        let Old := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side}
        let End := Old ∪ B
        IsCompact End ∧ f '' U ⊆ End ∧ p '' P.boundary ℝ ⊆ End ∧
        ∃ F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup), Function.Injective F ∧
          (∀ x : Old, F ⟨x,Or.inl x.property⟩ = x.val.2) ∧
          F.Homotopic ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ ∧
          ∃ H : (CY × I) ≃ₜ B,
            range (fun y => (H (y,1) : X)) = p '' P.boundary ℝ ∧
            (∀ z : CY × I, ∃ w : CY × J, w.1 = z.1 ∧
              (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
              (H z : X) = W w) ∧
            ∃ v : C(CY,κ → ℝ), Function.Injective v ∧
              (∀ y, ‖v y‖ = (3/2 : ℝ)) ∧
              (∀ z : CY × I, F ⟨H z,Or.inr (H z).property⟩ =
                QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1)) ∧
              range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
                Metric.ball 0 (3/4))ᶜ := by
  classical
  intro X R E S A U C f hPS hA hU hf hfi hS hF
  let : CompactSpace CY := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Fin 2 → ℝ) 1)
  let : ConnectedSpace CY := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank];simp) (0 : Fin 2 → ℝ) zero_le_one)
  obtain ⟨W0,aT9,eZ6,lP⟩ := b.aaFE
    he hdim hi p hp hpi cW kL hint rP P hP hPi ahb beB
  let W : (CY × J) ≃ₜ ↥(E ∩ D) := W0.trans (Homeomorph.setCongr aT9)
  have hWe : ∀ z, (W z : X) ∈ frontier R ↔
      (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 := eZ6
  have hWc : (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0} = p '' P.boundary ℝ := lP
  obtain ⟨a,ha,hal,side,kH⟩ := b.aaJF
    he hdim hi W hWe (hWc.subset.trans hPS) hA hU hf hfi hS hF
  refine ⟨W,hWe,hWc,a,ha,hal,side,?_⟩
  intro B Old End
  obtain ⟨F,hFi,hFO,dgv,H,hH,v,hvi,hvn,_,hFv,dbD⟩ :=
    b.aaIa he hdim hi W hWe a hal side
  have dQq : IsCompact E := (b.bQQ he hdim hi).1
  have hOc : IsClosed Old :=
    (isClosed_closure.inter isClosed_frontier).inter (isClosed_eq continuous_fst continuous_const)
  have hOK : IsCompact Old := dQq.of_isClosed_subset hOc (fun _ hx => hx.1.1)
  have hHr : range (fun z => (H z : X)) = B := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact (H z).property
    · intro hx; exact ⟨H.symm ⟨x,hx⟩,congrArg Subtype.val (H.apply_symm_apply _)⟩
  have hBK : IsCompact B := hHr ▸ isCompact_range (continuous_subtype_val.comp H.continuous)
  have hPE : p '' P.boundary ℝ ⊆ End := by
    rw [←hWc]
    rintro x ⟨z,hz,rfl⟩
    apply Or.inr
    refine ⟨z,?_,rfl⟩
    change (z.2 : ℝ) = 0 at hz
    cases side <;> simp [hz]
  have bk8 : range (fun y => (H (y,1) : X)) = p '' P.boundary ℝ := by
    rw [←hWc]
    apply Subset.antisymm
    · rintro x ⟨y,rfl⟩
      obtain ⟨w,_,hwt,hw⟩ := hH (y,1)
      refine ⟨w,?_,hw.symm⟩
      change (w.2 : ℝ) = 0
      cases side <;> simpa using hwt
    · rintro x ⟨z,hz,rfl⟩
      obtain ⟨w,hwf,hwt,hw⟩ := hH (z.1,1)
      have hw0 : (w.2 : ℝ) = 0 := by cases side <;> simpa using hwt
      have hwz : w = z := Prod.ext hwf (Subtype.ext (hw0.trans hz.symm))
      exact ⟨z.1,hw.trans (congrArg (fun w => (W w : X)) hwz)⟩
  exact ⟨hOK.union hBK,kH,hPE,F,hFi,hFO,dgv,H,bk8,hH,v,hvi,hvn,hFv,dbD⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
private noncomputable def aaIZ : V3 ≃ᴬ[ℝ] C3 :=
  let L : V3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x 1,x 2),x 0)
      invFun := fun z => ![z.2,z.1.1,z.1.2]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem uY.aaI0
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : ∀i k,(e i).symm.trans (e k)∈jz V3)
    (hcover : ∀x∈S,∃i,x∈(e i).source)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D2×ˢIoo (-1:ℝ) 1))))
    {z : V2×ℝ} (hz : z∈D2×ˢIoo (-1:ℝ) 1)
    (hzS : P.map z∈S) :
    ∃ (O : Set X) (W : Set ℝ),
      IsOpen O ∧ P.map z∈O ∧ W.Finite ∧
      ∀t∈I,∀y∈O∩S,y∈interior R → y∈P.slice t '' D2 → t∉W →
        Nonempty (aes e (S∩R) (P.slice t '' D2) y false) := by
  classical
  obtain ⟨Q,hzQ,_,hQ,hQS⟩ := s.gQH he hcover hzS
  obtain ⟨f,U,O,hU,hf,hO,hzO,hOQ,hQU,oW,_⟩ :=
    P.qR9 hopen Q hQ hz hzQ
  let A := aaIZ
  have b23 : k7 A univ :=
    adV A.toContinuousAffineMap isOpen_univ
  have qT2 : k7 A.symm univ :=
    adV A.symm.toContinuousAffineMap isOpen_univ
  have hUA : IsOpen (A.symm ⁻¹' U) := hU.preimage A.symm.continuous
  have hFA : k7 (f ∘ A.symm) (A.symm ⁻¹' U) := by
    simpa using hf.comp qT2
  have hzUA : A (Q (P.map z))∈A.symm ⁻¹' U := by
    change A.symm (A (Q (P.map z)))∈U
    rw [A.symm_apply_apply]
    exact hQU ⟨P.map z,hzO,rfl⟩
  obtain ⟨V,W,hV,hzV,hVU,hW,abp⟩ :=
    SimplicialComplex.aaGk hFA hzUA
  let O' := O ∩ (Q.source ∩ Q ⁻¹' (A ⁻¹' V))
  have hO' : IsOpen O' := hO.inter
    (Q.isOpen_inter_preimage (hV.preimage A.continuous))
  have hzO' : P.map z∈O' := ⟨hzO,hzQ,hzV⟩
  refine ⟨O',W,hO',hzO',hW,?_⟩
  intro t ht y hy aB5 hyt htW
  have hyO := hy.1.1
  have hyQ : y∈Q.source := hy.1.2.1
  have hfy : f (Q y)=t := ((oW t ht y hyO).mp hyt).2
  have hAy : (A (Q y)).2=0 := (hQS y hyQ).mp hy.2
  obtain ⟨H,hyH,hHy,hHV,hH,adH,ju⟩ := abp (A (Q y)) hy.1.2.2 hAy
    (by simpa only [Function.comp_apply,A.symm_apply_apply,hfy] using htW)
  let C₀ := A.toHomeomorph.toOpenPartialHomeomorph.trans H
  let V₀ := Q.target ∩ Q.symm ⁻¹' (O'∩interior R)
  have hV₀ : IsOpen V₀ := Q.symm.isOpen_inter_preimage (hO'.inter isOpen_interior)
  let C := C₀.restrOpen V₀ hV₀
  have hyC : Q y∈C.source := by
    refine ⟨⟨mem_univ _,hyH⟩,Q.map_source hyQ,?_⟩
    change Q.symm (Q y)∈O'∩interior R
    rw [Q.left_inv hyQ]
    exact ⟨hy.1,aB5⟩
  have hCs : C.source⊆Q.target := fun _ hx => hx.2.1
  have aaI3 : k7 C₀ C₀.source := by
    exact hH.1.comp b23
  have aaI4 : k7 C₀.symm C₀.target := by
    exact qT2.comp hH.2
  refine ⟨aes.mKk Q C hQ hyQ hyC hHy hCs
    (aaI3.mono C.open_source inter_subset_left)
    (aaI4.mono C.open_target inter_subset_left) ?_ ?_⟩
  · intro q hq
    have fPX : Q.symm q∈O' := hq.2.2.1
    have hqQ : Q.symm q∈Q.source := Q.map_target hq.2.1
    have hqR : Q.symm q∈R := interior_subset hq.2.2.2
    have hh := hQS (Q.symm q) hqQ
    rw [Q.right_inv hq.2.1] at hh
    change Q.symm q∈S∩R ↔ (H (A q)).2=0
    rw [adH (A q) hq.1.2]
    exact (and_iff_left hqR).trans hh
  · intro q hq
    have fPX : Q.symm q∈O' := hq.2.2.1
    have hqR : Q.symm q∈R := interior_subset hq.2.2.2
    have hh := oW t ht (Q.symm q) fPX.1
    rw [Q.right_inv hq.2.1] at hh
    change Q.symm q∈P.slice t '' D2 ↔ (H (A q)).1.1=0
    rw [ju (A q) hq.1.2]
    simp only [Function.comp_apply,A.symm_apply_apply,hfy]
    exact hh.trans ((and_iff_right hqR).trans sub_eq_zero.symm)
theorem uY.aaIr
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : ∀i k,(e i).symm.trans (e k)∈jz V3)
    (hcover : ∀x∈S,∃i,x∈(e i).source)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D2×ˢIoo (-1:ℝ) 1)))) :
    ∃ W : Set ℝ,W.Finite ∧
      ∀t∈Icc (-(1/2):ℝ) (1/2),t∉W →
        ∀y∈S∩interior R,y∈P.slice t '' D2 →
          Nonempty (aes e (S∩R) (P.slice t '' D2) y false) := by
  classical
  let J := Icc (-(1/2):ℝ) (1/2)
  have hJI : J⊆I := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have cRD : J⊆Ioo (-1:ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  let C := S∩P.map '' (D2×ˢJ)
  have hcompact : Qc C :=
    (((isCompact_closedBall (0:V2) 1).prod isCompact_Icc).image_of_continuousOn
      (P.polyhedral.continuousOn.mono (fun z hz => ⟨hz.1,hJI hz.2⟩))).inter_left
        s.isCompact.isClosed
  have hlocal (x:C) : ∃ (O:Set X) (W:Set ℝ),
      IsOpen O ∧ (x:X)∈O ∧ W.Finite ∧
      ∀t∈I,∀y∈O∩S,y∈interior R → y∈P.slice t '' D2 → t∉W →
        Nonempty (aes e (S∩R) (P.slice t '' D2) y false) := by
    obtain ⟨z,hz,hzx⟩ := x.property.2
    have hzS : P.map z∈S := hzx.symm ▸ x.property.1
    obtain ⟨O,W,hO,hzO,hW,mD⟩ := P.aaI0
      s he hcover hopen ⟨hz.1,cRD hz.2⟩ hzS
    exact ⟨O,W,hO,hzx ▸ hzO,hW,mD⟩
  choose O W hO xQ hW mD using hlocal
  obtain ⟨F,hF⟩ := hcompact.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,xQ ⟨x,hx⟩⟩)
  let W₀ := ⋃i∈F,W i
  refine ⟨W₀,F.finite_toSet.biUnion (fun i _ => hW i),?_⟩
  intro t ht htW y hy hyt
  have hyC : y∈C := by
    obtain ⟨z,hz,hzy⟩ := hyt
    exact ⟨hy.1,(z,t),⟨hz,ht⟩,hzy⟩
  obtain ⟨i,hi,hyO⟩ := mem_iUnion₂.mp (hF hyC)
  exact mD i t (hJI ht) y ⟨hyO,hy.1⟩ hy.2 hyt
    (fun htWi => htW (mem_iUnion₂.mpr ⟨i,hi,htWi⟩))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => J ×ˢ I
local notation "Wide" => Set.prod (Icc (-1 : ℝ) 2) (Icc (-1 : ℝ) 1)
local notation "WideRim" => Set.union (Set.prod ({-1,2} : Set ℝ) (Icc (-1 : ℝ) 1))
  (Set.prod (Icc (-1 : ℝ) 2) ({-1,1} : Set ℝ))
theorem qR3
    {X E ι : Type*} [Qb X]
    [Qg E] [Ql ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {A B a b : Set E} (hA : c8 P2 A a) (hB : c8 P2 B b)
    {f g : E → X} (hf : e5 e f A) (hg : e5 e g B)
    (hag : ∀ x ∈ A ∩ B,f x = g x) :
    ∃ h : E → X,e5 e h (A ∪ B) ∧ EqOn h f A ∧ EqOn h g B := by
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hA
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hB
  obtain ⟨h,hh,hf',hg'⟩ := _root_.dO.bJ8 he K L hK hL
    (hKs.symm ▸ hf) (hLs.symm ▸ hg)
    (fun x hx hy => hag x ⟨hKs.subset hx,hLs.subset hy⟩)
  exact ⟨h,by simpa only [hKs,hLs] using hh,hKs ▸ hf',hLs ▸ hg'⟩
theorem aaDS
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {a : P2 → X} {k : P2 × ℝ → X}
    (ha : e5 e a Rect) (hai : InjOn a Rect)
    (hk : e5 e k (Rect ×ˢ J)) (hki : InjOn k (Rect ×ˢ J))
    (hk0 : ∀ t ∈ I,k ((0,t),0) = a (0,t))
    (hk1 : ∀ t ∈ I,k ((1,t),0) = a (1,t))
    (htrace : ∀ z ∈ Rect ×ˢ J,k z ∈ a '' Rect → z.2 = 0) :
    ∃ f : P2 → X,e5 e f Wide ∧ InjOn f Wide ∧
      (∀ z ∈ Icc (-1 : ℝ) 0 ×ˢ I,f z = k ((0,z.2),-z.1)) ∧
      (∀ z ∈ Rect,f z = a z) ∧
      ∀ z ∈ Icc (1 : ℝ) 2 ×ˢ I,f z = k ((1,z.2),z.1-1) := by
  let Left : Set P2 := Icc (-1 : ℝ) 0 ×ˢ I
  let Right : Set P2 := Icc (1 : ℝ) 2 ×ˢ I
  let iOs : Set P2 := Icc (-1 : ℝ) 1 ×ˢ I
  let AL : P2 →ᴬ[ℝ] (P2 × ℝ) :=
    ((ContinuousAffineMap.const ℝ P2 0).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)
  let AR : P2 →ᴬ[ℝ] (P2 × ℝ) :=
    ((ContinuousAffineMap.const ℝ P2 1).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ P2 1)
  have hAL (z : P2) : AL z = ((0,z.2),-z.1) := rfl
  have hAR (z : P2) : AR z = ((1,z.2),z.1-1) := rfl
  have iOt : MapsTo AL Left (Rect ×ˢ J) := by
    rintro z ⟨hz,ht⟩
    exact ⟨⟨by norm_num [hAL],ht⟩,⟨by change 0 ≤ -z.1; linarith [hz.2],
      by change -z.1 ≤ 1; linarith [hz.1]⟩⟩
  have iOu : MapsTo AR Right (Rect ×ˢ J) := by
    rintro z ⟨hz,ht⟩
    exact ⟨⟨by norm_num [hAR],ht⟩,⟨by change 0 ≤ z.1-1; linarith [hz.1],
      by change z.1-1 ≤ 1; linarith [hz.2]⟩⟩
  have afm (l u : ℝ) (hlu : l < u) :=
    (aa2 hlu).prod (aa2 (by norm_num : (-1 : ℝ) < 1))
  have hcomp (B b : Set P2) (hB : c8 P2 B b)
      (A : P2 →ᴬ[ℝ] (P2 × ℝ)) (hmap : MapsTo A B (Rect ×ˢ J)) :
      e5 e (k ∘ A) B := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hB
    rw [←hKs]
    exact hk.afH K hK
      ((K.wY A).afb hK)
      (fun z hz => hmap (hKs.subset hz))
  have hleft := hcomp _ _ (afm (-1) 0 (by norm_num)) AL iOt
  have hright := hcomp _ _ (afm 1 2 (by norm_num)) AR iOu
  have hLM : Left ∪ Rect = iOs := by
    ext z
    simp only [Left,iOs,mem_union,mem_prod,mem_Icc]
    constructor
    · rintro (⟨hz,ht⟩ | ⟨hz,ht⟩) <;> exact ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,ht⟩
    · rintro ⟨hz,ht⟩
      by_cases h : z.1 ≤ 0
      · exact Or.inl ⟨⟨hz.1,h⟩,ht⟩
      · exact Or.inr ⟨⟨by linarith,hz.2⟩,ht⟩
  obtain ⟨g,hg,hgL,hgM⟩ := qR3 he
    (afm (-1) 0 (by norm_num)) (afm 0 1 (by norm_num)) hleft ha (by
      intro z hz
      have hz0 : z.1 = 0 := by linarith [hz.1.1.2,hz.2.1.1]
      change k (AL z) = a z
      rw [hAL,hz0,neg_zero]
      exact (hk0 z.2 hz.1.2).trans (congrArg a (Prod.ext hz0.symm rfl)))
  have hgML : e5 e g iOs := hLM ▸ hg
  have oL : iOs ∪ Right = Wide := by
    ext z
    simp only [iOs,Right,mem_union,mem_prod,mem_Icc]
    constructor
    · rintro (⟨hz,ht⟩ | ⟨hz,ht⟩) <;> exact ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,ht⟩
    · rintro ⟨hz,ht⟩
      by_cases h : z.1 ≤ 1
      · exact Or.inl ⟨⟨hz.1,h⟩,ht⟩
      · exact Or.inr ⟨⟨by linarith,hz.2⟩,ht⟩
  obtain ⟨f,hf,qR4,hfR⟩ := qR3 he
    (afm (-1) 1 (by norm_num)) (afm 1 2 (by norm_num)) hgML hright (by
      intro z hz
      have hz1 : z.1 = 1 := by linarith [hz.1.1.2,hz.2.1.1]
      rw [hgM ⟨by rw [hz1]; norm_num,hz.1.2⟩]
      change a z = k (AR z)
      rw [hAR,hz1,sub_self]
      exact (congrArg a (show z = (1,z.2) from Prod.ext hz1 rfl)).trans (hk1 z.2 hz.1.2).symm)
  have hfL (z : P2) (hz : z ∈ Left) : f z = k (AL z) :=
    (qR4 (hLM.subset (Or.inl hz))).trans (hgL hz)
  have hfM (z : P2) (hz : z ∈ Rect) : f z = a z :=
    (qR4 (hLM.subset (Or.inr hz))).trans (hgM hz)
  have ftF (z : P2) (hz : z ∈ Right) : f z = k (AR z) := hfR hz
  have hALi : Function.Injective AL := by
    intro z w h
    have h1 := congrArg Prod.snd h
    have h2 := congrArg (fun p : P2 × ℝ => p.1.2) h
    exact Prod.ext (neg_injective h1) h2
  have hARi : Function.Injective AR := by
    intro z w h
    have h1 := congrArg Prod.snd h
    have h2 := congrArg (fun p : P2 × ℝ => p.1.2) h
    change z.1-1 = w.1-1 at h1
    exact Prod.ext (by linarith) h2
  have jR3 (z w : P2) (hz : z ∈ Left) (hw : w ∈ Rect) (h : f z = f w) : z = w := by
    have hkw : k (AL z) = a w := (hfL z hz).symm.trans (h.trans (hfM w hw))
    have hz0 : z.1 = 0 := neg_eq_zero.mp (htrace _ (iOt hz) ⟨w,hw,hkw.symm⟩)
    have hzw : a (0,z.2) = a w := by simpa only [hAL,hz0,neg_zero,hk0 z.2 hz.2] using hkw
    have h : (0,z.2) = w := @hai (0,z.2) ⟨by norm_num,hz.2⟩ w hw hzw
    exact (show z = (0,z.2) from Prod.ext hz0 rfl).trans h
  have qR5 (z w : P2) (hz : z ∈ Right) (hw : w ∈ Rect) (h : f z = f w) : z = w := by
    have hkw : k (AR z) = a w := (ftF z hz).symm.trans (h.trans (hfM w hw))
    have hz1 : z.1 = 1 := sub_eq_zero.mp (htrace _ (iOu hz) ⟨w,hw,hkw.symm⟩)
    have hzw : a (1,z.2) = a w := by simpa only [hAR,hz1,sub_self,hk1 z.2 hz.2] using hkw
    have h : (1,z.2) = w := @hai (1,z.2) ⟨by norm_num,hz.2⟩ w hw hzw
    exact (show z = (1,z.2) from Prod.ext hz1 rfl).trans h
  have aDB (z w : P2) (hz : z ∈ Left) (hw : w ∈ Right) : f z ≠ f w := by
    intro h
    have jU := hki (iOt hz) (iOu hw) ((hfL z hz).symm.trans (h.trans (ftF w hw)))
    have hbad := congrArg (fun p : P2 × ℝ => p.1.1) jU
    norm_num [hAL,hAR] at hbad
  refine ⟨f,oL ▸ hf,?_,hfL,hfM,ftF⟩
  intro z hz w hw h
  have aqU (y : P2) (hy : y ∈ Wide) : y ∈ Left ∨ y ∈ Rect ∨ y ∈ Right := by
    rcases oL.symm.subset hy with hm | hr
    · rcases hLM.symm.subset hm with hl | hm
      · exact Or.inl hl
      · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hr)
  rcases aqU z hz with hz | hz | hz <;> rcases aqU w hw with hw | hw | hw
  · exact hALi (hki (iOt hz) (iOt hw) ((hfL z hz).symm.trans (h.trans (hfL w hw))))
  · exact jR3 z w hz hw h
  · exact False.elim (aDB z w hz hw h)
  · exact (jR3 w z hw hz h.symm).symm
  · exact hai hz hw ((hfM z hz).symm.trans (h.trans (hfM w hw)))
  · exact (qR5 w z hw hz h.symm).symm
  · exact False.elim (aDB w z hw hz h.symm)
  · exact qR5 z w hz hw h
  · exact hARi (hki (iOu hz) (iOu hw) ((ftF z hz).symm.trans (h.trans (ftF w hw))))
theorem aaDW
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {a : P2 → X} {k : P2 × ℝ → X} {E F : Set X}
    (ha : e5 e a Rect) (hai : InjOn a Rect)
    (hk : e5 e k (Rect ×ˢ J)) (hki : InjOn k (Rect ×ˢ J))
    (hk0 : ∀ t ∈ I,k ((0,t),0) = a (0,t))
    (hk1 : ∀ t ∈ I,k ((1,t),0) = a (1,t))
    (haE : a '' Rect ⊆ E)
    (hkE : ∀ z ∈ Rect ×ˢ J,k z ∈ E → z.2 = 0)
    (haF : ∀ z ∈ Rect,a z ∈ F ↔ z.1 = 0 ∨ z.1 = 1)
    (hkF : ∀ z ∈ Rect ×ˢ J,k z ∈ F ↔ z.2 = 0) :
    c8 P2 Wide WideRim ∧
    ∃ f : P2 → X,e5 e f Wide ∧ InjOn f Wide ∧
      EqOn f a Rect ∧
      f '' Wide = a '' Rect ∪ k '' ((({0,1} : Set ℝ) ×ˢ I) ×ˢ J) ∧
      (∀ z ∈ Wide,f z ∈ F ↔ z.1 = 0 ∨ z.1 = 1) ∧
      f '' Wide ∩ F = a '' (({0,1} : Set ℝ) ×ˢ I) ∧
      f '' WideRim ∩ F = a '' (({0,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ)) := by
  have hpair : c8 P2 Wide WideRim :=
    (aa2 (by norm_num : (-1 : ℝ) < 2)).prod
      (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨f,hf,hfi,hfL,hfM,hfR⟩ := aaDS he ha hai hk hki hk0 hk1
    (fun z hz hza => hkE z hz (haE hza))
  have hRW : Rect ⊆ Wide := fun z hz => ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have bkx (z : P2) (hz : z ∈ Wide) : f z ∈ F ↔ z.1 = 0 ∨ z.1 = 1 := by
    by_cases h0 : z.1 ≤ 0
    · rw [hfL z ⟨⟨hz.1.1,h0⟩,hz.2⟩,hkF _ ⟨⟨by norm_num,hz.2⟩,
        ⟨by linarith,by linarith [hz.1.1]⟩⟩]
      change -z.1=0 ↔ z.1=0 ∨ z.1=1
      constructor
      · intro h; exact Or.inl (neg_eq_zero.mp h)
      · rintro (h | h) <;> linarith
    by_cases h1 : z.1 ≤ 1
    · have hzR : z ∈ Rect := ⟨⟨by linarith,h1⟩,hz.2⟩
      rw [hfM z hzR,haF z hzR]
    · rw [hfR z ⟨⟨by linarith,hz.1.2⟩,hz.2⟩,hkF _ ⟨⟨by norm_num,hz.2⟩,
        ⟨by linarith,by linarith [hz.1.2]⟩⟩]
      change z.1-1=0 ↔ z.1=0 ∨ z.1=1
      constructor
      · intro h; exact Or.inr (sub_eq_zero.mp h)
      · rintro (h | h) <;> linarith
  have qR6 {z : P2} (hz : z ∈ ({0,1} : Set ℝ) ×ˢ I) : z ∈ Rect := by
    refine ⟨?_,hz.2⟩
    rcases hz.1 with h | h
    · rw [h]; norm_num
    · rw [mem_singleton_iff.mp h]; norm_num
  have qR7 {z : P2} (hz : z ∈ Wide) (h : z.1=0 ∨ z.1=1) : z ∈ Rect := by
    rcases h with h | h <;> exact ⟨by rw [h]; norm_num,hz.2⟩
  refine ⟨hpair,f,hf,hfi,hfM,?_,bkx,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      by_cases h0 : z.1 ≤ 0
      · rw [hfL z ⟨⟨hz.1.1,h0⟩,hz.2⟩]
        exact Or.inr ⟨((0,z.2),-z.1),⟨⟨by simp,hz.2⟩,by constructor <;> linarith [hz.1.1]⟩,rfl⟩
      by_cases h1 : z.1 ≤ 1
      · have hzR : z ∈ Rect := ⟨⟨by linarith,h1⟩,hz.2⟩
        rw [hfM z hzR]
        exact Or.inl ⟨z,hzR,rfl⟩
      · rw [hfR z ⟨⟨by linarith,hz.1.2⟩,hz.2⟩]
        exact Or.inr ⟨((1,z.2),z.1-1),⟨⟨by simp,hz.2⟩,by constructor <;> linarith [hz.1.2]⟩,rfl⟩
    · rintro x (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · exact ⟨z,hRW hz,hfM z hz⟩
      · rcases hz.1.1 with h | h
        · refine ⟨(-z.2,z.1.2),⟨⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩,hz.1.2⟩,?_⟩
          rw [hfL (-z.2,z.1.2) ⟨⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩,hz.1.2⟩]
          simp only [neg_neg]
          exact congrArg k (Prod.ext (Prod.ext h.symm rfl) rfl)
        · have h1 := mem_singleton_iff.mp h
          refine ⟨(1+z.2,z.1.2),⟨⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩,hz.1.2⟩,?_⟩
          rw [hfR (1+z.2,z.1.2) ⟨⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩,hz.1.2⟩]
          exact congrArg k (Prod.ext (Prod.ext h1.symm rfl) (by ring))
  · apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hxF⟩
      have d5Z := (bkx z hz).mp hxF
      refine ⟨z,⟨?_,hz.2⟩,(hfM z (qR7 hz d5Z)).symm⟩
      exact d5Z.elim (fun h => Or.inl h) (fun h => Or.inr (mem_singleton_iff.mpr h))
    · rintro x ⟨z,hz,rfl⟩
      have hzR := qR6 hz
      refine ⟨⟨z,hRW hzR,hfM z hzR⟩,(haF z hzR).mpr ?_⟩
      exact hz.1.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mp h))
  · apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hxF⟩
      have hzW := hpair.1 hz
      have d5Z := (bkx z hzW).mp hxF
      have hzt : z.2 ∈ ({-1,1} : Set ℝ) := by
        rcases hz with hz | hz
        · rcases hz.1 with h | h
          · rcases d5Z with h' | h' <;> linarith
          · have h2 := mem_singleton_iff.mp h
            rcases d5Z with h' | h' <;> linarith
        · exact hz.2
      refine ⟨z,⟨?_,hzt⟩,(hfM z (qR7 hzW d5Z)).symm⟩
      exact d5Z.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mpr h))
    · rintro x ⟨z,hz,rfl⟩
      have hzt : z.2 ∈ I := by
        rcases hz.2 with h | h
        · rw [h]; norm_num
        · rw [mem_singleton_iff.mp h]; norm_num
      have hzR := qR6 ⟨hz.1,hzt⟩
      refine ⟨⟨z,Or.inr ⟨(hRW hzR).1,hz.2⟩,hfM z hzR⟩,(haF z hzR).mpr ?_⟩
      exact hz.1.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mp h))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem oG.qUb
    {X F ι : Type*} [Qb X] [T2Space X]
    [Qg F] [Ql ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (hpS : p '' d ⊆ S) (hout : (S \ p '' d).Nonempty) :
    S \ (p '' d \ p '' q) = closure (S \ p '' d) := by
  obtain ⟨k,r,hk,_,hg,hgi,himage,lW⟩ := s.mKr he hd p hp hpi hpS hout
  have z8 : s.map '' (k \ r) = S \ p '' d := by
    rw [hgi.image_sdiff_subset hk.1,himage,lW]
    ext x
    have hq : x ∈ p '' q → x ∈ p '' d := fun h => image_mono hd.1 h
    simp only [mem_sdiff]
    tauto
  have hclosed : IsClosed (s.map '' k) := (hk.isCompact.image_of_continuousOn hg.continuousOn).isClosed
  have hdense : s.map '' k ⊆ closure (s.map '' (k \ r)) := by
    have hc : Qk s.map (closure (k \ r)) := hk.closure_sdiff.symm ▸ hg.continuousOn
    simpa only [hk.closure_sdiff] using hc.image_closure
  rw [←himage,←z8]
  exact Subset.antisymm hdense (closure_minimal (image_mono sdiff_subset) hclosed)
theorem oG.aaEz
    {X F ι : Type*} [Qb X] [T2Space X]
    [Qg F] [Ql ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {S Q T : Set X}
    (s : oG e S) (u : adW e Q T)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : Q ∩ S = p '' d) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty) :
    (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)) =
      closure (S \ Q) ∪ closure (T \ S) := by
  obtain ⟨t⟩ := u.dYb
  rw [s.qUb he hd p hp hpi
    (kS.symm.subset.trans inter_subset_right) bYQ,
    t.qUb he hd p hp hpi hdT bpp]
  have hS : S \ p '' d = S \ Q := by
    rw [←kS]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  have hT : T \ p '' d = T \ S := by
    rw [←kS]
    ext x
    have hQ : x ∈ T → x ∈ Q := fun h => u.aoY h
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  rw [hS,hT]
theorem aaEy
    {X : Type*} [Qb X]
    (H : Qa X C3) {S Q : Set X}
    (hS : ∀ y ∈ H.source,y ∈ S ↔ (H y).1.1 = 0)
    (hQ : ∀ y ∈ H.source,y ∈ Q ↔ (H y).1.1 ≤ 0 ∧ (H y).1.2 ≤ 0) :
    ∀ y ∈ H.source,y ∈ closure (S \ Q) ∪ closure (frontier Q \ S) ↔
      ((H y).1.1 = 0 ∧ 0 ≤ (H y).1.2) ∨
      ((H y).1.2 = 0 ∧ (H y).1.1 ≤ 0) := by
  let Plane : Set C3 := (({0} : Set ℝ) ×ˢ univ) ×ˢ univ
  let ftX : Set C3 := (Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)) ×ˢ univ
  have hs : H.IsImage S Plane := by
    intro y hy
    simpa only [Plane,mem_prod,mem_singleton_iff,mem_univ,and_true] using (hS y hy).symm
  have hq : H.IsImage Q ftX := by
    intro y hy
    simpa only [ftX,mem_prod,mem_Iic,mem_univ,and_true] using (hQ y hy).symm
  have n90 : Plane \ ftX = (({0} : Set ℝ) ×ˢ Ioi 0) ×ˢ univ := by
    ext z
    simp only [Plane,ftX,mem_sdiff,mem_prod,mem_singleton_iff,mem_univ,and_true,mem_Iic,mem_Ioi]
    constructor
    · intro h
      exact ⟨h.1,lt_of_not_ge (fun hz => h.2 ⟨by rw [h.1],hz⟩)⟩
    · exact fun h => ⟨h.1,fun hn => (not_le_of_gt h.2) hn.2⟩
  have aaJv : frontier ftX \ Plane = (Iio (0 : ℝ) ×ˢ ({0} : Set ℝ)) ×ˢ univ := by
    dsimp only [ftX]
    rw [frontier_prod_univ_eq,frontier_prod_eq,frontier_Iic,closure_Iic]
    ext z
    simp only [Plane,mem_sdiff,mem_prod,mem_singleton_iff,mem_univ,and_true,mem_union,mem_Iic,mem_Iio]
    constructor
    · rintro ⟨h,hn⟩
      rcases h with h | h
      · exact ⟨lt_of_le_of_ne h.1 hn,h.2⟩
      · exact False.elim (hn h.1)
    · exact fun h => ⟨Or.inl ⟨h.1.le,h.2⟩,h.1.ne⟩
  have hc1 : closure (Plane \ ftX) = (({0} : Set ℝ) ×ˢ Ici 0) ×ˢ univ := by
    rw [n90,closure_prod_eq,closure_prod_eq,closure_singleton,closure_Ioi,closure_univ]
  have hc2 : closure (frontier ftX \ Plane) = (Iic (0 : ℝ) ×ˢ ({0} : Set ℝ)) ×ˢ univ := by
    rw [aaJv,closure_prod_eq,closure_prod_eq,closure_Iio,closure_singleton,closure_univ]
  have hh := (hs.diff hq).closure.union (hq.frontier.diff hs).closure
  intro y hy
  have h := (hh.apply_mem_iff hy).symm
  rw [hc1,hc2] at h
  simpa only [mem_union,mem_prod,mem_singleton_iff,mem_Iic,mem_Ici,mem_univ,and_true,true_and,and_comm] using h
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.aaHq
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q T S F A r : Set X}
    (u : adW e Q T) (hAT : A ⊆ T)
    (mD : ∀ x ∈ S ∩ F,
      ∃ H : Qa X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i,(e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0) :
    ∀ x ∈ ((S \ (A \ r)) ∪ (T \ (A \ r))) ∩ F, x ∉ Q →
      ∃ H : Qa X V3,
        x ∈ H.source ∧ H x = 0 ∧ H.source ⊆ Qᶜ ∧
        (∀ i,(e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source,y ∈ (S \ (A \ r)) ∪ (T \ (A \ r)) ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0 := by
  have hlocal (y : X) (hy : y ∉ Q) :
      y ∈ (S \ (A \ r)) ∪ (T \ (A \ r)) ↔ y ∈ S := by
    constructor
    · rintro (h | h)
      · exact h.1
      · exact (hy (u.aoY h.1)).elim
    · exact fun h => Or.inl ⟨h,fun hn => hy (u.aoY (hAT hn.1))⟩
  intro x hx hxQ
  obtain ⟨H,hxH,hHx,hHe,hHS,hHF⟩ := mD x ⟨(hlocal x hxQ).mp hx.1,hx.2⟩
  let P := H.restrOpen Qᶜ u.isCompact.isClosed.isOpen_compl
  refine ⟨P,⟨hxH,hxQ⟩,hHx,fun y hy => hy.2,?_,?_,?_⟩
  · intro i
    exact (e i).blG H (hHe i) u.isCompact.isClosed.isOpen_compl
  · intro y hy
    exact (hlocal y hy.2).trans (hHS y hy.1)
  · intro y hy
    exact hHF y hy.1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Box" => Set.prod Square (Icc (-1 : ℝ) 1)
local notation "Minus" => Set.prod Square (Icc (-1 : ℝ) 0)
local notation "Plus" => Set.prod Square (Icc (0 : ℝ) 1)
local notation "Base" => Set.prod Square ({0} : Set ℝ)
theorem adW.aaHx
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q T S F A r : Set X}
    (b : adW e Q T) (aNE : IsClosed S) (hAS : A ⊆ S)
    (H : Qa X V3)
    (hH : ∀ i,(e i).symm.trans H ∈ jz V3)
    (L : V3 ≃L[ℝ] C3) {x : X} (hx : x ∈ H.source) (hHx : H x = 0)
    (hxS : x ∉ S)
    (hQ : ∀ y ∈ H.source,y ∈ Q ↔ (L (H y)).1.1 ≤ 0)
    (hF : ∀ y ∈ H.source,y ∈ F ↔ (L (H y)).2 = 0) :
    ∃ P : Qa X V3,
      x ∈ P.source ∧ P x = 0 ∧ P.source ⊆ Sᶜ ∧
      (∀ i,(e i).symm.trans P ∈ jz V3) ∧
      (∀ y ∈ P.source,y ∈ (S \ (A \ r)) ∪ (T \ (A \ r)) ↔ P y 1 = 0) ∧
      ∀ y ∈ P.source,y ∈ F ↔ P y 0 = 0 := by
  let H0 := H.trans L.toHomeomorph.toOpenPartialHomeomorph
  have qTu : H0.source = H.source := by
    change H.source ∩ H ⁻¹' univ = H.source
    rw [preimage_univ,inter_univ]
  have hQi : H0.IsImage Q ((Iic (0 : ℝ) ×ˢ univ) ×ˢ univ) := by
    intro y hy
    change ((L (H y)).1.1 ∈ Iic 0 ∧ (L (H y)).1.2 ∈ univ) ∧ (L (H y)).2 ∈ univ ↔ y ∈ Q
    simpa only [mem_prod,mem_Iic,mem_univ,and_true] using (hQ y (qTu.subset hy)).symm
  have hT (y : X) (hy : y ∈ H.source) : y ∈ T ↔ (L (H y)).1.1 = 0 := by
    have h := (hQi.frontier.apply_mem_iff (qTu.symm.subset hy)).symm
    rw [b.frontier_eq,frontier_prod_univ_eq,frontier_prod_univ_eq,frontier_Iic] at h
    change y ∈ T ↔ ((L (H y)).1.1 ∈ ({0} : Set ℝ) ∧ (L (H y)).1.2 ∈ univ) ∧ (L (H y)).2 ∈ univ at h
    simpa only [mem_prod,mem_singleton_iff,mem_univ,and_true] using h
  let N : C3 ≃ₗ[ℝ] V3 := {
    toFun := fun z => ![z.2,z.1.1,z.1.2]
    invFun := fun z => ((z 1,z 2),z 0)
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl
    left_inv := by intro z; rfl
    right_inv := by intro z; ext i; fin_cases i <;> rfl }
  let M := L.trans N.toContinuousLinearEquiv
  let H1 := H.restrOpen Sᶜ aNE.isOpen_compl
  let P := H1.trans M.toHomeomorph.toOpenPartialHomeomorph
  have hPs : P.source = H.source ∩ Sᶜ := by
    change (H.source ∩ Sᶜ) ∩ H ⁻¹' univ = H.source ∩ Sᶜ
    rw [preimage_univ,inter_univ]
  have hM : M.toHomeomorph.toOpenPartialHomeomorph ∈ jz V3 :=
    ⟨adV M.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ,
      adV M.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ⟩
  refine ⟨P,hPs.symm.subset ⟨hx,hxS⟩,?_,fun y hy => (hPs.subset hy).2,?_,?_,?_⟩
  · change M (H x) = 0
    rw [hHx,map_zero]
  · intro i
    have hc := (e i).blG H (hH i) aNE.isOpen_compl
    simpa only [P,←OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans hc hM
  · intro y hy
    have hy' := hPs.subset hy
    have hlocal : y ∈ (S \ (A \ r)) ∪ (T \ (A \ r)) ↔ y ∈ T := by
      constructor
      · rintro (h | h)
        · exact (hy'.2 h.1).elim
        · exact h.1
      · exact fun h => Or.inr ⟨h,fun hn => hy'.2 (hAS hn.1)⟩
    exact hlocal.trans (hT y hy'.1)
  · intro y hy
    exact hF y (hPs.subset hy).1
theorem adW.aaDO
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q T S F A r E : Set X}
    (b : adW e Q T) (aNE : IsClosed S) (hAS : A ⊆ S)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {u v : C3 → X}
    (hu : e5 e u Minus) (hui : InjOn u Minus)
    (hv : e5 e v Plus) (hvi : InjOn v Plus)
    (huE : u '' Minus ⊆ E) (hvE : ∀ z ∈ Plus,v z ∈ E ↔ z.2 = 0)
    (huv : EqOn u v Base) (L : V3 ≃L[ℝ] C3) (hxS : u 0 ∉ S)
    (c4J : ∀ z ∈ Minus,(u z ∈ Q ↔ z.1.1 ≤ 0) ∧ (u z ∈ F ↔ z.2 = 0))
    (cVk : ∀ z ∈ Plus,(v z ∈ Q ↔ z.1.1 ≤ 0) ∧ (v z ∈ F ↔ z.2 = 0)) :
    ∃ P : Qa X V3,
      u 0 ∈ P.source ∧ P (u 0) = 0 ∧ P.source ⊆ Sᶜ ∧
      (∀ i,(e i).symm.trans P ∈ jz V3) ∧
      (∀ y ∈ P.source,y ∈ (S \ (A \ r)) ∪ (T \ (A \ r)) ↔ P y 1 = 0) ∧
      ∀ y ∈ P.source,y ∈ F ↔ P y 0 = 0 := by
  obtain ⟨f,H,_,_,hfu,hfv,hHs,_,_,hHf,hxH,hHx,hH⟩ :=
    aaC4 he hu hui hv hvi huE hvE huv L
  have hmarks (z : C3) (hz : z ∈ Box) :
      (f z ∈ Q ↔ z.1.1 ≤ 0) ∧ (f z ∈ F ↔ z.2 = 0) := by
    by_cases ht : z.2 ≤ 0
    · have hzM : z ∈ Minus := ⟨hz.1,⟨hz.2.1,ht⟩⟩
      rw [hfu hzM]
      exact c4J z hzM
    · have hzP : z ∈ Plus := ⟨hz.1,⟨(lt_of_not_ge ht).le,hz.2.2⟩⟩
      rw [hfv hzP]
      exact cVk z hzP
  have ae5 (y : X) (hy : y ∈ H.source) :
      (y ∈ Q ↔ (L (H y)).1.1 ≤ 0) ∧ (y ∈ F ↔ (L (H y)).2 = 0) := by
    obtain ⟨z,hz,rfl⟩ := hHs.subset hy
    rw [hHf z hz,L.apply_symm_apply]
    exact hmarks z (interior_subset hz)
  exact b.aaHx aNE hAS H hH L hxH hHx hxS
    (fun y hy => (ae5 y hy).1) (fun y hy => (ae5 y hy).2)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Base" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aatq
    {X E ι : Type*} [MetricSpace X]
    [Qg E] [Ql ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R U S V : Set X}
    (s : oG e S) (hR : Qc R) (he : j3 e R)
    (W : U ≃ₜ (Base ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (Base ×ˢ I))
    (aBp : ∀ z : (Base ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X))
    (b : Bool) (hSU : S ⊆ U) (hUR : U ⊆ interior R)
    (hmark : ∀ x : U, (x : X) ∈ S ↔
      (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0)
    (hV : IsOpen V) (hSV : S ⊆ V)
    (hno : ank e f (R \ interior U))
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ∃ (c : V3 × ℝ → X) (ε : ℝ),
      e5 e c (Sphere ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn c (Sphere ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Sphere, c (x,0) = s.map x) ∧
      0 < ε ∧ ε ≤ 1 / 24 ∧
      MapsTo c (Sphere ×ˢ Icc (-ε) ε) (V ∩ interior R) ∧
      (∀ η : ℝ, 0 < η → η ≤ ε → IsOpen (c '' (Sphere ×ˢ Ioo (-η) η))) ∧
      ank e f (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
      ∃ (D : Bool → Set X) (_sD : ∀ i, oG e (D i))
        (H : (Sphere × unitInterval) ≃ₜ closure (c '' (Sphere ×ˢ Ioo (-ε) ε))),
        Qc (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
        j3 e (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
        Pairwise (fun i j => Disjoint (D i) (D j)) ∧
        (∀ i, D i ⊆ closure (c '' (Sphere ×ˢ Ioo (-ε) ε))) ∧
        frontier (c '' (Sphere ×ˢ Ioo (-ε) ε)) = D false ∪ D true ∧
        frontier (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) = frontier R ∪ ⋃ i, D i ∧
        closure (c '' (Sphere ×ˢ Ioo (-ε) ε)) ⊆ interior R ∧
        (∀ z, (H z : X) ∈ c '' (Sphere ×ˢ Ioo (-ε) ε) ↔
          (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ z, (H z : X) ∈ S ↔ (z.2 : ℝ) = 1 / 2) ∧
        S ⊆ closure (c '' (Sphere ×ˢ Ioo (-ε) ε)) := by
  obtain ⟨hUc,T,sT,a6F,hST⟩ :=
    aasU W σ hσ aBp b hSU hmark
  have c4z := mDh W σ hσ aBp he.compatible he.cover
  exact s.aatG sT hR he c4z hUc hUR
    a6F hST hV hSV hno L g hf hg hgi hreal
end PoincareMT.aY
end
section
universe u
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aaRS
    {E : Type u} {E' X ι κ ν : Type*} [Qg E] [Ql ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    [Qg E'] [Ql ℝ E'] [FiniteDimensional ℝ E']
    [Qb X] [T2Space X] [Finite κ] [Finite ν]
    {e : ι → Qa X V3} {R Q₀ : Set X} {f : X → E'}
    (hno : ank e f Q₀)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
    (B₀ : ν → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (cW : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f (g '' K.space))
    (O : κ → Set X) (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (aoW : Q₀ = R \ ⋃ i, O i)
    (hO : ∀ i, IsOpen (O i)) (hOR : ∀ i, closure (O i) ⊆ R)
    (blM : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hSC : ∀ i, S i ⊆ closure (O i))
    (amu : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (bkS : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hTR : g '' convexHull ℝ (t : Set E) ⊆ R)
    (hzero : b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) = 0) :
    ∃ γ : Type u, Finite γ ∧ ∃ cut rim : γ → Set E,
      (∀ j, c8 (ℝ × ℝ) (cut j) (rim j)) ∧
      (∀ j, cut j ⊆ convexHull ℝ (t : Set E)) ∧
      (∀ j, cut j ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim j) ∧
      Pairwise (fun j k => Disjoint (cut j) (cut k)) ∧
      g '' (⋃ j, cut j) = (⋃ i, S i) ∩ (g '' convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨HB,c,hc,hci,hc0,_,hopen,j6,hSQ⟩ :=
    aaoc S O (fun i => (sS i).isCompact) W
      aoW hO hOR blM hSC amu bkS
  obtain ⟨γ,hγ,C,hC,bgc,btb,aj9⟩ :=
    aaRA he K hK g hg hgi Q A hmap hA
      S sS hS hdis kO alO arx ht ht4 hzero
  let : Finite γ := hγ
  let P := fun j => g '' (C j).space
  have hCK (j) : (C j).space ⊆ K.space := (hC j).2.2.trans (K.convexHull_subset_space ht)
  have a98 (j) : IsClosed (P j) :=
    (((C j).adC (hC j).1).image_of_continuousOn
      (hg.continuousOn.mono (hCK j))).isClosed
  have bUU (j) : IsConnected (P j) := (hC j).2.1.image g (hg.continuousOn.mono (hCK j))
  have aLv : Pairwise fun j k => Disjoint (P j) (P k) := by
    intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact disjoint_left.mp (bgc hjk) hx (hgi (hCK k hy) (hCK j hx) hyx ▸ hy)
  have a38 : (⋃ j, P j) = (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i) := by
    dsimp only [P]
    rw [←image_iUnion,btb,image_inter_preimage]
  have hall (j) : c8 (ℝ × ℝ) (C j).space
      ((C j).space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
    apply aj9 j
    obtain ⟨x,hx⟩ := (bUU j).nonempty
    have hxS := a38.subset (mem_iUnion.mpr ⟨j,hx⟩)
    have hcc := kf5 P a98 bUU aLv a38 j hx
    have nZ := hno.aavC he K hK g hg hgi S sS hS hdis
      hQ₀ aVX B₀ sB₀ a3r cW hf hfi hSQ S HB c (fun _ => 1)
      (fun _ => ⟨zero_lt_one,le_rfl⟩) hc hci hc0 hopen j6 ht ht4
      (disjoint_left.mpr (fun _ hxT hxR => hxR.2 (interior_mono hTR hxT))) hxS
    rw [hcc,not_disjoint_iff_nonempty_inter] at nZ
    obtain ⟨y,hyC,hyF⟩ := nZ
    obtain ⟨z,hz,hzy⟩ := hyC
    obtain ⟨w,hw,hwy⟩ := hyF
    have hFK : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ⊆ K.space :=
      (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans
        (K.convexHull_subset_space ht)
    exact ⟨z,hz,hgi (hFK hw) (hCK j hz) (hwy.trans hzy.symm) ▸ hw⟩
  refine ⟨γ,hγ,(fun j => (C j).space),
    (fun j => (C j).space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))),hall,
    (fun j => (hC j).2.2),(fun _ => rfl),bgc,?_⟩
  rw [btb,image_inter_preimage,inter_comm]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaUq
    {E X ι : Type*} [Qg E] [Ql ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq ι]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {g : E → X} {S : Set X} {t : Finset E}
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B : Set E} (cut : ι → Set E) (owner : ∀ f, (D f).Arc → ι)
    (ayR : ∀ f j, (D f).arc j ⊆ cut (owner f j))
    (dIy : ∀ f k i, (D f).carrier k ∩ cut i =
      (if owner f ((D f).cap k false) = i then (D f).arc ((D f).cap k false) else ∅) ∪
      (if owner f ((D f).cap k true) = i then (D f).arc ((D f).cap k true) else ∅))
    (hconn : IsPreconnected (⋃ z : avy D B, (D z.1.1).carrier z.1.2))
    (kS : ∀ z w : avy D B, z ≠ w →
      ((D z.1.1).carrier z.1.2 ∩ (D w.1.1).carrier w.1.2).Nonempty →
      ∃ b c, (D z.1.1).side z.1.2 b = (D w.1.1).side w.1.2 c) :
    ∀ z w : avy D B, ∀ i,
      ((D z.1.1).carrier z.1.2 ∩ cut i).Nonempty ↔
        ((D w.1.1).carrier w.1.2 ∩ cut i).Nonempty := by
  classical
  let := K.bwK hK 3
  let M (z : avy D B) := (D z.1.1).carrier z.1.2
  let label (z : avy D B) : Set ι := {i | (M z ∩ cut i).Nonempty}
  have heq := aaUr M
    (fun z => ((D z.1.1).e1Q z.1.2).isCompact.isClosed)
    (fun z => ((D z.1.1).qXU z.1.2).mono sdiff_subset) hconn label
    (by
      intro z w nZ
      by_cases hzw : z = w
      · exact congrArg label hzw
      obtain ⟨b,c,kH⟩ := kS z w hzw nZ
      ext i
      change (M z ∩ cut i).Nonempty ↔ (M w ∩ cut i).Nonempty
      rw [(D z.1.1).mMU cut (owner z.1.1) (ayR z.1.1)
          (dIy z.1.1),
        ←(D z.1.1).mMV cut (owner z.1.1) (ayR z.1.1)
          (dIy z.1.1) z.1.2 b,kH,
        (D w.1.1).mMV cut (owner w.1.1) (ayR w.1.1)
          (dIy w.1.1) w.1.2 c,
        (D w.1.1).mMU cut (owner w.1.1) (ayR w.1.1)
          (dIy w.1.1)])
  intro z w i
  exact Set.ext_iff.mp (heq z w) i
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
variable {E X : Type*} [Qg E] [Ql ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {t : Finset E}
def avy.flag
    {D : ∀ f : ax2 K t, axw K g S f.1.1} {B : Set E}
    (z : avy D B) (b : Bool) : e1S D B :=
  ⟨⟨z.1.1,z.1.2,b⟩,z.2⟩
def e1S.rectangle
    {D : ∀ f : ax2 K t, axw K g S f.1.1} {B : Set E}
    (z : e1S D B) : avy D B :=
  ⟨⟨z.1.1,z.1.2.1⟩,z.2⟩
theorem aaUf
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (hgi : InjOn g K.space) (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 (Fin 3 → ℝ) B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional) :
    (∀ z : avy D B,
      (D z.1.1).carrier z.1.2 ∩
        (⋃ w : {w : avy D B // w ≠ z}, (D w.1.1.1).carrier w.1.1.2) =
      (D z.1.1).side z.1.2 false ∪ (D z.1.1).side z.1.2 true) ∧
    (∀ z w v : avy D B, ∀ x,
      x ∈ (D z.1.1).carrier z.1.2 → x ∈ (D w.1.1).carrier w.1.2 →
      x ∈ (D v.1.1).carrier v.1.2 → z = w ∨ z = v ∨ w = v) := by
  classical
  let M (z : avy D B) := (D z.1.1).carrier z.1.2
  have n8 (z w : avy D B) (hne : z ≠ w)
      (nZ : (M z ∩ M w).Nonempty) : z.1.1 ≠ w.1.1 := by
    rcases z with ⟨⟨f,k⟩,hk⟩
    rcases w with ⟨⟨u,l⟩,hl⟩
    intro hfu
    dsimp only at hfu
    subst u
    have hkl : k ≠ l := fun he => hne (Subtype.ext (by subst l; rfl))
    obtain ⟨x,hx,hx'⟩ := nZ
    exact disjoint_left.mp (kgh K g hgi ht ht4 D
      cut rim j8 hsub lW hdis aar hB hR oL f hk hl hkl) hx hx'
  have kS (z w : avy D B) (hne : z ≠ w)
      (nZ : (M z ∩ M w).Nonempty) :
      ∃ b c, (z.flag b).carrier = (w.flag c).carrier ∧
        M z ∩ M w = (z.flag b).carrier := by
    obtain ⟨b,c,_,hinter,kH⟩ := mMM K g hgi ht ht4 D
      cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
      z.1.1 w.1.1 (n8 z w hne nZ) z.1.2 w.1.2 z.2 w.2 nZ
    exact ⟨b,c,kH,hinter⟩
  have bYS := aaTU hgi ht ht4 D
    hB.isCompact.isClosed hcomp l7
  constructor
  · intro z
    ext x
    constructor
    · rintro ⟨hx,abZ⟩
      obtain ⟨w,hw⟩ := mem_iUnion.mp abZ
      obtain ⟨b,c,_,hc⟩ := kS z w w.2.symm ⟨x,hx,hw⟩
      have hxb := hc.subset ⟨hx,hw⟩
      cases b
      · exact Or.inl hxb
      · exact Or.inr hxb
    · intro hx
      have hex : ∃ b, x ∈ (z.flag b).carrier := by
        rcases hx with hx | hx
        · exact ⟨false,hx⟩
        · exact ⟨true,hx⟩
      obtain ⟨b,hxb⟩ := hex
      obtain ⟨w,hw,_⟩ := bYS (z.flag b)
      have hne : w.rectangle ≠ z := fun he => hw.1 (congrArg (fun v => v.1.1) he)
      refine ⟨(D z.1.1).cVD z.1.2 b hxb,
        mem_iUnion.mpr ⟨⟨w.rectangle,hne⟩,?_⟩⟩
      exact (D w.1.1).cVD w.1.2.1 w.1.2.2 (hw.2.symm.subset hxb)
  · intro z w v x hz hw hv
    by_cases hzw : z = w
    · exact Or.inl hzw
    by_cases hzv : z = v
    · exact Or.inr (Or.inl hzv)
    obtain ⟨b,c,hbc,aaUn⟩ := kS z w hzw ⟨x,hz,hw⟩
    obtain ⟨d,e,hde,aaUo⟩ := kS z v hzv ⟨x,hz,hv⟩
    have hbd : b = d := by
      have hb := aaUn.subset ⟨hz,hw⟩
      have hd := aaUo.subset ⟨hz,hv⟩
      cases b <;> cases d
      · rfl
      · exact (disjoint_left.mp ((D z.1.1).eg3 z.1.2) hb hd).elim
      · exact (disjoint_left.mp ((D z.1.1).eg3 z.1.2) hd hb).elim
      · rfl
    subst d
    obtain ⟨p,_,hp⟩ := bYS (z.flag b)
    have heq : w.flag c = v.flag e :=
      (hp (w.flag c) ⟨(n8 z w hzw ⟨x,hz,hw⟩).symm,hbc.symm⟩).trans
        (hp (v.flag e) ⟨(n8 z v hzv ⟨x,hz,hv⟩).symm,hde.symm⟩).symm
    exact Or.inr (Or.inr (congrArg e1S.rectangle heq))
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def afQ (b : Bool) : I ≃ₜ I :=
  if b then unitInterval.symmHomeomorph else Homeomorph.refl I
@[simp] theorem aaUx (t : I) : afQ false t = t := rfl
@[simp] theorem afza (t : I) : afQ true t = unitInterval.symm t := rfl
@[simp] theorem aaUy (b : Bool) (t : I) : afQ b (afQ b t) = t := by
  cases b
  · rfl
  · exact unitInterval.symm_symm t
theorem mMY (b : Bool) : (afQ b).f8 := by
  obtain ⟨K,_,hK,hKs,_,_⟩ :=
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).aN8
  cases b
  · exact Homeomorph.cD4 rfl K hK hKs
  · let f : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ
    exact ⟨f,⟨K,hK,hKs,K.wY f⟩,fun _ => rfl⟩
def e1W (b : Bool) : Square ≃ₜ Square :=
  (Homeomorph.Set.prod I I).trans
    (((Homeomorph.refl I).prodCongr (afQ b)).trans (Homeomorph.Set.prod I I).symm)
theorem aaUz (b : Bool) : (e1W b).f8 :=
  (mMY false).prod (mMY b)
@[simp] theorem qX7 (x : Square) : e1W false x = x := by
  apply Subtype.ext
  exact Prod.ext rfl rfl
@[simp] theorem aaUA (b : Bool) (u t : I) :
    e1W b ⟨(u,t),u.property,t.property⟩ =
      ⟨(u,afQ b t),u.property,(afQ b t).property⟩ := rfl
@[simp] theorem qX8 (b : Bool) :
    (afQ b 0 : ℝ) = if b then 1 else 0 := by
  cases b
  · rfl
  · change (1 : ℝ) - 0 = 1
    ring
@[simp] theorem afzb (b : Bool) :
    (afQ b 1 : ℝ) = if b then 0 else 1 := by
  cases b
  · rfl
  · change (1 : ℝ) - 1 = 0
    ring
end PoincareMT.aY.aeQ
end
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
theorem ab6W
    {E ι κ : Type*} [TopologicalSpace E] [Zero E]
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        (∀ side : Bool,
          let N := R ∩ wM psi ⁻¹'
            AddCircle.nV p (if side then b else a) (if side then a + p else b)
          j3 e N ∧ frontier N = (N ∩ frontier R) ∪
            ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
              (R ∩ wM psi ⁻¹' {(b : C0)})) ∧
          ∀ theta ∈ ({a, b} : Set ℝ),
            let S := R ∩ wM psi ⁻¹' {(theta : C0)}
            ∃ hSN : S ⊆ N, ∀ x : S,
              Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          let S := R ∩ wM psi ⁻¹' {(theta : C0)}
          S.Nonempty ∧ ∀ x : S,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
  have rsX (x : K) : (Q0 (q5 phi (c (x, 0)))).1 = g x :=
    ad7 x 0 ⟨by linarith, hr.le⟩
  have fq := nbh
    hK hne phi c hzero g hg rsX
  have zW (z : E × ℝ) (hz : z ∈ K ×ˢ Icc (-r) r) :
      wM phi (c z) = wM phi (c (z.1, 0)) := by
    rw [bnI, bnI]
    exact congrArg Prod.snd ((ad7 ⟨z.1, hz.1⟩ z.2 hz.2).trans (rsX ⟨z.1, hz.1⟩).symm)
  obtain ⟨a, ha, b, hb, hreg, aJO⟩ := ab6Q
    e d hd phi jw heR
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  obtain ⟨he, hf⟩ := aJO (a, b) (Or.inl rfl)
  have heC := (aJO (b, a + p) (Or.inr rfl)).1
  exact ⟨a, ha, b, hb, hreg, ab65 e d hd phi jw
    F0 heR ha0 hab hbp he heC hf hreg (fun theta _ => fq theta)
    hK hr c hc hi ho hzero kH zW⟩
end PoincareMT.aY
end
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
theorem rqS
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    {D : Set X0} (hD : IsClosed D)
    {cut u v lambda : ℝ} (hu : cut < u) (hv : v < cut + p)
    (aaY : lambda ∈ Icc u v)
    (e4Z : (a : C0) ≠ (lambda : C0)) (e41 : (b : C0) ≠ (lambda : C0))
    (hrange : D ⊆ rG phi ⁻¹' AddCircle.nV p u v)
    (bbm : ∀ x ∈ frontier D, rG phi x = (lambda : C0))
    (nZ : ((rG phi ⁻¹' {(a : C0), (b : C0)}) ∩ D).Nonempty) :
    ∃ m, dKf e d base m ∧ m < lower.count + upper.count := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨psi, aad, ⟨aXE⟩, ⟨auY⟩, _, oW, hdomain, _⟩ :=
    ab20 hd jw F hD hu hv
      aaY hrange bbm
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have gYe : b < p := by linarith [hb.2]
  have bej := AddCircle.dJZ p ha0 hab.le gYe
  obtain ⟨ejt, eju⟩ := hdomain (AddCircle.nV p a b)
    (AddCircle.br5 p a b).isClosed (by
      rw [bej]
      exact fun h => h.elim (fun h => e4Z h.symm) (fun h => e41 h.symm))
    he (cW.trans (congrArg (fun S => rG phi ⁻¹' S) bej.symm))
  rw [bej] at eju
  have kO (c : C0) (hc : c ≠ (lambda : C0)) :
      Disjoint (rG phi ⁻¹' {c}) (frontier D) := by
    apply disjoint_left.mpr
    intro x hx hxD
    exact hc (hx.symm.trans (bbm x hxD))
  have hnonempty (c : C0) (hc : c ≠ (lambda : C0)) :
      ((rG phi ⁻¹' {c}) \ D).Nonempty := by
    rw [← oW c hc]
    obtain ⟨x, hx⟩ := d0o psi auY c
    exact ⟨x, hx⟩
  have nW := lower.rqT hD
    (kO _ e4Z) (hnonempty _ e4Z)
  have hup := upper.rqT hD
    (kO _ e41) (hnonempty _ e41)
  rw [← oW _ e4Z] at nW
  rw [← oW _ e41] at hup
  obtain ⟨bRl, hleA, hltA, fA, hfA⟩ := nW
  obtain ⟨bRm, hleB, hltB, fB, hfB⟩ := hup
  have ab23 (i) : ¬ Nonempty (oG e (bRl.components i)) := by
    rw [hfA i]
    exact cL9 (fA i)
  have ab24 (i) : ¬ Nonempty (oG e (bRm.components i)) := by
    rw [hfB i]
    exact c51 (fB i)
  have m92 (i) : ∀ x : bRl.components i,
      Nontrivial (FundamentalGroup (bRl.components i) x) := by
    rw [hfA i]
    exact b8c (fA i)
  have m93 (i) : ∀ x : bRm.components i,
      Nontrivial (FundamentalGroup (bRm.components i) x) := by
    rw [hfB i]
    exact b8d (fB i)
  have iPb : frontier (rG psi ⁻¹' AddCircle.nV p a b) =
      frontier (rG phi ⁻¹' AddCircle.nV p a b) \ D := by
    rw [eju, cW]
    ext x
    have hA := Set.ext_iff.mp (oW _ e4Z) x
    have hB := Set.ext_iff.mp (oW _ e41) x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_sdiff] at *
    tauto
  have hcount : bRl.count + bRm.count < lower.count + upper.count := by
    obtain ⟨x, hx, hxD⟩ := nZ
    rcases hx with hxa | hxb
    · have := hltA ⟨x, hxa, hxD⟩
      omega
    · have := hltB ⟨x, hxb, hxD⟩
      omega
  have c5X := ab25 hD iPb hinj
  obtain ⟨hA, _, hB, _, hAB, hR, _, _, aec, bNG, _, hne, bzw⟩ :=
    cdw.m9Z
      e d hd psi aad auY a b ha0 hab gYe ejt eju
  have kH := ejt.ab26
    hR aec hne bzw c5X
  let bGl := rG psi ⁻¹' AddCircle.nV p a b
  have hsplit : frontier bGl =
      (rG psi ⁻¹' {(a : C0)}) ∪
        (rG psi ⁻¹' {(b : C0)}) := by
    rw [eju]
    ext x
    simp
  have m90 : bGl ⊆ p7 (Fin 0) (Fin 3) L0 := by
    rw [br7]
    exact subset_univ _
  have gR0 : (interior bGl)ᶜ ⊆ p7 (Fin 0) (Fin 3) L0 := by
    rw [br7]
    exact subset_univ _
  have i0x := hI.kpQ ejt m90 hA.isClosed hB.isClosed
    hAB hsplit bRl bRm m92 m93 c5X
  have c4Y : frontier (interior bGl)ᶜ = frontier bGl := ejt.cLC
  have e3l : ∀ x : frontier (interior bGl)ᶜ, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier (interior bGl)ᶜ)) x) := by
    rw [c4Y]
    exact c5X
  have m91 := hI.kpQ bNG gR0 hA.isClosed hB.isClosed
    hAB (c4Y.trans hsplit) bRl bRm m92 m93 e3l
  refine ⟨bRl.count + bRm.count, ?_, hcount⟩
  exact ⟨a, ha, b, hb, psi, aad, ⟨cWZ.trans aXE⟩, ⟨auY⟩,
    ejt, eju, i0x, m91, c5X, kH, a7o, a7p,
    bRl, bRm, rfl, ab23, ab24, m92, m93⟩
end PoincareMT.aY
end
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
open Classical in
theorem ab2v {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ n, (∀ m, dKf e d phi m → n ≤ m) ∧
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let q := rG psi
        let arc := AddCircle.nV p a b
        let R := q ⁻¹' arc
        j3 e R ∧ frontier R = q ⁻¹' {(a : C0), (b : C0)} ∧
        q ⁻¹' interior arc = interior R ∧
        q ⁻¹' (interior arc)ᶜ = (interior R)ᶜ ∧
        alo e R ∧ alo e (interior R)ᶜ ∧
        (∀ x : frontier R, Function.Injective
          (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) ∧
        (∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)), ∀ x : T,
          Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x)) ∧
        (∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
          ∀ x : q ⁻¹' {theta},
            Function.Injective (FundamentalGroup.map
              (VanKampen.inclusion (q ⁻¹' {theta})) x) ∧
            Function.Injective (FundamentalGroup.map (i0a psi theta) x)) ∧
        (∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (q ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (q ⁻¹' {(b : C0)})),
          lower.count + upper.count = n ∧
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))) ∧
        ∃ (s : Finset R) (rho : ℝ), 0 < rho ∧
          ∀ theta ∈ ({a, b} : Set ℝ),
            ∃ (J : SimplicialComplex ℝ (s → ℝ × V3))
              (H : J.space ≃ₜ (q ⁻¹' {(theta : C0)} : Set X0))
              (c : (s → ℝ × V3) × ℝ → X0)
              (K : SimplicialComplex ℝ ((s → ℝ × V3) × ℝ)),
              J.faces.Finite ∧ K.faces.Finite ∧
              K.space = J.space ×ˢ Icc (-rho) rho ∧
              e5 e c K.space ∧
              Topology.IsEmbedding (fun z : K.space => c z) ∧
              (∀ x : J.space, c ((x : s → ℝ × V3), 0) = H x) ∧
              (∀ eps : ℝ, 0 < eps → eps ≤ rho →
                IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps))) ∧
              (∀ x ∈ J.space, ∀ t ∈ Icc (-rho) rho,
                q (c (x, t)) = (theta : C0) +
                  (((if theta = a then 1 else -1) * t : ℝ) : C0)) ∧
              (∀ x : J.space, ∀ t ∈ Icc (-rho) rho,
                Q0 (q5 psi (c ((x : s → ℝ × V3), t))) =
                  ((Q0 (q5 psi (H x))).1,
                    (theta : C0) + (((if theta = a then 1 else -1) * t : ℝ) : C0))) ∧
              q ⁻¹' AddCircle.nV p (theta - rho) (theta + rho) =
                c '' K.space := by
  obtain ⟨n, guq, hmin⟩ :=
    ab2q e d hI hd phi jw F
  obtain ⟨a, ha, b, hb, kpO, c9o, ⟨H⟩, ⟨F'⟩, he, cW,
    i0x, ab2K, fyp, ao6, a7o, a7p, lower, upper,
    hcount, fyn, fyo, b8c, b8d⟩ := guq
  have aQt := ab2J
    kpO F' ha hb cW fyp
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have gYe : b < p := by linarith [hb.2]
  obtain ⟨psi, aad, ⟨G⟩, ⟨auY⟩, hA, hB, hR, hinterior, ayC,
    s, rho, jD, bJL⟩ :=
    ab2L
      e d hd kpO c9o F' a b ha0 hab gYe he cW
  have zW (theta : C0) (lX : theta ∈ ({(a : C0), (b : C0)} : Set C0)) :
      rG psi ⁻¹' {theta} = rG kpO ⁻¹' {theta} := by
    rcases lX with rfl | rfl
    · exact hA
    · exact hB
  have hpair : rG psi ⁻¹' {(a : C0), (b : C0)} =
      rG kpO ⁻¹' {(a : C0), (b : C0)} := by
    rw [show ({(a : C0), (b : C0)} : Set C0) = {(a : C0)} ∪ {(b : C0)} by
      ext; simp [or_comm]]
    rw [preimage_union, preimage_union, hA, hB]
  refine ⟨n, hmin, a, ha, b, hb, psi, aad, ⟨H.trans G⟩, ⟨auY⟩, ?_⟩
  dsimp only
  rw [hR]
  refine ⟨he, cW.trans hpair.symm, hinterior, ayC,
    i0x, ab2K, fyp, ao6, ?_, ?_, s, rho, jD, ?_⟩
  · intro theta lX x
    have hi : ∀ x : rG psi ⁻¹' {theta}, Function.Injective
        (FundamentalGroup.map
          (VanKampen.inclusion (rG psi ⁻¹' {theta})) x) := by
      rw [zW theta lX]
      exact fun y => (aQt theta lX y).1
    exact ⟨hi x, m9g psi auY theta x (hi x)⟩
  · rw [hA, hB]
    exact ⟨a7o, a7p, lower, upper, hcount, fyn, fyo, b8c, b8d⟩
  · intro theta lX
    have fKG : (theta : C0) ∈ ({(a : C0), (b : C0)} : Set C0) := by
      rcases lX with rfl | rfl <;> simp
    rw [zW theta fKG]
    exact bJL theta lX
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
theorem abY3
    {α β : Type*} (e : α → OpenPartialHomeomorph X V3)
    (d : β → OpenPartialHomeomorph X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X), IsCompact K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel eta B) ∧
        eta ⁻¹' B = phi ⁻¹' B ∧
        ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          let N := wQ eta uv.1 uv.2
          IsCompact N ∧ ∃ _he : j3 e N,
            frontier N = (N ∩ frontier R) ∪
              (v7 eta (uv.1 : C) ∪ v7 eta (uv.2 : C)) ∧
            ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
              (∃ hSN : v7 eta (theta : C) ⊆ N,
                ∀ x : v7 eta (theta : C),
                  Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
              ∀ x ∈ v7 eta (theta : C) ∩ frontier R,
                ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3)
                    (G : OpenPartialHomeomorph X V3),
                  psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
                  x ∈ G.source ∧ psi (G x) = 0 ∧
                  (∀ i, (e i).symm.trans G ∈ jz V3) ∧
                  (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
                  (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔
                    psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
                  ∀ y ∈ G.source, y ∈ v7 eta (theta : C) ↔
                    psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  obtain ⟨a, haI, b, hbI, _, he, hf, _, he', hf', _, _, _, _, aCa⟩ :=
    abUV e d hd phi jw F0
  have ha : 0 < a := by linarith [haI.1]
  have hab : a < b := by linarith [haI.2, hbI.1]
  have hb : b < p := by linarith [hbI.2]
  obtain ⟨eta, K, hK, hKR, nT, jh, buz, ⟨bh8⟩, hB, aJO⟩ :=
    abY4 e d hd phi jw F0 ha hab hb he he' hf hf'
  have habq : (a : C) ≠ (b : C) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  have hdis : Disjoint (v7 eta (a : C)) (v7 eta (b : C)) := by
    rw [bpG, bpG]
    exact disjoint_left.mpr (fun _ hx hy => habq (hx.2.symm.trans hy.2))
  refine ⟨a, haI, b, hbI, eta, K, hK, hKR, nT, jh, buz, ⟨bh8⟩, hB, ?_⟩
  intro uv huv
  obtain ⟨hN, heN, cW, aNB⟩ := aJO uv huv
  refine ⟨hN, heN, cW, ?_⟩
  intro theta lX
  have aij := fun x (hx : x ∈ v7 eta (theta : C) ∩ frontier R) => by
    have hxK : x ∉ K := fun h => hx.2.2 (hKR h)
    have eMW : x ∈ v7 phi (theta : C) :=
      (kpm phi eta nT (theta : C) x hxK).mp hx.1
    exact roO e phi eta hK.isClosed hKR nT
      uv.1 uv.2 (theta : C) hx.2 (aCa uv huv theta lX x ⟨eMW, hx.2⟩)
  refine ⟨?_, aij⟩
  have hpair : Disjoint (v7 eta (uv.1 : C)) (v7 eta (uv.2 : C)) := by
    rcases huv with huv | huv
    · rw [show uv = (a, b) from huv]
      exact hdis
    · rw [show uv = (b, a + p) from huv]
      simpa only [AddCircle.coe_add_period] using hdis.symm
  obtain ⟨other, fx9, gXS⟩ :
      ∃ other : C,
        frontier (wQ eta uv.1 uv.2) =
          (wQ eta uv.1 uv.2 ∩ frontier R) ∪
            (v7 eta (theta : C) ∪ v7 eta other) ∧
          Disjoint (v7 eta (theta : C)) (v7 eta other) := by
    rcases lX with ht | ht
    · change theta = uv.1 at ht
      rw [ht]
      exact ⟨(uv.2 : C), cW, hpair⟩
    · change theta = uv.2 at ht
      rw [ht]
      exact ⟨(uv.1 : C), by simpa only [union_comm] using cW, hpair.symm⟩
  have gvT : ∀ x ∈ v7 eta (theta : C) ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : OpenPartialHomeomorph X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ wQ eta uv.1 uv.2 ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ eta uv.1 uv.2 ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 eta (theta : C) ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
    intro x hx
    obtain ⟨psi, lambda, w, z, G, hpw, hpz, hlz, hxG, _, _, hGN, hGO, hGS⟩ := aij x hx
    exact ⟨psi, lambda, w, z, G, hpw, hpz, hlz, hxG, hGN, hGO, hGS⟩
  obtain ⟨hSF, hpi⟩ := abVo e eta bh8 heN
    fx9 gXS gvT
  obtain ⟨D, hzero, aas, j6⟩ := abVD e eta bh8 heN
    fx9 gXS gvT
  obtain ⟨hMF, hker⟩ := aNB theta lX
  exact abVt eta heN hSF hpi D hzero aas j6 hMF hker
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "W" => (V2 × ℝ)
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem abW6 (x : C) :
    ∃ (l u : ℝ) (c : Qa ℝ C),
      l < u ∧ u < l + p ∧ x ∈ c.target ∧ c.symm x ∈ Ioo l u ∧
      (∀ t, c t = (t : C)) ∧ ((l = -1 ∧ u = 1) ∨ (0 < l ∧ u < p)) := by
  obtain ⟨t, ht, htx⟩ := AddCircle.eq_coe_Ico x
  by_cases ht0 : t = 0
  · subst t
    let c := AddCircle.openPartialHomeomorphCoe p (-2)
    have htS : (0 : ℝ) ∈ c.source := by change 0 ∈ Ioo (-2 : ℝ) (-2 + p); norm_num
    have hc0 : c 0 = x := htx
    have hInv : c.symm x = 0 := by rw [← hc0]; exact c.left_inv htS
    refine ⟨-1, 1, c, by norm_num, by norm_num, ?_, ?_, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [← hc0]; exact c.map_source htS
    · rw [hInv]; norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let c := AddCircle.openPartialHomeomorphCoe p 0
    have htS : t ∈ c.source := by change t ∈ Ioo 0 (0 + p); simpa using ⟨htpos, ht.2⟩
    have hct : c t = x := htx
    have hInv : c.symm x = t := by rw [← hct]; exact c.left_inv htS
    refine ⟨t / 2, (t + p) / 2, c, by linarith, by linarith, ?_, ?_,
      fun _ => rfl, Or.inr ⟨by linarith, by linarith [ht.2]⟩⟩
    · rw [← hct]; exact c.map_source htS
    · rw [hInv]; constructor <;> linarith [ht.2]
theorem abW7
    {E Y α β : Type*} [Qg E] [Ql ℝ E] [FiniteDimensional ℝ E]
    [Qb Y] {e : α → Qa Y V3}
    {d : β → Qa X V3} {N : Set Y}
    (he : j3 e N) (hd : aex (Fin 1) (Fin 2) L d)
    (a b : ℝ) (hab : a < b) (tO : b < a + p)
    (G : C(D × C, Y)) (g : W → Y)
    (hg : e5 e g (D ×ˢ Icc 0 p))
    (oL : ∀ z : D, ∀ t ∈ Icc (0 : ℝ) p, G (z, (t : C)) = g (z, t))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (r : E → wQ (ContinuousMap.id H) a b)
    (hr : e5 d (fun z => (r z : X)) K.space) :
    e5 e
      (fun z => G ((dvk a b hab tO).symm (r z))) K.space := by
  let T := dvk a b hab tO
  let s : E → D × C := fun z => T.symm (r z)
  have hrc : Qk r K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hr.continuousOn
  have hs : Qk s K.space := T.symm.continuous.comp_continuousOn hrc
  have p8 : e5 e (G ∘ cWS) (D ×ˢ Icc 0 p) :=
    hg.congr (by
      intro z hz
      rw [Function.comp_apply, m8C z.1 hz.1]
      exact (oL ⟨z.1, hz.1⟩ z.2 hz.2).symm)
  have bj3 := abWY he G p8
  change e5 e (fun z => G (s z)) K.space
  refine ⟨G.continuous.comp_continuousOn hs, ?_⟩
  intro x
  obtain ⟨l, u, c, hlu, oT, hxC, hxI, azf, hcase⟩ := abW6 (s x).2
  let O : Set K.space := (fun y : K.space => (s y).2) ⁻¹'
    (c.target ∩ c.symm ⁻¹' Ioo l u)
  have hO : IsOpen O := (c.symm.isOpen_inter_preimage isOpen_Ioo).preimage
    (continuous_snd.comp hs.domRestrict)
  obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJO⟩ :=
    K.a7f hK x hO ⟨hxC, hxI⟩
  have hlocal (y : E) (hy : y ∈ J.space) :
      (s y).2 ∈ c.target ∧ c.symm (s y).2 ∈ Ioo l u := hJO (a := ⟨y, hJK hy⟩) hy
  let lift : E → W := fun y => ((s y).1, c.symm (s y).2)
  have hlc : Qk lift J.space :=
    (continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn
      (hs.mono hJK))).prodMk
      (c.symm.continuousOn.comp (continuous_snd.comp_continuousOn (hs.mono hJK))
        (fun y hy => (hlocal y hy).1))
  have fff : MapsTo lift J.space (D ×ˢ Icc l u) :=
    fun y hy => ⟨(s y).1.property, Ioo_subset_Icc_self (hlocal y hy).2⟩
  have aM4 (y : E) (hy : y ∈ J.space) : cWS (lift y) = s y := by
    rw [m8C (s y).1 (s y).1.property]
    apply Prod.ext
    · rfl
    · exact (azf _).symm.trans (c.right_inv (hlocal y hy).1)
  have htarget (y : E) (hy : y ∈ J.space) :
      cdo a b (lift y) = (r y : X) := by
    have hh : cdo a b (lift y) =
        (T (cWS (lift y)) : X) := by
      rw [m8C (s y).1 (s y).1.property]
      exact (kpb a b hab tO (s y).1 _).symm
    rw [hh, aM4 y hy]
    exact congrArg Subtype.val (T.apply_symm_apply (r y))
  have m8H : fF lift J.space :=
    (abWW hd a b hlu).a4T
      hd.domain.compatible (abWX a b hab tO oT)
      J hJ hlc fff ((hr.restrict_finite J hJ hJK).congr (fun y hy => (htarget y hy).symm))
  have abW8 : e5 e (G ∘ cWS) (D ×ˢ Icc l u) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hl, hu⟩
    · exact bj3
    · obtain ⟨B, hB, hBS⟩ := dhU hlu
      exact hBS ▸ p8.restrict_finite B hB (by
        intro y hy
        obtain ⟨hyD, hyl, hyu⟩ := hBS.subset hy
        exact ⟨hyD, (hl.trans_le hyl).le, (hyu.trans_lt hu).le⟩)
  have hPL : e5 e (fun y => G (s y)) J.space :=
    (abW8.afH J hJ m8H fff).congr
      (fun y hy => congrArg G (aM4 y hy))
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨i, A, U, hA, hAJ, hU, hxU, hUA, hfi, oA⟩ := hPL.coordinates ⟨x, hxJ⟩
  obtain ⟨Z, hZ, hZU⟩ := isOpen_induced_iff.mp hU
  have hxZ : (x : E) ∈ Z := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' Z
    rw [hZU]
    exact hxU
  refine ⟨i, A, V ∩ (Subtype.val : K.space → E) ⁻¹' Z, hA, hAJ.trans hJK,
    hV.inter (hZ.preimage continuous_subtype_val), ⟨hxV, hxZ⟩, ?_, hfi, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  apply hUA
  refine ⟨⟨z, hzJ⟩, ?_, rfl⟩
  rw [← hZU]
  exact hz.2
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
open aef
namespace Geometry.aaU.a8u
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "T" => br9
local notation "D" => bw7
variable {U M ι : Type*} [Qg U] [Ql ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem acyU
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (K : aH5 s.charts A.map (T \ interior D)
      (frontier T ∪ frontier D) (s.projection ⁻¹' R))
    (i : K.Index) (nZ : (K.pieces i ∩ frontier T).Nonempty)
    (kO : Disjoint (K.pieces i) (frontier D)) :
    ∃ B : a8u s R F, B.bVm < A.bVm := by
  have hsource : T \ interior D = Ann := dvD
  have hf : e5 s.charts A.map (T \ interior D) := hsource.symm ▸ A.afd
  have hin : MapsTo A.map (T \ interior D) (s.projection ⁻¹' R) := hsource.symm ▸ A.region
  have cW : ∀ x ∈ T \ interior D,
      A.map x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ frontier T ∪ frontier D := by
    simpa only [hsource, gev] using A.proper
  obtain ⟨c, τ, hcs, hcd, aczT, hcQ, hτ, hτi, hτR, hval, kL,
    hcenter, a4U, bQ4⟩ := A.aczU he hF hopen hdis K i nZ kO
  obtain ⟨E⟩ := aczV gd1
    dic gY3 c (fun b ↦ (hcs b).1)
      (fun b ↦ (hcs b).2.1) (fun b x hx ↦ ((hcs b).2.2 hx).1) hcQ hcd aczT
  have h0 := fun p hp ↦ hval false p hp
  have h1 := fun p hp ↦ hval true p hp
  obtain ⟨N, g, hg, aas, _⟩ := E.aczW s.compatible
    dic hcd hf hτ h0 h1
  have hgR := E.aczX N hin hτR aas
  have kZ := E.aczY N dic hcQ hcd cW a4U aas
  have hmarks := E.aczZ N (fun b ↦ s.projection ⁻¹' F b)
    dic hcQ hcd
    (fun x hx hq ↦ A.gew false ⟨x, hsource ▸ hx⟩ ((b8g x).mp hq))
    (fun x hx hq ↦ A.gew true ⟨x, hsource ▸ hx⟩ ((bY9 x).mp hq))
    bQ4 aas
  let original : C(Ann, R) :=
    ⟨fun x ↦ ⟨s.projection (g x), hgR x.property⟩,
      (s.projection.continuous.comp hg.continuousOn.domRestrict).subtype_mk _⟩
  have bon (x : Ann) : (original x : M) = s.projection (g x) := rfl
  have aze := E.acz0 N s.projection A.original original A.bKi
    bon aas (A.essential true)
  obtain ⟨hcompact, hunique, z8, _⟩ := E.acz1 N
    gd1.isCompact dic K hf.continuousOn hg.continuousOn
      (fun b ↦ (hcs b).1.continuousOn) (fun b ↦ (hcs b).2.1) (fun b ↦ (hcs b).2.2)
      hcd hτi h0 h1 kL aas
  have hcount := E.acz2 N dic K cW
    (fun b ↦ (hcs b).2.1) (fun b ↦ (hcs b).2.2) hcd hτi h0 h1 kL
    (fun b ↦ if b then K.mate i else i) hcenter
    (nZ.mono (inter_subset_inter_right _ subset_union_left)) kZ aas
  have a5U (b : Bool) (z : AddCircle (4 * (8 : ℝ))) :
      s.projection (g (ab3 b z)) ∈ F b := by
    cases b
    · exact hmarks.1 _ (ab3 false z).property (by simpa using bcZ false z)
    · exact hmarks.2 _ (ab3 true z).property (by simpa using bcZ true z)
  let B : a8u s R F :=
    ⟨g, original, bon, hg, kZ, a5U, aze, hcompact, z8, hunique⟩
  refine ⟨B, ?_⟩
  simpa only [bVm, B, hsource, gev] using hcount.1
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
theorem acqu (r₀ r₁ : Bool) (j : Fin 2) (z : P2) :
    (cWl r₀ r₁ z).2 =
      (if j = 0 then (cWl r₀ r₁ z).1 else -(cWl r₀ r₁ z).1) ↔
      z.2 = (if j = 0 then z.1 else -z.1) := by
  fin_cases j <;> cases r₀ <;> cases r₁ <;>
    simp [cWl,eq_comm,neg_eq_iff_eq_neg] <;> constructor <;> intro h <;> linarith
theorem cW4.acqv
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    {i : D.decomposition.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) D.decomposition i L d)
    (hi : D.decomposition.pieces i = C₀)
    (hmi : D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁)
    (gea : ∀ z ∈ T.iG '' aeU L d, z ∈ f₀ '' S₀ ↔ z ∈ f₀ '' D.first.space)
    (geb : ∀ z ∈ T.iG '' aeU L d, z ∈ f₁ '' S₁ ↔ z ∈ f₁ '' D.second.space) :
    ∃ (A : Fin 2 → Set P2) (B : ∀ j, azb L d (A j)) (τ : C3 → X),
      e5 e τ (aeU L d) ∧ MapsTo τ (aeU L d) (interior R) ∧
      (∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      (∀ j, A j ⊆ if T.label j = 0 then interior S₀ else interior S₁) ∧
      (∀ j, (fun p : m9 L d => ((B j).chart p : P2)) '' {p | depth L p = 0} =
        if T.label j = 0 then C₀ else C₁) ∧
      (∀ j z, z ∈ aeU L d →
        (τ z ∈ (if T.label j = 0 then f₀ '' S₀ else f₁ '' S₁) ↔
          z.1.2 = if j = 0 then z.1.1 else -z.1.1)) ∧
      ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
        (p : m9 L d), (p : P2) = aen L (by linarith [T.depth_pos,T.a7g])
          ((s : AddCircle (4 * L)),u) →
        (if T.label j = 0 then f₀ else f₁) ((B j).chart p) = τ (a05 j u,s) := by
  classical
  choose A c hc hsub hvalue agG using D.acqw T hi hmi
  obtain ⟨B,τ,hτ,himage,abD,⟨r₀,r₁,hr⟩,hcenter,p8⟩ :=
    acqx (ContinuousLinearEquiv.refl ℝ P2) e
      T.depth_pos T.a7g A c hc (fun j => if T.label j = 0 then f₀ else f₁)
      T.iG T.iG_PL T.iG_fibers (fun j s hs u =>
        (hvalue j _).trans (T.cWb j s hs u))
  refine ⟨A,B,τ,hτ,fun z hz => T.iG_interior (himage.subset ⟨z,hz,rfl⟩),abD,hsub,?_,?_,?_⟩
  · intro j
    rw [← agG j]
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(c j).symm ((B j).chart p),(hcenter j p).mpr hp,
        congrArg Subtype.val ((c j).apply_symm_apply _)⟩
    · rintro ⟨p,hp,rfl⟩
      let q := (B j).chart.symm (c j p)
      have hq : (B j).chart q = c j p := (B j).chart.apply_symm_apply _
      refine ⟨q,(hcenter j q).mp ?_,congrArg Subtype.val hq⟩
      rwa [hq,(c j).symm_apply_apply]
  · intro j z hz
    rw [hr]
    change T.iG (cWm r₀ r₁ z) ∈ _ ↔ _
    rw [D.acqy T hi hmi gea geb j _
      ((kkR r₀ r₁ L d z).mpr hz)]
    exact acqu r₀ r₁ j z.1
  · intro j s hs u p hp
    have hp' : p = ⟨aen L (by linarith [T.depth_pos,T.a7g])
        ((s : AddCircle (4 * L)),u),ax1 T.depth_pos T.a7g _ u⟩ :=
      Subtype.ext hp
    rw [hp']
    exact p8 j s hs u
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpe
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T Q₀ Q₁ C D : Set P2} {f₀ f₁ f : P2 → X}
    (he : j3 e R) (a : P2 ≃ᴬ[ℝ] P2)
    (hS : Qc S) (hT : Qc T) (hdis : Disjoint S (a '' T))
    (hf₀ : Qk f₀ S) (hf₁ : Qk f₁ T)
    (hfi : InjOn f₀ S) (hgi : InjOn f₁ T)
    (hf : e5 e f (S ∪ a '' T))
    (a4Y : EqOn f f₀ S) (beD : ∀ x ∈ T, f (a x) = f₁ x)
    (hQ₁ : Q₁ ⊆ T) (hC : C ⊆ S) (hD : D ⊆ T)
    (hball : c8 ℝ C (C ∩ Q₀)) (himage : f₀ '' C = f₁ '' D)
    (hrest : IsClosed ((S ∩ f₀ ⁻¹' (f₁ '' T)) \ C))
    (aEM : aac f (S ∪ a '' T) =
      (S ∩ f₀ ⁻¹' (f₁ '' T)) ∪ a '' (T ∩ f₁ ⁻¹' (f₀ '' S)))
    (old : aH5 e f (S ∪ a '' T) (Q₀ ∪ a '' Q₁) R)
    (hin : MapsTo f (S ∪ a '' T) R)
    (cW : ∀ x ∈ S ∪ a '' T, f x ∈ frontier R ↔ x ∈ Q₀ ∪ a '' Q₁)
    (hW : IsOpen W) (hCW : f₀ '' C ⊆ W) :
    ∃ (c : Bool → P2 → P2) (τ : C3 → X),
      (∀ j, fF (c j) source ∧
        IsEmbedding (fun p : source => c j p)) ∧
      MapsTo (c false) source S ∧ MapsTo (c true) source (a '' T) ∧
      e5 e τ iG ∧ IsEmbedding (fun z : iG => τ z) ∧
      MapsTo τ iG R ∧ MapsTo τ iG W ∧
      (∀ j p, p ∈ source → f (c j p) = τ (aIu j p)) ∧
      (S ∪ a '' T) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source ∧
      c false '' arm 0 = C ∧ c true '' arm 0 = a '' D ∧
      ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
  have acpn : C ⊆ aac f (S ∪ a '' T) := by
    intro x hx
    rw [aEM]
    exact Or.inl ⟨hC hx,image_mono hD (himage.subset ⟨x,hx,rfl⟩)⟩
  have gdU : IsClosed (T ∩ f₁ ⁻¹' (f₀ '' S)) :=
    hf₁.preimage_isClosed_of_isClosed hT.isClosed (hS.image_of_continuousOn hf₀).isClosed
  have neE := acpo a hdis hC
    (inter_subset_left (s := T)) aEM hrest gdU
  have hCQ : C ∩ (Q₀ ∪ a '' Q₁) = C ∩ Q₀ := by
    ext x
    constructor
    · rintro ⟨hx,hq | ⟨y,hy,hyx⟩⟩
      · exact ⟨hx,hq⟩
      · exact (disjoint_left.mp hdis (hC hx) ⟨y,hQ₁ hy,hyx⟩).elim
    · exact fun h => ⟨h.1,Or.inl h.2⟩
  have fO : f '' C = f₀ '' C := image_congr (a4Y.mono hC)
  have hiC : InjOn f C := by
    intro x hx y hy hxy
    exact hfi (hC hx) (hC hy) ((a4Y (hC hx)).symm.trans (hxy.trans (a4Y (hC hy))))
  obtain ⟨c,τ,hc,_,hτ,hτi,hτR,hτW,hval,hpre,hcenter,a4U,_⟩ :=
    old.acpj hf he (hCQ.symm ▸ hball) acpn neE hiC
      (fun _ hx => Or.inr (image_mono hD hx)) (hdis.mono hC (image_mono hD))
      (acpp a hC hD hfi hgi a4Y beD himage)
      hin cW hW (fO.symm ▸ hCW)
  have aKi : c false '' arm 0 = C := by simpa using hcenter false
  have b1p : c true '' arm 0 = a '' D := by simpa using hcenter true
  have hzero : ((0,0) : P2) ∈ arm 0 := by
    exact ⟨⟨by norm_num,by norm_num⟩,rfl⟩
  obtain ⟨hc₀,hc₁⟩ := acpq hS.isClosed
    (a.toHomeomorph.isClosedMap _ hT.isClosed) hdis c
    (fun j => (hc j).1.continuousOn) (fun j => (hc j).2.2)
    (hC (aKi.subset ⟨(0,0),hzero,rfl⟩))
    (image_mono hD (b1p.subset ⟨(0,0),hzero,rfl⟩))
  exact ⟨c,τ,fun j => ⟨(hc j).1,(hc j).2.1⟩,hc₀,hc₁,
    hτ,hτi,hτR,hτW,hval,hpre,aKi,b1p,a4U⟩
end PoincareMT.aY.dO.Annuli
end
