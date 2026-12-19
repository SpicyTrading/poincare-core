/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import PoincareCore.Part392
import PoincareCore.Part393
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => IsManifold
local notation:max "Qj" => LocallyPathConnectedSpace
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem lwq
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x) {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    ∃ V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos),
      (∀ u ∈ V.afZ, (Z + u • W, s) ∈ E.domain) ∧
      ∀ r ∈ nU 0 (s ^ 2), ∀ u,
        V.wJ r u = E.gamma (Z + u • W) r := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qc (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨U, hU, hZU, ajU, hsm⟩ := vF7 jo j5 E hs hpos
  have w8 : ContDiff ℝ ∞ (fun u : ℝ => Z + u • W) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have iJ : {u : ℝ | Z + u • W ∈ U} ∈ 𝓝 0 :=
    (hU.preimage w8.continuous).mem_nhds (by
      change Z + (0 : ℝ) • W ∈ U
      simpa only [zero_smul, add_zero] using hZU)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp iJ
  have u7 (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : Z + u • W ∈ U := by
    apply czd
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hu
  have hC : nU 0 (s ^ 2) = Icc 0 s := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le]
  let H : ℝ × ℝ → G.Point := fun z => E.gamma (Z + z.2 • W) z.1
  have hk : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Z + z.2 • W, z.1)) :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst
  have hkM : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × ℝ => (Z + z.2 • W, z.1)) := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod, chartedSpaceSelf_prod]
    exact hk.contMDiff
  have hH : Ql ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU 0 (s ^ 2) ×ˢ Ioo (-ρ) ρ) :=
    hsm.comp hkM.contMDiffOn (fun z hz => ⟨u7 z.2 hz.2, hC ▸ hz.1⟩)
  have lB (r : ℝ) (hr : r ∈ nU 0 (s ^ 2))
      (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : G.e9.rW (H (r, u)) = T - r ^ 2 :=
    E.clock _ _ (ajU ⟨u7 u hu, hC ▸ hr⟩)
  have hzero (r : ℝ) (hr : r ∈ nU 0 (s ^ 2)) :
      H (r, 0) = (E.adZ Z s hs hpos).curve r := by
    simpa only [H, zero_smul, add_zero] using (cmx E Z hs hpos hr).symm
  obtain ⟨V, lwF, hV⟩ :=
    iix j5 (E.adZ Z s hs hpos) H hρ hH lB hzero
  refine ⟨V, ?_, hV⟩
  intro u hu
  exact ajU ⟨u7 u (lwF ▸ hu), hpos.le, le_rfl⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
universe u
namespace PoincareMT.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def fYJ (i l : Fin 3) :
    (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l)).comp
    (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ i))
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qg E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qi (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
theorem xQr
    (P : alX.{u}) (N : d9 (G.limit.flow.metric 0))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    (a : G.limit.rS.carrier) {H : Set E₃} (hH : Qd H)
    (hHt : H ⊆ (extChartAt (𝓡 3) a).target) {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop, ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, z) ∈ (extChartAt (𝓡 3) a).source →
      (extChartAt (𝓡 3) a) (N.cO (q, z)) ∈ H →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
              (avJ (G.embedding k) N.cO 0)
              (chartAt E₂ q) y i l -
            vh
              (oP (G.limit.flow.metric 0) N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let c := extChartAt (𝓡 3) a
  obtain ⟨D, hD, bfd⟩ := Proofs.je.ivW
    N m hm a hH hHt
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := E₃) (F := E₃) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let E0 : ℝ := ∑ il : Fin 3 × Fin 3, ‖fYJ il.1 il.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  let A0 := E0 * B0 * L0 ^ m
  have hA0 : 0 ≤ A0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  let eta := rho / (A0 + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : A0 * eta < rho := by
    have hh : (A0 + 1) * eta = rho := by dsimp only [eta]; field_simp
    nlinarith
  have abE : bJq G.limit a 0 =
      (G.limit.flow.metric 0).c7 c.symm := by
    funext x
    ext v w
    exact jPh a 0 x v w
  have hconv := ix5 P G a 0 G.limit.zero_mem
  change aCh
    (fun k => bJp (G.embedding k) a 0)
    ((G.limit.flow.metric 0).c7 c.symm) atTop c.target at hconv
  rw [← abE] at hconv
  have htail : ∀ᶠ k in atTop, ∀ j : Fin (m + 1), ∀ x ∈ H,
      ‖iteratedFDeriv ℝ (j : ℕ) (bJp (G.embedding k) a 0) x -
        iteratedFDeriv ℝ (j : ℕ) (bJq G.limit a 0) x‖ ≤ eta := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv.aX1 j H hH hHt) eta jh]
      with k hk x hx
    simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
  filter_upwards [hconv.bMy H hH hHt, htail]
    with k hks hkj q z hz hsource hcenter j hj i l
  let phi := N.bhF q z
  let f := c ∘ phi
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    bJp (G.embedding k) a 0 y - bJq G.limit a 0 y
  have aW0 : phi 0 = N.cO (q, z) :=
    congrArg N.cO (dT5 q z)
  have hf0 : f 0 = c (N.cO (q, z)) := congrArg c aW0
  have jw : ContMDiffAt (𝓡 3) (𝓡 3) ∞ phi 0 :=
    N.cnp q z (by simpa using hz)
  have lC : phi 0 ∈ c.source := by rw [aW0]; exact hsource
  have hf : ContDiffAt ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds lC)).comp 0 jw)
  have hBk : ContDiffAt ℝ ∞ (bJp (G.embedding k) a 0) (f 0) :=
    hks _ (hf0.symm ▸ hcenter)
  have iyj : ContDiffAt ℝ ∞ (bJq G.limit a 0) (f 0) :=
    hconv.smooth.contDiffAt (hconv.isOpen.mem_nhds (hHt (hf0.symm ▸ hcenter)))
  have hT : ContDiffAt ℝ ∞ T (f 0) := hBk.sub iyj
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f 0)‖ ≤ eta := by
    change ‖iteratedFDeriv ℝ r (fun y =>
      bJp (G.embedding k) a 0 y -
        bJq G.limit a 0 y) (f 0)‖ ≤ eta
    rw [fun_iteratedFDeriv_sub_apply (hBk.of_le (by exact_mod_cast le_top))
      (iyj.of_le (by exact_mod_cast le_top)), hf0]
    exact hkj ⟨r, by omega⟩ _ hcenter
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let A := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hA : ContDiffAt ℝ ∞ A 0 := hf.ewk hT
  have dEK : ‖iteratedFDeriv ℝ j A 0‖ ≤ B j' * eta :=
    hbound j' f T 0 hf hT (fun r hr => bfd q z hz hsource hcenter r (by omega))
      eta jh.le cnu
  let F0 : n6 → ℝ := fun y =>
    vh
        (avJ (G.embedding k) N.cO 0)
        (chartAt E₂ q) y i l -
      vh
        (oP (G.limit.flow.metric 0) N.cO)
        (chartAt E₂ q) y i l
  have heq : (fun x : E₃ => F0 (a4y x + (0, z)))
      =ᶠ[𝓝 (0 : E₃)] (fYJ i l) ∘ A := by
    have iJ := jw.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds lC)
    have mJ : ∀ᶠ x : E₃ in 𝓝 0, x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      have hc : ContinuousAt (fun x : E₃ => x 2 + z) 0 :=
        ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
      exact hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hz))
    filter_upwards [iJ, mJ] with x hx bSi
    exact prO (G.embedding k) N q z a
      ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ bSi hx i l
  have hscalar := (fYJ i l).contDiff.contDiffAt.comp 0 hA
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖fYJ i l‖ ≤ E0 :=
    Finset.single_le_sum (fun il _ => norm_nonneg (fYJ il.1 il.2))
      (Finset.mem_univ (i, l))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ ≤
        E0 * B0 * eta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖fYJ i l‖ * ‖iteratedFDeriv ℝ j A 0‖ :=
        (fYJ i l).norm_iteratedFDeriv_comp_left hA
          (by exact_mod_cast le_top)
      _ ≤ E0 * (B j' * eta) := mul_le_mul hE dEK (norm_nonneg _) hE0
      _ ≤ E0 * (B0 * eta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh.le) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 z j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * eta) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = A0 * eta := by dsimp only [A0]; ring
    _ < rho := cQ
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afjx : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afjy : Qg
    (Qe ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjz : Qi (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xPO
    (P : alX.{u}) (j : ℕ) {d K : ℝ} (hd : 0 < d)
    (hc : -H.toReal + d / 4 ∈ acV H)
    (xPW : ∀ᶠ k : ℕ in atTop,
      ∃ hI : Icc (-H.toReal + d / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
        G.exhaustion.space j ⊆ G.exhaustion.space k ∧
        ∃ (b : ℝ) (_hb : b < -(H.toReal + d / 2)),
          ∃ E : rJ (F (G.subsequence k)) G.limit.rS
              (zG (G.subsequence k)) ((V).scale (G.subsequence k))
              (Icc b 0) (G.exhaustion.space j),
            (∀ s (hs : s ∈ Icc (-H.toReal + d / 4) 0) (hs' : s ∈ Icc b 0),
              ∀ x ∈ G.exhaustion.space j,
                E.forward s hs' x = (history (G.subsequence k)).history.forward
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                  (bei G k s (hI hs))
                  ((G.embedding k).forward s (hI hs) x)) ∧
            ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
              |((F (G.subsequence k)).connection
                (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
                  (E.forward s hs x)| ≤ K * (V).scale (G.subsequence k)) :
    let U : TopologicalSpace.Opens G.limit.rS.carrier :=
      ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
    ∃ A : ℕ → bY 3 U (Icc (-(H.toReal + d / 2)) 0),
      ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc (-H.toReal + d / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b < -(H.toReal + d / 2)),
            ∃ E : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc (-H.toReal + d / 4) 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  E.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                  s / (V).scale (G.subsequence k))).iQ (E.forward s hs x)| ≤
                    K * (V).scale (G.subsequence k)) ∧
              (∀ s ∈ Icc (-(H.toReal + d / 2)) 0, ∀ x : U,
                |((A k).connection s).iQ x| ≤ K) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d / 2)) 0) (x : U),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A k).metric s).inner x v w = E.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3)
                      (Subtype.val : U → G.limit.rS.carrier) x w) := by
  intro U
  let good := fun (k : ℕ) (A : bY 3 U (Icc (-(H.toReal + d / 2)) 0)) =>
    ∃ hI : Icc (-H.toReal + d / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
      G.exhaustion.space j ⊆ G.exhaustion.space k ∧
      ∃ (b : ℝ) (hb : b < -(H.toReal + d / 2)),
        ∃ E : rJ (F (G.subsequence k)) G.limit.rS
            (zG (G.subsequence k)) ((V).scale (G.subsequence k))
            (Icc b 0) (G.exhaustion.space j),
          (∀ s (hs : s ∈ Icc (-H.toReal + d / 4) 0) (hs' : s ∈ Icc b 0),
            ∀ x ∈ G.exhaustion.space j,
              E.forward s hs' x = (history (G.subsequence k)).history.forward
                (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                (bei G k s (hI hs))
                ((G.embedding k).forward s (hI hs) x)) ∧
          (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
            |((F (G.subsequence k)).connection
              (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
                (E.forward s hs x)| ≤ K * (V).scale (G.subsequence k)) ∧
          (∀ s ∈ Icc (-(H.toReal + d / 2)) 0, ∀ x : U,
            |(A.connection s).iQ x| ≤ K) ∧
          (∀ s (hs : s ∈ Icc (-(H.toReal + d / 2)) 0) (x : U),
            ∀ v w : TangentSpace (𝓡 3) x,
              (A.metric s).inner x v w = E.abL s
                ⟨hb.le.trans hs.1, hs.2⟩ x.val
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x w)) ∧
          ∀ s (_hs : s ∈ Icc (-(H.toReal + d / 2)) 0)
            (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U),
            ∀ v w : TangentSpace (𝓡 3) x,
              (A.metric s).inner x v w = (G.embedding k).abL s hs' x.val
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x w)
  have adX : ∀ᶠ k : ℕ in atTop, ∃ A, good k A := by
    filter_upwards [xPW] with k hk
    obtain ⟨hI, oD, b, hb, E, hmap, kq⟩ := hk
    have kB : 0 < H.toReal + d / 2 := by
      linarith only [ENNReal.toReal_nonneg (a := H), hd]
    have hzero : ∀ (hE0 : (0 : ℝ) ∈ Icc b 0)
        (he0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0), ∀ x ∈ U,
        E.forward 0 hE0 x = (history (G.subsequence k)).history.forward
          (zG (G.subsequence k) + 0 / (V).scale (G.subsequence k))
          (((history (G.subsequence k)).generalized.aXf _).mp
            ⟨(G.embedding k).forward 0 he0 x⟩)
          ((G.embedding k).forward 0 he0 x) := by
      intro hE0 he0 x hx
      exact hmap 0 ⟨hc.1, le_rfl⟩ hE0 x hx
    obtain ⟨A, yA, hbound, hold⟩ := xO3 P
      (history (G.subsequence k)) U (G.exhaustion.ak0 k) oD
      ⟨G.limit.base, G.exhaustion.aKG j⟩ (ajo (G.subsequence k))
      (G.exhaustion.af7 k) kB hb E (G.embedding k) hzero kq
    refine ⟨A, hI, oD, b, hb, E, hmap, kq, hbound, ?_, hold⟩
    intro s hs x v w
    exact (yA s hs x).1 v w
  obtain ⟨A, hA⟩ := Filter.Eventually.choice adX
  refine ⟨A, ?_⟩
  filter_upwards [hA] with k hk
  obtain ⟨hI, oD, b, hb, E, hmap, kq, hbound, yA, hold⟩ := hk
  exact ⟨hI, oD, b, hb, E, hmap, kq, hbound, yA, hold⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xOK
    {F : kW.{u}} (awX : ai7 F)
    {C : l5.{u}} {base Q b tau K eta : ℝ}
    (U : TopologicalSpace.Opens C.carrier) (hb : b ≤ -tau) (hK : 0 ≤ K)
    (E : rJ F C base Q (Icc b 0) U)
    (A : bY 3 U (Icc (-tau) 0))
    (kq : ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
      |(F.connection (base + s / Q)).iQ (E.forward s hs x)| ≤ K * Q)
    (d7 : ∀ s (hs : s ∈ Icc (-tau) 0) (x : U),
      ∀ v w : Qh (𝓡 3) x,
        (A.metric s).inner x v w = E.abL s ⟨hb.trans hs.1, hs.2⟩ x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (jh : 0 < eta) (jg : bP8 (3 * K) eta ≤ Q) :
    ∀ s ∈ Icc (-tau) 0, ∀ (x : U) (v w : Qh (𝓡 3) x),
      -eta ≤ (A.connection s).oH x v w := by
  intro s hs x v w
  let hsE : s ∈ Icc b 0 := ⟨hb.trans hs.1, hs.2⟩
  let f := fun y : U => E.forward s hsE y.val
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    intro y
    exact ((E.aa6 s hsE y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have hm : ∀ y ∈ (univ : Set U), ∀ a b : Qh (𝓡 3) y,
      (A.metric s).inner y a b = Q * (F.metric (base + s / Q)).inner
        (f y) (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) := by
    intro y _ a b
    have hd := mfderiv_comp y
      (((E.aa6 s hsE y.val y.property).contMDiffAt
        (U.isOpen.mem_nhds y.property)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) f y = _ at hd
    rw [d7 s hs y a b, hd]
    rfl
  have hscalar : (F.connection (base + s / Q)).aF (f x) ≤ (3 * K) * Q := by
    calc
      _ ≤ 3 * (F.connection (base + s / Q)).iQ (f x) :=
        (F.connection (base + s / Q)).b82 (f x)
      _ ≤ 3 * (K * Q) := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (kq s hsE x.val x.property)) (by norm_num)
      _ = _ := by ring
  have hp := awX (base + s / Q) (E.afN (mem_image_of_mem _ hsE))
  have abH : (F.connection (base + s / Q)).agn (f x) ≤ eta * Q :=
    pJF (by positivity : 0 ≤ 3 * K) jh jg hp.1
      hscalar (hp.2.2 (f x) (mem_univ _))
  exact pFr
    (A.connection s) (F.connection (base + s / Q)) E.iO
    isOpen_univ hf.contMDiffOn hm (mem_univ x) abH v w
theorem xOL
    (F : ℕ → kW.{u}) (awX : ∀ k, ai7 (F k))
    (index : ℕ → ℕ) (base Q : ℕ → ℝ)
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier)
    {tau K : ℝ} (hK : 0 ≤ K) (A : ℕ → bY 3 U (Icc (-tau) 0))
    (aar : ∀ᶠ k in atTop, ∃ b, ∃ hb : b ≤ -tau,
      ∃ E : rJ (F (index k)) C
        (base (index k)) (Q (index k)) (Icc b 0) U,
        (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
          |((F (index k)).connection (base (index k) + s / Q (index k))).iQ
            (E.forward s hs x)| ≤ K * Q (index k)) ∧
        (∀ s (hs : s ∈ Icc (-tau) 0) (x : U), ∀ v w : Qh (𝓡 3) x,
          ((A k).metric s).inner x v w = E.abL s ⟨hb.trans hs.1, hs.2⟩ x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)))
    (hQ : Tendsto (fun k => Q (index k)) atTop atTop) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ s ∈ Icc (-tau) 0,
      ∀ (x : U) (v w : Qh (𝓡 3) x),
        -eta ≤ ((A k).connection s).oH x v w := by
  intro eta jh
  filter_upwards [aar, hQ.eventually
    (eventually_ge_atTop (bP8 (3 * K) eta))] with k hk jg
  obtain ⟨b, hb, E, kq, d7⟩ := hk
  exact xOK (awX (index k)) U hb hK E (A k)
    kq d7 jh jg
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qa C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qg E C.limit.carrier.carrier := C.limit.carrier.chartedSpace
local instance : Qi (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem xMK
    (P : alX.{u}) (q : C.limit.rS.carrier)
    {aYd : Set ℝ} (bMF : Qd aYd) (hKJ : aYd ⊆ J)
    {index : ℕ → ℕ} (hindex : Tendsto index atTop atTop)
    {z : ℕ → ℝ × E} {p : ℝ × E}
    (htime : ∀ k, (z k).1 ∈ aYd) (hp : p.1 ∈ aYd)
    (hvalid : ∀ k, (z k).1 ∈ Icc (-C.exhaustion.time (index k)) 0)
    (lC : p.2 ∈ (extChartAt (𝓡 3) q).target)
    (hz : Tendsto z atTop (𝓝 p)) :
    Tendsto (fun k => (S.flow (C.subsequence (index k))).aPX
      ((C.embedding (index k)).aaF (z k).1 (hvalid k)
        ((extChartAt (𝓡 3) q).symm (z k).2)) / S.scale (C.subsequence (index k)))
      atTop (𝓝 ((C.limit.flow.connection p.1).iQ
        ((extChartAt (𝓡 3) q).symm p.2))) := by
  classical
  let c := extChartAt (𝓡 3) q
  obtain ⟨H, hH, hpH, hHt⟩ := exists_compact_subset (isOpen_extChartAt_target q) lC
  have hzH := (continuousAt_snd.tendsto.comp hz).eventually
    (mem_interior_iff_mem_nhds.mp hpH)
  obtain ⟨j, hj⟩ := C.aoZ
    (hH.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hHt))
  have hdomain : ∀ᶠ k in atTop, (z k).2 ∈ c.target ∧
      c.symm (z k).2 ∈ C.exhaustion.space (index k) := by
    filter_upwards [hzH, hindex.eventually (eventually_ge_atTop j)] with k hk hjk
    exact ⟨hHt hk, C.exhaustion.avu hjk (hj ⟨(z k).2, hk, rfl⟩)⟩
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := C.limit.carrier.bDa
    (C.limit.flow.metric p.1) q p.1 p.2 lC
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k in atTop,
      ∃ gd : Σ g : RiemannianMetric 3 E, aO g,
        ∀ᶠ y in 𝓝 (z k).2, ∀ a b : Fin 3,
          gd.1.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) =
            azQ (C.embedding (index k)) q a b ((z k).1, y) := by
    filter_upwards [hdomain] with k hk
    obtain ⟨gk, Dk, Vk, dcz, irc, _, heqk⟩ :=
      (C.embedding (index k)).bDa
        (C.exhaustion.ak0 (index k)) q (hvalid k) (z k).2 hk
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds irc) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hid (k : ℕ) : (gd k).1.c7 id = (gd k).1.jd := by
    ext y v w
    simp +instances [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  have qO (r : ℕ) (_hr : r ≤ 2) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (gd k).1.c7 id y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
          (z k).2) atTop
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p.2)) := by
    simp_rw [hid]
    erw [C.limit.carrier.bXw
      q _ p.1 p.2 g hg r a b]
    apply (pNF C P q bMF hKJ hindex
      htime hp lC hz r a b).congr'
    filter_upwards [hgd] with k hk
    have he : (fun y => (gd k).1.jd y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (z k).2]
        (fun y => azQ (C.embedding (index k)) q a b ((z k).1, y)) :=
      hk.mono (fun y hy => hy a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := xML (fun k => (gd k).2)
    (fun _ => id) D (fun k => (z k).2) p.2
    (Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => by
      refine ⟨contMDiffAt_id, ?_⟩
      rw [mfderiv_id]
      exact Function.injective_id))) qO
  rw [C.limit.carrier.exA
    (C.limit.flow.metric p.1) (C.limit.flow.connection p.1) q p.1 p.2 lC g D hg] at hn
  apply hn.congr'
  filter_upwards [hgd, hdomain] with k hk hdom
  exact ((C.embedding (index k)).lMX
    (C.exhaustion.ak0 (index k)) q (hvalid k) (z k).2 hdom
    (gd k).1 (gd k).2 hk).2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xlh
    (P : alX.{u}) {F : kW.{u}}
    {a T kappa : ℝ} (haT : a < T)
    (hinterior : cu2 F (Ico a T) kappa (fun _ _ => True)) :
    cu2 F (Icc a T) kappa (fun _ _ => True) := by
  intro t ht htF x _ r hr byH e agZ kq
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact hinterior t ⟨ht.1, hlt⟩ htF x trivial r hr byH e agZ kq
  · subst t
    apply xlj P haT x hr byH e agZ kq
    intro s hs hslt has q hq xlk d iuO iuP
    exact hinterior (T + s / 1)
      ⟨has, by simpa only [div_one] using add_lt_of_neg_right T hslt⟩
      (e.afN (mem_image_of_mem _ hs)) (e.forward s hs x) trivial
      q hq xlk d iuO iuP
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIt
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (aqL : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r) (hTH : T ≤ O.H)
    {endpoint : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL T 0
      (T - wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val endpoint)
    (hmin : ajV path)
    (tO : ag5 H.e9.geometry.toacL path ≤
      3 * Real.sqrt (T - wO (p.i - 1)))
    {tau : ℝ}
    (c2V : tau ∈ Icc (max (p.setup.epsilon ^ 2) (T - wO p.i))
      (T - wO (p.i - 1) - p.setup.epsilon ^ 2))
    (aeP : T - tau < wO p.i)
    (nW : afA H.e9.geometry.toacL.wC
      (path.curve tau) < (p.r (Fin.last p.i))⁻¹ ^ 2)
    (cRB : ¬ cJ7 H.e9.history.history (path.curve tau))
    (ahL : ∀ (s : ℝ) (hs : s ∈ F.lG) [Nonempty (F.slice s).carrier],
      s ∈ abg O → wO (p.i - 1) ≤ s →
      ∀ i : Fin (F.event s hs).w6, ∀ y ∈ ((F.event s hs).caps i).carrier,
        c / (2 * (F.parameters.h s) ^ 2) ≤ (F.connection s).aF y) :
    p.setup.epsilon ^ 2 ≤ tau + a60 B (p.r (Fin.last p.i)) ∧
    tau + a60 B (p.r (Fin.last p.i)) ≤ T - wO (p.i - 1) ∧
    tau + a60 B (p.r (Fin.last p.i)) ≤ wO (p.i + 1) ∧
    T - (tau + a60 B (p.r (Fin.last p.i))) ∈
      interior H.e9.history.generalized.interval ∧
    ∃ A : Set (H.e9.geometry.toacL.slices
        (T - (tau + a60 B (p.r (Fin.last p.i))))).Point,
      IsOpen A ∧ A.Nonempty ∧
      ENNReal.ofReal (p.kappa (Fin.last p.i) *
        bJB B (p.r (Fin.last p.i)) ^ 3 / 8) ≤
        m7 (H.e9.geometry.toacL.slices
          (T - (tau + a60 B (p.r (Fin.last p.i))))).abN A ∧
      ∀ q ∈ closure A, ∃ comparison : zH H.e9.geometry.toacL T 0
          (tau + a60 B (p.r (Fin.last p.i)))
          ((H.e9.geometry.ag2 T).identification H.center).val q.val,
        ag5 H.e9.geometry.toacL comparison < aPZ p / 2 := by
  let G := H.e9.geometry.toacL
  let jUP := p.r (Fin.last p.i)
  let d := a60 B jUP
  have dFf : 0 < jUP := p.r_pos _
  have hd : 0 < d := fYp hB dFf
  have xI0 : d ≤ p.setup.epsilon ^ 2 := by
    apply (ixo hB dFf).le.trans
    apply (l0F hB dFf).trans
    exact (sq_le_sq₀ dFf.le p.setup.epsilon_pos.le).mpr (p.bd5 _)
  have bo9 : T ≤ wO (p.i + 1) := hTH.trans inputs.b62.2
  have iw7 : p.setup.epsilon ^ 2 ≤ tau :=
    (le_max_left _ _).trans c2V.1
  have kB : 0 < tau := (sq_pos_of_pos p.setup.epsilon_pos).trans_le iw7
  have b18 : tau ≤ T - wO (p.i - 1) := by
    linarith [c2V.2, sq_nonneg p.setup.epsilon]
  have aby : wO (p.i - 1) + p.setup.epsilon ^ 2 ≤ T - tau := by
    linarith [c2V.2]
  have cnO : T - tau ∈ abg O := by
    refine ⟨?_, (sub_lt_self _ kB).trans_le hTH⟩
    linarith [bro (p.i - 1), sq_nonneg p.setup.epsilon]
  have aR4 : T - tau ∈ abg O ∩ auk p.i :=
    ⟨cnO, pMk p c2V.2 aeP
      ⟨by linarith [sq_nonneg p.setup.epsilon], le_rfl⟩⟩
  have bvo : T - tau ∈ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact ⟨cnO.1, sub_le_self _ kB.le⟩
  let q0 : (G.slices (T - tau)).Point :=
    ⟨path.curve tau, path.ay6 tau ⟨kB.le, b18⟩⟩
  let y0 := (H.e9.geometry.ag2 (T - tau)).identification.symm q0
  let x0 := H.e9.history.history.forward (T - tau) bvo y0
  have agN :
      ((H.e9.geometry.ag2 (T - tau)).identification y0).val =
        path.curve tau := congrArg Subtype.val
      ((H.e9.geometry.ag2 (T - tau)).identification.apply_symm_apply q0)
  have hpoint : path.curve tau =
      (⟨T - tau, y0⟩ : H.e9.geometry.toacL.Point) :=
    agN.symm.trans
      ((H.e9.geometry.ag2 (T - tau)).b5T y0)
  have mo : ¬ auT F (T - tau) x0 := by
    intro hpos
    apply cRB
    rw [hpoint]
    exact fun _ => hpos
  have l0G : (F.connection (T - tau)).aF x0 ≤ jUP⁻¹ ^ 2 := by
    rw [hpoint] at nW
    change afA H.e9.geometry.wC
      (⟨T - tau, y0⟩ : H.e9.history.generalized.point) < jUP⁻¹ ^ 2 at nW
    rw [Proofs.M13.dFd H.e9.geometry P.m13,
      ← H.e9.history.aBH (T - tau) bvo] at nW
    exact nW.le
  obtain ⟨e, hbase, hscalar, hRm⟩ := pMl P P44 S p hp
    hB baZ hc aqL akr aix inputs cnO aby aeP x0 mo
    l0G ahL
  have htime : ∀ s ∈ Icc (-d) 0,
      (T - tau) + s / 1 ∈ H.e9.history.generalized.interval := by
    intro s hs
    rw [H.e9.history.aPg]
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2, bro (p.i - 1)]
  have ecF : T - wO (p.i - 1) ≤ T := by
    linarith [bro (p.i - 1)]
  have ko : Icc (T - (T - wO (p.i - 1))) T ⊆
      H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    exact ⟨by linarith [ht.1, bro (p.i - 1)], ht.2⟩
  have hfloor := l0p P inputs.amQ H.e9 path ko
  have ixp : tau + d ≤ T - wO (p.i - 1) := by
    linarith [c2V.2]
  have ixq : tau + d ≤ wO (p.i + 1) :=
    ixp.trans (ecF.trans bo9)
  have hinterior : T - (tau + d) ∈ interior H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    change T - (tau + d) ∈ interior (Icc (0 : ℝ) T)
    rw [interior_Icc]
    constructor
    · linarith [bro (p.i - 1)]
    · linarith
  refine ⟨by linarith, ixp, ixq, hinterior, ?_⟩
  exact pMm P P44 p inputs.old inputs.amQ H.e9 hB path hmin
    kB b18 (ecF.trans bo9) ixq hfloor tO aR4 htime bvo y0 x0 rfl
    hpoint mo e hbase hscalar hRm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIn
    (hC : kD.{u})
    {F : kW.{u}} {O : adG F}
    (a5O : aIo F (abg O))
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r) (hTO : T ∈ abg O)
    {a b : ℝ} (hb : b ∈ Icc (-T) 0) (ha : a ∈ Icc b 0)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = connectedComponent x)
    (hcompact : Qd (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (ahL : T + b / 1 = 0 ∨ ∃ bd8 : T + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (T + b / 1)).carrier],
        ∃ i : Fin (F.event (T + b / 1) bd8).w6,
          (e.forward b ⟨le_rfl, hb.2⟩ '' (U : Set (F.slice T).carrier) ∩
            ((F.event (T + b / 1) bd8).caps i).carrier).Nonempty)
    (ece : a = b ∨ ∀ z : U,
      ¬ auT F (T + a / 1) (e.forward a ha z.val))
    {S : ℝ} {endpoint : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL T 0 S
      ((H.e9.geometry.ag2 T).identification H.center).val endpoint)
    {tau : ℝ} (kB : tau ∈ Ioc 0 S)
    (fX9 : 0 ≤ T - tau) (aeP : T - tau < T + a / 1) :
    ¬ cJ7 H.e9.history.history (path.curve tau) := by
  have hx : x ∈ U := by
    change x ∈ (U : Set (F.slice T).carrier)
    rw [hU]
    exact mem_connectedComponent
  let x0 : U := ⟨x, hx⟩
  have ahM : Icc (T + b) T ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro s hs
    exact ⟨by linarith [hb.1, hs.1], hs.2⟩
  by_cases hab : a = b
  · subst a
    by_cases aDA : b = 0
    · subst b
      obtain ⟨bd8, kS⟩ := Proofs.je.xIX
        hT U e agZ ahL
      let : Nonempty (F.slice T).carrier := ⟨x⟩
      obtain ⟨i, hi⟩ := kS
      have bcj : (connectedComponent
          (H.e9.history.history.forward T H.agF H.center) ∩
          ((F.event T bd8).caps i).carrier).Nonempty := by
        rw [H.bfG, ← hU]
        exact hi
      exact xIE hC H.e9 a5O hTO bd8
        H.agF H.center bcj path kB
    · have fMj : b < 0 := lt_of_le_of_ne hb.2 aDA
      have eN5 : T + b / 1 ≠ 0 := by
        intro hzero
        rw [hzero] at aeP
        exact (not_lt_of_ge fX9) aeP
      obtain ⟨bd8, kS⟩ := ahL.resolve_left eN5
      let : Nonempty (F.slice (T + b / 1)).carrier :=
        ⟨e.forward b ⟨le_rfl, hb.2⟩ x⟩
      obtain ⟨i, hi⟩ := kS
      have bcj : (connectedComponent (e.forward b ⟨le_rfl, hb.2⟩ x0.val) ∩
          ((F.event (T + b / 1) bd8).caps i).carrier).Nonempty := by
        rw [← dUF e U.isOpen hcompact hconnected
          b ⟨le_rfl, hb.2⟩ x0.property]
        exact hi
      have xIY : T + b / 1 ∈ abg O := by
        simp only [abg, mem_Ico, div_one]
        exact ⟨by linarith [hb.1], by linarith [hTO.2]⟩
      exact xIN hC H.e9 a5O fMj
        U hcompact hconnected x0 e ahM agZ H.agF H.center H.bfG
        xIY bd8 bcj path kB aeP
  · have hba : b < a := lt_of_le_of_ne ha.1 (Ne.symm hab)
    have hnot := ece.resolve_left hab
    exact xII H.e9 U hcompact e ahM agZ
      H.agF H.center x0 H.bfG ⟨hba, ha.2⟩ hnot path kB aeP
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem l0T
    (hC : kD.{u}) {F : kW.{u}} {J : Set ℝ}
    (a5O : aIo F J)
    {T s0 b : ℝ} {I : Set ℝ} {V : Set (F.slice T).carrier}
    (hI : Icc s0 0 ⊆ I) (hJ : Icc (T + s0) T ⊆ J)
    (test : rJ F (F.slice T) T 1 I V)
    (fYr : ∀ hs y, y ∈ V → HEq (test.forward 0 hs y) y)
    (x : (F.slice T).carrier) (hx : x ∈ V) (hs0 : s0 ≤ 0)
    (mo : auT F (T + s0 / 1)
      (test.forward s0 (hI ⟨le_rfl, hs0⟩) x))
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qd (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier)) (hxU : x ∈ U)
    (e : rJ F (F.slice T) T 1 (Icc b 0) U) (hb : b ≤ 0)
    (based : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (ahL : T + b / 1 = 0 ∨ ∃ ahL : T + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (T + b / 1)).carrier],
        ∃ i : Fin (F.event (T + b / 1) ahL).w6,
          (e.forward b ⟨le_rfl, hb⟩ '' (U : Set (F.slice T).carrier) ∩
            ((F.event (T + b / 1) ahL).caps i).carrier).Nonempty) :
    b ≤ s0 := by
  by_contra hnot
  have jUX : s0 < b := lt_of_not_ge hnot
  have pMw : 0 ≤ T + s0 / 1 := F.ao7
    (test.afN (mem_image_of_mem _ (hI ⟨le_rfl, hs0⟩)))
  have eN5 : T + b / 1 ≠ 0 := by
    simp only [div_one] at pMw ⊢
    linarith only [pMw, jUX]
  obtain ⟨l0U, hcap⟩ := ahL.resolve_left eN5
  have pMx : b ∈ I := hI ⟨jUX.le, hb⟩
  have hagree : e.forward b ⟨le_rfl, hb⟩ x = test.forward b pMx x :=
    PoincareMT.je.fXl e test hb
      (Subset.refl _) ((Icc_subset_Icc jUX.le le_rfl).trans hI) x hxU x hx
      (eq_of_heq ((based _ x hxU).trans (fYr _ x hx).symm))
  let : Nonempty (F.slice (T + b / 1)).carrier := ⟨e.forward b ⟨le_rfl, hb⟩ x⟩
  obtain ⟨i, hi⟩ := hcap
  have himage := PoincareMT.je.dUF e U.isOpen hcompact
    hconnected b ⟨le_rfl, hb⟩ hxU
  rw [himage, hagree] at hi
  have hbJ : T + b / 1 ∈ J := hJ (by
    simp only [div_one]
    exact ⟨by linarith, by linarith⟩)
  exact pMy hC a5O test hx
    (hI ⟨le_rfl, hs0⟩) pMx jUX hbJ l0U hi mo
theorem l0V
    {F : kW.{u}} {T s0 a b : ℝ}
    {I : Set ℝ} {V : Set (F.slice T).carrier}
    (hI : Icc s0 0 ⊆ I)
    (test : rJ F (F.slice T) T 1 I V)
    (fYr : ∀ hs y, y ∈ V → HEq (test.forward 0 hs y) y)
    (x : (F.slice T).carrier) (hx : x ∈ V) (hs0 : s0 ≤ 0)
    (mo : auT F (T + s0 / 1)
      (test.forward s0 (hI ⟨le_rfl, hs0⟩) x))
    (U : TopologicalSpace.Opens (F.slice T).carrier) (hxU : x ∈ U)
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (based : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (hb : b ≤ s0)
    (aeP : ∀ s ∈ Ico b a, ∀ (hs : s ∈ Icc b 0) (y : U),
      ¬ auT F (T + s / 1) (e.forward s hs y.val)) :
    a ≤ s0 := by
  by_contra hnot
  have xJK : s0 < a := lt_of_not_ge hnot
  have hagree : e.forward s0 ⟨hb, hs0⟩ x =
      test.forward s0 (hI ⟨le_rfl, hs0⟩) x :=
    PoincareMT.je.fXl e test hs0
      (Icc_subset_Icc hb le_rfl) hI x hxU x hx
      (eq_of_heq ((based _ x hxU).trans (fYr _ x hx).symm))
  apply aeP s0 ⟨hb, xJK⟩ ⟨hb, hs0⟩ ⟨x, hxU⟩
  rwa [hagree]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem fYs
    (P : alX.{u}) {F : kW.{u}} {J : Set ℝ}
    (a5O : aIo F J)
    {origin c : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hc : c ≤ 0) (horigin : origin ∈ J)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (q : (F.slice origin).carrier) (xO : U ⊆ connectedComponent q)
    (ahL : ¬ auT F origin q ∨
      ∃ hT : origin ∈ F.lG,
        ∀ [Nonempty (F.slice origin).carrier],
          ∃ i : Fin (F.event origin hT).w6,
            (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty)
    (s : ℝ) (hs : s ∈ Icc c 0) (hs0 : s < 0)
    (x : (F.slice origin).carrier) (hx : x ∈ U) :
    ¬ auT F (origin + s / 1) (e.forward s hs x) := by
  let l07 : (t : ℝ) → (F.slice t).carrier → Prop := fun t y =>
    ¬ auT F t y ∨
      ∃ hT : t ∈ F.lG, ∀ [Nonempty (F.slice t).carrier],
        ∃ i : Fin (F.event t hT).w6,
          (connectedComponent y ∩ ((F.event t hT).caps i).carrier).Nonempty
  have xKc : l07 origin x := by
    rcases ahL with hnot | ⟨hT, hcap⟩
    · exact Or.inl (jTS hnot (xO hx))
    · right
      refine ⟨hT, ?_⟩
      intro hn
      obtain ⟨i, hi⟩ := hcap
      exact ⟨i, by simpa only [connectedComponent_eq (xO hx)] using hi⟩
  have hzero : 0 ∈ Icc c 0 := ⟨hc, le_rfl⟩
  have hpoint : (⟨origin + 0 / 1, e.forward 0 hzero x⟩ :
      (t : ℝ) × (F.slice t).carrier) = ⟨origin, x⟩ := by
    apply Sigma.ext (by simp)
    exact hbase hzero x hx
  have yP : l07 (origin + 0 / 1) (e.forward 0 hzero x) :=
    (congrArg (fun z : (t : ℝ) × (F.slice t).carrier => l07 z.1 z.2) hpoint).mpr xKc
  rcases yP with hnot | ⟨hT, hcap⟩
  · exact xJ9 e hx hs hzero hs0.le hnot
  · let : Nonempty (F.slice (origin + 0 / 1)).carrier := ⟨e.forward 0 hzero x⟩
    obtain ⟨i, hi⟩ := hcap
    exact pMy P.m04 a5O e hx hs hzero hs0
      (by simpa only [zero_div, add_zero] using horigin) hT hi
theorem xKd
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (ab5 : ai7 F)
    (a5O : aIo F (abg O))
    {origin c H B : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hc : c ≤ 0) (acR : 0 ≤ origin + c)
    (horigin : origin ∈ abg O ∩ cu7 p)
    (hH : 0 < H) (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H)
    (hB : wI.bcJ S ≤ B)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (q : (F.slice origin).carrier) (xO : U ⊆ connectedComponent q)
    (ahL : ¬ auT F origin q ∨
      ∃ hT : origin ∈ F.lG,
        ∀ [Nonempty (F.slice origin).carrier],
          ∃ i : Fin (F.event origin hT).w6,
            (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty)
    (z5 : ∀ x ∈ U, (F.connection origin).aF x ≤ 2 * H)
    (tO : 64 * B * H * (-c) ≤ 1) :
    ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤ 4 * H ∧
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤
        13 * max (4 * H) (Real.exp 4) := by
  apply pMC P S p compatible old ab5 e hc hH oW hB
    hbase z5 ?_ ?_ tO
  · intro s hs
    rcases horigin with ⟨horigin, hprefix⟩
    change 0 ≤ origin ∧ origin < O.H at horigin
    change 0 ≤ origin ∧ origin < wO p.i at hprefix
    change (0 ≤ origin + s / 1 ∧ origin + s / 1 < O.H) ∧
      (0 ≤ origin + s / 1 ∧ origin + s / 1 < wO p.i)
    simp only [div_one]
    constructor
    · constructor
      · linarith [hs.1]
      · linarith [hs.2, horigin.2]
    · constructor
      · linarith [hs.1]
      · linarith [hs.2, hprefix.2]
  · intro s hs x hx
    exact fYs P a5O e hc horigin.1 hbase q xO
      ahL s (Ioo_subset_Icc_self hs) hs.2 x hx
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set VectorField
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xoG
    {M : Type u} [Qa M] [T3Space M] [ConnectedSpace M]
    [Qg (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u}) (hg : mC g)
    (hsec : D.ahW) (cover : eSl D)
    (hrank : ∀ x, at3 D x = 1)
    (c2M : ∀ p : auR D,
      ∃ (U : Set M) (V : (y : M) → Qh (𝓡 3) y),
        IsOpen U ∧ p.val.proj ∈ U ∧
        Ql (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
        V p.val.proj = p.val.snd ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          (∀ w, D.e4 y (V y) w = 0) ∧ ∀ w, D.connection V y w = 0)
    (b9 : d9 g) (cQ : b9.epsilon ≤ 1 / 200) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  let := azN D cover.covering
  let := aEW D cover.covering
  let := cuA D cover.covering
  obtain ⟨pf⟩ : Nonempty (am7 D ⁻¹' {b9.center}) :=
    (Nat.card_ne_zero.mp (by rw [cover.fSN]; norm_num)).1
  let p := pf.val
  let g' := b6W D cover.covering
  let W0 := iu7 D cover.covering
  have hg' : mC g' :=
    lWn D cover.covering cover.fSN hg
  have aaL := xpw D cover.covering hrank c2M
  let C := Poincare.atD (Qe ℝ (Fin 3)) p
  let gC := g'.aFF p
  let E := gC.abj
  let W := mpullback (𝓡 3) (𝓡 3) (Subtype.val : C → auR D) W0
  let projection := fun q : C => am7 D q.val
  have xO := xoR g'.abj hg' W0 aaL.1
    (fun q => (aaL.2 q).1) (fun q => (aaL.2 q).2) p
  let : ConnectedSpace C := xO.1
  have yA := xpj D cover p
  have d7 (q : C) (v w : Qh (𝓡 3) q) :
      gC.inner q v w = g.inner (projection q)
        (mfderiv (𝓡 3) (𝓡 3) projection q v) (mfderiv (𝓡 3) (𝓡 3) projection q w) :=
    (yA q).1 v w
  have xpy : E.ahW := by
    intro q v w
    rw [(yA q).2.1 v w]
    exact hsec _ _ _
  have r8 := fj5 D cover.covering p
  have hsurj := ivd D cover.covering cover.fSN p
  have hcover := pcx D
    cover.covering cover.fSN p
  let bP7 := (b9.dD b9.center).1
  let : Nonempty aZ := ⟨bP7⟩
  obtain ⟨q0, hq0⟩ := hsurj (b9.cO (bP7, 0))
  obtain ⟨F, hF, _, _, _, _, adH⟩ := xpz
    D E projection hcover r8 d7 b9 cQ bP7 q0 hq0
  obtain ⟨B, hB, hbound⟩ := xoV
    E (hC.acO 3 C gC E) xO.2.1 xpy W xO.2.2.1
    (fun q => (xO.2.2.2 q).2.1) (fun q => (xO.2.2.2 q).2.2)
    (fun q => (yA q).2.2.1) F hF adH
  refine ⟨B, hB, ?_⟩
  intro x
  obtain ⟨q, rfl⟩ := hsurj x
  exact (yA q).2.2.2 ▸ hbound q
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xqe
    (a5S : afB.{u})
    (S : ℕ → kW.{u}) (C : ℕ → l5.{u})
    (b Q tau r : ℕ → ℝ) (kB : ∀ k, 0 < tau k)
    (V : ∀ k, TopologicalSpace.Opens (C k).carrier) (q : ∀ k, V k)
    (e : ∀ k, rJ (S k) (C k) (b k) (Q k) (Icc (-tau k) 0) (V k))
    (F : ∀ k, bY 3 (V k) (Icc (-tau k) 0))
    (d7 : ∀ k (s : ℝ) (hs : s ∈ Icc (-tau k) 0) (y : V k)
      (v w : Qh (𝓡 3) y),
      ((F k).metric s).inner y v w = (e k).abL s hs y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V k → (C k).carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V k → (C k).carrier) y w))
    {X : Type v} [Qa X] [Qg E X]
    [Qi (𝓡 3) ∞ X] [T2Space X] [T3Space X] [ConnectedSpace X]
    (g : RiemannianMetric 3 X) (D : aO g) (hcomplete : mC g)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ) (hcompact : ∀ j, Qd (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X (V k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i m K, Qd K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (((F k).metric 0).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    (bm6 : ∀ k, (S k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (S k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (S k) (Ico 0 (b k)) (r k)) :
    ∀ x : X, 2 ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = 2 * a5S.setup.epsilon ∧
        D.aF x ≤ (4 * max 1 a5S.setup.C) * D.aF N.center) ∨
        Qd (univ : Set X) := by
  obtain ⟨s, hs, _hs0, htime, psi, iu6, _hpsi_map, qO⟩ :=
    xpf S C b Q tau kB V q e F d7
      g U hU hmono hcover phi hsource c nQ
  let t : ℕ → ℝ := fun k => b k + s k / Q k
  have cQ : 2 * a5S.setup.epsilon < 1 / 2 :=
    (a5S.aiz.fmR.trans
      a5S.aiz.fXa).trans_lt (by norm_num)
  have aeV : a5S.setup.epsilon ≤ 1 / 200 :=
    a5S.aiz.fXb.trans (min_le_left _ _)
  intro x hx
  have ae8 := pFB
    S b t Q r (fun k => (e k).iO) hfloor g D U hU hmono hcover
    psi iu6 c aJM qO x (by linarith) bm6 hC axr
    (fun k => (htime k).1) (fun k => (htime k).2)
  have ahJ (R : ℝ) (hR : 0 < R) : ∃ j, ∀ᶠ k in atTop,
      (ac3 ((S k).metric (t k)) (Q k) (e k).iO).ball (psi k x) R ⊆
        psi k '' U j :=
    lWj
      (fun k => ac3 ((S k).metric (t k)) (Q k) (e k).iO)
      g hcomplete U hU hmono hcover psi iu6 c aJM
      (fun i => qO i 0) x hR
  exact pFo
    S t Q (fun k => (e k).iO) g D U hU hmono hcover hcompact p hp
    psi iu6 c aJM qO x (by linarith) ahJ
    a5S.setup.epsilon_pos cQ aeV a5S.setup.C_pos
    (ae8.mono (fun _ hk => hk.2))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
structure cCj
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    {F₀ : kW.{u}} (O : adG F₀)
    {W : al9 F₀}
    (H : apc W)
    {C₀ : l5.{u}}
    {base Q τ nO : ℝ}
    (U : TopologicalSpace.Opens C₀.carrier)
    (e : abI H.generalized C₀ base Q
      (Icc (-τ) 0) (U : Set C₀.carrier))
    (F : bY 3 U (Icc (-τ) 0))
    {R L eta : ℝ} (C : bm7 (F.metric 0) R) : Prop where
  awR : F₀.n5 = S.setup.n5
  aPY : F₀.aj5 = S.constants
  hC : F₀.parameters.C = S.setup.C
  hBase : base ∈ Ico (wO p.i) O.H
  lWo : 0 ≤ τ
  aN1 : 64 * (τ + 1) ≤ Q
  aAE : B.bo6 ≤ Q
  aCi : nO⁻¹ ^ 2 ≤ Q
  awX : ai7 F₀
  auz : apl F₀
    (abg O ∩ Iio base) nO
  aGp : ∀ u ∈ abg O ∩
    Ico (wO (p.i - 1)) O.H,
    F₀.parameters.delta u ≤ B.delta S.setup.n5 S.constants
  hne : (U : Set C₀.carrier).Nonempty
  htime : ∀ s ∈ Icc (-τ) 0,
    base + s / Q ∈ H.generalized.interval
  hnorm : ∀ (s : ℝ) (hs : s ∈ Icc (-τ) 0) (x : U),
    (F.connection s).iQ x =
      (H.generalized.connection (base + s / Q)).iQ
        (e.forward s hs x.val) / Q
  hL : 1 ≤ L
  bGm : ∀ x : C₀.carrier, x ∈ (U : Set C₀.carrier) →
    bee e x 0 ≤ L
  bCI : aTJ S B * L * τ ≤ 1 / 4
  jh : 0 < eta
  bT5 : bP8 (4 * L / 3) eta ≤ Q
theorem lWN
    {α : Type v} (l : Filter α)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    (P : aBn.{u})
    {τ R L eta : ℝ} (hτ : 0 < τ)
    (F₀ : α → kW.{u})
    (O : ∀ k, adG (F₀ k))
    (W : ∀ k, al9 (F₀ k))
    (H : ∀ k, apc (W k))
    (C₀ : α → l5.{u})
    (base Q nO : α → ℝ)
    (U : ∀ k, TopologicalSpace.Opens (C₀ k).carrier)
    (e : ∀ k, abI (H k).generalized (C₀ k)
      (base k) (Q k) (Icc (-τ) 0) (U k : Set (C₀ k).carrier))
    (F : ∀ k, bY 3 (U k) (Icc (-τ) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (aMv : ∀ᶠ k in l,
      cCj S B p (O k) (H k) (U k) (e k) (F k)
        (τ := τ) (base := base k) (Q := Q k) (nO := nO k)
        (R := R) (L := L) (eta := eta) (C k)) :
    ∀ᶠ k in l, ∀ s ∈ Icc (-τ) 0, ∀ y ∈
      (C k).chart '' Metric.ball 0 R,
      ((F k).connection s).iQ y ≤
        13 * max (4 * L / 3) 1 := by
  filter_upwards [aMv] with k hk
  have h := xs5 S B p (O k)
    hk.awR hk.aPY hk.hC hk.hBase hk.lWo hk.aN1 hk.aAE
    hk.aCi hk.awX hk.auz hk.aGp P (H k) hτ (U k) (e k)
    (F k) hk.htime hk.hnorm hk.hL hk.bGm hk.bCI hk.jh
    hk.bT5 (C k)
  exact h.2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {S : kW.{u}} {W : al9 S}
  (H : apc W) {C : l5.{u}} {b Q τ : ℝ}
  (U : TopologicalSpace.Opens C.carrier)
  (htime : ∀ s ∈ Icc (-τ) 0, b + s / Q ∈ H.generalized.interval)
  (e : abI H.generalized C b Q (Icc (-τ) 0) U)
noncomputable def cu4 :
    rJ S C b Q (Icc (-τ) 0) U :=
  (H.ecm C b Q (Icc (-τ) 0) U ordConnected_Icc U.isOpen htime e).choose
theorem gHt :
    let d := cu4 H U htime e
    (∀ s hs, (fun x : U => d.forward s hs x.val) = fun x : U =>
      H.history.forward (b + s / Q) (htime s hs) (e.forward s hs x.val)) ∧
    ∀ s hs x, x ∈ U → ∀ v w : TangentSpace (𝓡 3) x,
      d.abL s hs x v w = e.abL s hs x v w := by
  have hd := (H.ecm C b Q (Icc (-τ) 0) U
    ordConnected_Icc U.isOpen htime e).choose_spec
  refine ⟨?_, hd.2⟩
  intro s hs
  funext x
  exact hd.1 s hs x.val x.property
theorem pGa (p0 : U)
    (h0 : (0 : ℝ) ∈ Icc (-τ) 0) :
    let j := bXS U p0
      (cu4 H U htime e) h0
    (⟨b, fun x : U => j x⟩ : (t : ℝ) × (U → (S.slice t).carrier)) =
      ⟨b + 0 / Q, fun x : U =>
        H.history.forward (b + 0 / Q) (htime 0 h0) (e.forward 0 h0 x.val)⟩ := by
  have hj := (fmT U p0
    (cu4 H U htime e) h0).2.2
  exact hj.trans (congrArg (fun f : U → (S.slice (b + 0 / Q)).carrier =>
    (⟨b + 0 / Q, f⟩ : (t : ℝ) × (U → (S.slice t).carrier)))
      ((gHt H U htime e).1 0 h0))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrn
    {A R r K v : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hr : 0 < r) (hv : 0 < v)
    (hAR : A ≤ R) (hAr : A + r ≤ R) :
    let cnB := RiemannianMetric.bz2 3 K R v
    ∃ rho : ℝ, 0 < rho ∧ 2 * rho < cnB ∧
      (∀ s : ℝ, |s| ≤ 2 * rho →
        (K * s ^ 2) * Real.exp (max 1 (K * s ^ 2)) ≤ 3) ∧
      ∀ (S : kW.{u}) (C : l5.{u})
        (b Q tau : ℝ) (U : TopologicalSpace.Opens C.carrier) (p0 : U)
        (e : rJ S C b Q (Icc (-tau) 0) U)
        (h0 : (0 : ℝ) ∈ Icc (-tau) 0) (F : bY 3 U (Icc (-tau) 0)),
        (∀ (x : U) (w z : TangentSpace (𝓡 3) x),
          (F.metric 0).inner x w z = e.abL 0 h0 x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x z)) →
        (∀ x : U, (F.connection 0).iQ x =
          (S.connection (b + 0 / Q)).iQ (e.forward 0 h0 x.val) / Q) →
        (S.metric b).ball (bXS U p0 e h0 p0)
          (6 * R / Real.sqrt Q) ⊆
            range (fun x : U => bXS U p0 e h0 x) →
        (∀ z ∈ (S.metric b).ball (bXS U p0 e h0 p0)
            (5 * R / Real.sqrt Q),
          (S.connection b).iQ z ≤ K * Q) →
        ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤ m7 (S.metric b)
          ((S.metric b).ball (bXS U p0 e h0 p0)
            (r / Real.sqrt Q)) →
        ∃ cover : ewZ (F.metric 0) p0 A cnB rho
            (⌈RiemannianMetric.akE 3 K (3 * A) /
              RiemannianMetric.akE 3 K (min (A / 2) (rho / 4) / 2)⌉₊ + 1),
          ∀ i, ∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ w : E,
            (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤
              (F.metric 0).c7 (cover.chart i).chart x w w ∧
            (F.metric 0).c7 (cover.chart i).chart x w w ≤
              (9 / 4 : ℝ) * ‖w‖ ^ 2 := by
  classical
  let cnB := RiemannianMetric.bz2 3 K R v
  have hR : 0 < R := hA.trans_le hAR
  have ivu : 0 < cnB := RiemannianMetric.dyU 3 K hR v
  have afd1 : cnB < R := RiemannianMetric.dOe 3 K hR v
  obtain ⟨rho, jD, atx, cQ⟩ :=
    RiemannianMetric.fa7 ivu K
  refine ⟨rho, jD, atx, cQ, ?_⟩
  intro S C b Q tau U p0 e h0 F d7 hnorm hcover kq hvol
  let j := bXS U p0 e h0
  have hj := fmT U p0 e h0
  have hm := jTg U p0 e h0 F d7 hnorm
  have hb : b ∈ S.vO := by
    simpa only [zero_div, add_zero] using e.afN ⟨0, h0, rfl⟩
  have buffers := pGB (F.metric 0) (F.connection 0)
    (S.metric b) (S.connection b) j hj.1 e.iO hR (by linarith : r ≤ R)
    hm.1 hm.2 p0 (S.aLV b hb) (hj.2.1.symm ▸ hcover) kq hvol
  have normal := xs6 U p0 e h0 F d7 hnorm
    hK hA hr hv hAR hAr hcover kq hvol
  have hball : (F.metric 0).ball p0 (5 * A) ⊆ (F.metric 0).ball p0 (5 * R) := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hcompact : IsCompact (closure ((F.metric 0).ball p0 (5 * A))) :=
    buffers.1.of_isClosed_subset isClosed_closure (closure_mono hball)
  obtain ⟨cover⟩ := xs7
    (F.metric 0) (F.connection 0) p0 hA jD (by linarith : rho / 4 < cnB)
    hK hcompact (fun x hx => buffers.2.1 x (hball hx))
    (fun x hx => by obtain ⟨C, hC, _⟩ := normal.2.2 x hx; exact ⟨C, hC⟩)
  refine ⟨cover, ?_⟩
  intro i x hx w
  apply (cover.chart i).pGq (F.connection 0) atx cQ ?_ hx w
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  have eNU : (cover.chart i).chart z ∈
      (F.metric 0).ball (cover.chart i).centre cnB := by
    rw [← (cover.chart i).target]
    exact (cover.chart i).chart.map_source ((cover.chart i).source.symm ▸ hz)
  apply buffers.2.1
  calc
    (F.metric 0).edist p0 ((cover.chart i).chart z) ≤
        (F.metric 0).edist p0 (cover.chart i).centre +
          (F.metric 0).edist (cover.chart i).centre ((cover.chart i).chart z) :=
      M36.cuN (F.metric 0) _ _ _
    _ < ENNReal.ofReal A + ENNReal.ofReal cnB :=
      ENNReal.add_lt_add (cover.cRo i) eNU
    _ = ENNReal.ofReal (A + cnB) := (ENNReal.ofReal_add hA.le ivu.le).symm
    _ ≤ ENNReal.ofReal (5 * R) := ENNReal.ofReal_le_ofReal (by linarith)
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.amn
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
private theorem pXs
    {X : Type*} [Qa X]
    [Qg (Qe ℝ (Fin 3)) X] [Qi (𝓡 3) ∞ X]
    (h : RiemannianMetric 3 X) :
    vX (fun x (v : Fin 2 → Qh (𝓡 3) x) =>
      h.inner x (v 0) (v 1)) := by
  constructor
  · intro x
    refine ⟨{ toFun := fun v => h.inner x (v 0) (v 1)
              map_update_add' := ?_
              map_update_smul' := ?_ }, fun _ => rfl⟩
    · intro _ v i a b
      fin_cases i <;> simp [Function.update, map_add]
    · intro _ v i c a
      fin_cases i <;> simp [Function.update, map_smul]
  · intro U hU X hX x hx
    have hpair := ((h.contMDiff x).clm_bundle_apply
      ((hX 0 x hx).contMDiffAt (hU.mem_nhds hx))).clm_bundle_apply
      ((hX 1 x hx).contMDiffAt (hU.mem_nhds hx))
    exact (contMDiffAt_totalSpace.mp hpair).2.contMDiffWithinAt
theorem gEP : vX N.aUL :=
  (pXs N.aOH).sub (pXs N.afY)
theorem yeM (j : ℕ) :
    vX
      (N.aCP.aaC N.aUL j) :=
  N.aCP.bdw N.gEP j
theorem yeN (j : ℕ) (hj : j ≤ ⌊epsilon⁻¹⌋₊)
    (x : N.model.carrier) (v : Fin (2 + j) → Qh (𝓡 3) x) :
    |N.aCP.aaC N.aUL j x v| ≤
      epsilon * ∏ i, N.afY.cV x (v i) := by
  obtain ⟨A, hA⟩ := (N.yeM j).1 x
  have he := bSa N.afY _ x A hA v
  exact he.trans (mul_le_mul_of_nonneg_right (N.yeK j hj x).le
    (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
theorem yeI (hepsilon : epsilon ≤ 1 / 200)
    (j : ℕ) (hj : j ≤ 2) (x : N.model.carrier)
    (v : Fin (2 + j) → Qh (𝓡 3) x) :
    |N.aCP.aaC N.aUL j x v| ≤
      epsilon * ∏ i, N.afY.cV x (v i) :=
  N.yeN j (hj.trans (N.yeL hepsilon)) x v
end PoincareMT.amn
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : Nat}
  (Q : a0S S N C F0 k)
theorem ipW (n : Nat) {a b : Real}
    (hfree : Disjoint Q.a1U (Ioc a b)) :
    Disjoint (Q.flow n).lG (Ioc a b) :=
  hfree.mono_left (fun _ ht => Q.lKg n ht)
theorem evX {a b : Real} (hJ : Icc a b ⊆ Ici 0)
    {t : Real} (ht : t ∈ Icc a b) :
    t ∈ (Q.flow (Q.aBG b)).vO :=
  Q.fUf _ (hJ ht)
    (ht.2.trans_lt (Q.pnD b))
noncomputable def jNw (a b : Real) (hab : a < b)
    (hJ : Icc a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioc a b)) :
    az4 (Q.flow (Q.aBG b)).slice
      (Q.flow (Q.aBG b)).metric a b :=
  (Q.flow (Q.aBG b)).am3 a b hab
    (fun _ ht => Q.evX hJ ht) (Q.ipW _ hfree)
noncomputable def wDG (a b : Real) (hab : a < b)
    (hJ : Icc a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioc a b)) :
    az4.bDg (Q.jNw a b hab hJ hfree)
      Q.aMG Q.cSQ
      (Q.a3h (Q.aBG b) a
        (Q.evX hJ ⟨le_rfl, hab.le⟩)).symm :=
  az4.bDg.wDH (Q.jNw a b hab hJ hfree)
    Q.aMG Q.cSQ
    (Q.a3h (Q.aBG b) a
      (Q.evX hJ ⟨le_rfl, hab.le⟩)).symm
    (fun t => Q.a3h (Q.aBG b) t.1
      (Q.evX hJ t.2))
    (fun x => Diffeomorph.apply_symm_apply _ x)
    (fun t x v w => Q.gEq (Q.aBG b) t.1
      (Q.evX hJ t.2) x v w)
noncomputable def fk3 (a b : Real) (hab : a < b)
    (hJ : Icc a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioc a b)) :
    az4 Q.aMG Q.cSQ a b :=
  az4.pullback (Q.jNw a b hab hJ hfree)
    (Q.wDG a b hab hJ hfree)
theorem lKk (a b : Real) (hab : a < b)
    (hJ : Icc a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioc a b))
    (s t : Icc a b) (x : (Q.aMG s.1).carrier) :
    (Q.fk3 a b hab hJ hfree).transport s t x =
      Q.a3h (Q.aBG b) t.1 (Q.evX hJ t.2)
        ((Q.jNw a b hab hJ hfree).transport s t
          ((Q.a3h (Q.aBG b) s.1
            (Q.evX hJ s.2)).symm x)) :=
  az4.wDI _ _ s t x
theorem pnB (a b : Real) (hab : a < b)
    (hJ : Icc a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioc a b))
    (n : Nat) (c d : Real) (hcd : c < d)
    (hK : Icc c d ⊆ (Q.flow n).vO)
    (aGM : Disjoint (Q.flow n).lG (Ioc c d))
    (s t : Real) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Icc c d) (ht' : t ∈ Icc c d)
    (x : ((Q.flow n).slice s).carrier) :
    (Q.fk3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (Q.a3h n s (hK hs') x) =
        Q.a3h n t (hK ht')
          (((Q.flow n).am3 c d hcd hK aGM).transport
            ⟨s, hs'⟩ ⟨t, ht'⟩ x) := by
  rw [Q.lKk]
  exact Q.pnx (Q.aBG b) n a b c d
    hab (fun _ ht => Q.evX hJ ht) (Q.ipW _ hfree)
    hcd hK aGM s t hs ht hs' ht' _ x
    (Diffeomorph.apply_symm_apply _ _)
theorem wC9 (a b c d : Real)
    (hab : a < b) (hJ : Icc a b ⊆ Ici 0)
    (hfree : Disjoint Q.a1U (Ioc a b))
    (hcd : c < d) (hK : Icc c d ⊆ Ici 0)
    (aGM : Disjoint Q.a1U (Ioc c d))
    (s t : Real) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Icc c d) (ht' : t ∈ Icc c d)
    (x : (Q.aMG s).carrier) :
    (Q.fk3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩ x =
      (Q.fk3 c d hcd hK aGM).transport ⟨s, hs'⟩ ⟨t, ht'⟩ x := by
  rw [Q.lKk, Q.lKk]
  apply Q.pnx (Q.aBG b) (Q.aBG d)
    a b c d hab (fun _ ht => Q.evX hJ ht)
    (Q.ipW _ hfree)
    hcd (fun _ ht => Q.evX hK ht) (Q.ipW _ aGM)
    s t hs ht hs' ht'
  rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
noncomputable def cSR (T : ℝ) (hT : T ∈ Q.a1U)
    [IsEmpty (Q.aMG T).carrier] :
    aTG (Q.flow (Q.aBG T)).parameters
      (Q.flow (Q.aBG T)).slice
      (Q.flow (Q.aBG T)).metric T := by
  letI := Q.gEo T hT
  exact (Q.flow (Q.aBG T)).aPe T
    (Q.cnc T hT)
theorem jNu (T : ℝ) (hT : T ∈ Q.a1U)
    [IsEmpty (Q.aMG T).carrier]
    (t : Set.Ico (Q.cSR T hT).kQ T) :
    t.1 ∈ (Q.flow (Q.aBG T)).vO := by
  let := Q.gEo T hT
  exact (Q.flow (Q.aBG T)).fUg T
    (Q.cnc T hT) t.2
noncomputable def lKi (T : ℝ) (hT : T ∈ Q.a1U)
    [IsEmpty (Q.aMG T).carrier]
    (t : Set.Ico (Q.cSR T hT).kQ T) :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow (Q.aBG T)).slice t.1).carrier
      (Q.aMG t.1).carrier ∞ :=
  Q.a3h _ t.1 (Q.jNu T hT t)
noncomputable def ipT (T : ℝ) (hT : T ∈ Q.a1U)
    [IsEmpty (Q.aMG T).carrier] :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow (Q.aBG T)).slice
        (Q.cSR T hT).kQ).carrier
      (Q.aMG (Q.cSR T hT).kQ).carrier ∞ :=
  Q.lKi T hT
    ⟨(Q.cSR T hT).kQ, le_rfl,
      (Q.cSR T hT).ag9⟩
noncomputable def wDr
    (T : ℝ) (hT : T ∈ Q.a1U) [IsEmpty (Q.aMG T).carrier] :
    aTG.bDg (Q.cSR T hT)
      Q.aMG Q.cSQ (Q.ipT T hT).symm where
  aTH := Q.lKi T hT
  fUd := (Q.ipT T hT).apply_symm_apply
  ipL t x v w :=
    Q.gEq _ t.1 (Q.jNu T hT t) x v w
noncomputable def wDs
    (m13 : avd.{u} 3)
    (T : ℝ) (hT : T ∈ Q.a1U) [IsEmpty (Q.aMG T).carrier] :
    aTG (Q.flow (Q.aBG T)).parameters
      Q.aMG Q.cSQ T :=
  aTG.bDg.toEvent m13
    (Q.cSR T hT) (Q.wDr T hT)
noncomputable def dTM
    (m13 : avd.{u} 3)
    (T : ℝ) (hT : T ∈ Q.a1U) [IsEmpty (Q.aMG T).carrier] :
    aTG F0.parameters Q.aMG Q.cSQ T :=
  (Q.wDs m13 T hT).ipU (Q.a1T _)
variable (m13 : avd.{u} 3)
  (T : ℝ) (hT : T ∈ Q.a1U) [IsEmpty (Q.aMG T).carrier]
@[simp] theorem ae7N :
    (Q.dTM m13 T hT).kQ =
      (Q.cSR T hT).kQ := rfl
@[simp] theorem ae7O :
    (Q.dTM m13 T hT).aRp =
      (Q.cSR T hT).aRp := rfl
@[simp] theorem ae7P :
    (Q.dTM m13 T hT).bJi =
      (Q.cSR T hT).bJi := rfl
@[simp] theorem pnA
    (t : Set.Ico (Q.cSR T hT).kQ T)
    (x : (Q.aMG (Q.cSR T hT).kQ).carrier) :
    (Q.dTM m13 T hT).abr t x =
      Q.lKi T hT t
        ((Q.cSR T hT).abr t
          ((Q.ipT T hT).symm x)) := rfl
theorem wDi :
    cSL (Q.dTM m13 T hT) := by
  apply aTG.wDt
  apply aTG.bDg.toEvent_terminalPolicy
  let := Q.gEo T hT
  exact (Q.a6U (Q.aBG T)).vanishing T
    (Q.eTp T hT) (Q.cnc T hT)
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem yop (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (p : ℕ → zH G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn (fun k r => (p k).curve (r ^ 2)) gamma atTop (Icc 0 (Real.sqrt tau)))
    {D : ℝ} (zQ : ∀ k,
      IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ r in 0..Real.sqrt tau, k6.aFz (p k) r) ≤ D)
    (afT : Tendsto (fun k => ag5 G (p k)) atTop
      (𝓝 (aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau))))) :
    ContMDiffOn (𝓘(ℝ, ℝ)) (gI 3) ∞ gamma (Icc 0 (Real.sqrt tau)) := by
  have hS : 0 < Real.sqrt tau := Real.sqrt_pos.mpr kB
  have agG : Real.sqrt tau / 2 ∈ Ioo 0 (Real.sqrt tau) :=
    ⟨half_pos hS, half_lt_self hS⟩
  obtain ⟨R, hR, _⟩ := mag j5 agG p gamma kN hlim zQ afT
  have p0d : R.node 0 < R.node (Fin.last R.count) := by rw [R.first, R.last]; exact hS
  have aqP (j : Fin R.count) (hj : R.node j.castSucc < R.node j.succ) :=
    p0c j5 kB gamma kN lB R hfinite hR j hj
  intro s hs
  by_cases hzero : s = 0
  · subst s
    obtain ⟨j, hj, hz⟩ := l96 R.node R.monotone p0d
      (by simpa only [R.first, R.last] using hs)
    have hleft : R.node j.castSucc = 0 := le_antisymm hz.1
      (by simpa only [R.first] using R.monotone (Fin.zero_le j.castSucc))
    have iJ : Icc (R.node j.castSucc) (R.node j.succ) ∈ 𝓝[Icc 0 (Real.sqrt tau)] 0 := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      refine ⟨Iio (R.node j.succ), Iio_mem_nhds (by simpa only [hleft] using hj), ?_⟩
      intro z hz
      exact ⟨by simpa only [hleft] using hz.2.1, hz.1.le⟩
    exact (aqP j hj 0 hz).mono_of_mem_nhdsWithin iJ
  · by_cases hlast : s = Real.sqrt tau
    · subst s
      obtain ⟨j, hj, hz⟩ := l96 R.node R.monotone p0d
        (by simpa only [R.first, R.last] using hs)
      have hright : R.node j.succ = Real.sqrt tau := le_antisymm
        (by simpa only [R.last] using R.monotone (Fin.le_last j.succ)) hz.2
      have iJ : Icc (R.node j.castSucc) (R.node j.succ) ∈
          𝓝[Icc 0 (Real.sqrt tau)] (Real.sqrt tau) := by
        apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        refine ⟨Ioi (R.node j.castSucc), Ioi_mem_nhds (by simpa only [hright] using hj), ?_⟩
        intro z hz
        exact ⟨hz.1.le, by simpa only [hright] using hz.2.2⟩
      exact (aqP j hj _ hz).mono_of_mem_nhdsWithin iJ
    · have hsint : s ∈ Ioo 0 (Real.sqrt tau) :=
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hzero), lt_of_le_of_ne hs.2 hlast⟩
      obtain ⟨Q, hQ, j, hjs, hsj⟩ := mag j5 hsint p gamma
        kN hlim zQ afT
      have hq := p0c j5 kB gamma kN lB Q
        hfinite hQ j (hjs.trans hsj)
      exact ((hq s ⟨hjs.le, hsj.le⟩).contMDiffAt (Icc_mem_nhds hjs hsj)).contMDiffWithinAt
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (dFd)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
theorem yl4
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {D : bcN F O} (H : ccb D)
    (bT7 : wO p.i ≤ D.time)
    (C : blj H.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((H.e9.geometry.ag2 D.time).identification H.center).val)
    (avZ : C.barrier = aPZ p)
    (M : dUS H.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((H.e9.geometry.ag2 D.time).identification H.center).val C)
    (positive : pZg H)
    (ahL : ∀ (s : ℝ) (hs : s ∈ F.lG)
      [Nonempty (F.slice s).carrier], s ∈ abg O →
      wO (p.i - 1) ≤ s →
      ∀ i : Fin (F.event s hs).w6,
      ∀ y ∈ ((F.event s hs).caps i).carrier,
        c / (2 * (F.parameters.h s) ^ 2) ≤ (F.connection s).aF y) :
    Nonempty (eyo H (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon))
      (p.kappa (Fin.last p.i) * bJB B (p.r (Fin.last p.i)) ^ 3 / 8)) := by
  let G := H.e9.geometry.toacL
  let r := p.r (Fin.last p.i)
  let d := a60 B r
  have dFf : 0 < r := p.r_pos _
  have hd : 0 < d := fYp hB dFf
  have xI0 : d ≤ p.setup.epsilon ^ 2 := by
    apply (ixo hB dFf).le.trans
    apply (l0F hB dFf).trans
    exact (sq_le_sq₀ dFf.le p.setup.epsilon_pos.le).mpr (p.bd5 _)
  have bo9 : D.time ≤ wO (p.i + 1) :=
    D.agF.2.le.trans inputs.b62.2
  obtain ⟨endpoint, path, hmin, tO, tau, c2V, aeP, nW⟩ :=
    H.ymJ P p inputs.old bT7 bo9 C M
  have iw7 : p.setup.epsilon ^ 2 ≤ tau :=
    (le_max_left _ _).trans c2V.1
  have kB : 0 < tau := (sq_pos_of_pos p.setup.epsilon_pos).trans_le iw7
  have b18 : tau ≤ D.time - wO (p.i - 1) := by
    linarith [c2V.2, sq_nonneg p.setup.epsilon]
  have aby : wO (p.i - 1) + p.setup.epsilon ^ 2 ≤ D.time - tau := by
    linarith [c2V.2]
  have cnO : D.time - tau ∈ abg O := by
    refine ⟨?_, ?_⟩
    · linarith [bro (p.i - 1), sq_nonneg p.setup.epsilon]
    · exact (sub_lt_self _ kB).trans D.agF.2
  have aR4 : D.time - tau ∈ abg O ∩ auk p.i :=
    ⟨cnO, pMk p c2V.2 aeP
      ⟨by linarith [sq_nonneg p.setup.epsilon], le_rfl⟩⟩
  have bvo : D.time - tau ∈ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact ⟨cnO.1, sub_le_self _ kB.le⟩
  let q0 : (G.slices (D.time - tau)).Point :=
    ⟨path.curve tau, path.ay6 tau ⟨kB.le, b18⟩⟩
  let y0 := (H.e9.geometry.ag2 (D.time - tau)).identification.symm q0
  let x0 := H.e9.history.history.forward (D.time - tau) bvo y0
  have agN :
      ((H.e9.geometry.ag2 (D.time - tau)).identification y0).val =
        path.curve tau := by
    exact congrArg Subtype.val
      ((H.e9.geometry.ag2 (D.time - tau)).identification.apply_symm_apply q0)
  have hpoint : path.curve tau =
      (⟨D.time - tau, y0⟩ : H.e9.geometry.toacL.Point) :=
    agN.symm.trans
      ((H.e9.geometry.ag2 (D.time - tau)).b5T y0)
  have mo : ¬ auT F (D.time - tau) x0 := by
    apply positive tau kB bvo y0
    rw [agN]
    exact ⟨k6.cmv path tau kB b18⟩
  have l0G : (F.connection (D.time - tau)).aF x0 ≤ r⁻¹ ^ 2 := by
    rw [hpoint] at nW
    change afA H.e9.geometry.wC
      (⟨D.time - tau, y0⟩ : H.e9.history.generalized.point) < r⁻¹ ^ 2 at nW
    rw [M13.dFd H.e9.geometry P.m13,
      ← H.e9.history.aBH (D.time - tau) bvo] at nW
    exact nW.le
  obtain ⟨e, hbase, hscalar, hRm⟩ := pMl P P44 S p hp
    hB baZ hc hr akr aix inputs cnO aby aeP x0 mo l0G
    ahL
  have htime : ∀ s ∈ Icc (-d) 0,
      (D.time - tau) + s / 1 ∈ H.e9.history.generalized.interval := by
    intro s hs
    rw [H.e9.history.aPg]
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2, bro (p.i - 1)]
  have ecF : D.time - wO (p.i - 1) ≤ D.time := by
    linarith [bro (p.i - 1)]
  have ko :
      Icc (D.time - (D.time - wO (p.i - 1))) D.time ⊆
        H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    refine ⟨?_, ht.2⟩
    linarith [ht.1, bro (p.i - 1)]
  have hfloor := l9w P inputs.old H.e9 path
    D.agF ecF ko
  have ixp : tau + d ≤ D.time - wO (p.i - 1) := by
    linarith [c2V.2]
  have ixq : tau + d ≤ wO (p.i + 1) :=
    ixp.trans (ecF.trans bo9)
  obtain ⟨A, hA, hne, z9, arf⟩ := pMm P P44 p inputs.old
    inputs.amQ H.e9 hB path hmin kB b18 (ecF.trans bo9) ixq
    hfloor tO aR4 htime bvo y0 x0 rfl hpoint mo e hbase hscalar hRm
  have hinterior : D.time - (tau + d) ∈ interior H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    change D.time - (tau + d) ∈ interior (Icc (0 : ℝ) D.time)
    rw [interior_Icc]
    constructor
    · linarith [bro (p.i - 1)]
    · linarith
  exact yme P p inputs.old H C avZ M
    (by linarith : p.setup.epsilon ^ 2 ≤ tau + d) ixp ixq hinterior A hA hne
    z9 (fun q hq => by
      obtain ⟨comparison, mK⟩ := arf q hq
      exact ⟨comparison, mK.le⟩)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1O
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) (k : ℕ) (x : H.aej g9) :
    ((H.am8 g9).connection t).aah k x =
      (H.reference.flow.connection t).aah k (x : M) := by
  apply ((H.am8 g9).connection t).ckG
    (H.reference.flow.connection t) (f := Subtype.val) isOpen_univ
    ((Poincare.auM (𝓡 3) (H.aej g9)).contMDiff.contMDiffOn)
    ?_ ?_ k (mem_univ x)
  · intro y _
    rw [Poincare.Geometry.Manifold.ahV.a6g]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · intro y _ v w
    rw [Poincare.Geometry.Manifold.ahV.a6g]
    exact H.dqZ g9 ht y v w
theorem l45
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qd A) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico s T, ∀ x ∈ A,
        ((H.am8 g9).connection t).aah k x ≤ C := by
  obtain ⟨s, hs, hsT, hbound⟩ := H.pRN g9
    (hA.image continuous_subtype_val) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  refine ⟨s, hs, hsT, fun k => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound k
  refine ⟨C, hC, fun t ht x hx => ?_⟩
  rw [H.x1O g9 ht.2.ne]
  exact hbound t ht x (mem_image_of_mem _ hx)
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.amn
open aho.byV
variable {M : Type*} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem x1W (N : amn g epsilon)
    (x : N.model.carrier) (v : Qh (𝓡 3) x) :
    |N.aOH.inner x v v - N.afY.inner x v v| ≤
      epsilon * N.afY.inner x v v := by
  let E : r6 3 N.model.carrier 2 := fun y w =>
    N.aOH.inner y (w 0) (w 1) - N.afY.inner y (w 0) (w 1)
  have hs : vX E :=
    (Poincare.bY.ad8.bES N.aOH).sub
      (Poincare.bY.ad8.bES N.afY)
  obtain ⟨A, hA⟩ := hs.1 x
  have h := bSa N.afY E x A hA (fun _ => v)
  have hn : ∏ _ : Fin 2, N.afY.cV x v = N.afY.inner x v v := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (Real.sqrt (N.afY.inner x v v)) ^ 2 = _
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · simp [hv]
    · exact (N.afY.pos x v hv).le
  rw [hn] at h
  have hnorm : N.afY.acp E x ≤ epsilon :=
    (N.l49 (r := 0) (Nat.zero_le _) x).le
  have hnonneg : 0 ≤ N.afY.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (N.afY.pos x v hv).le
  exact h.trans (mul_le_mul_of_nonneg_right hnorm hnonneg)
theorem x1T (N : amn g epsilon)
    (hepsilon : epsilon ≤ c28)
    {f : Qe ℝ (Fin 3) → N.model.carrier}
    (d7 : ∀ v w : Qe ℝ (Fin 3),
      b65.inner 0 v w = N.afY.inner (f 0)
        (mfderiv (𝓡 3) (𝓡 3) f 0 v) (mfderiv (𝓡 3) (𝓡 3) f 0 w))
    (v : Qe ℝ (Fin 3)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ N.aOH.c7 f 0 v v ∧
      N.aOH.c7 f 0 v v ≤ 2 * ‖v‖ ^ 2 := by
  have h := N.x1W (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 v)
  rw [← d7 v v, x1P, real_inner_self_eq_norm_sq] at h
  change |N.aOH.c7 f 0 v v - ‖v‖ ^ 2| ≤
    epsilon * ‖v‖ ^ 2 at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have he : epsilon ≤ 1 / 200 := hepsilon.trans l47
  have cQ := mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)
  constructor <;> linarith [sq_nonneg ‖v‖]
end PoincareMT.amn
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aho.byV
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
theorem x2b
    {g₀ : RiemannianMetric 3 E} (D₀ : aO g₀) (p : E) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [Qa X] [Qg E X] [Qi (𝓡 3) ∞ X]
        {g h : RiemannianMetric 3 X} (D : aO g)
        {f : E → X} {U : Set E}, IsOpen U → p ∈ U →
        Ql (𝓡 3) (𝓡 3) ∞ f U →
        (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) →
        (∀ y ∈ U, ∀ v w : E, g₀.inner y v w = g.inner (f y)
          (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w)) →
        ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ r ≤ m, g.acp (D.aaC (k := 2)
          (fun y v => h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) (f p) ≤ ρ) →
        ‖iteratedFDeriv ℝ m (h.c7 f - g₀.jd) p‖ ≤ C * ρ := by
  obtain ⟨C, hC, hbound⟩ := x1Z D₀ p m
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ g h D f U hU hp hf hinv d7 ρ hρ lZ
  have hB : ContDiffOn ℝ ∞ (h.c7 f - g₀.jd) U := by
    intro y hy
    exact ((h.aii (hf.contMDiffAt (hU.mem_nhds hy))).sub
      (g₀.afL y)).contDiffWithinAt
  obtain ⟨B, aHj, heq⟩ := adY.flp hU hB hp
  obtain ⟨V, asj, hV, hpV⟩ := mem_nhds_iff.mp (inter_mem heq (hU.mem_nhds hp))
  have nQ (r : ℕ) : g₀.acp (D₀.aaC (k := 2)
      (fun y v => B y (v 0) (v 1)) r) p =
      g.acp (D.aaC (k := 2)
        (fun y v => h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) (f p) := by
    apply l48 D₀ D hV
      (hf.mono (fun y hy => (asj hy).2))
      (fun y hy => hinv y (asj hy).2) (fun y hy => d7 y (asj hy).2)
      (adY.ebg aHj)
      ((Poincare.bY.ad8.bES h).sub
        (Poincare.bY.ad8.bES g))
      (fun y hy v => ?_) r hpV
    rw [(asj hy).1]
    change h.inner (f y) _ _ - g₀.inner y (v 0) (v 1) = _
    rw [d7 y (asj hy).2]
    rfl
  have h := hbound B aHj ρ hρ (fun r hr => (nQ r).trans_le (lZ r hr))
  rwa [(heq.iteratedFDeriv ℝ m).eq_of_nhds] at h
theorem x1R (m : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧
      ∀ {X : Type u} [Qa X] [Qg E X] [Qi (𝓡 3) ∞ X]
        {g : RiemannianMetric 3 X} {epsilon : ℝ} (N : amn g epsilon),
        epsilon ≤ 1 → m ≤ ⌊epsilon⁻¹⌋₊ → ∀ x : N.model.carrier,
        ∃ (U : Set E) (f : E → N.model.carrier), IsOpen U ∧ (0 : E) ∈ U ∧ f 0 = x ∧
          Ql (𝓡 3) (𝓡 3) ∞ f U ∧
          (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) ∧
          (∀ y ∈ U, ∀ v w : E, b65.inner y v w =
            N.afY.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
              (mfderiv (𝓡 3) (𝓡 3) f y w)) ∧
          ∀ j ≤ m,
            ‖iteratedFDeriv ℝ j (N.aOH.c7 f) 0‖ ≤ Z := by
  classical
  choose C hC bpU using fun j : Fin (m + 1) =>
    x2b.{u} b65.abj 0 j
  let Z : ℝ := 1 + ∑ j : Fin (m + 1),
    (C j + ‖iteratedFDeriv ℝ j b65.jd 0‖)
  have hZ : 0 < Z := by
    have hsum : 0 ≤ ∑ j : Fin (m + 1),
        (C j + ‖iteratedFDeriv ℝ j b65.jd 0‖) :=
      Finset.sum_nonneg (fun j _ => add_nonneg (hC j).le (norm_nonneg _))
    dsimp [Z]
    linarith
  refine ⟨Z, hZ, ?_⟩
  intro X _ _ _ g epsilon N hepsilon hm x
  let : CompactSpace N.model.carrier := isCompact_univ_iff.mp N.bSX
  obtain ⟨U, f, hU, hzero, hfzero, hf, hinv, d7⟩ :=
    x1Q N.aCP N.bPl x
  refine ⟨U, f, hU, hzero, hfzero, hf, hinv, d7, ?_⟩
  intro j hj
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have yJ := bpU j' N.aCP hU hzero hf hinv d7
    epsilon N.epsilon_pos.le (fun r hr =>
      (N.l49 (by dsimp [j'] at hr; omega) (f 0)).le)
  have aB6 := N.aOH.aii
    (hf.contMDiffAt (hU.mem_nhds hzero))
  change ‖iteratedFDeriv ℝ j (fun y => N.aOH.c7 f y -
    b65.jd y) 0‖ ≤ C j' * epsilon at yJ
  rw [fun_iteratedFDeriv_sub_apply
    (aB6.of_le (by exact_mod_cast le_top))
    ((b65.afL 0).of_le
      (by exact_mod_cast le_top))] at yJ
  have hnorm := norm_le_norm_sub_add
    (iteratedFDeriv ℝ j (N.aOH.c7 f) 0)
    (iteratedFDeriv ℝ j b65.jd 0)
  have hsum := Finset.single_le_sum
    (fun l _ => add_nonneg (hC l).le
      (norm_nonneg (iteratedFDeriv ℝ l b65.jd 0)))
    (Finset.mem_univ j')
  have cQ : C j' * epsilon ≤ C j' :=
    (mul_le_mul_of_nonneg_left hepsilon (hC j').le).trans_eq (mul_one _)
  dsimp only [Z]
  exact (hnorm.trans (add_le_add (yJ.trans cQ) le_rfl)).trans
    (hsum.trans (le_add_of_nonneg_left zero_le_one))
end PoincareMT.aho.byV
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.amn
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qa M] [Qg E M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem x1V (N : amn g epsilon)
    (x : N.model.carrier) : (mfderiv (𝓡 3) (𝓡 3) N.forward x).IsInvertible := by
  let L : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) N.forward x
  have hi : Function.Injective L := N.flH x
  have hs : Function.Surjective L := LinearMap.surjective_of_injective
    (f := L.toLinearMap) hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
theorem x1S (N : amn g epsilon)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) :
    (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) x).IsInvertible := by
  rw [mfderiv_comp x ((N.aa6 (f x)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  exact (N.x1V (f x)).comp (hi x hx)
theorem pSQ
    (N : amn g epsilon)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f U) {x : E} (hx : x ∈ U) :
    N.aOH.c7 f x =
      N.scale • g.c7 (N.forward ∘ f) x := by
  ext v w
  change N.scale * g.inner (N.forward (f x))
    (mfderiv (𝓡 3) (𝓡 3) N.forward (f x) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (mfderiv (𝓡 3) (𝓡 3) N.forward (f x) (mfderiv (𝓡 3) (𝓡 3) f x w)) =
    N.scale * g.inner (N.forward (f x))
      (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) x w)
  rw [mfderiv_comp x ((N.aa6 (f x)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  rfl
theorem x1U (N : amn g epsilon)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f U) {x : E} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j (N.aOH.c7 f) x =
      N.scale • iteratedFDeriv ℝ j (g.c7 (N.forward ∘ f)) x := by
  have heq : N.aOH.c7 f =ᶠ[𝓝 x]
      (fun y => N.scale • g.c7 (N.forward ∘ f) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact N.pSQ hU hf hy
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  apply iteratedFDeriv_const_smul_apply'
  exact (g.aii
    ((N.aa6 (f x)).comp x (hf.contMDiffAt (hU.mem_nhds hx)))).of_le
    (by exact_mod_cast le_top)
end PoincareMT.amn
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x09
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) (x : H.aej g9)
    (u v w z : Qh (𝓡 3) x) :
    ((H.am8 g9).connection t).jW x u v w z =
      (H.reference.flow.connection t).jW (x : M) u v w z := by
  have h := ((H.am8 g9).connection t).bdj
    (H.reference.flow.connection t) (f := Subtype.val) isOpen_univ
    ((contMDiff_subtype_val (n := ∞)).contMDiffOn)
    (fun y _ a b => by
      rw [Poincare.Geometry.Manifold.ahV.a6g]
      exact H.dqZ g9 ht y a b)
    (mem_univ x) u v w z
  simp only [Poincare.Geometry.Manifold.ahV.a6g] at h
  exact h
theorem x1a
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) (u v w z : Qh (𝓡 3) x) :
    ((H.am8 g9).connection T).jW x u v w z =
      (H.agV g9).jW x u v w z :=
  congrArg (fun g : RiemannianMetric 3 (H.aej g9) =>
    g.abj.jW x u v w z) (H.fZh g9)
theorem x1c
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) (u v w z : Qh (𝓡 3) x) :
    Tendsto (fun t => (H.reference.flow.connection t).jW (x : M) u v w z)
      (𝓝[<] T) (𝓝 ((H.agV g9).jW x u v w z)) := by
  have hc := (aaH.gwt
    (H.am8 g9) x u v w z).continuousOn T ⟨H.reference.ag9, le_rfl⟩
  have hfilter : 𝓝[<] T ≤ 𝓝[Ioc H.reference.kQ T] T :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT H.reference.ag9)
  have h := hc.tendsto.mono_left hfilter
  rw [H.x1a g9] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact H.x09 g9 (ne_of_lt ht) x u v w z
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
theorem fNX
    {n : ℕ} {M : Type u} [Qa M]
    [Qg (Qe ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {T : ℝ} (hT : T ∈ J)
    {K : Set M} (hK : Qd K) :
    TendstoUniformlyOn (fun t x => (F.connection t).aF x)
      (F.connection T).aF (𝓝[J] T) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨V, hV, hbound⟩ := hK.mem_uniformity_of_prod
    (f := fun t x => (F.connection t).aF x)
    (F.bAa.continuousOn.mono
      (prod_mono subset_rfl (subset_univ K))) hT (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with t ht x hx
  have hb : dist ((F.connection t).aF x)
      ((F.connection T).aF x) < ε := hbound t ht x hx
  rwa [dist_comm] at hb
end PoincareMT.bY
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem dVb
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) (x : H.aej g9) :
    ((H.am8 g9).connection t).aF x = H.reference.scalar t x := by
  apply ((H.am8 g9).connection t).av9
    (H.reference.flow.connection t) (f := Subtype.val) isOpen_univ
    (contMDiff_subtype_val.contMDiffOn) (hx := mem_univ x)
  intro y _ v w
  rw [Poincare.Geometry.Manifold.ahV.a6g]
  exact H.dqZ g9 ht y v w
theorem ec6
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) :
    ((H.am8 g9).connection T).aF x =
      (H.agV g9).aF x :=
  congrArg (fun g : RiemannianMetric 3 (H.aej g9) =>
    g.abj.aF x) (H.fZh g9)
theorem eau
    (H : zX F T M) (g9 : kD.{u})
    {K : Set (H.aej g9)} (hK : Qd K) :
    TendstoUniformlyOn (fun t (x : H.aej g9) => H.reference.scalar t x)
      (H.agV g9).aF (𝓝[<] T) K := by
  have hfilter : 𝓝[<] T ≤ 𝓝[Ioc H.reference.kQ T] T :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT H.reference.ag9)
  have h := ((H.am8 g9).fNX
    ⟨H.reference.ag9, le_rfl⟩ hK)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hfilter (Metric.tendstoUniformlyOn_iff.mp h ε hε),
    self_mem_nhdsWithin] with t ht htT
  intro x hx
  simpa only [H.ec6 g9 x,
    H.dVb g9 (ne_of_lt htT) x] using ht x hx
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Bundle
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
def fop :
    Ioo H.reference.kQ T × H.aej g9 →
      Ioc H.reference.kQ T × H.aej g9 :=
  Prod.map (Set.inclusion fun _ ht => ⟨ht.1, ht.2.le⟩) id
theorem pUa :
    IsOpenEmbedding (H.fop g9) :=
  (IsOpenEmbedding.inclusion
    (show Ioo H.reference.kQ T ⊆ Ioc H.reference.kQ T from
      fun _ ht => ⟨ht.1, ht.2.le⟩)
    (isOpen_Ioo.preimage continuous_subtype_val)).prodMap IsOpenEmbedding.id
theorem jWZ
    (p : Ioo H.reference.kQ T × H.aej g9) :
    H.bQg g9 (H.fop g9 p) =
      H.bQd g9 (H.reference.eV0 (H.aej g9) p) := by
  rw [H.reference.x7v]
  exact H.fZq g9 p.1 ⟨p.1.property.1, p.1.property.2.le⟩
    p.1.property.2 p.2
theorem pUb (p : F.point)
    (q : Ioc H.reference.kQ T × H.aej g9) :
    H.bQd g9 p = H.bQg g9 q ↔
      ∃ r : Ioo H.reference.kQ T × H.aej g9,
        H.reference.eV0 (H.aej g9) r = p ∧
          H.fop g9 r = q := by
  constructor
  · intro hpq
    have ht : p.1 = (q.1 : ℝ) := by
      simpa only [pUc, jW0] using
        congrArg Sigma.fst hpq
    have hlt : (q.1 : ℝ) < T := ht ▸ (H.dFp (H.l57 p)).2
    let r : Ioo H.reference.kQ T × H.aej g9 :=
      (⟨q.1, ⟨q.1.property.1, hlt⟩⟩, q.2)
    have hr : H.fop g9 r = q := by
      apply Prod.ext
      · exact Subtype.ext rfl
      · rfl
    refine ⟨r, H.gJu g9 ?_, hr⟩
    exact (H.jWZ g9 r).symm.trans
      ((congrArg (H.bQg g9) hr).trans hpq.symm)
  · rintro ⟨r, rfl, rfl⟩
    exact (H.jWZ g9 r).symm
theorem x7z
    (V : Set (Ioc H.reference.kQ T × H.aej g9)) :
    H.bQd g9 ⁻¹' (H.bQg g9 '' V) =
      H.reference.eV0 (H.aej g9) ''
        (H.fop g9 ⁻¹' V) := by
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨r, hrp, hrq⟩ := (H.pUb g9 p q).mp hqp.symm
    refine ⟨r, ?_, hrp⟩
    change H.fop g9 r ∈ V
    exact hrq.symm ▸ hq
  · rintro ⟨r, hr, hrp⟩
    exact ⟨H.fop g9 r, hr,
      (H.jWZ g9 r).trans
        (congrArg (H.bQd g9) hrp)⟩
theorem x7A (U : Set F.point) :
    H.bQg g9 ⁻¹' (H.bQd g9 '' U) =
      H.fop g9 ''
        (H.reference.eV0 (H.aej g9) ⁻¹' U) := by
  ext q
  constructor
  · rintro ⟨p, hp, hpq⟩
    obtain ⟨r, hrp, hrq⟩ := (H.pUb g9 p q).mp hpq
    refine ⟨r, ?_, hrq⟩
    change H.reference.eV0 (H.aej g9) r ∈ U
    exact hrp.symm ▸ hp
  · rintro ⟨r, hr, hrq⟩
    exact ⟨H.reference.eV0 (H.aej g9) r, hr,
      (H.jWZ g9 r).symm.trans
        (congrArg (H.bQg g9) hrq)⟩
theorem l58
    (V : Set (Ioc H.reference.kQ T × H.aej g9)) (hV : IsOpen V) :
    IsOpen (H.bQd g9 ⁻¹' (H.bQg g9 '' V)) := by
  rw [H.x7z g9]
  exact (H.reference.pT9 (H.aej g9)).isOpenMap _
    (hV.preimage (H.pUa g9).continuous)
theorem l59 (U : Set F.point) (hU : IsOpen U) :
    IsOpen (H.bQg g9 ⁻¹' (H.bQd g9 '' U)) := by
  rw [H.x7A g9]
  exact (H.pUa g9).isOpenMap _
    (hU.preimage (H.reference.pT9 (H.aej g9)).continuous)
@[instance_reducible] def dVd : TopologicalSpace (H.bQe g9) :=
  aho.fZr.topology (H.bQd g9) (H.bQg g9)
theorem l6a :
    @IsOpenEmbedding F.point (H.bQe g9) _ (H.dVd g9)
      (H.bQd g9) :=
  aho.fZr.l6b _ _
    (H.gJu g9) (H.l59 g9)
theorem l6c :
    @IsOpenEmbedding (Ioc H.reference.kQ T × H.aej g9) (H.bQe g9)
      _ (H.dVd g9) (H.bQg g9) :=
  aho.fZr.l6d _ _
    (H.l6e g9) (H.l58 g9)
theorem pUd :
    Continuous (Sigma.fst ∘ H.bQg g9) := by
  have h : Continuous (fun p : Ioc H.reference.kQ T × H.aej g9 =>
      (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  simpa only [Function.comp_def, jW0] using h
theorem x7B :
    @Continuous (H.bQe g9) ℝ (H.dVd g9) _ Sigma.fst := by
  apply (aho.fZr.continuous_iff _ _ Sigma.fst).mpr
  exact ⟨F.cf8, H.pUd g9⟩
theorem x7C :
    @SecondCountableTopology (H.bQe g9) (H.dVd g9) := by
  let _ : SecondCountableTopology F.point := F.gxd
  exact aho.fZr.secondCountableTopology _ _
    (H.gJu g9) (H.l6e g9)
    (H.l58 g9) (H.l59 g9)
    (H.jW1 g9)
theorem x7D :
    @T2Space (H.bQe g9) (H.dVd g9) := by
  let _ : T2Space F.point := F.dni
  apply aho.fZr.t2Space _ _
    (H.gJu g9) (H.l6e g9)
    (H.l58 g9) (H.l59 g9)
    Sigma.fst F.cf8 (H.pUd g9)
  intro p q hold l7 hpq
  by_cases hpT : p.1 = T
  · have hqT : q.1 = T := hpq.symm.trans hpT
    apply l7
    constructor
    · rcases H.jW1 g9 p with h | h
      · exact False.elim ((H.jW2 g9 p).mp h hpT)
      · exact h
    · rcases H.jW1 g9 q with h | h
      · exact False.elim ((H.jW2 g9 q).mp h hqT)
      · exact h
  · exact hold ⟨(H.jW2 g9 p).mpr hpT,
      (H.jW2 g9 q).mpr (hpq ▸ hpT)⟩
theorem x7E (t : ℝ) :
    @IsEmbedding (H.aYf g9 t).slice.carrier (H.bQe g9)
      _ (H.dVd g9) (fun x => ⟨t, x⟩) := by
  let _ := H.dVd g9
  by_cases ht : t = T
  · subst t
    have h := (H.l6c g9).isEmbedding.comp
      ((isEmbedding_prodMkRight (⟨T, ⟨H.reference.ag9, le_rfl⟩⟩ :
        Ioc H.reference.kQ T)).comp (H.aQH g9).isEmbedding)
    simpa only [Function.comp_def, gJt,
      Homeomorph.symm_apply_apply] using h
  · have h := (H.l6a g9).isEmbedding.comp
      ((F.dBs t).comp (H.bA7 g9 ht).symm.isEmbedding)
    simpa only [Function.comp_def, H.gJo g9 ht,
      Homeomorph.apply_symm_apply] using h
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u v
noncomputable section
namespace PoincareMT.aho
def chX {X : Type u} [Qa X]
    (U : Opens X) (x₀ : U) (x : X) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else x₀
@[simp] theorem gJj {X : Type u} [TopologicalSpace X]
    (U : Opens X) (x₀ x : U) : chX U x₀ (x : X) = x := by
  simp only [chX, dif_pos x.property]
theorem exY {X : Type u} [Qa X]
    (U : Opens X) (x₀ : U) {x : X} (hx : x ∈ U) :
    (chX U x₀ x : X) = x := by
  simp only [chX, dif_pos hx]
theorem fZl
    {X : Type u} {Y : Type v} [Qa X] [Qa Y]
    [Qg (Qe ℝ (Fin 3)) X]
    [Qg (Qe ℝ (Fin 3)) Y]
    [Qi (𝓡 3) ∞ X] [Qi (𝓡 3) ∞ Y]
    (U : Opens Y) (x₀ : U) {f : X → Y} {S : Set X}
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f S) (hS : MapsTo f S U) :
    Ql (𝓡 3) (𝓡 3) ∞ (chX U x₀ ∘ f) S := by
  intro x hx
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff U]
  exact (hf x hx).congr_of_mem
    (fun y hy => exY U x₀ (hS hy)) hx
theorem aXs.x7n
    {G K : aXs.{u}} (h : G = K) (x : K.slice.carrier)
    (v w : Qh (𝓡 3) x) :
    G.metric.inner ((aXs.cCF h).symm x)
      (mfderiv (𝓡 3) (𝓡 3) (aXs.cCF h).symm x v)
      (mfderiv (𝓡 3) (𝓡 3) (aXs.cCF h).symm x w) =
        K.metric.inner x v w := by
  subst K
  change G.metric.inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id]
  rfl
end PoincareMT.aho
namespace PoincareMT.zX
open aho
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def dVc (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    H.aej g9 → (H.aYf g9 t).slice.carrier := by
  by_cases hT : t = T
  · subst t
    exact fun x => (H.aQH g9).symm x
  · exact H.bA7 g9 hT ∘
      (H.reference.forward t ⟨ht.1.le, lt_of_le_of_ne ht.2 hT⟩ ∘ Subtype.val)
@[simp] theorem izV (H : zX F T M)
    (g9 : kD.{u}) (ht : T ∈ Ioc H.reference.kQ T) :
    H.dVc g9 T ht = (H.aQH g9).symm := by
  simp [dVc]
theorem gJs (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T)
    (hlt : t < T) :
    H.dVc g9 t ht = H.bA7 g9 hlt.ne ∘
      (H.reference.forward t ⟨ht.1.le, hlt⟩ ∘ Subtype.val) := by
  simp only [dVc, dif_neg hlt.ne]
def fZp (H : zX F T M)
    (g9 : kD.{u}) (x₀ : H.aej g9)
    (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    (H.aYf g9 t).slice.carrier → H.aej g9 := by
  by_cases hT : t = T
  · subst t
    exact fun x => H.aQH g9 x
  · exact chX (H.aej g9) x₀ ∘
      (H.reference.inverse t ⟨ht.1.le, lt_of_le_of_ne ht.2 hT⟩ ∘
        (H.bA7 g9 hT).symm)
@[simp] theorem pT5 (H : zX F T M)
    (g9 : kD.{u}) (x₀ : H.aej g9)
    (ht : T ∈ Ioc H.reference.kQ T) :
    H.fZp g9 x₀ T ht = H.aQH g9 := by
  simp [fZp]
theorem pT6 (H : zX F T M)
    (g9 : kD.{u}) (x₀ : H.aej g9)
    (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) (hlt : t < T) :
    H.fZp g9 x₀ t ht = chX (H.aej g9) x₀ ∘
      (H.reference.inverse t ⟨ht.1.le, hlt⟩ ∘
        (H.bA7 g9 hlt.ne).symm) := by
  simp only [fZp, dif_neg hlt.ne]
theorem x7o (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    Topology.IsOpenEmbedding (H.dVc g9 t ht) := by
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.izV g9]
    exact (H.aQH g9).symm.isOpenEmbedding
  · rw [H.gJs g9 t ht hlt]
    exact (H.bA7 g9 hlt.ne).isOpenEmbedding.comp
      ((H.reference.az5 t ⟨ht.1.le, hlt⟩).comp
        (H.aej g9).isOpen.isOpenEmbedding_subtypeVal)
theorem x7p (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.dVc g9 t ht) := by
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.izV g9]
    exact H.l5S g9
  · rw [H.gJs g9 t ht hlt]
    exact (H.izW g9 hlt.ne).comp
      ((H.reference.aa6 t ⟨ht.1.le, hlt⟩).comp contMDiff_subtype_val)
theorem pT7 (H : zX F T M)
    (g9 : kD.{u}) (x₀ : H.aej g9)
    (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    Function.LeftInverse (H.fZp g9 x₀ t ht) (H.dVc g9 t ht) := by
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.izV g9, H.pT5 g9]
    exact (H.aQH g9).apply_symm_apply
  · rw [H.gJs g9 t ht hlt, H.pT6 g9 x₀ t ht hlt]
    intro x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply,
      H.reference.tA t ⟨ht.1.le, hlt⟩ (x : M), gJj]
theorem x7q (H : zX F T M)
    (g9 : kD.{u}) (x₀ : H.aej g9)
    (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) :
    Ql (𝓡 3) (𝓡 3) ∞ (H.fZp g9 x₀ t ht)
      (range (H.dVc g9 t ht)) := by
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.pT5 g9]
    exact (H.izN g9).contMDiffOn
  · rw [H.gJs g9 t ht hlt, H.pT6 g9 x₀ t ht hlt]
    apply fZl
      (hf := ((H.reference.yF t ⟨ht.1.le, hlt⟩).comp
        (H.l53 g9 hlt.ne)).contMDiffOn)
    rintro z ⟨x, rfl⟩
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply,
      H.reference.tA t ⟨ht.1.le, hlt⟩ (x : M)]
    exact x.property
theorem x7r (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T)
    (x : H.aej g9) (v w : Qh (𝓡 3) x) :
    (H.aYf g9 t).metric.inner (H.dVc g9 t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (H.dVc g9 t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (H.dVc g9 t ht) x w) =
        ((H.am8 g9).metric t).inner x v w := by
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.izV g9, H.jWv g9]
    exact aXs.x7n
      (G := H.aYf g9 T) (K := H.izU g9)
      (H.edb g9) x v w
  · rw [H.gJs g9 t ht hlt, H.pSs g9 hlt]
    let r := H.reference.forward t ⟨ht.1.le, hlt⟩
    let i := (Subtype.val : H.aej g9 → M)
    have hr := H.reference.aa6 t ⟨ht.1.le, hlt⟩
    have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i := contMDiff_subtype_val
    have hcomp := (hr.comp hi).mdifferentiable (by simp) x
    rw [mfderiv_comp x ((H.izW g9 hlt.ne).mdifferentiable
      (by simp) _) hcomp]
    refine (H.l54 g9 hlt.ne ((r ∘ i) x)
      (mfderiv (𝓡 3) (𝓡 3) (r ∘ i) x v)
      (mfderiv (𝓡 3) (𝓡 3) (r ∘ i) x w)).trans ?_
    rw [mfderiv_comp x (hr.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) x)]
    exact H.reference.amg t ⟨ht.1.le, hlt⟩ x
      (mfderiv (𝓡 3) (𝓡 3) i x v) (mfderiv (𝓡 3) (𝓡 3) i x w)
theorem x7s (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty) :
    ∃ U : Set ℝ, IsOpen U ∧ Ioc H.reference.kQ T = H.cTH g9 ∩ U := by
  refine ⟨Ioi H.reference.kQ, isOpen_Ioi, ?_⟩
  ext t
  simp only [cTH, if_pos hΩ, mem_Ioc, mem_inter_iff, mem_Icc, mem_Ioi]
  constructor
  · intro ht
    exact ⟨⟨(H.dU2 H.reference.fYL).trans ht.1.le, ht.2⟩, ht.1⟩
  · intro ht
    exact ⟨ht.2, ht.1.2⟩
def cnX (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty) :
    c0H
      (fun t => (H.aYf g9 t).slice)
      (fun t => (H.aYf g9 t).metric)
      (H.cTH g9) where
  carrier := H.gJm g9
  interval := Ioc H.reference.kQ T
  bi9 := H.x7s g9 hΩ
  flow := H.am8 g9
  forward := H.dVc g9
  inverse := H.fZp g9 ⟨hΩ.choose, hΩ.choose_spec⟩
  az5 := H.x7o g9
  aa6 := H.x7p g9
  yF := H.x7q g9 _
  tA := H.pT7 g9 _
  z7 := by
    intro t ht z hz
    rcases hz with ⟨x, rfl⟩
    rw [H.pT7 g9 _ t ht x]
  amg := H.x7r g9
@[simp] theorem l5R (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (ht : T ∈ Ioc H.reference.kQ T) (x : H.aej g9) :
    (H.cnX g9 hΩ).forward T ht x = (H.aQH g9).symm x := by
  exact congrFun (H.izV g9 ht) x
theorem pTI (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) (hlt : t < T)
    (x : H.aej g9) :
    (H.cnX g9 hΩ).forward t ht x = H.bA7 g9 hlt.ne
      (H.reference.forward t ⟨ht.1.le, hlt⟩ x) := by
  exact congrFun (H.gJs g9 t ht hlt) x
theorem jWW (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (p : Ioc H.reference.kQ T × H.aej g9) :
    (⟨p.1, (H.cnX g9 hΩ).forward p.1 p.1.property p.2⟩ : H.bQe g9) =
      H.bQg g9 p := by
  rcases p with ⟨⟨t, ht⟩, x⟩
  rcases ht.2.eq_or_lt with hT | hlt
  · subst t
    rw [H.l5R g9, H.gJt g9]
  · rw [H.pTI g9 hΩ t ht hlt,
      H.fZq g9 t ht hlt, H.gJo g9 hlt.ne]
end PoincareMT.zX
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x7I
    (H : zX F T M) (g9 : kD.{u})
    (b : F.alS) (x : (F.box b).carrier.carrier) (y : H.aej g9)
    {t : ℝ} (ht : t ∈ Ioc H.reference.kQ T) (hbt : t ∈ (F.box b).interval)
    (heq : H.bQg g9 (⟨t, ht⟩, y) =
      H.bQd g9 ⟨t, (F.box b).forward t hbt x⟩)
    {s : ℝ} (hs : s ∈ Ioc H.reference.kQ T) (hbs : s ∈ (F.box b).interval) :
    H.bQg g9 (⟨s, hs⟩, y) =
      H.bQd g9 ⟨s, (F.box b).forward s hbs x⟩ := by
  have htT := (H.dFp (F.l55 b hbt)).2
  have hsT := (H.dFp (F.l55 b hbs)).2
  rw [H.fZq g9 t ht htT] at heq
  have hbase : H.reference.forward t ⟨ht.1.le, htT⟩ y = (F.box b).forward t hbt x :=
    eq_of_heq (Sigma.mk.inj_iff.mp (H.gJu g9 heq)).2
  rw [H.fZq g9 s hs hsT]
  apply congrArg (H.bQd g9)
  apply congrArg (Sigma.mk s)
  exact H.reference.pTL b x (y : M) ⟨ht.1.le, htT⟩ hbt hbase
    ⟨hs.1.le, hsT⟩ hbs
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qg (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qk M] [Qm M] [T3Space M]
  {g : RiemannianMetric 3 M}
noncomputable def nJ.bBD (C : nJ g) (x : M) :
    ℝ≥0∞ :=
  ⨅ y ∈ C.carrierᶜ, g.edist x y
theorem nJ.cdJ (C : nJ g) :
    C.core ⊆ C.carrier := by
  rw [C.ar6]
  exact interior_subset.trans (by rw [C.al8]; exact sdiff_subset)
omit [Qk M] [Qm M] [T3Space M] in
private theorem adbP
    (D D' : aO g) (x : M) :
    D.aF x = D'.aF x := by
  unfold aO.aF aO.e4
  simp_rw [D.eO5 D' x]
theorem nJ.adbQ (C : nJ g)
    {x : M} (hx : x ∈ C.carrier) :
    C.connection.aF x ≤ aem g C.connection C.carrier ∧
      aem g C.connection C.carrier <
        C.aan * C.connection.aF x := by
  obtain ⟨b, hb, hratio⟩ := C.aKj
  let S : Set ℝ := range (fun y : C.carrier => C.connection.aF y)
  have hxS : C.connection.aF x ∈ S := ⟨⟨x, hx⟩, rfl⟩
  have hbound : ∀ r ∈ S, r ≤ b * C.connection.aF x := by
    rintro r ⟨y, rfl⟩
    exact hratio x hx y y.property
  change C.connection.aF x ≤ sSup S ∧
    sSup S < C.aan * C.connection.aF x
  refine ⟨le_csSup ⟨_, hbound⟩ hxS, (csSup_le ⟨_, hxS⟩ hbound).trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right hb (C.ahx x hx)
theorem nJ.adbR (C : nJ g)
    {x : M} (hx : x ∈ C.carrier) {B : ℝ} (hCB : C.aan ≤ B) :
    aog g C.carrier <
      ENNReal.ofReal (B * (C.connection.aF x) ^ (-1 / 2 : ℝ)) := by
  have hQ := C.ahx x hx
  have hpow := Real.rpow_le_rpow_of_nonpos hQ
    (C.adbQ hx).1 (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  refine C.aPT.trans_le (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left hpow C.axN.le).trans
    (mul_le_mul_of_nonneg_right hCB (Real.rpow_pos_of_pos hQ _).le)
theorem nJ.adbS
    (C : nJ g) {x : M} (hx : x ∈ C.carrier)
    (kZ : ¬ connectedComponent x ⊆ C.carrier) :
    0 < C.bBD x ∧
      C.bBD x ≤ aog g C.carrier := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qe ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have cW : (frontier C.carrier).Nonempty := by
    by_contra h
    have hclopen : IsClopen C.carrier :=
      isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    exact kZ (hclopen.connectedComponent_subset hx)
  obtain ⟨p, hp⟩ := cW
  rw [C.rO.frontier_eq] at hp
  have hbound : C.carrier ⊆ {y | g.edist x y ≤ aog g C.carrier} := by
    intro y hy
    apply (g.pfw C.carrier x y).trans
    exact le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hclosed : IsClosed {y | g.edist x y ≤ aog g C.carrier} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hclosure := closure_minimal hbound hclosed
  change 0 < Metric.infEDist x C.carrierᶜ ∧
    Metric.infEDist x C.carrierᶜ ≤ aog g C.carrier
  refine ⟨?_, (Metric.infEDist_le_edist_of_mem hp.2).trans (hclosure hp.1)⟩
  apply Metric.infEDist_pos_iff_notMem_closure.mpr
  rw [C.rO.isClosed_compl.closure_eq]
  exact fun h => h hx
theorem avV.adbi
    (H : avV g) {x : M}
    (aqD : ∃ C ∈ H.caps, x ∈ C.core)
    (kZ : ∀ C ∈ H.caps, x ∈ C.core → ¬ connectedComponent x ⊆ C.carrier)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C0 ∈ H.caps, x ∈ C0.core ∧
      (∀ C ∈ H.caps, x ∈ C.core →
        0 < C.bBD x ∧ C.bBD x < ⊤) ∧
      (∀ C ∈ H.caps, x ∈ C.core →
        (C.bBD x).toReal < (C0.bBD x).toReal + δ) := by
  classical
  obtain ⟨seed, aqD, ekG⟩ := aqD
  let B : ℝ := H.aan * (seed.connection.aF x) ^ (-1 / 2 : ℝ)
  have hbounds : ∀ C ∈ H.caps, x ∈ C.core →
      0 < C.bBD x ∧ C.bBD x < ENNReal.ofReal B := by
    intro C hC hxC
    have bDp := C.cdJ hxC
    have hd := C.adbS bDp (kZ C hC hxC)
    have hdiam := C.adbR bDp (H.bFU C hC)
    rw [adbP C.connection seed.connection x] at hdiam
    exact ⟨hd.1, hd.2.trans_lt hdiam⟩
  let F := {C : nJ g // C ∈ H.caps ∧ x ∈ C.core}
  let n : F → ℕ := fun C => ⌊(C.val.bBD x).toReal / δ⌋₊
  have hnonempty : (range n).Nonempty :=
    ⟨n ⟨seed, aqD, ekG⟩, mem_range_self _⟩
  have hbounded : BddAbove (range n) := by
    refine ⟨⌊B / δ⌋₊, ?_⟩
    rintro k ⟨C, rfl⟩
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_lt_of_lt_ofReal (hbounds C.val C.property.1 C.property.2).2).le hδ.le
  obtain ⟨C0, hC0⟩ := Nat.sSup_mem hnonempty hbounded
  refine ⟨C0.val, C0.property.1, C0.property.2, ?_, ?_⟩
  · intro C hC hxC
    have h := hbounds C hC hxC
    exact ⟨h.1, h.2.trans_le le_top⟩
  · intro C hC hxC
    have hmax : n ⟨C, hC, hxC⟩ ≤ n C0 := by
      rw [hC0]
      exact le_csSup hbounded (mem_range_self _)
    have adbT : (n ⟨C, hC, hxC⟩ : ℝ) ≤ (n C0 : ℝ) := by exact_mod_cast hmax
    have afCe := Nat.lt_floor_add_one ((C.bBD x).toReal / δ)
    have afCf : (⌊(C0.val.bBD x).toReal / δ⌋₊ : ℝ) ≤
        (C0.val.bBD x).toReal / δ :=
      Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hδ.le)
    have hquot : (C.bBD x).toReal / δ <
        (C0.val.bBD x).toReal / δ + 1 := by
      dsimp only [n] at adbT
      linarith
    apply (div_lt_div_iff_of_pos_right hδ).mp
    simpa only [add_div, div_self hδ.ne'] using hquot
end PoincareMT
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def alJ.toAccepted
    {f : S2 → E3} {M : ama f} {g : S2 → E3}
    {P : amr (M.v : E3) (fun q => M.D (f q)) g}
    {p : S2} {e : Qb E2 S2}
    (d : a8d.alJ M P p e)
    (hk : d.model = Saddle.shear ∨ d.model = Saddle.Nested.shear (3/10)) :
    ahp.alJ M P p e :=
  { D := d.D
    frame := d.frame
    bjF := d.bjF
    ezG := d.ezG
    ezH := d.ezH
    r := d.r
    delta := d.delta
    r_pos := d.r_pos
    dGM := d.dGM
    avI := d.avI
    eYz := d.eYz
    brz := d.brz
    strips := d.strips
    a := d.a
    b := d.b
    blB := d.blB
    blC := d.blC
    eeL := d.eeL
    model := d.model
    aqJ := hk
    transport := d.transport
    scale := d.scale
    iO := d.iO
    ap8 := d.ap8
    c3Q := d.c3Q
    c3P := d.c3P
    dsb := d.dsb
    aPi := d.aPi
    cKT := d.cKT
    eeR := d.eeR
    dsa := d.dsa
    bUz := d.bUz
    matching := d.matching
    ends := d.ends
    eta := d.eta
    aIP := d.aIP
    dWi := d.dWi
    bYi := d.bYi
    bYj := d.bYj
    labels := d.labels
    aZa := d.aZa
    dGP := d.dGP }
def ayn.toAccepted
    {f : S2 → E3} {M : ama f} {g : S2 → E3}
    {P : amr (M.v : E3) (fun q => M.D (f q)) g}
    {p : S2} {e : Qb E2 S2}
    (d : a8d.ayn M P p e)
    (hk : d.toalJ.model = Saddle.shear ∨
      d.toalJ.model = Saddle.Nested.shear (3/10)) :
    ahp.ayn M P p e :=
  { toalJ := d.toalJ.toAccepted hk
    aUY := d.aUY
    dGS := d.dGS
    dWk := d.dWk
    ezU := d.ezU
    ezV := d.ezV
    am9 := d.am9
    cvS := d.cvS
    dWl := d.dWl
    eeU := d.eeU
    cir := d.cir
    dGT := d.dGT
    dGU := d.dGU
    ezW := d.ezW
    cUq := d.cUq
    dWm := d.dWm
    de4 := d.de4 }
theorem qwJ
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    {P : amr (M.v : E3) (fun p => M.D (f p)) g}
    {p : S2} {e : Qb E2 S2}
    (data : a8d.ayn M P p e)
    (hk : data.toalJ.model = Saddle.shear ∨
      data.toalJ.model = Saddle.Nested.shear (3/10))
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (K : Set E2) (χ : Real → Real)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (hK : Qd K)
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
  intro H₁ hH₁
  obtain ⟨H₂, sW, adJ⟩ :=
    ahp.j7G M hg (data.toAccepted hk) Φ K χ hzero hΦ hΦinv hK
      hfix hχ awy apm ae0 H₁ hH₁
  exact ⟨H₂, sW, adJ⟩
end Poincare.Manifold.kG.ahp.a8d
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem aa0F
    (L : Submodule ℤ V2) {α : Type*}
    {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
    {h : Qb (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h)
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N : Set (V1 × V2)} (hN : IsOpen N)
    (fq : frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    ∃ k : (V1 × V2) → aIU L retained,
      e5 (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
        (b7R L retained)) k source ∧
      IsEmbedding (fun x : source ↦ k x) ∧ MapsTo k source (aNW L retained) ∧
      (∀ x ∈ Rim, (k x : V3) = h (coordinates x)) ∧
      ∀ x : source, k x ∈ frontier (aNW L retained) ↔
        x.val.1 ∈ sphere (0 : V1) 1 := by
  obtain ⟨d⟩ := abat L retained he hsource hN fq hPL
  obtain ⟨j, hj, hji, hjR, cLj, abfM⟩ :=
    d.abfN L retained hsource
  obtain ⟨k, hk, hki, hkR, bbt, fs3⟩ :=
    abfO L retained d.ayU d.a9B hsource
      d.brW (kg9 L retained he) d.reaches
      j hj hji hjR cLj abfM
  exact d.abfP L retained k hk hki hkR bbt fs3
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem q1w
    {X : Type*} [Qa X] {S T : Set X} {L d : ℝ}
    (hST : S ⊆ T) (c : m9 L d ≃ₜ T)
    (lP : ∀ p, (c p : X) ∈ S ↔ depth L p = 0) :
    b7U c (frontier (_root_.dO.aeD L 0)) = S := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (lP p).mpr ((_root_.dO.bey L 0 p).mp hp)
  · intro hx
    let p := c.symm ⟨x, hST hx⟩
    have hp : (c p : X) = x := congrArg Subtype.val (c.apply_symm_apply ⟨x, hST hx⟩)
    refine ⟨p, ?_, hp⟩
    exact (_root_.dO.bey L 0 p).mpr
      ((lP p).mp (hp.symm ▸ hx))
theorem q1x
    {R S : Set V3} (hR : Qd R)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : Q2 ≃ₜ S) (kN : gamma.f8)
    (f : C(D2, R))
    (fq : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) :
    ∃ (D : Set V3) (b : D2 ≃ₜ D),
      Qd D ∧ D ⊆ R ∧ b.f8 ∧
      (∀ x : Q2, (b ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) ∧
      ∀ x : D2, (b x : V3) ∈ frontier R ↔ (x : V2) ∈ Q2 := by
  obtain ⟨T, c, hTB, hST, hc, lP, j, rim, hj, hi, hjR, hjb, _, hje, ahb⟩ :=
    aa3n hR he hS gamma kN f fq
  obtain ⟨n, P, hP, hPi, _, aeF, hinner, o9⟩ :=
    aa3F c hc j hj hi rim hjb hje ahb
  obtain ⟨a₀, a₁, ha₀, ha₁, hA₀, hA₁, ehv, ehw, ehx, ehy⟩ :=
    q1z P hP hPi
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 1)
      hinner o9
  have hB : c8 (ℝ × ℝ) (j '' D2)
      (b7U c (P.boundary ℝ)) := by
    rw [aeF]
    exact ((arl (ι := Fin 2)).image hj hi).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨D, hD, hDR, cW⟩ := aa3G
    hR he c hc hTB hA₀ hA₁ a₀ a₁ ha₀ ha₁ ehv ehw ehx ehy
    hB (image_subset_iff.mpr hjR)
  have agG := q1w hST c lP
  rw [agG] at hD cW
  have hDV : c8 V2 D S :=
    hD.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨b, hb, gTT, f8J⟩ :=
    aa3H hDV cW gamma kN
  exact ⟨D, b, hDV.isCompact, hDR, hb, gTT, f8J⟩
end PoincareMT.aY.dO
namespace PoincareMT.aY
theorem aaZU : khK := by
  intro R hR he S hS gamma kN f fq
  exact dO.q1x hR he hS gamma kN f fq
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem j3.aams
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R C O : Set X}
    (he : j3 e R) (hR : Qd R) (hC : Qd C) (hCR : C ⊆ R)
    (hO : IsOpen O) (hOC : closure O ⊆ interior C) (j8 : j3 e (C \ O)) :
    j3 e (R \ O) := by
  have hOR : closure O ⊆ interior R := hOC.trans (interior_mono hCR)
  obtain ⟨hcompact,_,cW,_⟩ := eBq hR hO hOR
  have dA3 := (eBq hC hO hOC).2.2.1
  refine ⟨he.cover,he.compatible,hcompact.isClosed,?_⟩
  intro x hx
  rcases cW.subset hx with hxR | xQ
  · obtain ⟨ell,v,H,hv,hxH,hzero,lV,kF⟩ := he.halfspace x hxR
    have bYz : x ∈ (closure O)ᶜ := fun h => hxR.2 (hOR h)
    refine ⟨ell,v,H.restrOpen (closure O)ᶜ isClosed_closure.isOpen_compl,
      hv,⟨hxH,bYz⟩,hzero,?_,?_⟩
    · intro j
      exact (e j).blG H (lV j)
        isClosed_closure.isOpen_compl
    · intro y hy
      change y ∈ R \ O ↔ 0 ≤ ell (H y)
      exact ⟨fun h => (kF y hy.1).mp h.1,
        fun h => ⟨(kF y hy.1).mpr h,fun hyO => hy.2 (subset_closure hyO)⟩⟩
  · have aamt : x ∈ frontier (C \ O) := dA3.symm.subset (Or.inr xQ)
    obtain ⟨ell,v,H,hv,hxH,hzero,lV,kF⟩ := j8.halfspace x aamt
    refine ⟨ell,v,H.restrOpen (interior C) isOpen_interior,
      hv,⟨hxH,hOC (frontier_subset_closure xQ)⟩,hzero,?_,?_⟩
    · intro j
      exact (e j).blG H (lV j) isOpen_interior
    · intro y hy
      change y ∈ R \ O ↔ 0 ≤ ell (H y)
      exact ⟨fun h => (kF y hy.1).mp ⟨interior_subset hy.2,h.2⟩,
        fun h => ⟨hCR (interior_subset hy.2),((kF y hy.1).mpr h).2⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aaob
    {X ι κ : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X}
    (c : aA6 e R κ) (d : aA6 e R (Option κ))
    (j8 : d.carrier = c.carrier \ d.collar none)
    (lU : closure (d.collar none) ⊆ interior c.carrier)
    {x : X} (_hx : x ∈ d.carrier) (side : Bool)
    (bza : d.ports (none,side) ⊆ connectedComponentIn d.carrier x) :
    ∃ y : X, y ∈ d.ports (none,!side) ∧
      connectedComponentIn c.carrier x =
        (connectedComponentIn d.carrier x ∪ connectedComponentIn d.carrier y) ∪
          closure (d.collar none) ∧
      ((d.ports (none,!side) ⊆ connectedComponentIn d.carrier x ∧
        connectedComponentIn c.carrier x =
          connectedComponentIn d.carrier x ∪ closure (d.collar none)) ∨
       (Disjoint (d.ports (none,!side)) (connectedComponentIn d.carrier x) ∧
        Disjoint (connectedComponentIn d.carrier y) (connectedComponentIn d.carrier x))) := by
  classical
  let : Qj d.carrier := d.b2Y.locallyPathConnectedSpace
  have b0v : d.carrier ∪ closure (d.collar none) = c.carrier := by
    apply Subset.antisymm
    · exact union_subset (j8.subset.trans sdiff_subset) (lU.trans interior_subset)
    · intro z hz
      by_cases hn : z ∈ d.collar none
      · exact Or.inr (subset_closure hn)
      · exact Or.inl (j8.symm.subset ⟨hz,hn⟩)
  have ad6 : IsConnected (closure (d.collar none)) := by
    let : ConnectedSpace (d.spheres none) :=
      isConnected_iff_connectedSpace.mp (d.dHG none).dHK.2
    let : ConnectedSpace (closure (d.collar none)) :=
      (d.product none).connectedSpace_iff.mp inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have hp (j : Bool) : IsConnected (d.ports (none,j)) :=
    (d.bDP (none,j)).dHK.2
  have kS : d.carrier ∩ closure (d.collar none) =
      d.ports (none,side) ∪ d.ports (none,!side) := by
    rw [inter_comm]
    change closure (d.collar none) ∩ (R \ ⋃ j, d.collar j) = _
    rw [d.dHH]
    cases side
    · rfl
    · exact union_comm _ _
  have iMf (j : Bool) : d.ports (none,j) ⊆ d.carrier := by
    intro z hz
    apply ((d.dHH none).symm.subset _).2
    cases j
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨a,ha⟩ := (hp side).nonempty
  obtain ⟨y,hy⟩ := (hp (!side)).nonempty
  have haC := bza ha
  have bjy := connectedComponentIn_mono x (j8.subset.trans sdiff_subset) haC
  have oA := (Topology.gQC
    (P := d.carrier) d.b2Y.closed isClosed_closure ad6
    (hp side) (hp (!side)) kS ha hy).1
  rw [b0v,← connectedComponentIn_eq haC,← connectedComponentIn_eq bjy] at oA
  have abZ : d.ports (none,!side) ⊆ connectedComponentIn d.carrier y :=
    (hp (!side)).isPreconnected.subset_connectedComponentIn hy (iMf (!side))
  refine ⟨y,hy,oA,?_⟩
  by_cases hyC : y ∈ connectedComponentIn d.carrier x
  · left
    have heq := connectedComponentIn_eq hyC
    refine ⟨heq.symm ▸ abZ, ?_⟩
    simpa only [← heq,union_self] using oA
  · right
    have hdis : Disjoint (connectedComponentIn d.carrier y)
        (connectedComponentIn d.carrier x) := by
      apply disjoint_left.mpr
      intro z hzy hzx
      have heq := (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hzx).symm
      exact hyC (heq ▸ mem_connectedComponentIn (iMf (!side) hy))
    exact ⟨hdis.mono_left abZ,hdis⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem f5I
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (b : Bool) :
    P.adB b ∩ frontier R = P.aw0 b := by
  apply Subset.antisymm
  · rintro x ⟨⟨z, hz, rfl⟩, hxf⟩
    exact ⟨z, ⟨(P.proper z (b7z b hz)).mp hxf, hz.2⟩, rfl⟩
  · rintro x ⟨z, hz, rfl⟩
    have aP5 := b7z b ⟨sphere_subset_closedBall hz.1, hz.2⟩
    exact ⟨⟨z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, rfl⟩,
      (P.proper z aP5).mpr hz.1⟩
theorem aamA
    {X E ι : Type*} [Qa X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f P.wR) (b : Bool) :
    c8 (ℝ × ℝ) (f '' P.adB b) (f '' P.aw0 b) := by
  have hpi : InjOn (P.b7B b) (closedBall (0 : V2) 1) := by
    intro x hx y hy hxy
    have hh : (⟨x, hx⟩ : closedBall (0 : V2) 1) = ⟨y, hy⟩ :=
      (P.kb5 b).injective hxy
    exact congrArg Subtype.val hh
  have h6M : MapsTo (P.b7B b) (closedBall (0 : V2) 1) P.wR := by
    intro x hx
    exact ⟨(x, if b then (1 / 2 : ℝ) else -(1 / 2)),
      ⟨hx, by cases b <;> norm_num⟩, rfl⟩
  have hp := iMg (arl (ι := Fin 2))
    (P.f5N b) subset_rfl hpi h6M hf hfi
  rw [P.cDX, P.iMh] at hp
  exact hp.blH (ContinuousLinearEquiv.ofFinrankEq (by simp) : V2 ≃L[ℝ] (ℝ × ℝ))
theorem aamD
    {X E ι : Type*} [Qa X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f P.wR) : aE2 e f P.wR := by
  obtain ⟨b⟩ := P.gQL
  exact b.qMh f hf hfi
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.mC6
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R : Set X} {f : X → E}
    (c : aA6 e R κ)
    (fq : ∀ (S : Set X), oG e S → ¬ S ⊆ frontier R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    {x : X} (hx : x ∈ c.carrier)
    (hm : aE2 e f (connectedComponentIn c.carrier x)) :
    Qd (connectedComponentIn c.carrier x) ∧
      j3 e (connectedComponentIn c.carrier x) ∧
      IsConnected (connectedComponentIn c.carrier x) ∧
      Disjoint (connectedComponentIn c.carrier x) (frontier R) ∧
      frontier (connectedComponentIn c.carrier x) =
        ⋃ j : {j : κ × Bool // c.ports j ⊆ connectedComponentIn c.carrier x}, c.ports j := by
  classical
  let C := connectedComponentIn c.carrier x
  have aBf : C ⊆ c.carrier := connectedComponentIn_subset _ _
  have hCc : Qd C := bnk c.dfT hx
  let : Qj c.carrier := c.b2Y.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z aBf
    (bNc hx)
  have hCf : frontier C = C ∩ frontier c.carrier :=
    b20 c.b2Y.closed hCc.isClosed hU hCU
  have qLy : Disjoint (⋃ j, c.ports j) (frontier R) := by
    apply disjoint_left.mpr
    intro y hy hyR
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact hyR.2 (c.cwh j.1 (c.ciG j hj))
  have aalD : IsClosed (⋃ j, c.ports j) :=
    isClosed_iUnion_of_finite (fun j => (c.bDP j).dHK.1.isClosed)
  obtain ⟨n,S,sS,hSC,aP4,hSf⟩ := hm.iL2 hCc.isClosed K g hg hgi
    (fun y hy => hreal y ((aBf hy).1))
  have f5A (i : Fin n) : S i ⊆ ⋃ j, c.ports j := by
    have b24 : S i ⊆ frontier R ∪ ⋃ j, c.ports j :=
      (subset_iUnion S i).trans (hSf.symm.subset.trans
        (hCf.subset.trans (inter_subset_right.trans c.cLv.subset)))
    have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      (sS i).dHK.2.isPreconnected
      (frontier R) (⋃ j, c.ports j) isClosed_frontier aalD b24
      (by rw [qLy.symm.inter_eq, inter_empty])
    exact hsplit.resolve_left (fq (S i) (sS i))
  have aHg : Disjoint C (frontier R) := by
    apply disjoint_left.mpr
    intro y hyC hyR
    have hyCf : y ∈ frontier C := hCf.symm.subset
      ⟨hyC, c.cLv.symm.subset (Or.inl hyR)⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hSf.subset hyCf)
    exact disjoint_left.mp qLy (f5A i hi) hyR
  obtain ⟨hcompact,hPL,hconnected,cW⟩ := c.b2Y.mC7
    c.dfT c.ports c.bDP c.cLv hx aHg
  exact ⟨hcompact,hPL,hconnected,aHg,cW⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Set
theorem IsConnected.mCU
    {X κ : Type*} [Qa X] [Finite κ] {B T : Set X}
    (hB : IsConnected B) (bGO : IsClosed B) (cAK : IsClosed T)
    (hBT : Disjoint B T) (S : κ → Set X)
    (hS : ∀ i, IsConnected (S i)) (aNE : ∀ i, IsClosed (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : B ∪ T = ⋃ i, S i) :
    ∃ i, S i = B ∧ (∀ j, j ≠ i → Disjoint (S j) B) ∧
      T = ⋃ j : {j : κ // j ≠ i}, S j := by
  classical
  obtain ⟨i, hBi, _⟩ := hB.cDW
    S aNE aP4 (subset_union_left.trans hcover.subset)
  have hSiB : S i ⊆ B := by
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp (hS i).isPreconnected
      B T bGO cAK ((subset_iUnion S i).trans hcover.symm.subset)
      (by rw [hBT.inter_eq, inter_empty])
    rcases h with h | h
    · exact h
    · obtain ⟨x, hx⟩ := hB.nonempty
      exact False.elim (disjoint_left.mp hBT hx (h (hBi hx)))
  have heq : S i = B := Subset.antisymm hSiB hBi
  have abZ (j : κ) (hji : j ≠ i) : Disjoint (S j) B := heq ▸ aP4 hji
  refine ⟨i, heq, abZ, ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.subset (Or.inr hx))
    have hji : j ≠ i := by
      rintro rfl
      exact disjoint_left.mp hBT (heq ▸ hj) hx
    exact mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have h := hcover.symm.subset (mem_iUnion.mpr ⟨j, hj⟩)
    exact h.resolve_left (fun hB => disjoint_left.mp (abZ j j.property) hj hB)
end Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aam0
    {X ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3} {R K : Set X}
    (hR : Qd R) (aZc : j3 e R) (aRw : j3 e K)
    (hKR : K ⊆ interior R)
    (B : Bool → Set X) (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aUt : frontier K = B false ∪ B true)
    (owner : Bool) {x : X}
    (hBC : B owner ⊆ _root_.connectedComponentIn (R ∩ (interior K)ᶜ) x)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier (_root_.connectedComponentIn (R ∩ (interior K)ᶜ) x) = ⋃ i, S i) :
    ∃ i, S i = B owner ∧ (∀ j, j ≠ i → Disjoint (S j) (B owner)) ∧
      ((_root_.connectedComponentIn (R ∩ (interior K)ᶜ) x) ∩ frontier R) ∪
        ((_root_.connectedComponentIn (R ∩ (interior K)ᶜ) x) ∩ B (!owner)) =
          ⋃ j : {j : κ // j ≠ i}, S j := by
  let L := R ∩ (interior K)ᶜ
  let C := _root_.connectedComponentIn L x
  obtain ⟨hL, ccQ, _, _, brD⟩ := aZc.ds0 hR aRw hKR
  have hBK (b : Bool) : B b ⊆ frontier K := by
    rw [aUt]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hBL (b : Bool) : B b ⊆ L := by
    intro y hy
    have hyK := hBK b hy
    exact ⟨interior_subset (hKR (aRw.closed.frontier_subset hyK)),hyK.2⟩
  have hxL : x ∈ L := connectedComponentIn_nonempty_iff.mp
    ((sB owner).isConnected.nonempty.mono hBC)
  have a1D : Qd C := bnk hL hxL
  let : Qj L := ccQ.locallyPathConnectedSpace
  obtain ⟨U, hU, hCU⟩ := b2Z (connectedComponentIn_subset L x)
    (bNc hxL)
  have bao : frontier C = C ∩ frontier L :=
    b20 hL.isClosed a1D.isClosed hU hCU
  let T := (C ∩ frontier R) ∪ (C ∩ B (!owner))
  have hcover : B owner ∪ T = frontier C := by
    rw [bao,brD,aUt]
    dsimp only [T]
    ext y
    have hb : y ∈ B owner → y ∈ C := fun hy => hBC hy
    cases owner <;>
      simp only [Bool.not_false, Bool.not_true, mem_union, mem_inter_iff] at * <;> tauto
  have hBT : Disjoint (B owner) T := by
    apply disjoint_left.mpr
    intro y hyB hyT
    rcases hyT with hyR | b7s
    · exact hyR.2.2 (hKR (aRw.closed.frontier_subset (hBK owner hyB)))
    · cases owner
      · exact disjoint_left.mp avM hyB b7s.2
      · exact disjoint_left.mp avM b7s.2 hyB
  exact (sB owner).isConnected.mCU
    (sB owner).isCompact.isClosed
    ((a1D.isClosed.inter isClosed_frontier).union
      (a1D.isClosed.inter (sB (!owner)).isCompact.isClosed))
    hBT S (fun i => (sS i).isConnected) (fun i => (sS i).isCompact.isClosed)
    aP4 (hcover.trans cW)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem dO.qUt
    {Y : Type*} [Qa Y] (rim : C(Q2, Y))
    (F : C(D2, Y))
    (hF : ∀ x : Q2, F ⟨x, sphere_subset_closedBall x.property⟩ = rim x) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) = 1 := by
  let : ContractibleSpace D2 := (convex_closedBall (0 : V2) 1).contractibleSpace
    ⟨0, mem_closedBall_self (by norm_num)⟩
  let inclusion : C(Q2, D2) :=
    ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hcomp : F.comp inclusion = rim := by ext x; exact hF x
  subst rim
  have aag := (SimplyConnectedSpace.paths_homotopic
    (acZ.map inclusion.continuous)
    (Path.refl (inclusion ajf))).map F
  have abf : (acZ.map inclusion.continuous).map F.continuous =
      acZ.map (F.comp inclusion).continuous := by ext t; rfl
  have href : (Path.refl (inclusion ajf)).map F.continuous =
      Path.refl ((F.comp inclusion) ajf) := by ext t; rfl
  rw [abf, href] at aag
  have hh : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (acZ.map (F.comp inclusion).continuous)) = 1 :=
    Path.Homotopic.Quotient.eq.mpr aag
  exact hh
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaNv
    {X α : Type*} [Qa X] [T2Space X]
    {e : α → Qb X V3} {R S : Set X}
    (s : oG e S) (he : j3 e R)
    (hconn : IsConnected (frontier R)) (hS : S ⊆ frontier R) : S = frontier R := by
  let : PreconnectedSpace (frontier R) :=
    isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hclopen := s.qVo he hS
  obtain ⟨x, hx⟩ := s.isConnected.nonempty
  have hu := hclopen.eq_univ ⟨⟨x, hS hx⟩, hx⟩
  apply Subset.antisymm hS
  intro y hy
  have hh : (⟨y, hy⟩ : frontier R) ∈ (Subtype.val : frontier R → X) ⁻¹' S :=
    hu.symm ▸ mem_univ _
  exact hh
theorem aiV.aaNw
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ¬ Nonempty (oG e
      (frontier (closure (p7 ι κ L \ D)))) := by
  rintro ⟨s⟩
  obtain ⟨j, rim, hj, hji, hjE, lW, kZ, anv⟩ :=
    b.qVp he hdim hi
  let : SimplyConnectedSpace (frontier (closure (p7 ι κ L \ D))) :=
    s.simplyConnectedSpace
  exact anv (Subsingleton.elim _ _)
theorem aiV.mLe
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {S : Set (lY ι κ L)}
    (hS : S ⊆ frontier (closure (p7 ι κ L \ D))) :
    ¬ Nonempty (oG e S) := by
  rintro ⟨s⟩
  have hEq := s.aaNv (b.dX2 he hdim hi)
    (b.keB he hdim hi) hS
  exact b.aaNw he hdim hi ⟨hEq ▸ s⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem oG.qT1
    {X α : Type*} [MetricSpace X]
    {e : α → Qb X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {B : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qb X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0)
    {A U W : Set P2} (hA : c8 P2 A (U ∪ W))
    (hAK : A ⊆ K.space) (hUB : U ⊆ B) (hW : IsClosed W) :
    ∃ C : Set P2, Qd C ∧ A ∪ C = K.space ∧ A ∩ C = W := by
  have a3J : ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ K.space ∩ B :=
    fun z hz => (kZ z hz).trans ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
  have cW := s.mI9 he K hK inter_subset_left
    p hp hpi hps a3J mD
  have hdis : Disjoint (K.space ∩ B) (interior K.space) := by
    rw [←cW]
    exact disjoint_interior_frontier.symm
  have mKs : U ⊆ K.space ∩ B :=
    fun x hx => ⟨hAK (hA.1 (Or.inl hx)),hUB hx⟩
  have hopen := aaJb hA hAK mKs hW
    hdis (s.aaJw he K hK p hp hpi hps a3J mD)
  exact aaJc
    (K.adC hK) hA hAK hopen
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1)
theorem qT0
    {X α F : Type*} [Qa X] [T2Space X]
    [Qc F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qb X V3}
    {d U C : Set F} {a b : F} {S : Set X}
    (hU : c8 ℝ U {a,b}) (hab : a ≠ b)
    (hUd : U ⊆ d) (hUC : U ∩ C = {a,b}) {k : F × ℝ → X}
    (hk : e5 e k (d ×ˢ I)) (hki : InjOn k (d ×ˢ I))
    (hkS : ∀ z ∈ d ×ˢ I, k z ∈ S ↔ z.1 ∈ C) :
    ∃ r : P2 → X, e5 e r Rect ∧ InjOn r Rect ∧
      r '' Rect = k '' (U ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) = k '' (U ×ˢ ({-1,1} : Set ℝ)) ∧
      (∀ t ∈ I,r (0,t) = k (a,t)) ∧ (∀ t ∈ I,r (1,t) = k (b,t)) ∧
      (∀ z ∈ Rect,r z ∈ S ↔ z.1 = 0 ∨ z.1 = 1) ∧
      ∃ j : V2 → X,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 = k '' (U ×ˢ I) ∧
        j '' sphere 0 1 = k '' (({a,b} ×ˢ I) ∪ (U ×ˢ ({-1,1} : Set ℝ))) := by
  obtain ⟨r,hr,hri,aNN,dIa,hr0,hr1,hbase⟩ :=
    aaHt hU hab hUd hk hki
  have haU : a ∈ U := hU.1 (by simp)
  have hbU : b ∈ U := hU.1 (by simp)
  have haC : a ∈ C := (hUC.symm.subset (by simp)).2
  have hbC : b ∈ C := (hUC.symm.subset (by simp)).2
  refine ⟨r,hr,hri,aNN,dIa,hr0,hr1,?_,hbase⟩
  intro z hz
  constructor
  · intro hS
    obtain ⟨w,hw,hwz⟩ := aNN.subset ⟨z,hz,rfl⟩
    have hwC := (hkS w ⟨hUd hw.1,hw.2⟩).mp (hwz.symm ▸ hS)
    have hab' : w.1 = a ∨ w.1 = b := hUC.subset ⟨hw.1,hwC⟩
    rcases hab' with ha | hb
    · left
      have heq : r (0,w.2) = r z := by rw [hr0 w.2 hw.2,←ha]; exact hwz
      exact (congrArg Prod.fst (hri ⟨by norm_num,hw.2⟩ hz heq)).symm
    · right
      have heq : r (1,w.2) = r z := by rw [hr1 w.2 hw.2,←hb]; exact hwz
      exact (congrArg Prod.fst (hri ⟨by norm_num,hw.2⟩ hz heq)).symm
  · rintro (h0 | h1)
    · have heq : z = (0,z.2) := Prod.ext h0 rfl
      rw [heq,hr0 z.2 hz.2]
      exact (hkS (a,z.2) ⟨hUd haU,hz.2⟩).mpr haC
    · have heq : z = (1,z.2) := Prod.ext h1 rfl
      rw [heq,hr1 z.2 hz.2]
      exact (hkS (b,z.2) ⟨hUd hbU,hz.2⟩).mpr hbC
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1200000
set_option quotPrecheck false
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rect" => (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
local notation "Ends" => (({0,1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
local notation "Corners" => (({0,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ))
local notation "Sides" => (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ))
private theorem iOH {A B : Type*} {f : A → B} {s t u : Set A}
    (hf : InjOn f u) (hs : s ⊆ u) (ht : t ⊆ u) :
    f '' (s \ t) = f '' s \ f '' t := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hxt⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨z,hz,hzx⟩
    exact hxt (hf (ht hz) (hs hx) hzx ▸ hz)
  · rintro ⟨⟨x,hx,rfl⟩,hxt⟩
    exact ⟨x,⟨hx,fun ht => hxt ⟨x,ht,rfl⟩⟩,rfl⟩
private theorem aaFy {E : Type*} (r : P2 → E)
    (hr : InjOn r Rect) :
    (r '' Ends \ r '' Corners) =
      ((r '' (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) \ {r (0,-1),r (0,1)}) ∪
      ((r '' (({1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) \ {r (1,1),r (1,-1)}) := by
  have he : Ends ⊆ Rect := by
    rintro x ⟨hx,hy⟩
    rcases hx with hx | hx <;> exact ⟨by simp_all,hy⟩
  have hc : Corners ⊆ Rect := by
    rintro x ⟨hx,hy⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    refine ⟨?_,?_⟩
    · rcases hx with hx | hx <;> norm_num [hx]
    · rcases hy with hy | hy <;> norm_num [hy]
  have h0 : ({0} ×ˢ Icc (-1 : ℝ) 1 : Set P2) ⊆ Rect := by
    rintro x ⟨hx,hy⟩; exact ⟨by simp_all,hy⟩
  have h1 : ({1} ×ˢ Icc (-1 : ℝ) 1 : Set P2) ⊆ Rect := by
    rintro x ⟨hx,hy⟩; exact ⟨by simp_all,hy⟩
  have hc0 : ({(0,-1),(0,1)} : Set P2) ⊆ Rect := by
    rintro x (rfl | rfl) <;> norm_num
  have hc1 : ({(1,1),(1,-1)} : Set P2) ⊆ Rect := by
    rintro x (rfl | rfl) <;> norm_num
  rw [←iOH hr he hc,←image_pair r (0,-1) (0,1),←image_pair r (1,1) (1,-1),
    ←iOH hr h0 hc0,←iOH hr h1 hc1,←image_union]
  congr 1
  ext ⟨x,y⟩
  simp only [mem_sdiff,mem_prod,mem_insert_iff,mem_singleton_iff,mem_union,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,hy⟩,hn⟩
    rcases hx with h | h
    · exact Or.inl ⟨⟨h,hy⟩,by tauto⟩
    · exact Or.inr ⟨⟨h,hy⟩,by tauto⟩
  · rintro (⟨⟨h,hy⟩,hn⟩ | ⟨⟨h,hy⟩,hn⟩)
    · exact ⟨⟨Or.inl h,hy⟩,by tauto⟩
    · exact ⟨⟨Or.inr h,hy⟩,by tauto⟩
private theorem aaFz
    {X I : Type*} [Qa X] [T2Space X] [Finite I]
    {s : Set P2} (p : P2 → X) (hp : ContinuousOn p s) (hpi : InjOn p s)
    (n : I → ℕ) (P : ∀ k,Polygon P2 (n k+3))
    (hPs : ∀ k,(P k).boundary ℝ ⊆ s)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    {A : Set X} (hA : IsPreconnected A) (hAs : A ⊆ p '' (⋃ k,(P k).boundary ℝ))
    (i : I) (hi : (A ∩ p '' (P i).boundary ℝ).Nonempty) : A ⊆ p '' (P i).boundary ℝ := by
  classical
  let T (k : I) := p '' (P k).boundary ℝ
  have hT (k : I) : IsClosed (T k) :=
    ((P k).bJ6.image_of_continuousOn (hp.mono (hPs k))).isClosed
  have hd : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro a b hab
    apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,hzx⟩
    exact disjoint_left.mp (hdis hab) hx ((hpi (hPs b hz) (hPs a hx) hzx) ▸ hz)
  let V := ⋃ k : {k : I // k ≠ i},T k
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun k => hT k)
  have hAV : A ⊆ T i ∪ V := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hAs hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    by_cases hki : k = i
    · exact Or.inl ⟨z,hki ▸ hk,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hki⟩,z,hk,rfl⟩)
  intro y hy
  by_contra hni
  have hyV : y ∈ V := (hAV hy).resolve_left hni
  obtain ⟨z,_,hzT,hzV⟩ := isPreconnected_closed_iff.mp hA (T i) V (hT i) hV hAV hi ⟨y,hy,hyV⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hzV
  exact disjoint_left.mp (hd (Ne.symm k.property)) hzT hk
theorem aaFA
    {X α I : Type*} [Qa X] [T2Space X] [Finite I]
    {e : α → Qb X V3}
    (Q : Qb X V3)
    (hQ : ∀ a,(e a).symm.trans Q ∈ jz V3)
    {s : Set P2} (p : P2 → X) (hp : e5 e p s)
    (hpi : InjOn p s) (hpQ : MapsTo p s Q.source)
    (n : I → ℕ) (P : ∀ k,Polygon P2 (n k+3))
    (hP : ∀ k,Function.Injective (P k) ∧ (P k).vH)
    (hPs : ∀ k,(P k).boundary ℝ ⊆ s)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    {C C' : Set X} (hC : p '' (⋃ k,(P k).boundary ℝ) = C)
    (G : SimplicialComplex ℝ V3) (hG : G.space = Q '' C)
    (i j : I) (hij : i ≠ j) (r : P2 → X)
    (hr : e5 e r Rect) (hri : InjOn r Rect)
    (hrQ : MapsTo r Rect Q.source)
    (htrace : r '' Rect ∩ C = r '' Ends)
    (dm5 : r (0,0) ∈ p '' (P i).boundary ℝ)
    (c9P : r (1,0) ∈ p '' (P j).boundary ℝ)
    (hnew : C' = (C \ (r '' Ends \ r '' Corners)) ∪ r '' Sides) :
    ∃ G' : SimplicialComplex ℝ V3,G'.faces.Finite ∧ G'.space = Q '' C' ∧
      asa G'.space ∧
      (∀ a ∈ G'.faces,a.card ≤ 2) ∧
      (∀ x : G'.vertices,(G'.lJ.pZ.neighborSet x).ncard = 2) ∧
      Nat.card (ConnectedComponents G'.space) + 1 =
        Nat.card (ConnectedComponents G.space) ∧
      Nat.card (ConnectedComponents G'.space) <
        Nat.card (ConnectedComponents G.space) := by
  classical
  have qSL (a : ℝ) (ha : a = 0 ∨ a = 1) (k : I)
      (hk : r (a,0) ∈ p '' (P k).boundary ℝ) :
      r '' ({a} ×ˢ Icc (-1 : ℝ) 1) ⊆ p '' (P k).boundary ℝ := by
    have haR : ({a} ×ˢ Icc (-1 : ℝ) 1 : Set P2) ⊆ Rect := by
      rintro z ⟨hz,ht⟩
      rcases ha with ha | ha <;> exact ⟨by simp_all,ht⟩
    apply aaFz p hp.continuousOn hpi n P hPs hdis
      ((isPreconnected_singleton.prod isPreconnected_Icc).image r (hr.continuousOn.mono haR))
      (i := k)
    · rintro y ⟨z,hz,rfl⟩
      apply hC.symm.subset
      apply (htrace.symm.subset ?_).2
      refine ⟨z,⟨?_,hz.2⟩,rfl⟩
      rcases ha with ha | ha <;> simp_all
    · exact ⟨r (a,0),⟨(a,0),by simp,rfl⟩,hk⟩
  have hleft := qSL 0 (Or.inl rfl) i dm5
  have hright := qSL 1 (Or.inr rfl) j c9P
  have am5 (k : I) : ∃ (N : ℕ) (T : Polygon V3 (N+3)),Function.Injective T ∧
      T.vH ∧ T.boundary ℝ = (Q ∘ p) '' (P k).boundary ℝ := by
    let K := (P k).aSn (hP k).2
    have hK := (P k).bew (hP k).2
    have hKs : K.space = (P k).boundary ℝ := (P k).a69 (hP k).2
    have hpK := hp.restrict_finite K hK (hKs.subset.trans (hPs k))
    have hf := hpK.c4F K hK Q hQ
      (fun x hx => hpQ (hPs k (hKs.subset hx)))
    apply (P k).brO (hP k).2 (hP k).1 hf hKs.symm.subset
    intro x hx y hy hxy
    exact hpi (hPs k hx) (hPs k hy) (Q.injOn (hpQ (hPs k hx)) (hpQ (hPs k hy)) hxy)
  choose N T hTi hTe hTb using am5
  have hTd : Pairwise fun i j => Disjoint ((T i).boundary ℝ) ((T j).boundary ℝ) := by
    intro a b hab
    apply disjoint_left.mpr
    rintro y hya hyb
    obtain ⟨x,hx,hxy⟩ := (hTb a).subset hya
    obtain ⟨z,hz,hzy⟩ := (hTb b).subset hyb
    have hxz := hpi (hPs a hx) (hPs b hz)
      (Q.injOn (hpQ (hPs a hx)) (hpQ (hPs b hz)) (hxy.trans hzy.symm))
    exact disjoint_left.mp (hdis hab) hx (hxz.symm ▸ hz)
  have hTC : (⋃ k,(T k).boundary ℝ) = Q '' C := by
    rw [←hC,image_image]
    simp only [hTb,image_iUnion,Function.comp_def]
  have hCQ : C ⊆ Q.source := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := hC.symm.subset hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact hpQ (hPs k hk)
  have iOI := (aa2 (by norm_num : (0 : ℝ) < 1)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨K,_,hK,hKs,_,_⟩ := iOI.aN8
  have hrp : fF (Q ∘ r) Rect := by
    rw [←hKs]
    exact (hKs.symm ▸ hr).c4F K hK Q hQ
      (fun x hx => hrQ (hKs.subset hx))
  have fMg : InjOn (Q ∘ r) Rect := by
    intro x hx y hy he
    exact hri hx hy (Q.injOn (hrQ hx) (hrQ hy) he)
  have jwA : (Q ∘ r) '' Rect ∩ (⋃ k,(T k).boundary ℝ) = (Q ∘ r) '' Ends := by
    rw [hTC]
    simpa only [image_image,Function.comp_def] using
      ((Q.injOn.image_inter hrQ.image_subset hCQ).symm.trans (congrArg (Q '' ·) htrace))
  have hl : (Q ∘ r) '' ({0} ×ˢ Icc (-1 : ℝ) 1) ⊆ (T i).boundary ℝ := by
    rw [hTb i]
    simpa only [image_image,Function.comp_def] using (image_mono hleft : Q '' _ ⊆ Q '' _)
  have hh : (Q ∘ r) '' ({1} ×ˢ Icc (-1 : ℝ) 1) ⊆ (T j).boundary ℝ := by
    rw [hTb j]
    simpa only [image_image,Function.comp_def] using (image_mono hright : Q '' _ ⊆ Q '' _)
  obtain ⟨G',hG',hGs,hpres,q7,hdegree,hcount⟩ :=
    aaFB N T (fun k => ⟨hTi k,hTe k⟩)
      hTd i j hij (Q ∘ r) hrp fMg jwA hl hh
  have heR : Ends ⊆ Rect := by
    rintro x ⟨hx,hy⟩; rcases hx with hx | hx <;> exact ⟨by simp_all,hy⟩
  have hcR : Corners ⊆ Rect := by
    rintro x ⟨hx,hy⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    refine ⟨?_,?_⟩
    · rcases hx with hx | hx <;> norm_num [hx]
    · rcases hy with hy | hy <;> norm_num [hy]
  have kH : (Q ∘ r) '' Sides =
      (Q ∘ r) '' (Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) ∪
      (Q ∘ r) '' (Icc (0 : ℝ) 1 ×ˢ ({-1} : Set ℝ)) := by
    rw [show ({-1,1} : Set ℝ) = {1} ∪ {-1} by ext x; simp [or_comm],prod_union,image_union]
  have himage : Q '' C' = G'.space := by
    rw [hnew,image_union,iOH Q.injOn hCQ
      (sdiff_subset.trans ((image_mono heR).trans hrQ.image_subset)),
      iOH Q.injOn ((image_mono heR).trans hrQ.image_subset)
        ((image_mono hcR).trans hrQ.image_subset),image_image,image_image,image_image]
    change Q '' C \ ((Q ∘ r) '' Ends \ (Q ∘ r) '' Corners) ∪ (Q ∘ r) '' Sides = _
    rw [aaFy (Q ∘ r) fMg,kH,←hTC]
    exact hGs.symm
  have eCf : Nat.card (ConnectedComponents G'.space) + 1 =
      Nat.card (ConnectedComponents G.space) := by
    convert hcount using 2
    exact congrArg (fun A : Set V3 => ConnectedComponents A) (hG.trans hTC.symm)
  exact ⟨G',hG',himage.symm,hpres,q7,hdegree,eCf,by omega⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Band" => Icc (-1 : ℝ) 1
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
local notation "Quarter" => Set.prod (Set.prod (Icc (-1 : ℝ) 0) Band) (Icc (0 : ℝ) 1)
theorem aaE1
    {X ι V : Type*} [Qa X]
    [Qc V] [Qf ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qb X V3} {N F S : Set X}
    {d U C : Set V} {a b : V}
    (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hC : c8 ℝ C {a,b})
    (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    {k : V × ℝ → X} (hk : e5 e k (d ×ˢ Band)) (hki : InjOn k (d ×ˢ Band))
    (hkN : MapsTo k (d ×ˢ Band) N)
    (hkF : ∀ z ∈ d ×ˢ Band,k z ∈ F ↔ z.1 ∈ U)
    (hkS : ∀ z ∈ d ×ˢ Band,k z ∈ S ↔ z.1 ∈ C)
    (positive : Bool) :
    ∃ (q : P2 → V) (u : C3 → X),
      fF q Rect ∧ InjOn q Rect ∧ MapsTo q Rect d ∧ q 0 = a ∧
      e5 e u Quarter ∧ InjOn u Quarter ∧
      (∀ z,u z = k (q (z.2,-z.1.1),if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4))) ∧
      u 0 = k (a,if positive then (1/2 : ℝ) else -1/2) ∧
      u '' Quarter ⊆ N ∧
      (∀ z ∈ Quarter,u z ∈ F ↔ z.1.1 = 0) ∧
      (∀ z ∈ Quarter,u z ∈ S ↔ z.2 = 0) ∧
      ∀ z ∈ Quarter,u z ∈ k '' (d ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ z.1.2 ≤ 0 := by
  obtain ⟨q,hq,hqi,hqd,hq0,hqU,hqC⟩ := aaE2 hd hU hC hab hUC
  let t : C3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ C3 (1/2 : ℝ) +
    (1/4 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap
  let A : C3 →ᴬ[ℝ] (P2 × ℝ) :=
    ((ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap.prod
      (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap)).prod
      (if positive then t else -t)
  have czs (z : C3) : A z = ((z.2,-z.1.1),
      if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) := by
    apply Prod.ext
    · rfl
    · cases positive
      · change -((1/2 : ℝ)+(1/4)*z.1.2) = -(1/2+z.1.2/4)
        ring
      · change (1/2 : ℝ)+(1/4)*z.1.2 = 1/2+z.1.2/4
        ring
  have bcg (z : C3) (hz : z ∈ Quarter) : A z ∈ Rect ×ˢ Band := by
    rw [czs]
    refine ⟨⟨hz.2,⟨by linarith [hz.1.1.2],by linarith [hz.1.1.1]⟩⟩,?_⟩
    change -1 ≤ (if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) ∧
      (if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) ≤ 1
    split <;> constructor <;> linarith [hz.1.2.1,hz.1.2.2]
  have hAf : fF A Quarter := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
      ((aa2 (by norm_num : (-1 : ℝ) < 0)).prod
        (aa2 (by norm_num : (-1 : ℝ) < 1))).prod
        (aa2 (by norm_num : (0 : ℝ) < 1))
    exact ⟨K,hK,hKs,K.wY A⟩
  have hid : fF (id : ℝ → ℝ) Band := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := aa2 (by norm_num : (-1 : ℝ) < 1)
    exact ⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let g := Prod.map q (id : ℝ → ℝ) ∘ A
  have hg : fF g Quarter := (hq.prodMap hid).comp hAf bcg
  have ag6 (z : C3) : g z = (q (z.2,-z.1.1),
      if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) := by
    change Prod.map q id (A z) = _
    rw [czs]
    rfl
  have hgd (z : C3) (hz : z ∈ Quarter) : g z ∈ d ×ˢ Band :=
    ⟨hqd (bcg z hz).1,(bcg z hz).2⟩
  have hgi : InjOn g Quarter := by
    intro z hz w hw heq
    have heq' := heq
    rw [ag6,ag6] at heq'
    have hh := hqi (bcg z hz).1 (bcg w hw).1 (congrArg Prod.fst heq')
    have ht := congrArg Prod.snd heq'
    have h0 : z.1.1 = w.1.1 := by have h := congrArg Prod.snd hh; change -z.1.1 = -w.1.1 at h; linarith
    have h1 : z.1.2 = w.1.2 := by dsimp at ht; split at ht <;> linarith
    exact Prod.ext (Prod.ext h0 h1) (congrArg Prod.fst hh)
  let u := k ∘ g
  have hu : e5 e u Quarter := by
    obtain ⟨K,hK,hKs,hKf⟩ := hg
    rw [←hKs]
    exact hk.afH K hK ⟨K,hK,rfl,hKf⟩ (fun z hz => hgd z (hKs.subset hz))
  have hui : InjOn u Quarter := fun z hz w hw heq => hgi hz hw (hki (hgd z hz) (hgd w hw) heq)
  refine ⟨q,u,hq,hqi,hqd,hq0,hu,hui,fun z => congrArg k (ag6 z),?_,?_,?_,?_,?_⟩
  · change k (g 0) = _
    rw [ag6]
    have h00 : ((0 : C3).2,-(0 : C3).1.1) = (0 : P2) := by ext <;> simp
    rw [h00,hq0]
    congr 1
    apply Prod.ext
    · rfl
    · split <;> norm_num
  · rintro _ ⟨z,hz,rfl⟩
    exact hkN (hgd z hz)
  · intro z hz
    change k (g z) ∈ F ↔ _
    rw [hkF _ (hgd z hz),ag6]
    exact (hqU (z.2,-z.1.1) (bcg z hz).1).trans neg_eq_zero
  · intro z hz
    change k (g z) ∈ S ↔ _
    rw [hkS _ (hgd z hz),ag6]
    exact hqC (z.2,-z.1.1) (bcg z hz).1
  · intro z hz
    have hm : u z ∈ k '' (d ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ (g z).2 ∈ Icc (-1/2 : ℝ) (1/2) := by
      constructor
      · rintro ⟨w,hw,heq⟩
        have hwI : w ∈ d ×ˢ Band := ⟨hw.1,by constructor <;> linarith [hw.2.1,hw.2.2]⟩
        have hh := hki hwI (hgd z hz) heq
        exact hh ▸ hw.2
      · exact fun h => ⟨g z,⟨(hgd z hz).1,h⟩,rfl⟩
    rw [hm,ag6]
    change ((-1/2 : ℝ) ≤ (if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) ∧
      (if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4)) ≤ 1/2) ↔ z.1.2 ≤ 0
    split <;> constructor <;> intro h
    · linarith [h.2]
    · constructor <;> linarith [hz.1.2.1]
    · linarith [h.1]
    · constructor <;> linarith [hz.1.2.1]
theorem uY.aaE3
    {X ι V : Type*} [Qa X] [T2Space X]
    [Qc V] [Qf ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qb X V3} {N E S : Set X} {j : V2 → X}
    (P : uY e N j)
    (bDX : frontier N = N ∩ (frontier E ∪ S))
    {d U C : Set V} {a b : V}
    (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hC : c8 ℝ C {a,b})
    (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    (H : Disk ≃ₜ d) (hH : H.f8)
    (aRy : ∀ z : Disk,(z : V2) ∈ Rim ↔ (H z : V) ∈ U ∪ C)
    {f : V → X} (hj : ∀ z : Disk,j z = f (H z))
    (hjU : ∀ z : Disk,j z ∈ frontier E ↔ (H z : V) ∈ U)
    (hjC : ∀ z : Disk,j z ∈ S ↔ (H z : V) ∈ C)
    (hmark : ∀ z ∈ Rim,∀ t ∈ Band,
      (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (P.map (z,t) ∈ S ↔ j z ∈ S)) (positive : Bool) :
    ∃ (k : V × ℝ → X) (q : P2 → V) (u : C3 → X),
      (∀ z (hz : z ∈ d ×ˢ Band),k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2)) ∧
      fF q Rect ∧ InjOn q Rect ∧ MapsTo q Rect d ∧ q 0 = a ∧
      e5 e u Quarter ∧ InjOn u Quarter ∧
      (∀ z,u z = k (q (z.2,-z.1.1),if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4))) ∧
      u 0 = k (a,if positive then (1/2 : ℝ) else -1/2) ∧
      u '' Quarter ⊆ N ∧
      (∀ z ∈ Quarter,u z ∈ frontier E ↔ z.1.1 = 0) ∧
      (∀ z ∈ Quarter,u z ∈ S ↔ z.2 = 0) ∧
      ∀ z ∈ Quarter,u z ∈ P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ z.1.2 ≤ 0 := by
  obtain ⟨k,hk,hki,hkP,_,hkN,_,hkF,hkS,_⟩ :=
    P.qSz bDX (O := univ) (fun _ _ => mem_univ _)
      hd H hH aRy hj hjU hjC hmark
  obtain ⟨q,u,hq,hqi,hqd,hq0,hu,hui,aw6,hu0,huN,huF,huS,huQ⟩ :=
    aaE1 hd hU hC hab hUC hk hki
      (fun _ hz => (hkN hz).1) hkF hkS positive
  have himage : k '' (d ×ˢ Icc (-1/2 : ℝ) (1/2)) =
      P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hzB : z ∈ d ×ˢ Band := ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      exact ⟨(H.symm ⟨z.1,hz.1⟩,z.2),⟨(H.symm ⟨z.1,hz.1⟩).property,hz.2⟩,
        (hkP z hzB).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      have ht : z.2 ∈ Band := by constructor <;> linarith [hz.2.1,hz.2.2]
      refine ⟨((H ⟨z.1,hz.1⟩ : V),z.2),⟨(H ⟨z.1,hz.1⟩).property,hz.2⟩,?_⟩
      rw [hkP _ ⟨(H ⟨z.1,hz.1⟩).property,ht⟩]
      simp only [H.symm_apply_apply]
  refine ⟨k,q,u,hkP,hq,hqi,hqd,hq0,hu,hui,aw6,hu0,huN,huF,huS,?_⟩
  simpa only [himage] using huQ
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (0 : ℝ) 1
theorem aiV.aaGn
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hW : j3 e W) (hWS : frontier W = S)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,
      ∃ H : OpenPartialHomeomorph X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0)
      {j : V2 → X} (_hj : e5 e j Disk)
      (_hji : InjOn j Disk) (_hjF : MapsTo j Disk (frontier E))
      (_hjW : MapsTo j Disk W) (_hjR : MapsTo j Disk (interior R))
      {O : Set X} (_hO : IsOpen O) (_hjO : j '' Disk ⊆ O),
    ∃ k : V2 × ℝ → X,
      e5 e k (Disk ×ˢ J) ∧ InjOn k (Disk ×ˢ J) ∧
      MapsTo k (Disk ×ˢ J) (D ∩ W) ∧ MapsTo k (Disk ×ˢ J) (O ∩ interior R) ∧
      (∀ x ∈ Disk, k (x,0) = j x) ∧
      (∀ z ∈ Disk ×ˢ J, k z ∈ E ↔ z.2 = 0) ∧
      (∀ z ∈ Disk ×ˢ J, k z ∈ S ↔ j z.1 ∈ S) ∧
      k '' (Disk ×ˢ J) ∩ E = j '' Disk ∧
      Nonempty (adW e (k '' (Disk ×ˢ J))
        (k '' ((Rim ×ˢ J) ∪ (Disk ×ˢ ({0,1} : Set ℝ))))) ∧
      ∃ (K : Set X) (s : Finset (D ∪ K : Set X))
        (P : c4N e D W (O ∩ interior R) j K s), P.map = k := by
  intro X R E mD j hj hji hjF hjW hjR O hO hjO
  have heD := b.ball.qSY he.compatible he.cover
  have mJv : ∀ x ∈ frontier D ∩ frontier W,
      ∃ H : OpenPartialHomeomorph X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ frontier D ↔ H y 0 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier W ↔ H y 1 = 0 := by
    intro x hx
    have hxS : x ∈ S := hWS ▸ hx.2
    have hxR := hSR hxS
    have hxE := (b.eCh he hdim hi hxR).mpr hx.1
    obtain ⟨H,hxH,hHz,hHe,hHS,hHE⟩ := mD x ⟨hxS,hxE⟩
    let G := H.restrOpen (interior R) isOpen_interior
    refine ⟨G,⟨hxH,hxR⟩,hHz,?_,?_,?_⟩
    · intro i
      exact (e i).blG H (hHe i) isOpen_interior
    · intro y hy
      exact (b.eCh he hdim hi hy.2).symm.trans (hHE y hy.1)
    · intro y hy
      exact hWS ▸ hHS y hy.1
  have hjD : MapsTo j Disk (frontier D) := fun z hz =>
    (b.eCh he hdim hi (hjR hz)).mp (hjF hz)
  obtain ⟨K,s,⟨P⟩⟩ :=
    aaGo e D W (O ∩ interior R) j
      b.ball.isCompact heD hW mJv
      hj hji hjD hjW (hO.inter isOpen_interior)
      (subset_inter hjO (image_subset_iff.mpr hjR))
  let k := P.map
  have hk0 : ∀ z ∈ Disk,k (z,0) = j z := P.f7c
  have gSi : MapsTo k (Disk ×ˢ J) (D ∩ W) := fun z hz => (P.gSj hz).1.1
  have hkO : MapsTo k (Disk ×ˢ J) (O ∩ interior R) := fun z hz => (P.gSj hz).1.2
  have hout : E ⊆ (interior D)ᶜ := closure_minimal
    (fun _ hy hz => hy.2 (interior_subset hz)) isOpen_interior.isClosed_compl
  have hkE (z) (hz : z ∈ Disk ×ˢ J) : k z ∈ E ↔ z.2 = 0 := by
    constructor
    · intro hzE
      exact (P.keK z hz).mp ⟨subset_closure (gSi hz).1,hout hzE⟩
    · intro ht
      rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]
      exact isClosed_closure.frontier_subset (hjF hz.1)
  refine ⟨k,P.dX5,P.map_injective,gSi,hkO,P.f7c,hkE,?_,?_,?_,K,s,P,rfl⟩
  · intro z hz
    simpa only [hWS] using P.qSZ z hz
  · ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hx⟩
      have ht := (hkE z hz).mp hx
      rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]
      exact ⟨z.1,hz.1,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨(z,0),⟨hz,by norm_num⟩,P.f7c z hz⟩,
        isClosed_closure.frontier_subset (hjF hz)⟩
  · exact bUI
      ((arl (ι := Fin 2)).prod
        (aa2 (show (0 : ℝ) < 1 by norm_num)))
      (ContinuousLinearEquiv.ofFinrankEq (by simp)) P.dX5 subset_rfl P.map_injective
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aiV.aaFE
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
    let E := closure (p7 ι κ L \ D)
    ∃ W : ((sphere (0 : Fin 2 → ℝ) 1) × Icc (-1 : ℝ) 1) ≃ₜ (p '' Ann),
      p '' Ann = E ∩ D ∧
      (∀ z, (W z : lY ι κ L) ∈
        frontier (p7 ι κ L) ↔
          (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1) ∧
      (fun z => (W z : lY ι κ L)) '' {z | (z.2 : ℝ) = 0} =
        p '' P.boundary ℝ := by
  classical
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  let A := E ∩ frontier R
  let T := p '' Ann
  have e1i : IsCompact Ann :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  have hT : T = E ∩ D :=
    (f67 p hp cW kL hint rP).trans
      (he.e1l b.ball.isCompact.isClosed b.a0c
        b.ball.aJn).symm
  obtain ⟨_,_,_,kS,_,_,f68⟩ := b.bQQ he hdim hi
  have hcover : A ∪ T = frontier E := by
    rw [f68,←kS,←hT]
    exact union_comm _ _
  let f : Ann → T := fun z => ⟨p z,z,z.property,rfl⟩
  have hf : Continuous f := hp.domRestrict.subtype_mk _
  have hfi : Function.Injective f := fun x y h =>
    Subtype.ext (hpi x.property y.property (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨x,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  let : CompactSpace Ann := isCompact_iff_compactSpace.mp e1i
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  obtain ⟨gamma,a,hgi,ha,hav,hgd,hgr,_,hge⟩ :=
    mIW P hP hPi ahb beB
  obtain ⟨G,_,_,hfix,hrange,_⟩ :=
    dO.mJc gamma hgi a ha hav hgd hge
  have atp (z : Ann) (hz : depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
      G z = z := by
    rcases hz with hz | hz
    · obtain ⟨w,rfl⟩ := (dO.beC false).symm.subset hz
      exact hfix false w
    · obtain ⟨w,rfl⟩ := (dO.beC true).symm.subset hz
      exact hfix true w
  have efn (z : Ann) :
      (depth 8 (G.symm z : P2) = -1 ∨ depth 8 (G.symm z : P2) = 1) ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 := by
    constructor
    · intro hz
      have hh := atp (G.symm z) hz
      rw [G.apply_symm_apply] at hh
      exact hh ▸ hz
    · intro hz
      have hh : G.symm z = z := by
        apply G.injective
        rw [G.apply_symm_apply,atp z hz]
      simpa only [hh] using hz
  obtain ⟨C,_,hCv⟩ := dO.Annuli.egG
  let CY := sphere (0 : Fin 2 → ℝ) 1
  let J := Icc (-1 : ℝ) 1
  let W : (CY × J) ≃ₜ T :=
    (Homeomorph.Set.prod CY J).symm.trans (C.symm.trans (G.symm.trans H))
  have egH (z : CY × J) : (W z : X) ∈ A ↔
      (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 := by
    have hWE : (W z : X) ∈ E := (hT.subset (W z).property).1
    change ((p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩))) ∈ E ∧
      p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) ∈ frontier R) ↔ _
    change p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) ∈ E at hWE
    rw [and_iff_right hWE,rP,efn]
    have hh := hCv (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)
    rw [C.apply_symm_apply] at hh
    rw [←hh]
  have lP : (fun z => (W z : X)) '' {z : CY × J | (z.2 : ℝ) = 0} =
      p '' P.boundary ℝ := by
    have a15 : G.symm '' {z : Ann | depth 8 (z : P2) = 0} = range gamma := by
      rw [←qSM,←hrange,image_image]
      simp only [G.symm_apply_apply,image_id']
    have cv2 : (fun z : CY × J => C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩) ''
        {z | (z.2 : ℝ) = 0} = {z : Ann | depth 8 (z : P2) = 0} := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        have hh := hCv (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)
        rw [C.apply_symm_apply] at hh
        exact hh.symm.trans hz
      · intro hw
        let z : CY × J := (⟨(C w).val.1,(C w).property.1⟩,⟨(C w).val.2,(C w).property.2⟩)
        refine ⟨z,(hCv w).trans hw,?_⟩
        exact C.symm_apply_apply w
    change ((p ∘ Subtype.val) ∘ G.symm ∘
      (fun z : CY × J => C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) '' _ = _
    simp only [image_comp]
    rw [cv2,a15,hgr]
  refine ⟨W,hT,?_,lP⟩
  intro z
  have hWE : (W z : X) ∈ E := (hT.subset (W z).property).1
  exact (and_iff_right hWE).symm.trans (egH z)
theorem aaFF
    {X Y : Type*} [Qa X] [T2Space X] [Qa Y] [CompactSpace Y]
    {T F : Set X} (W : (Y × Icc (-1 : ℝ) 1) ≃ₜ T)
    (rP : ∀ z, (W z : X) ∈ F ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
    (side : Bool) :
    ∃ B : Set X, IsClosed B ∧ B ⊆ T ∧
      ∃ H : (Y × I) ≃ₜ B,
        (∀ z, (H z : X) ∈ F ↔ (z.2 : ℝ) = 0) ∧
        (range (fun y => (H (y,1) : X)) =
          (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0}) ∧
        ∀ z, ∃ w, w.1 = z.1 ∧
          (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
          (H z : X) = W w := by
  let height : I → ℝ := fun t => if side then 1 - t else t - 1
  have hh (t : I) : height t ∈ Icc (-1 : ℝ) 1 := by
    have ht0 := t.property.1
    have ht1 := t.property.2
    cases side <;> simp only [height,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith
  let j : Y × I → Y × Icc (-1 : ℝ) 1 := fun z => (z.1,⟨height z.2,hh z.2⟩)
  have hjc : Continuous j := by
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    cases side <;> dsimp [height] <;> fun_prop
  have hji : Function.Injective j := by
    intro z w heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg (fun x : Y × Icc (-1 : ℝ) 1 => (x.2 : ℝ)) heq
    change z.1 = w.1 at hfst
    apply Prod.ext hfst
    apply Subtype.ext
    change height z.2 = height w.2 at hsnd
    cases side <;> dsimp [height] at hsnd <;> linarith
  let f : Y × I → X := fun z => W (j z)
  have hfc : Continuous f := continuous_subtype_val.comp (W.continuous.comp hjc)
  have hfi : Function.Injective f := fun z w h => hji (W.injective (Subtype.ext h))
  let B := range f
  let fB : Y × I → B := fun z => ⟨f z,mem_range_self z⟩
  have mJd : Continuous fB := hfc.subtype_mk _
  have hfBi : Function.Injective fB := fun z w h =>
    hfi (congrArg (fun x : B => (x : X)) h)
  have hfBs : Function.Surjective fB := by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  let H := (mJd.isClosedEmbedding hfBi).isEmbedding.toHomeomorphOfSurjective hfBs
  refine ⟨B,(isCompact_range hfc).isClosed,?_,H,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (W (j z)).property
  · intro z
    change f z ∈ F ↔ _
    rw [rP]
    change height z.2 = -1 ∨ height z.2 = 1 ↔ (z.2 : ℝ) = 0
    have ht0 := z.2.property.1
    have ht1 := z.2.property.2
    cases side <;> dsimp [height] <;> constructor
    · rintro (h | h) <;> linarith
    · intro h; left; linarith
    · rintro (h | h) <;> linarith
    · intro h; right; linarith
  · have hj1 (y : Y) : j (y,1) = (y,⟨0,by norm_num⟩) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        cases side <;> norm_num [j,height]
    apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      refine ⟨j (y,1),?_,rfl⟩
      rw [hj1]
      rfl
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨z.1,?_⟩
      change (W (j (z.1,1)) : X) = W z
      rw [hj1]
      have hh : ((z.1,⟨0,by norm_num⟩) : Y × Icc (-1 : ℝ) 1) = z :=
        Prod.ext             rfl (Subtype.ext hz.symm)
      rw [hh]
  · intro z
    exact ⟨j z,rfl,rfl,rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric unitInterval
namespace PoincareMT.aY
theorem qUv
    {Y κ : Type*} [Qa Y] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {r : ℝ} (hr : 0 < r)
    (hinj : InjOn (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup)
      (closedBall 0 r))
    (v : C(Y,κ → ℝ)) (hvi : Function.Injective v) (hvn : ∀ y, ‖v y‖ = r) :
    ∃ F : C(Y × I,(κ → ℝ) ⧸ L.toAddSubgroup),
      Function.Injective F ∧
      (∀ y, F (y,0) = QuotientAddGroup.mk (v y)) ∧
      (∀ z, F z = QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1)) ∧
      ∀ z, F z ∈ (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
        ball 0 r ↔ (z.2 : ℝ) ≠ 0 := by
  let w : Y × I → κ → ℝ := fun z => (1 - (z.2 : ℝ)/2) • v z.1
  have hc : Continuous w := by fun_prop
  have hpos (z : Y × I) : 0 < 1 - (z.2 : ℝ)/2 := by
    have := z.2.property.2
    linarith
  have hn (z : Y × I) : ‖w z‖ = (1 - (z.2 : ℝ)/2) * r := by
    change ‖(1 - (z.2 : ℝ)/2) • v z.1‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos z),hvn]
  have hw (z : Y × I) : w z ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff,hn]
    have := z.2.property.1
    nlinarith
  let F : C(Y × I,(κ → ℝ) ⧸ L.toAddSubgroup) :=
    ⟨fun z => QuotientAddGroup.mk (w z),QuotientAddGroup.continuous_mk.comp hc⟩
  refine ⟨F,?_,?_,fun _ => rfl,?_⟩
  · intro z z' hh
    have heq : w z = w z' := hinj (hw z) (hw z') hh
    have hnorm := congrArg norm heq
    rw [hn,hn] at hnorm
    have ht : (z.2 : ℝ) = z'.2 := by nlinarith
    have hv : v z.1 = v z'.1 := by
      apply smul_right_injective (κ → ℝ) (hpos z).ne'
      change (1 - (z.2 : ℝ)/2) • v z.1 = (1 - (z.2 : ℝ)/2) • v z'.1
      simpa only [w,←ht] using heq
    exact Prod.ext (hvi hv) (Subtype.ext ht)
  · intro y
    change QuotientAddGroup.mk ((1 - ((0 : I) : ℝ)/2) • v y) = _
    simp
  · intro z
    constructor
    · rintro ⟨x,hx,hxF⟩ hz
      have heq : x = w z := hinj (ball_subset_closedBall hx) (hw z) hxF
      have hh := mem_ball_zero_iff.mp hx
      rw [heq,hn,hz] at hh
      linarith
    · intro hz
      refine ⟨w z,?_,rfl⟩
      rw [mem_ball_zero_iff,hn]
      have ht := lt_of_le_of_ne z.2.property.1 (Ne.symm hz)
      nlinarith
theorem aaJ2
    {X Y κ : Type*} [Qa X] [Qa Y] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (H : (Y × I) ≃ₜ B)
    (lW : ∀ z, (H z : X) ∈ A ↔ (z.2 : ℝ) = 0)
    {r : ℝ} (hr : 0 < r)
    (hinj : InjOn (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup)
      (closedBall 0 r))
    (q : C(A,(κ → ℝ) ⧸ L.toAddSubgroup)) (hqi : Function.Injective q)
    (abY : ∀ x, q x ∉
      (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' ball 0 r)
    (v : C(Y,κ → ℝ)) (hvi : Function.Injective v) (hvn : ∀ y, ‖v y‖ = r)
    (hzero : ∀ y, q ⟨H (y,0),(lW _).mpr rfl⟩ = QuotientAddGroup.mk (v y)) :
    ∃ F : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup), Function.Injective F ∧
      (∀ x : A, F ⟨x,Or.inl x.property⟩ = q x) ∧
      ∀ z, F ⟨H z,Or.inr (H z).property⟩ =
        QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1) := by
  obtain ⟨g,hgi,hg0,hgv,iO9⟩ :=
    qUv L hr hinj v hvi hvn
  let C := A ∪ B
  let a : Set C := Subtype.val ⁻¹' A
  let b : Set C := Subtype.val ⁻¹' B
  let fA : C(a,(κ → ℝ) ⧸ L.toAddSubgroup) :=
    ⟨fun x => q ⟨x.val,x.property⟩,by fun_prop⟩
  let fB : C(b,(κ → ℝ) ⧸ L.toAddSubgroup) :=
    ⟨fun x => g (H.symm ⟨x.val,x.property⟩),by fun_prop⟩
  have hagree (x : C) (hxa : x ∈ a) (hxb : x ∈ b) :
      fA ⟨x,hxa⟩ = fB ⟨x,hxb⟩ := by
    let z := H.symm ⟨x,hxb⟩
    have hzx : (H z : X) = x := congrArg Subtype.val (H.apply_symm_apply _)
    have ht : (z.2 : ℝ) = 0 := (lW z).mp (hzx.symm ▸ hxa)
    have hz : z = (z.1,0) := Prod.ext rfl (Subtype.ext ht)
    change q ⟨x,hxa⟩ = g z
    rw [hz,hg0,←hzero]
    congr 1
    apply Subtype.ext
    exact hzx.symm.trans (congrArg (fun w => (H w : X)) hz)
  have hcover : a ∪ b = univ := by
    ext x
    exact iff_true_intro x.property
  obtain ⟨F,hFA,hFB⟩ := afP.e1k a b
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    hcover fA fB hagree
  have hFa (x : C) (hx : (x : X) ∈ A) : F x = q ⟨x,hx⟩ := hFA ⟨x,hx⟩
  have hFb (x : C) (hx : (x : X) ∈ B) : F x = g (H.symm ⟨x,hx⟩) := hFB ⟨x,hx⟩
  have mD (x : A) (z : Y × I) (hh : q x = g z) : (x : X) = H z := by
    have ht : (z.2 : ℝ) = 0 := by
      by_contra hn
      exact abY x (hh.symm ▸ (iO9 z).mpr hn)
    have hz : z = (z.1,0) := Prod.ext rfl (Subtype.ext ht)
    have hq : q x = q ⟨H (z.1,0),(lW _).mpr rfl⟩ := by
      rw [hzero,←hg0,←hz]
      exact hh
    have hx := congrArg Subtype.val (hqi hq)
    exact hx.trans (congrArg (fun w => (H w : X)) hz).symm
  refine ⟨F,?_,fun x => hFa _ x.property,?_⟩
  · intro x y hh
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · rw [hFa x hx,hFa y hy] at hh
      exact congrArg (fun z : A => (z : X)) (hqi hh)
    · rw [hFa x hx,hFb y hy] at hh
      exact (mD ⟨x,hx⟩ _ hh).trans (congrArg Subtype.val (H.apply_symm_apply _))
    · rw [hFb x hx,hFa y hy] at hh
      exact ((mD ⟨y,hy⟩ _ hh.symm).trans
        (congrArg Subtype.val (H.apply_symm_apply _))).symm
    · rw [hFb x hx,hFb y hy] at hh
      exact congrArg (fun z : B => (z : X)) (H.symm.injective (hgi hh))
  · intro z
    rw [hFb _ (H z).property]
    simpa only [H.symm_apply_apply] using hgv z
theorem aaJ3
    {X Y : Type*} [Qa X] [Qa Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (H : (Y × I) ≃ₜ B)
    (lW : ∀ z, (H z : X) ∈ A ↔ (z.2 : ℝ) = 0) :
    ∃ K : C(I × ↥(A ∪ B),↥(A ∪ B)),
      (∀ x, K (0,x) = x) ∧ (∀ x, (K (1,x) : X) ∈ A) ∧
      ∀ (t : I) (x : ↥(A ∪ B)), (x : X) ∈ A → K (t,x) = x := by
  let C := A ∪ B
  let a : Set (I × C) := {z | z.2.val ∈ A}
  let b : Set (I × C) := {z | z.2.val ∈ B}
  let coords : b → Y × I := fun z => H.symm ⟨z.val.2,z.property⟩
  have aae : Continuous coords := H.symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  let moved : b → Y × I := fun z => ((coords z).1,
    ⟨(1 - (z.val.1 : ℝ)) * ((coords z).2 : ℝ),
      mul_nonneg (sub_nonneg.mpr z.val.1.property.2) (coords z).2.property.1,
      mul_le_one₀ (by linarith [z.val.1.property.1]) (coords z).2.property.1
        (coords z).2.property.2⟩)
  have c31 : Continuous moved := by
    apply aae.fst.prodMk
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).mul
        (continuous_subtype_val.comp aae.snd)
  let f : C(a,C) := ⟨fun z => z.val.2,by fun_prop⟩
  let g : C(b,C) := ⟨fun z => ⟨H (moved z),Or.inr (H (moved z)).property⟩,
    (continuous_subtype_val.comp (H.continuous.comp c31)).subtype_mk _⟩
  have mKI (z : b) : (H (coords z) : X) = z.val.2 :=
    congrArg Subtype.val (H.apply_symm_apply _)
  have hagree (z : I × C) (ha : z ∈ a) (hb : z ∈ b) : f ⟨z,ha⟩ = g ⟨z,hb⟩ := by
    have hz : ((coords ⟨z,hb⟩).2 : ℝ) = 0 :=
      (lW _).mp ((mKI ⟨z,hb⟩).symm ▸ ha)
    have hh : moved ⟨z,hb⟩ = coords ⟨z,hb⟩ := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (1 - (z.1 : ℝ)) * ((coords ⟨z,hb⟩).2 : ℝ) = _
        rw [hz,mul_zero]
    apply Subtype.ext
    change z.2.val = (H (moved ⟨z,hb⟩) : X)
    rw [hh]
    exact (mKI ⟨z,hb⟩).symm
  have hcover : a ∪ b = univ := by
    ext z
    exact iff_true_intro z.2.property
  obtain ⟨K,hKa,hKb⟩ := afP.e1k a b
    (hA.preimage (continuous_subtype_val.comp continuous_snd))
    (hB.preimage (continuous_subtype_val.comp continuous_snd)) hcover f g hagree
  refine ⟨K,?_,?_,?_⟩
  · intro x
    by_cases hx : (x : X) ∈ A
    · exact hKa ⟨(0,x),hx⟩
    · have hb := x.property.resolve_left hx
      rw [hKb ⟨(0,x),hb⟩]
      apply Subtype.ext
      have hh : moved ⟨(0,x),hb⟩ = coords ⟨(0,x),hb⟩ := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          simp [moved]
      change (H (moved ⟨(0,x),hb⟩) : X) = x
      rw [hh]
      exact mKI _
  · intro x
    by_cases hx : (x : X) ∈ A
    · rw [hKa ⟨(1,x),hx⟩]
      exact hx
    · have hb := x.property.resolve_left hx
      rw [hKb ⟨(1,x),hb⟩]
      apply (lW _).mpr
      simp [moved]
  · intro t x hx
    exact hKa ⟨(t,x),hx⟩
theorem aaJ4
    {X Y Z : Type*} [Qa X] [Qa Y] [Qa Z]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (H : (Y × I) ≃ₜ B)
    (lW : ∀ z, (H z : X) ∈ A ↔ (z.2 : ℝ) = 0)
    (f g : C(↥(A ∪ B),Z))
    (hagree : ∀ x : ↥(A ∪ B), (x : X) ∈ A → f x = g x) :
    f.Homotopic g := by
  obtain ⟨K,h0,h1,_⟩ := aaJ3 hA hB H lW
  let last : C(↥(A ∪ B),↥(A ∪ B)) := K.comp ⟨fun x => (1,x),by fun_prop⟩
  have hf : f.Homotopic (f.comp last) := ⟨{
    toContinuousMap := f.comp K
    map_zero_left := fun x => congrArg f (h0 x)
    map_one_left := fun _ => rfl }⟩
  have hg : g.Homotopic (g.comp last) := ⟨{
    toContinuousMap := g.comp K
    map_zero_left := fun x => congrArg g (h0 x)
    map_one_left := fun _ => rfl }⟩
  have heq : f.comp last = g.comp last := ContinuousMap.ext (fun x => hagree _ (h1 x))
  exact hf.trans (heq ▸ hg.symm)
theorem aiV.aaF8
    {ι κ α Y : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace Y] [ConnectedSpace Y] [Nonempty Y]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ {B : Set X}, IsClosed B → B ⊆ E ∩ D →
    ∀ H : (Y × I) ≃ₜ B,
    (∀ z, (H z : X) ∈ frontier R ↔ (z.2 : ℝ) = 0) →
    ∃ a : sphere (0 : ι → ℝ) 1,
      let A := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a.val}
      ∃ F : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup), Function.Injective F ∧
        (∀ x : A, F ⟨x,Or.inl x.property⟩ = x.val.2) ∧
        (∀ z, F ⟨H z,Or.inr (H z).property⟩ ∈
          (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
            Metric.ball 0 (3/2) ↔ (z.2 : ℝ) ≠ 0) ∧
        F.Homotopic ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ ∧
        (∀ y, (H (y,0) : X).1 = a.val) ∧
        ∃ v : C(Y,κ → ℝ), Function.Injective v ∧ (∀ y, ‖v y‖ = (3/2 : ℝ)) ∧
          (∀ y, (QuotientAddGroup.mk (v y) : (κ → ℝ) ⧸ L.toAddSubgroup) =
            (H (y,0) : X).2) ∧
          ∀ z, F ⟨H z,Or.inr (H z).property⟩ =
            QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1) := by
  classical
  intro X R E B hB hBE H hHr
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hu
  let S := sphere (0 : ι → ℝ) 1
  have hSf : S.Finite := by
    apply ((Set.finite_singleton (fun _ : ι => (-1 : ℝ))).insert (fun _ : ι => (1 : ℝ))).subset
    intro x hx
    have hc : x = (fun _ => x default) := funext (fun i => congrArg x (Subsingleton.elim i default))
    have hn : |x default| = 1 := by
      have hh := mem_sphere_zero_iff_norm.mp hx
      rwa [hc,pi_norm_const,Real.norm_eq_abs] at hh
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with hn | hn
    · exact Or.inl (hc.trans (by rw [hn]))
    · exact Or.inr (hc.trans (by rw [hn]))
  let : Finite S := hSf.to_subtype
  let : DiscreteTopology S := inferInstance
  have cW (y : Y) : (H (y,0) : X) ∈ frontier R := (hHr _).mpr rfl
  have fO (y : Y) : (H (y,0) : X).1 ∈ S := by
    have hh := cW y
    change (H (y,0) : X) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
      (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hh
    rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hh
    exact hh.1
  let first : C(Y,S) := ⟨fun y => ⟨(H (y,0) : X).1,fO y⟩,
    (continuous_fst.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _⟩
  let a := first (Classical.choice ‹Nonempty Y›)
  have ha (y : Y) : first y = a :=
    (isPreconnected_range first.continuous).subsingleton (mem_range_self y)
      (mem_range_self (Classical.choice ‹Nonempty Y›))
  let A := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a.val}
  have hA : IsClosed A := (isClosed_closure.inter isClosed_frontier).inter
    (isClosed_eq continuous_fst continuous_const)
  have lW (z : Y × I) : (H z : X) ∈ A ↔ (z.2 : ℝ) = 0 := by
    constructor
    · exact fun hz => (hHr z).mp hz.1.2
    · intro hz
      have hh : z = (z.1,0) := Prod.ext rfl (Subtype.ext hz)
      refine ⟨⟨(hBE (H z).property).1,(hHr z).mpr hz⟩,?_⟩
      rw [hh]
      exact congrArg Subtype.val (ha z.1)
  obtain ⟨J,hJ,_,afyC⟩ := b.qUw (by omega)
  have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have j6 (y : Y) : (H (y,0) : X).2 ∈
      (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
        closedBall 0 (3/2) := by
    obtain ⟨z,hz,hzx⟩ := hmark.subset ⟨(hBE (H (y,0)).property).2,cW y⟩
    exact ⟨z.2,hz.2,congrArg Prod.snd hzx⟩
  let v : C(Y,κ → ℝ) := ⟨fun y => J.symm ⟨(H (y,0) : X).2,j6 y⟩,
    continuous_subtype_val.comp (J.symm.continuous.comp
      ((continuous_snd.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _))⟩
  have hv (y : Y) : (QuotientAddGroup.mk (v y) : (κ → ℝ) ⧸ L.toAddSubgroup) =
      (H (y,0) : X).2 := by
    exact (hJ (J.symm ⟨_,j6 y⟩)).symm.trans
      (congrArg Subtype.val (J.apply_symm_apply _))
  have hvi : Function.Injective v := by
    intro y z hh
    have kJ : (H (y,0) : X).2 = (H (z,0) : X).2 :=
      (hv y).symm.trans ((congrArg QuotientAddGroup.mk hh).trans (hv z))
    have a1l := congrArg Subtype.val ((ha y).trans (ha z).symm)
    exact congrArg Prod.fst (H.injective (Subtype.ext (Prod.ext a1l kJ)))
  have hvn (y : Y) : ‖v y‖ = (3/2 : ℝ) := by
    have hle := mem_closedBall_zero_iff.mp (J.symm ⟨_,j6 y⟩).property
    change ‖v y‖ ≤ (3/2 : ℝ) at hle
    apply le_antisymm hle
    by_contra hn
    have hh := b.keC he hdim hi
      ⟨(hBE (H (y,0)).property).1,cW y⟩
    exact hh ⟨v y,mem_ball_zero_iff.mpr (lt_of_not_ge hn),hv y⟩
  let q : C(A,(κ → ℝ) ⧸ L.toAddSubgroup) :=
    ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩
  have hqi : Function.Injective q := by
    intro x y hh
    exact Subtype.ext (Prod.ext (x.property.2.trans y.property.2.symm) hh)
  have abY (x : A) : q x ∉
      (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) '' Metric.ball 0 (3/2) :=
    b.keC he hdim hi x.property.1
  obtain ⟨F,hFi,hFa,hFb⟩ := aaJ2 L hA hB H lW
    (by norm_num : (0 : ℝ) < 3/2) (b.dIf (by omega))
    q hqi abY v hvi hvn (fun y => (hv y).symm)
  obtain ⟨g,_,_,hgv,iO9⟩ := qUv L
    (by norm_num : (0 : ℝ) < 3/2) (b.dIf (by omega)) v hvi hvn
  refine ⟨a,F,hFi,hFa,?_,?_,?_,v,hvi,hvn,hv,hFb⟩
  · intro z
    rw [hFb,←hgv]
    exact iO9 z
  · apply aaJ4 hA hB H lW
    intro x hx
    exact hFa ⟨x,hx⟩
  · exact fun y => congrArg Subtype.val (ha y)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aE2.mGU
    {X E F ι : Type*} [Qa X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qb X V3} {f : X → E} {R : Set X}
    (hm : aE2 e f R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (phi : X → F) (jw : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi R) : aE2 e phi R := by
  obtain ⟨_,n,A,r,M,G,C,hA,aSX,hG,hC,hmark⟩ := hm
  have hgG (x : R) : g (G x) = (x : X) := by
    rw [hG]
    exact (hreal x x.property).2
  have hgM (y : M) : g y = (G.symm y : X) := by
    simpa only [G.apply_symm_apply] using hgG (G.symm y)
  have hML : M ⊆ L.space := by
    intro y hy
    have h := (hreal (G.symm ⟨y,hy⟩) (G.symm ⟨y,hy⟩).property).1
    rwa [←hG,G.apply_symm_apply] at h
  have e0U : MapsTo g M R := by
    intro y hy
    rw [hgM ⟨y,hy⟩]
    exact (G.symm ⟨y,hy⟩).property
  have cVf := hC
  obtain ⟨_,⟨J,hJ,hJM,_⟩,_⟩ := cVf
  have hcomp : fF (phi ∘ g) M := by
    rw [←hJM]
    exact (hg.restrict_finite J hJ (hJM.subset.trans hML)).aQN J hJ jw
  have e0V : InjOn (phi ∘ g) M := by
    intro x hx y hy hxy
    have hxy' := bfy (e0U hx) (e0U hy) hxy
    have hh : G.symm ⟨x,hx⟩ = G.symm ⟨y,hy⟩ :=
      Subtype.ext ((hgM ⟨x,hx⟩).symm.trans (hxy'.trans (hgM ⟨y,hy⟩)))
    exact congrArg Subtype.val (G.symm.injective hh)
  obtain ⟨T,hT,bmv⟩ := hcomp.akI e0V
  refine ⟨jw,n,A,r,_,G.trans T,T.symm.trans C,hA,aSX,?_,hT.symm.trans hC,?_⟩
  · intro x
    change (T (G x) : F) = phi x
    rw [bmv]
    exact congrArg phi (hgG x)
  · intro x
    change (x : X) ∈ frontier R ↔ (C (T.symm (T (G x))) : Fin 4 → ℝ) ∈ ⋃ i, r i
    rw [T.symm_apply_apply]
    exact hmark x
theorem ank.mGU
    {X E F ι : Type*} [Qa X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qb X V3} {f : X → E} {R Q : Set X}
    (hno : ank e f Q)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) (hQR : Q ⊆ R)
    (L : SimplicialComplex ℝ F) (g : F → X)
    (hg : e5 e g L.space)
    (phi : X → F) (hreal : ∀ x ∈ R, phi x ∈ L.space ∧ g (phi x) = x) :
    ank e phi Q := by
  intro x hx hm
  apply hno x hx
  exact hm.mGU L g hg
    (fun y hy => hreal y (hQR (connectedComponentIn_subset _ _ hy))) f hf
    (hfi.mono ((connectedComponentIn_subset _ _).trans hQR))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.aar2
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {B bd Q : Set X}
    (ball : adW e B bd) (hQ : Qd Q) (hPL : j3 e Q)
    (hQB : Q ⊆ B) (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier Q = ⋃ i, S i)
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f B) {x : X} (hx : x ∈ Q) :
    aE2 e f (connectedComponentIn Q x) := by
  obtain ⟨_, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ :=
    ball.qMh f hf hfi
  obtain ⟨B', hB', avM, u, H, hH, hu, _, _, fq⟩ :=
    hPL.mCW hQ hQB A r
      (fun i => (hA i).1) (fun i => (hA i).2.1) aSX (fun i => (hA i).2.2)
      f hf G hG C hC hmark S sS aP4 cW hx
  exact aE2.f5z B' _
    (fun i => (hB' i).1) (fun i => (hB' i).2.1) avM (fun i => (hB' i).2.2)
    hf u hu H hH fq
theorem adW.aar3
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {B bd Q : Set X}
    (ball : adW e B bd) (hQ : Qd Q) (hPL : j3 e Q)
    (hQc : IsConnected Q) (hQB : Q ⊆ B)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier Q = ⋃ i, S i)
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f B) : aE2 e f Q := by
  obtain ⟨x, hx⟩ := hQc.nonempty
  have hm := ball.aar2 hQ hPL hQB S sS aP4 cW f hf hfi hx
  rwa [hQc.isPreconnected.connectedComponentIn hx] at hm
theorem ank.aar4
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {B bd Q : Set X} {f : X → E}
    (hno : ank e f Q)
    (ball : adW e B bd) {x : X} (hx : x ∈ Q)
    (hD : Qd (connectedComponentIn Q x))
    (bjI : j3 e (connectedComponentIn Q x))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier (connectedComponentIn Q x) = ⋃ i, S i)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f B) : ¬ connectedComponentIn Q x ⊆ B := by
  intro hDB
  exact hno x hx (ball.aar3 hD bjI
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
    hDB S sS aP4 cW f hf hfi)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem qOG
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {Q : Set X}
    (hQ : Qd Q) (hPL : j3 e Q) {x : X} (hx : x ∈ Q) :
    frontier (connectedComponentIn Q x) = connectedComponentIn Q x ∩ frontier Q := by
  let : Qj Q := hPL.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z (connectedComponentIn_subset Q x)
    (bNc hx)
  exact b20 hQ.isClosed
    (bnk hQ hx).isClosed hU hCU
theorem ank.mC9
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E}
    (R : Set X) (hR : IsClosed R)
    (Q : Bool → Set X) (O : Bool → κ → Set X) (S : κ → Set X)
    (W : ∀ b i, (S i × unitInterval) ≃ₜ closure (O b i))
    (hQ : ∀ b, Q b = R \ ⋃ i, O b i)
    (hcQ : ∀ b, Qd (Q b)) (hPL : ∀ b, j3 e (Q b))
    (lU : ∀ b i, closure (O b i) ⊆ interior R)
    (hdis : ∀ b, Pairwise fun i j => Disjoint (closure (O b i)) (closure (O b j)))
    (hO : ∀ b i z, (W b i z : X) ∈ O b i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS : ∀ b i z, (W b i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀ b i, S i ⊆ closure (O b i))
    (B : Bool → κ × Bool → Set X) (sB : ∀ b i, oG e (B b i))
    (avM : ∀ b, Pairwise fun i j => Disjoint (B b i) (B b j))
    (hBsub : ∀ b i, B b i ⊆ closure (O b i.1))
    (cW : ∀ b, frontier (Q b) = frontier R ∪ ⋃ i, B b i)
    (ake : Q false ⊆ Q true)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f (Q false)) :
    ank e f (Q true) := by
  classical
  have hCR (b i) : closure (O b i) ⊆ R := (lU b i).trans interior_subset
  have bQI (b) : frontier R ⊆ Q b := by
    intro x hx
    apply (hQ b).symm.subset
    refine ⟨hR.frontier_subset hx,?_⟩
    intro ho
    obtain ⟨i,hi⟩ := mem_iUnion.mp ho
    exact hx.2 (lU b i (subset_closure hi))
  have aCk (b i) : B b i ⊆ frontier (Q b) :=
    (subset_iUnion (B b) i).trans (subset_union_right.trans (cW b).symm.subset)
  have hBF (b) : Disjoint (frontier R) (⋃ i, B b i) := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact hx.2 (lU b i.1 (hBsub b i hi))
  obtain ⟨r,_,hrQ,_,cQy,lOe,_⟩ := f5B
    R (Q false) (O false) S (W false) (hQ false) (hcQ false).isClosed
    (hCR false) (hdis false) (hO false) (hS false) (hSC false)
  obtain ⟨_,_,_,_,_,hcomp1,_⟩ := f5B
    R (Q true) (O true) S (W true) (hQ true) (hcQ true).isClosed
    (hCR true) (hdis true) (hO true) (hS true) (hSC true)
  intro x hx hm
  have ezh : x ∈ R \ ⋃ i, S i := by
    have hh := mem_connectedComponentIn hx
    rw [hcomp1 x hx] at hh
    exact connectedComponentIn_subset _ _ hh.1
  have hy := hrQ ezh
  let D := connectedComponentIn (Q false) (r x)
  let C := connectedComponentIn (Q true) x
  have bhY : Qd D := bnk (hcQ false) hy
  have a1D : Qd C := bnk (hcQ true) hx
  have bjI : j3 e D := (hPL false).connectedComponentIn (hcQ false) hy
  have cfZ : IsConnected D := isConnected_connectedComponentIn_iff.mpr hy
  have e0F : r x ∈ C := by
    change r x ∈ connectedComponentIn (Q true) x
    rw [hcomp1 x hx]
    exact ⟨cQy x ezh,ake hy⟩
  have hDC : D ⊆ C := by
    have hh := connectedComponentIn_mono (r x) ake
    rwa [←connectedComponentIn_eq e0F] at hh
  have hDF : frontier D = D ∩ frontier (Q false) :=
    qOG (hcQ false) (hPL false) hy
  have hCF : frontier C = C ∩ frontier (Q true) :=
    qOG (hcQ true) (hPL true) hx
  have aap : D ∩ frontier R = C ∩ frontier R := by
    ext z
    constructor
    · exact fun hz => ⟨hDC hz.1,hz.2⟩
    · rintro ⟨hzC,hzF⟩
      refine ⟨?_,hzF⟩
      change z ∈ connectedComponentIn (Q false) (r x)
      rw [lOe (r x) hy,←connectedComponentIn_eq (cQy x ezh)]
      exact ⟨((hcomp1 x hx).subset hzC).1,bQI false hzF⟩
  obtain ⟨n,M,sM,hMC,efd,a3u⟩ := hm.iL2 a1D.isClosed L g hg hgi
    (fun z hz => hreal z ((hQ true).subset (connectedComponentIn_subset _ _ hz)).1)
  have iNn (j) : M j ⊆ frontier R ∨ M j ⊆ ⋃ i, B true i := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (sM j).isConnected.isPreconnected
      (frontier R) (⋃ i, B true i) isClosed_frontier
      (isClosed_iUnion_of_finite (fun i => (sB true i).isCompact.isClosed))
    · exact (subset_iUnion M j).trans (a3u.symm.subset.trans
        (hCF.subset.trans (inter_subset_right.trans (cW true).subset)))
    · rw [(hBF true).inter_eq,inter_empty]
  have hFM : D ∩ frontier R = ⋃ j : {j : Fin n // M j ⊆ frontier R}, M j.val := by
    rw [aap]
    apply Subset.antisymm
    · rintro z ⟨hzC,hzF⟩
      have avH : z ∈ frontier C := hCF.symm.subset
        ⟨hzC,(cW true).symm.subset (Or.inl hzF)⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (a3u.subset avH)
      rcases iNn j with h | h
      · exact mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩
      · exact (disjoint_left.mp (hBF true) hzF (h hj)).elim
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨hMC j.val hj,j.property hj⟩
  have dHZ (j) : B false j ⊆ D ∨ Disjoint (B false j) D := by
    by_cases hh : (B false j ∩ D).Nonempty
    · obtain ⟨z,hzB,hzD⟩ := hh
      left
      have hb := (sB false j).isConnected.isPreconnected.subset_connectedComponentIn hzB
        ((aCk false j).trans (hPL false).closed.frontier_subset)
      rwa [←connectedComponentIn_eq hzD] at hb
    · right
      exact disjoint_left.mpr (fun _ hzB hzD => hh ⟨_,hzB,hzD⟩)
  let labels : {j : Fin n // M j ⊆ frontier R} ⊕
      {j : κ × Bool // B false j ⊆ D} → Set X :=
    Sum.elim (fun j => M j.val) (fun j => B false j.val)
  have mFv : ∀ j, oG e (labels j) :=
    Sum.rec (fun j => sM j.val) (fun j => sB false j.val)
  have mFw : Pairwise fun j k => Disjoint (labels j) (labels k) := by
    intro j k hjk
    cases j with
    | inl j =>
      cases k with
      | inl k => exact efd (Subtype.val_injective.ne (by simpa using hjk))
      | inr k => exact (hBF false).mono j.property (subset_iUnion (B false) k.val)
    | inr j =>
      cases k with
      | inl k => exact ((hBF false).mono k.property (subset_iUnion (B false) j.val)).symm
      | inr k => exact avM false (Subtype.val_injective.ne (by simpa using hjk))
  have mFx : frontier D = ⋃ j, labels j := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨hzD,hzQ⟩ := hDF.subset hz
      rcases (cW false).subset hzQ with hzF | hzB
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (hFM.subset ⟨hzD,hzF⟩)
        exact mem_iUnion.mpr ⟨Sum.inl j,hj⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
        rcases dHZ j with hh | hh
        · exact mem_iUnion.mpr ⟨Sum.inr ⟨j,hh⟩,hj⟩
        · exact (disjoint_left.mp hh hj hzD).elim
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      apply hDF.symm.subset
      cases j with
      | inl j =>
        have hh := hFM.symm.subset (mem_iUnion.mpr ⟨j,hj⟩)
        exact ⟨hh.1,(cW false).symm.subset (Or.inl hh.2)⟩
      | inr j => exact ⟨j.property hj,aCk false j.val hj⟩
  exact hno (r x) hy (hm.mDG bhY bjI cfZ hDC
    labels mFv mFw mFx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem qPA
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {Q : Set X}
    (hQ : Qd Q) (hPL : j3 e Q) {x : X} (hx : x ∈ Q) :
    frontier (connectedComponentIn Q x) = connectedComponentIn Q x ∩ frontier Q := by
  let : Qj Q := hPL.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z (connectedComponentIn_subset Q x)
    (bNc hx)
  exact b20 hQ.isClosed
    (bnk hQ hx).isClosed hU hCU
theorem aE2.mFm
    {X E ι ν μ : Type*} [Qa X] [T2Space X] [Finite ν] [Finite μ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {Q Q' F : Set X}
    (hQ : Qd Q) (akn : j3 e Q)
    (hQ' : Qd Q') (mDD : j3 e Q') (hQQ' : Q ⊆ Q') (hF : IsClosed F)
    (B : ν → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (hFB : Disjoint F (⋃ i, B i)) (cW : frontier Q = F ∪ ⋃ i, B i)
    (B' : μ → Set X) (sB' : ∀ i, oG e (B' i))
    (kdl : Disjoint F (⋃ i, B' i)) (arA : frontier Q' = F ∪ ⋃ i, B' i)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ Q', f x ∈ L.space ∧ g (f x) = x)
    {x y : X} (hx : x ∈ Q') (hy : y ∈ Q)
    (hyC : y ∈ connectedComponentIn Q' x)
    (hm : aE2 e f (connectedComponentIn Q' x)) :
    aE2 e f (connectedComponentIn Q y) := by
  classical
  let D := connectedComponentIn Q y
  let C := connectedComponentIn Q' x
  have hDc : Qd D := bnk hQ hy
  have hCc : Qd C := bnk hQ' hx
  have bjI : j3 e D := akn.connectedComponentIn hQ hy
  have cfZ : IsConnected D := isConnected_connectedComponentIn_iff.mpr hy
  have hDC : D ⊆ C := by
    have hh := connectedComponentIn_mono y hQQ'
    rwa [←connectedComponentIn_eq hyC] at hh
  have hDf : frontier D = D ∩ frontier Q := qPA hQ akn hy
  have hCf : frontier C = C ∩ frontier Q' := qPA hQ' mDD hx
  have hFQ : F ⊆ Q := (subset_union_left.trans cW.symm.subset).trans hQ.isClosed.frontier_subset
  have aCk (j) : B j ⊆ frontier Q :=
    (subset_iUnion B j).trans (subset_union_right.trans cW.symm.subset)
  obtain ⟨n,M,sM,hMC,efd,a3u⟩ := hm.iL2 hCc.isClosed L g hg hgi
    (fun z hz => hreal z (connectedComponentIn_subset _ _ hz))
  have iNn (j) : M j ⊆ F ∨ M j ⊆ ⋃ i, B' i := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (sM j).isConnected.isPreconnected
      F (⋃ i, B' i) hF (isClosed_iUnion_of_finite (fun i => (sB' i).isCompact.isClosed))
    · exact (subset_iUnion M j).trans (a3u.symm.subset.trans
        (hCf.subset.trans (inter_subset_right.trans arA.subset)))
    · rw [kdl.inter_eq,inter_empty]
  have hFM : D ∩ F = ⋃ j : {j : Fin n // M j ⊆ F ∧ M j ⊆ D}, M j.val := by
    apply Subset.antisymm
    · rintro z ⟨hzD,hzF⟩
      have avH : z ∈ frontier C := hCf.symm.subset
        ⟨hDC hzD,arA.symm.subset (Or.inl hzF)⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (a3u.subset avH)
      rcases iNn j with hMF | hMB
      · have hMD : M j ⊆ D := by
          have hh := (sM j).isConnected.isPreconnected.subset_connectedComponentIn hj
            (hMF.trans hFQ)
          rwa [←connectedComponentIn_eq hzD] at hh
        exact mem_iUnion.mpr ⟨⟨j,hMF,hMD⟩,hj⟩
      · exact (disjoint_left.mp kdl hzF (hMB hj)).elim
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact ⟨j.property.2 hj,j.property.1 hj⟩
  have dHZ (j) : B j ⊆ D ∨ Disjoint (B j) D := by
    by_cases hh : (B j ∩ D).Nonempty
    · obtain ⟨z,hzB,hzD⟩ := hh
      left
      have hb := (sB j).isConnected.isPreconnected.subset_connectedComponentIn hzB
        ((aCk j).trans hQ.isClosed.frontier_subset)
      rwa [←connectedComponentIn_eq hzD] at hb
    · right
      exact disjoint_left.mpr (fun _ hzB hzD => hh ⟨_,hzB,hzD⟩)
  let labels : {j : Fin n // M j ⊆ F ∧ M j ⊆ D} ⊕ {j : ν // B j ⊆ D} → Set X :=
    Sum.elim (fun j => M j.val) (fun j => B j.val)
  have mFv : ∀ j, oG e (labels j) :=
    Sum.rec (fun j => sM j.val) (fun j => sB j.val)
  have mFw : Pairwise fun j k => Disjoint (labels j) (labels k) := by
    intro j k hjk
    cases j with
    | inl j =>
      cases k with
      | inl k => exact efd (Subtype.val_injective.ne (by simpa using hjk))
      | inr k => exact hFB.mono j.property.1 (subset_iUnion B k.val)
    | inr j =>
      cases k with
      | inl k => exact (hFB.mono k.property.1 (subset_iUnion B j.val)).symm
      | inr k => exact avM (Subtype.val_injective.ne (by simpa using hjk))
  have mFx : frontier D = ⋃ j, labels j := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨hzD,hzQ⟩ := hDf.subset hz
      rcases cW.subset hzQ with hzF | hzB
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (hFM.subset ⟨hzD,hzF⟩)
        exact mem_iUnion.mpr ⟨Sum.inl j,hj⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
        rcases dHZ j with hh | hh
        · exact mem_iUnion.mpr ⟨Sum.inr ⟨j,hh⟩,hj⟩
        · exact (disjoint_left.mp hh hj hzD).elim
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      apply hDf.symm.subset
      cases j with
      | inl j =>
        have hh := hFM.symm.subset (mem_iUnion.mpr ⟨j,hj⟩)
        exact ⟨hh.1,cW.symm.subset (Or.inl hh.2)⟩
      | inr j => exact ⟨j.property hj,aCk j.val hj⟩
  exact hm.mDG hDc bjI cfZ hDC labels mFv mFw mFx
theorem ank.aatN
    {X E ι ν μ : Type*} [Qa X] [T2Space X] [Finite ν] [Finite μ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {Q D F : Set X}
    (hQ : Qd Q) (akn : j3 e Q)
    (hQD : Qd (Q ∪ D)) (aavT : j3 e (Q ∪ D)) (hF : IsClosed F)
    (B : ν → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (hFB : Disjoint F (⋃ i, B i)) (cW : frontier Q = F ∪ ⋃ i, B i)
    (B' : μ → Set X) (sB' : ∀ i, oG e (B' i))
    (kdl : Disjoint F (⋃ i, B' i)) (arA : frontier (Q ∪ D) = F ∪ ⋃ i, B' i)
    (hD : IsPreconnected D) (kS : (Q ∩ D).Nonempty)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ Q ∪ D, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f Q) :
    ank e f (Q ∪ D) := by
  intro x hx hm
  obtain ⟨y,hy,e0F⟩ : ∃ y ∈ Q, y ∈ connectedComponentIn (Q ∪ D) x := by
    rcases hx with hxQ | hxD
    · exact ⟨x,hxQ,mem_connectedComponentIn (Or.inl hxQ)⟩
    · obtain ⟨y,hyQ,hyD⟩ := kS
      exact ⟨y,hyQ,hD.subset_connectedComponentIn hxD subset_union_right hyD⟩
  exact hno y hy (hm.mFm hQ akn hQD aavT subset_union_left hF
    B sB avM hFB cW B' sB' kdl arA L g hg hgi hreal hx hy e0F)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.qOJ
    {X E ι κ : Type*} [Qa X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {R Q : Set X}
    (S O : κ → Set X) (sS : ∀ i, oG e (S i))
    (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (aoW : Q = R \ ⋃ i, O i) (hQ : Qd Q) (akn : j3 e Q)
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hopen : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀ i, S i ⊆ closure (O i))
    (B : κ × Bool → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (hBsub : ∀ i, B i ⊆ closure (O i.1))
    (cW : frontier Q = frontier R ∪ ⋃ i, B i)
    (hno : ank e f Q)
    (F : X ≃ₜ X) (hfix : EqOn F id (interior R)ᶜ)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ∃ (sS' : ∀ i, oG e (F '' S i))
      (sB' : ∀ i, oG e (F '' B i))
      (W' : ∀ i, ((F '' S i) × unitInterval) ≃ₜ closure (F '' O i)),
      F '' R = R ∧ EqOn F id (frontier R) ∧
      F '' Q = R \ ⋃ i, F '' O i ∧ Qd (F '' Q) ∧ j3 e (F '' Q) ∧
      (∀ i, IsOpen (F '' O i)) ∧ (∀ i, closure (F '' O i) ⊆ interior R) ∧
      Pairwise (fun i j => Disjoint (closure (F '' O i)) (closure (F '' O j))) ∧
      (∀ i z, (W' i z : X) = F (W i ((F.image (S i)).symm z.1,z.2))) ∧
      (∀ i z, (W' i z : X) ∈ F '' O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ i z, (W' i z : X) ∈ F '' S i ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ i, F '' S i ⊆ closure (F '' O i)) ∧
      Pairwise (fun i j => Disjoint (F '' B i) (F '' B j)) ∧
      (∀ i, F '' B i ⊆ closure (F '' O i.1)) ∧
      frontier (F '' Q) = frontier R ∪ ⋃ i, F '' B i ∧
      ank e f (F '' Q) := by
  classical
  have hFR : F '' R = R := by
    apply Subset.antisymm
    · rintro x ⟨y,hy,rfl⟩
      by_contra hn
      have hh := hfix (fun hi => hn (interior_subset hi))
      exact hn ((F.injective hh).symm ▸ hy)
    · intro x hx
      refine ⟨F.symm x,?_,F.apply_symm_apply x⟩
      by_contra hn
      have hh := hfix (fun hi => hn (interior_subset hi))
      have heq : F.symm x = x := hh.symm.trans (F.apply_symm_apply x)
      exact hn (heq.symm ▸ hx)
  have hFi : F '' interior R = interior R := by rw [F.image_interior,hFR]
  have bDQ : F '' frontier R = frontier R := by rw [F.image_frontier,hFR]
  let W' (i) : ((F '' S i) × unitInterval) ≃ₜ closure (F '' O i) :=
    ((F.image (S i)).symm.prodCongr (Homeomorph.refl unitInterval)).trans
      ((W i).trans ((F.image (closure (O i))).trans (Homeomorph.setCongr (F.image_closure _))))
  have dnq (i) (z) : (W' i z : X) = F (W i ((F.image (S i)).symm z.1,z.2)) := rfl
  have dss : F '' Q = R \ ⋃ i, F '' O i := by
    rw [aoW,image_sdiff F.injective,image_iUnion,hFR]
  refine ⟨fun i => Classical.choice ((sS i).cDU F akn.cover hF),
    fun i => Classical.choice ((sB i).cDU F akn.cover hF),W',hFR,
    (fun x hx => hfix hx.2),dss,hQ.image F.continuous,
    akn.gQJ F hF,
    fun i => F.isOpenMap _ (hO i),?_,?_,dnq,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [←F.image_closure,←hFi]
    exact image_mono (hCR i)
  · intro i j hij
    rw [←F.image_closure,←F.image_closure]
    exact (hdis hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  · intro i z
    rw [dnq,F.injective.mem_set_image]
    exact hopen i _
  · intro i z
    rw [dnq,F.injective.mem_set_image]
    exact hcenter i _
  · intro i
    rw [←F.image_closure]
    exact image_mono (hSC i)
  · intro i j hij
    exact (avM hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  · intro i
    rw [←F.image_closure]
    exact image_mono (hBsub i)
  · rw [←F.image_frontier,cW,image_union,image_iUnion,bDQ]
  · exact hno.qPe F akn.cover hf hF
      (aoW.subset.trans inter_subset_left) interior_subset hfix L g hg hgi hreal
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaTy
    {E ι γ : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {Q : Set E}
    (D q : ι → Set E) (d r : γ → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hd : ∀ j, c8 ℝ (d j) (r j))
    (hsub : ∀ j, d j ⊆ Q ∩ ⋃ i, D i) :
    ∃ owner : γ → ι,
      (∀ j, d j ⊆ q (owner j)) ∧
      (∀ j i, i ≠ owner j → Disjoint (d j) (D i)) := by
  have hpair : Pairwise fun i j => D i ∩ D j ⊆ (∅ : Set E) := by
    intro i j hij
    exact (disjoint_iff_inter_eq_empty.mp (hdis hij)).subset
  have bO9 (j : γ) : ∃! i, d j ⊆ D i :=
    fuf D (fun i => (hD i).isCompact.isClosed)
      rfl hpair (hd j).isConnected ((hsub j).trans inter_subset_right) (disjoint_empty _)
  choose owner ayR hunique using bO9
  refine ⟨owner, ?_, ?_⟩
  · intro j x hx
    exact (lW (owner j)).subset ⟨ayR j hx, (hsub j hx).1⟩
  · intro j i hi
    exact (hdis (Ne.symm hi)).mono_left (ayR j)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
variable {E X : Type*} [Qc E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s t : Finset E}
theorem axw.qXU
    (D : axw K g S s) (k : D.aP7) :
    (D.carrier k \ ⋃ i, D.arc i).Nonempty := by
  obtain ⟨G,_,hW,hZ,_,_⟩ := D.rectangle k
  let p : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨(1/2,1/2),by norm_num⟩
  refine ⟨G p,(G p).property,?_⟩
  intro j8
  rcases (D.gS4 k).subset ⟨(G p).property,j8⟩ with hw | hz
  · have := (hW p).mp hw
    norm_num [p] at this
  · have := (hZ p).mp hz
    norm_num [p] at this
theorem axw.fuk
    (D : axw K g S s) (k : D.aP7) :
    D.carrier k ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨x,hx⟩ := D.qXU k
  rw [←(D.eCt k x hx).2]
  exact closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
abbrev avy
    (D : ∀ f : ax2 K t, axw K g S f.1.1) (B : Set E) :=
  {z : Σ f : ax2 K t, (D f).aP7 // (D z.1).carrier z.2 ⊆ B}
theorem qXV
    (hgi : InjOn g K.space)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B : Set E} (hB : IsClosed B)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (f : ax2 K t) (k : (D f).aP7) {x : E}
    (hx : x ∈ (D f).carrier k \ ⋃ i, (D f).arc i) (hxB : x ∈ B) :
    (D f).carrier k ⊆ B := by
  have aGG := ((D f).eCt k x hx).1
  have hxS : g x ∉ S := fun h => hx.2
    ((c40 K g hgi f.1.2.1 (D f).dXU
      (D f).cLS aGG.1).mpr h)
  rw [←((D f).eCt k x hx).2]
  apply closure_minimal ?_ hB
  apply (connectedComponentIn_mono x ?_).trans
    ((hcomp x ⟨hxB,hxS⟩).subset.trans sdiff_subset)
  intro y hy
  refine ⟨convexHull_mono f.2 hy.1,?_⟩
  intro hyS
  exact hy.2 ((c40 K g hgi f.1.2.1 (D f).dXU
    (D f).cLS hy.1).mpr hyS)
theorem mMR
    (hgi : InjOn g K.space) (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B R T : Set E} (hB : IsClosed B)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ T))
    (aar : ∀ x ∈ convexHull ℝ (t : Set E), x ∈ T ↔ g x ∈ S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional) :
    R = (B ∩ T) ∪ ⋃ z : avy D B, (D z.1.1).carrier z.1.2 := by
  have c4U (f : ax2 K t) : convexHull ℝ (f.1.1 : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    apply (K.indep ht).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨f.2,fun he => by
      have hc := congrArg Finset.card he
      rw [f.1.2.2,ht4] at hc
      omega⟩
  rw [hR]
  ext x
  constructor
  · rintro ⟨hxB,hxF | hxT⟩
    · by_cases hxT : x ∈ T
      · exact Or.inl ⟨hxB,hxT⟩
      have hxS : g x ∉ S := fun h => hxT ((aar x
        (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed hxF)).mpr h)
      obtain ⟨v,hv,hxv⟩ := ((K.indep ht).bYE
        (K.nonempty_of_mem_faces ht) x).mp hxF
      have hs3 : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
      have hs : t.erase v ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by omega))
      let f : ax2 K t := ⟨⟨t.erase v,hs,hs3⟩,Finset.erase_subset _ _⟩
      have aGG : x ∈ convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i :=
        ⟨hxv,fun bIB => hxS (((D f).cLS.subset (mem_image_of_mem g bIB)).1)⟩
      obtain ⟨k,hxk,_⟩ := ((D f).iPV ⟨x,aGG⟩).mp (l7 f ⟨x,aGG⟩ hxB)
      have hk := qXV hgi D hB hcomp f k hxk hxB
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨f,k⟩,hk⟩,hxk.1⟩)
    · exact Or.inl ⟨hxB,hxT⟩
  · rintro (⟨hxB,hxT⟩ | hxM)
    · exact ⟨hxB,Or.inr hxT⟩
    · obtain ⟨z,hxz⟩ := mem_iUnion.mp hxM
      exact ⟨z.2 hxz,Or.inl (c4U z.1.1 ((D z.1.1).fuk z.1.2 hxz))⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
universe u
local notation "V3" => (Fin 3 → ℝ)
structure bgl
    {E : Type u} {X : Type*} [Qc E] [Qf ℝ E]
    [DecidableEq E] (K : SimplicialComplex ℝ E) (g : E → X) (S : Set X) where
  bG4 : K.acf 4 → Type u
  qXX : ∀ t, Finite (bG4 t)
  cut : ∀ t, bG4 t → Set E
  rim : ∀ t, bG4 t → Set E
  dgN : ∀ t i, c8 (ℝ × ℝ) (cut t i) (rim t i)
  dIv : ∀ t i, cut t i ⊆ convexHull ℝ (t.1 : Set E)
  qXY : ∀ t i,
    cut t i ∩ intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) = rim t i
  qXZ : ∀ t, Pairwise fun i j => Disjoint (cut t i) (cut t j)
  physical : ∀ t, g '' (⋃ i, cut t i) = S ∩ (g '' convexHull ℝ (t.1 : Set E))
  asI : K.acf 4 → Type
  dIw : ∀ t, Finite (asI t)
  ball : ∀ t, asI t → Set E
  boundary : ∀ t, asI t → Set E
  ends : ∀ t, bG4 t → Bool → asI t
  afy7 : ∀ t, Nat.card (asI t) = Nat.card (bG4 t) + 1
  eCv : ∀ t k, c8 V3 (ball t k) (boundary t k)
  mMS : ∀ t k, boundary t k = ball t k ∩
    (intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) ∪ ⋃ i, cut t i)
  cover : ∀ t, (⋃ k, ball t k) = convexHull ℝ (t.1 : Set E)
  intersection : ∀ t, Pairwise fun k l => ball t k ∩ ball t l ⊆ ⋃ i, cut t i
  dIx : ∀ t i, ends t i false ≠ ends t i true
  incidence : ∀ t i k,
    ((k = ends t i false ∨ k = ends t i true) → ball t k ∩ cut t i = cut t i) ∧
    (k ≠ ends t i false → k ≠ ends t i true → Disjoint (ball t k) (cut t i))
  component : ∀ t k x, x ∈ ball t k \ ⋃ i, cut t i →
    connectedComponentIn (convexHull ℝ (t.1 : Set E) \ ⋃ i, cut t i) x =
      ball t k \ ⋃ i, cut t i
  afy8 : ∀ t k, closure (ball t k \ ⋃ i, cut t i) = ball t k
theorem aaRR
    {E : Type u} {X : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (S : Set X)
    (a5d : ∀ t ∈ K.faces, t.card = 4 →
      ∃ γ : Type u, Finite γ ∧ ∃ cut rim : γ → Set E,
        (∀ j, c8 (ℝ × ℝ) (cut j) (rim j)) ∧
        (∀ j, cut j ⊆ convexHull ℝ (t : Set E)) ∧
        (∀ j, cut j ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim j) ∧
        Pairwise (fun j k => Disjoint (cut j) (cut k)) ∧
        g '' (⋃ j, cut j) = S ∩ (g '' convexHull ℝ (t : Set E))) :
    Nonempty (bgl K g S) := by
  classical
  choose ι hι cut rim j8 hsub lW hdis aar using
    fun t : K.acf 4 => a5d t.1 t.2.1 t.2.2
  letI (t : K.acf 4) : Finite (ι t) := hι t
  have hpart (t : K.acf 4) := aaT5
    (dgI t.1 (K.indep t.2.1) t.2.2)
    (cut t) (rim t) (j8 t) (hsub t) (lW t) (hdis t)
  choose κ hκ B R ends hcard hB hR hcover hinter rP hinc cW hcap hcomp hclosure
    using hpart
  exact ⟨⟨ι,hι,cut,rim,j8,hsub,lW,hdis,aar,
    κ,hκ,B,R,ends,hcard,hB,hR,hcover,hinter,rP,hinc,hcomp,hclosure⟩⟩
theorem bgl.qX0
    {E : Type u} {X : Type*} [Qc E] [Qf ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (F : bgl K g S) (t : K.acf 4)
    (k : F.asI t) (i : F.bG4 t)
    (nZ : (F.ball t k ∩ F.cut t i).Nonempty) : F.cut t i ⊆ F.boundary t k := by
  have hi : k = F.ends t i false ∨ k = F.ends t i true := by
    by_contra hne
    obtain ⟨x,hxB,hxD⟩ := nZ
    exact disjoint_left.mp ((F.incidence t i k).2 (fun h => hne (Or.inl h))
      (fun h => hne (Or.inr h))) hxB hxD
  intro x hx
  exact (F.mMS t k).symm.subset
    ⟨((F.incidence t i k).1 hi).symm.subset hx |>.1,Or.inr (mem_iUnion.mpr ⟨i,hx⟩)⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "I" => Icc (-1 : ℝ) 1
theorem ab1p
    {α β : Type*} {e : α → Qb X V3}
    {d : β → Qb X V3}
    (he : j3 e R) (M : cc0 e R)
    (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ (T : Set (M.vertices → ℝ × V3)) (c : (Q ×ˢ I) ≃ₜ T)
      (j : V2 → (M.vertices → ℝ × V3)) (rim : C(Q, T)),
      T ⊆ M.boundary.space ∧ c.f8 ∧
      (∀ z : Q ×ˢ I, (c z : M.vertices → ℝ × V3) =
        M.coordinates (aFE z)) ∧
      fF j D ∧ InjOn j D ∧ MapsTo j D M.complex.space ∧
      (∀ z : Q, j z = (rim z : M.vertices → ℝ × V3)) ∧
      (∀ z : D, j z ∈ M.boundary.space ↔ (z : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (dO.acZ.map rim.continuous)) ≠ 1 ∧
      (∀ z : Q, (c.symm (rim z) : V2 × ℝ).2 ∈ Ioo (-1 : ℝ) 1) := by
  classical
  let E := M.vertices → ℝ × V3
  let fb : V2 × ℝ → E := M.coordinates ∘ aFE
  have f6i : MapsTo aFE (Q ×ˢ I) R :=
    fun _ hz => he.closed.frontier_subset (i0g hz)
  obtain ⟨K, hK, hKs⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have m9T := rpW hd phi jw F
  have hfb : fF fb (Q ×ˢ I) := by
    have h := (hKs.symm ▸ m9T).aQN K hK M.c4K
    exact hKs ▸ h
  have m8q : InjOn fb (Q ×ˢ I) := by
    intro x hx y hy hxy
    exact m9t hx hy
      (M.cwB (f6i hx) (f6i hy) hxy)
  obtain ⟨c, hc, azf⟩ := hfb.akI m8q
  let T : Set E := fb '' (Q ×ˢ I)
  have hTB : T ⊆ M.boundary.space := by
    rintro _ ⟨z, hz, rfl⟩
    exact (M.m8s _ (f6i hz)).mpr
      (i0g hz)
  obtain ⟨j, rim, hj, hji, hjR, blP, brJ, anv⟩ :=
    ab15 e he
  have iPA (z : Q) : (rim z : X) ∈ R :=
    he.closed.frontier_subset (rqs (rim z).property)
  have gc8 (z : Q) : M.coordinates (rim z : X) ∈ T := by
    obtain ⟨w, hw, hweq⟩ := (rim z).property
    exact ⟨w, ⟨hw.1, hw.2.1.le, hw.2.2.le⟩, congrArg M.coordinates hweq⟩
  let b3L : C(Q, T) :=
    ⟨fun z => ⟨M.coordinates (rim z : X), gc8 z⟩,
      (M.i0v.comp
        (continuous_subtype_val.comp rim.continuous)).subtype_mk gc8⟩
  have hlift (z : Q) :
      aFE (c.symm (b3L z)) = (rim z : X) := by
    apply M.cwB (f6i (c.symm (b3L z)).property) (iPA z)
    exact (azf (c.symm (b3L z))).symm.trans
      (congrArg Subtype.val (c.apply_symm_apply (b3L z)))
  have hstrict (z : Q) : (c.symm (b3L z) : V2 × ℝ).2 ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨w, hw, hweq⟩ := (rim z).property
    have heq := m9t (c.symm (b3L z)).property
      ⟨hw.1, hw.2.1.le, hw.2.2.le⟩ ((hlift z).trans hweq.symm)
    exact congrArg Prod.snd heq ▸ hw.2
  let project : C(T, Q) :=
    ⟨fun y => ⟨(c.symm y : V2 × ℝ).1, (c.symm y).property.1⟩,
      (continuous_fst.comp (continuous_subtype_val.comp c.symm.continuous)).subtype_mk _⟩
  have aAt (z : Q) : project (b3L z) = gYa (rim z) :=
    Subtype.ext (congrArg Prod.fst (hlift z))
  have m8t : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map b3L.continuous)) ≠ 1 := by
    intro alR
    have aag : (dO.acZ.map b3L.continuous).Homotopic
        (Path.refl (b3L dO.ajf)) := Path.Homotopic.Quotient.eq.mp alR
    have ecN := aag.map project
    have abf : ((dO.acZ.map b3L.continuous).map project.continuous).toContinuousMap =
        ((dO.acZ.map rim.continuous).map
          gYa.continuous).toContinuousMap :=
      ContinuousMap.ext (fun t => aAt (dO.acZ t))
    have hconst : ((Path.refl (b3L dO.ajf)).map project.continuous).toContinuousMap =
        (Path.refl (gYa (rim dO.ajf))).toContinuousMap :=
      ContinuousMap.ext (fun _ => aAt dO.ajf)
    change ((dO.acZ.map b3L.continuous).map project.continuous).toContinuousMap.HomotopicRel
      ((Path.refl (b3L dO.ajf)).map project.continuous).toContinuousMap {0, 1} at ecN
    rw [abf, hconst] at ecN
    exact anv (Path.Homotopic.Quotient.eq.mpr ecN)
  have hjM : fF (M.coordinates ∘ j) D := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJD, _⟩, _⟩, _⟩ :=
      arl (ι := Fin 2)
    have h := (hJD.symm ▸ hj).aQN J hJ M.c4K
    exact hJD ▸ h
  refine ⟨T, c, M.coordinates ∘ j, b3L, hTB, hc, azf, hjM, ?_,
    fun _ hz => M.gSb (hjR hz), ?_, ?_, m8t, hstrict⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hji.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (M.cwB (hjR hx) (hjR hy) hxy))
  · intro z
    exact congrArg M.coordinates (blP z)
  · intro z
    exact (M.m8s _ (hjR z.property)).trans (brJ z)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private theorem i04
    {N A B F : Set X0} (cW : frontier N = (N ∩ F) ∪ (A ∪ B))
    (hAB : Disjoint A B) (hB : IsClosed B) (hF : IsClosed F) :
    IsOpen ((Subtype.val : frontier N → X0) ⁻¹' (A \ F)) := by
  have heq : (Subtype.val : frontier N → X0) ⁻¹' (A \ F) =
      (Subtype.val : frontier N → X0) ⁻¹' (F ∪ B)ᶜ := by
    ext x
    change (x.val ∈ A ∧ x.val ∉ F) ↔ x.val ∉ F ∪ B
    constructor
    · rintro ⟨ha, hf⟩ (hf' | hb)
      · exact hf hf'
      · exact disjoint_left.mp hAB ha hb
    · intro hx
      have hf : x.val ∉ F := fun hf => hx (Or.inl hf)
      have hb : x.val ∉ B := fun hb => hx (Or.inr hb)
      exact ⟨(cW.subset x.property).elim (fun h => (hf h.2).elim)
        (fun h => h.resolve_right hb), hf⟩
  rw [heq]
  exact (hF.union hB).isOpen_compl.preimage continuous_subtype_val
theorem ab8B {ι : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (hR : IsClosed R) {a b : ℝ}
    (hPL : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (hAB : Disjoint (R ∩ wM phi ⁻¹' {(a : C0)})
      (R ∩ wM phi ⁻¹' {(b : C0)})) :
    let q := wM phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∀ theta ∈ ({a, b} : Set ℝ),
      let S := R ∩ q ⁻¹' {(theta : C0)}
      let M := S \ frontier R
      ∃ hMN : M ⊆ N, ∀ x : M,
        (∀ gamma : FundamentalGroup M x,
          FundamentalGroup.map (ContinuousMap.inclusion hMN) x gamma = 1 →
            FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x gamma = 1) ∨
        ∃ (j : V2 → X0) (rim : C(Q, M)),
          e5 e j D ∧
          Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D N ∧
          (∀ z : Q, j z = (rim z : X0)) ∧
          (∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
          (∀ z : D, j z ∉ frontier R) ∧
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((dO.acZ.map rim.continuous).map
              (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)).continuous)) ≠ 1 := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  intro q N theta lX
  let S := R ∩ q ⁻¹' {(theta : C0)}
  let M := S \ frontier R
  have hclosed (t : C0) : IsClosed (R ∩ q ⁻¹' {t}) :=
    hR.inter (isClosed_singleton.preimage q.continuous)
  have hMF : M ⊆ frontier N := by
    intro x hx
    rw [cW]
    right
    rcases lX with rfl | rfl
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have hMN : M ⊆ N := hMF.trans hPL.closed.frontier_subset
  have d0k : IsOpen ((Subtype.val : frontier N → X0) ⁻¹' M) := by
    rcases lX with rfl | rfl
    · exact i04 cW hAB (hclosed _) isClosed_frontier
    · rw [union_comm (R ∩ q ⁻¹' {(a : C0)})] at cW
      exact i04 cW hAB.symm (hclosed _) isClosed_frontier
  refine ⟨hMN, ?_⟩
  intro x
  obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, anv⟩ :=
    acr.m87 e hPL hMN hMF d0k
      (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x
  · exact Or.inl hker
  · refine Or.inr ⟨j, rim, hj, hi, hjN, blP, kZ, ?_, anv⟩
    intro z hz
    have avH := cW.symm.subset (Or.inl ⟨hjN z.property, hz⟩)
    have hzQ := (kZ z).mp avH
    exact (rim ⟨z, hzQ⟩).property.2 ((blP ⟨z, hzQ⟩) ▸ hz)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
private def i0y {ι : Type*} {e : ι → Qb X0 V3}
    {N A B : Set X0} (h : A = B) (M : arQ e N A) :
    arQ e N B := h ▸ M
private theorem rqJ {ι : Type*}
    {e : ι → Qb X0 V3} {N A B : Set X0}
    (h : A = B) (M : arQ e N A) :
    (i0y h M).complexity = M.complexity := by
  cases h
  rfl
private structure ejN {ι κ : Type*}
    (e : ι → Qb X0 V3)
    (d : κ → Qb X0 V3) (phi : C(H0, H0)) (a b : ℝ) where
  map : C(H0, H0)
  pl : aa8 e d (acD (Fin 0) (Fin 3) L0 map)
  cFb : phi.HomotopyRel map B0
  cdr : (ContinuousMap.id H0).HomotopyRel map B0
  domain : j3 e (rG map ⁻¹' AddCircle.nV p a b)
  frontier_eq : frontier (rG map ⁻¹' AddCircle.nV p a b) =
    rG map ⁻¹' {(a : C0), (b : C0)}
  cKV : Set X0
  i0z : Set X0
  cxo : arQ e cKV (rG map ⁻¹' {(a : C0)})
  cxp : arQ e i0z (rG map ⁻¹' {(b : C0)})
private def ejN.complexity {ι κ : Type*}
    {e : ι → Qb X0 V3} {d : κ → Qb X0 V3}
    {phi : C(H0, H0)} {a b : ℝ} (s : ejN e d phi a b) : ℕ :=
  s.cxo.complexity + s.cxp.complexity
theorem ab2x {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let R := rG psi ⁻¹' AddCircle.nV p a b
        j3 e R ∧ frontier R = rG psi ⁻¹' {(a : C0), (b : C0)} ∧
        ∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (rG psi ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (rG psi ⁻¹' {(b : C0)})),
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
        ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)),
          ∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
            ∃ hMT : rG psi ⁻¹' {theta} ⊆ T,
              ∀ x : rG psi ⁻¹' {theta},
                Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMT) x) := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  obtain ⟨a, haI, b, hbI, ha, hab, hb, hR, he, cW, _, _, _, _⟩ :=
    ab16 e d hd phi jw F
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haP : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp h)
  have ayf (theta other : C0) (hne : other ≠ theta)
      (afW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
        (rG phi ⁻¹' {other}) ∪ (rG phi ⁻¹' {theta})) :
      Nonempty (arQ e
        (rG phi ⁻¹' AddCircle.nV p a b)
        (rG phi ⁻¹' {theta})) := by
    have zW : (rG phi ⁻¹' {theta}).Nonempty := by
      obtain ⟨x, hx⟩ := d0o phi F theta
      exact ⟨x, hx⟩
    have hsub : rG phi ⁻¹' {theta} ⊆
        rG phi ⁻¹' AddCircle.nV p a b := by
      intro x hx
      exact he.closed.frontier_subset (afW.symm ▸ Or.inr hx)
    exact he.gXZ hR (zW.mono hsub)
      (isClosed_singleton.preimage (rG phi).continuous)
      (isClosed_singleton.preimage (rG phi).continuous)
      (Set.disjoint_left.mpr (fun x hxo hxt => hne (hxo.symm.trans hxt))) afW zW
  obtain ⟨cxo⟩ := ayf (a : C0) (b : C0) habq.symm (by rw [cW]; ext x; simp [or_comm])
  obtain ⟨cxp⟩ := ayf (b : C0) (a : C0) habq (by rw [cW]; ext x; simp)
  let initial : ejN e d phi a b :=
    ⟨phi, jw, ContinuousMap.HomotopyRel.refl phi B0, F, he, cW,
      _, _, cxo, cxp⟩
  have hex : ∃ n : ℕ, ∃ s : ejN e d phi a b, s.complexity = n :=
    ⟨initial.complexity, initial, rfl⟩
  obtain ⟨s0, hs0⟩ := Nat.find_spec hex
  have rqK : ∃ n : ℕ, ∃ s : ejN e d phi a b,
      s.complexity = Nat.find hex ∧ s.cxo.count + s.cxp.count = n :=
    ⟨s0.cxo.count + s0.cxp.count, s0, hs0, rfl⟩
  obtain ⟨s, hs, ab2M⟩ := Nat.find_spec rqK
  have aFM (t : ejN e d phi a b) : s.complexity ≤ t.complexity := by
    rw [hs]
    exact Nat.find_min' hex ⟨t, rfl⟩
  have rqL (t : ejN e d phi a b)
      (ht : t.complexity = s.complexity) :
      s.cxo.count + s.cxp.count ≤ t.cxo.count + t.cxp.count := by
    rw [ab2M]
    exact Nat.find_min' rqK ⟨t, ht.trans hs, rfl⟩
  have rqM (psi : C(H0, H0))
      (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
      (H : s.map.HomotopyRel psi B0) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
      (hdomain : j3 e (rG psi ⁻¹' AddCircle.nV p a b))
      (afW : frontier (rG psi ⁻¹' AddCircle.nV p a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)})
      (j4 : rG psi ⁻¹' {(b : C0)} = rG s.map ⁻¹' {(b : C0)})
      {cWU : Set X0} (aLy : arQ e cWU (rG psi ⁻¹' {(a : C0)}))
      (aRe : aLy.complexity < s.cxo.complexity) : False := by
    let t : ejN e d phi a b :=
      ⟨psi, aad, s.cFb.trans H, auY, hdomain, afW,
        cWU, s.i0z, aLy, i0y j4.symm s.cxp⟩
    have hmin := aFM t
    change s.cxo.complexity + s.cxp.complexity ≤
      aLy.complexity + (i0y j4.symm s.cxp).complexity at hmin
    rw [rqJ] at hmin
    omega
  have rqN (psi : C(H0, H0))
      (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
      (H : s.map.HomotopyRel psi B0) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
      (hdomain : j3 e (rG psi ⁻¹' AddCircle.nV p a b))
      (afW : frontier (rG psi ⁻¹' AddCircle.nV p a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)})
      (jG : rG psi ⁻¹' {(a : C0)} = rG s.map ⁻¹' {(a : C0)})
      {cWU : Set X0} (aLy : arQ e cWU (rG psi ⁻¹' {(b : C0)}))
      (aRe : aLy.complexity < s.cxp.complexity) : False := by
    let t : ejN e d phi a b :=
      ⟨psi, aad, s.cFb.trans H, auY, hdomain, afW,
        s.cKV, cWU, i0y jG.symm s.cxo, aLy⟩
    have hmin := aFM t
    change s.cxo.complexity + s.cxp.complexity ≤
      (i0y jG.symm s.cxo).complexity + aLy.complexity at hmin
    rw [rqJ] at hmin
    omega
  have ab2N (i : Fin s.cxo.count) :
      ¬ Nonempty (oG e (s.cxo.components i)) := by
    rintro ⟨sph⟩
    obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, hdomain, afW, bRl, bRm, hc, hn⟩ :=
      s.pl.rqO hI hd s.cdr
        ha hab hb s.domain s.frontier_eq s.cxo s.cxp a (Or.inl rfl)
        s.cxo i sph
    let t : ejN e d phi a b :=
      ⟨psi, aad, s.cFb.trans H, auY, hdomain, afW,
        s.cKV, s.i0z, bRl, bRm⟩
    have ht : t.complexity = s.complexity := le_antisymm hc (aFM t)
    exact Nat.not_lt_of_ge (rqL t ht) hn
  have ab2O (i : Fin s.cxp.count) :
      ¬ Nonempty (oG e (s.cxp.components i)) := by
    rintro ⟨sph⟩
    obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, hdomain, afW, bRl, bRm, hc, hn⟩ :=
      s.pl.rqO hI hd s.cdr
        ha hab hb s.domain s.frontier_eq s.cxo s.cxp b (Or.inr rfl)
        s.cxp i sph
    let t : ejN e d phi a b :=
      ⟨psi, aad, s.cFb.trans H, auY, hdomain, afW,
        s.cKV, s.i0z, bRl, bRm⟩
    have ht : t.complexity = s.complexity := le_antisymm hc (aFM t)
    exact Nat.not_lt_of_ge (rqL t ht) hn
  have bMd := ejM p (rG s.map)
    ha hab hb s.frontier_eq
  have kpP : j3 e
      (rG s.map ⁻¹' AddCircle.nV p b (a + p)) :=
    bMd ▸ s.domain.dHL
  have gYf : frontier
      (rG s.map ⁻¹' AddCircle.nV p b (a + p)) =
      rG s.map ⁻¹' {(a : C0), (b : C0)} := by
    rw [← bMd, s.domain.cLC, s.frontier_eq]
  have rqP : frontier
      (rG s.map ⁻¹' AddCircle.nV p b (a + p)) =
      rG s.map ⁻¹' {(b : C0), ((a + p : ℝ) : C0)} := by
    simpa only [AddCircle.coe_add_period, Set.pair_comm] using gYf
  have hca : (a + b) / 2 < b := by linarith
  have hcb : b < a + p := by linarith
  have hcc : a + p < (a + b) / 2 + 64 := by linarith
  refine ⟨a, haI, b, hbI, s.map, s.pl, ⟨s.cFb⟩, ⟨s.cdr⟩,
    s.domain, s.frontier_eq, s.cKV, s.i0z, s.cxo, s.cxp,
    ab2N, ab2O, ?_⟩
  intro T hT theta lX
  rcases hT with rfl | hT
  · have a3u : rG s.map ⁻¹' {theta} ⊆
        frontier (rG s.map ⁻¹' AddCircle.nV p a b) := by
      intro x hx
      rw [s.frontier_eq]
      change rG s.map x ∈ ({(a : C0), (b : C0)} : Set C0)
      change rG s.map x = theta at hx
      rw [hx]
      exact lX
    have hMR := a3u.trans s.domain.closed.frontier_subset
    refine ⟨hMR, ?_⟩
    intro x
    obtain hinj | ⟨j, rim, hj, hemb, hDR, lW, kZ, anv⟩ :=
      m9I e s.domain hMR a3u
        (m9V (rG s.map)
          habq s.frontier_eq lX) x
    · exact hinj
    · rcases lX with rfl | lX
      · obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, hdomain, afW, abZ, _, aLy, aRe⟩ :=
          s.pl.rqA hd s.cdr
            (c := 0) ha hab (by linarith) s.domain s.frontier_eq s.cxo
            hj hemb hDR kZ rim lW anv
        exact (rqM psi aad H auY hdomain afW abZ aLy aRe).elim
      · have ht : theta = (b : C0) := lX
        subst theta
        obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, hdomain, afW, abZ, _, aLy, aRe⟩ :=
          s.pl.rqB hd s.cdr
            (c := 0) ha hab (by linarith) s.domain s.frontier_eq s.cxp
            hj hemb hDR kZ rim lW anv
        exact (rqN psi aad H auY hdomain afW abZ aLy aRe).elim
  · have hTeq : T = (interior (rG s.map ⁻¹' AddCircle.nV p a b))ᶜ := hT
    rw [hTeq, bMd]
    have a3u : rG s.map ⁻¹' {theta} ⊆
        frontier (rG s.map ⁻¹' AddCircle.nV p b (a + p)) := by
      intro x hx
      rw [gYf]
      change rG s.map x ∈ ({(a : C0), (b : C0)} : Set C0)
      change rG s.map x = theta at hx
      rw [hx]
      exact lX
    have hMR := a3u.trans kpP.closed.frontier_subset
    refine ⟨hMR, ?_⟩
    intro x
    obtain hinj | ⟨j, rim, hj, hemb, hDR, lW, kZ, anv⟩ :=
      m9I e kpP hMR a3u
        (m9V (rG s.map)
          habq gYf lX) x
    · exact hinj
    · rcases lX with rfl | lX
      · have step := s.pl.rqB hd s.cdr
          hca hcb hcc kpP rqP (fym := s.cKV) (j := j)
        rw [AddCircle.coe_add_period p a] at step
        obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, m9W, m9X, abZ, _, aLy, aRe⟩ :=
          step s.cxo hj hemb hDR kZ rim lW anv
        have m9Y : frontier
            (rG psi ⁻¹' AddCircle.nV p b (a + p)) =
            rG psi ⁻¹' {(a : C0), (b : C0)} := by
          simpa only [Set.pair_comm] using m9X
        obtain ⟨hdomain, afW, _⟩ := j3.rqQ p
          (rG psi) ha hab hb m9W m9Y
        exact (rqM psi aad H auY hdomain afW abZ aLy aRe).elim
      · have ht : theta = (b : C0) := lX
        subst theta
        have hout := s.pl.rqA hd s.cdr
          hca hcb hcc kpP rqP s.cxp hj hemb hDR kZ rim lW anv
        simp only [AddCircle.coe_add_period] at hout
        obtain ⟨psi, aad, ⟨H⟩, ⟨auY⟩, m9W, m9X, abZ, _, aLy, aRe⟩ := hout
        have m9Y : frontier
            (rG psi ⁻¹' AddCircle.nV p b (a + p)) =
            rG psi ⁻¹' {(a : C0), (b : C0)} := by
          simpa only [Set.pair_comm] using m9X
        obtain ⟨hdomain, afW, _⟩ := j3.rqQ p
          (rG psi) ha hab hb m9W m9Y
        exact (rqN psi aad H auY hdomain afW abZ aLy aRe).elim
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abYU
    {N A A' F : Set X} (cW : frontier N = (N ∩ F) ∪ (A ∪ A'))
    (hAB : Disjoint A A') (hB : IsClosed A') (hF : IsClosed F) :
    IsOpen ((Subtype.val : frontier N → X) ⁻¹' (A \ F)) := by
  have heq : (Subtype.val : frontier N → X) ⁻¹' (A \ F) =
      (Subtype.val : frontier N → X) ⁻¹' (F ∪ A')ᶜ := by
    ext x
    change (x.val ∈ A ∧ x.val ∉ F) ↔ x.val ∉ F ∪ A'
    constructor
    · rintro ⟨ha, hf⟩ (hf' | hb)
      · exact hf hf'
      · exact disjoint_left.mp hAB ha hb
    · intro hx
      have hf : x.val ∉ F := fun hf => hx (Or.inl hf)
      have hb : x.val ∉ A' := fun hb => hx (Or.inr hb)
      have hmem := cW.subset x.property
      exact ⟨hmem.elim (fun h => (hf h.2).elim) (fun h => h.resolve_right hb), hf⟩
  rw [heq]
  exact (hF.union hB).isOpen_compl.preimage continuous_subtype_val
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
def gXK {X : Type*} [Qa X] {N T : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (B : Set X) : Set X :=
  {x | ∃ hx : x ∈ frontier N, (E ⟨x, hx⟩ : X) ∈ B}
theorem gXL {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) :
    gXK E B ⊆ frontier N := fun _ hx => hx.choose
noncomputable def abV5
    {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (hB : B ⊆ frontier T) :
    B ≃ₜ gXK E B where
  toFun x := ⟨E.symm ⟨x, hB x.property⟩, (E.symm ⟨x, hB x.property⟩).property,
    by simpa only [E.apply_symm_apply] using x.property⟩
  invFun x := ⟨E ⟨x, x.property.choose⟩, x.property.choose_spec⟩
  left_inv x := by
    apply Subtype.ext
    change (E (E.symm ⟨x, hB x.property⟩) : X) = x
    exact congrArg Subtype.val (E.apply_symm_apply _)
  right_inv x := by
    apply Subtype.ext
    change (E.symm (E ⟨x, x.property.choose⟩) : X) = x
    exact congrArg Subtype.val (E.symm_apply_apply _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (E.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (E.continuous.comp
      (continuous_subtype_val.subtype_mk _))
noncomputable def eEr
    {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (hB : B ⊆ frontier T)
    (c : ↥(Q ×ˢ I) ≃ₜ B) : ↥(Q ×ˢ I) ≃ₜ gXK E B :=
  c.trans (abV5 E hB)
theorem abV6
    {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (hB : B ⊆ frontier T)
    (c : ↥(Q ×ˢ I) ≃ₜ B) (x : Q ×ˢ I) :
    (E ⟨eEr E hB c x,
      gXL E (eEr E hB c x).property⟩ : X) = c x :=
  congrArg Subtype.val (E.apply_symm_apply _)
def dvj {X : Type*} [Qa X] {B : Set X}
    (c : ↥(Q ×ˢ I) ≃ₜ B) : Set X :=
  {x | ∃ y : Q ×ˢ I, y.val.2 ∈ Ioo (-1 : ℝ) 1 ∧ (c y : X) = x}
theorem gXJ {X : Type*} [Qa X] {B : Set X}
    (c : ↥(Q ×ˢ I) ≃ₜ B) : dvj c ⊆ B := by
  rintro x ⟨y, hy, rfl⟩
  exact (c y).property
theorem roa
    {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (hB : B ⊆ frontier T)
    (c : ↥(Q ×ˢ I) ≃ₜ B)
    (hopen : IsOpen ((Subtype.val : frontier T → X) ⁻¹' dvj c)) :
    IsOpen ((Subtype.val : frontier N → X) ⁻¹'
      dvj (eEr E hB c)) := by
  have heq : (Subtype.val : frontier N → X) ⁻¹'
      dvj (eEr E hB c) =
      E ⁻¹' ((Subtype.val : frontier T → X) ⁻¹' dvj c) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      have hh : E.symm ⟨c y, hB (c y).property⟩ = x := Subtype.ext hxy
      exact congrArg Subtype.val ((congrArg E hh).symm.trans (E.apply_symm_apply _)).symm
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      have hh : (⟨c y, hB (c y).property⟩ : frontier T) = E x := Subtype.ext hxy
      exact congrArg Subtype.val ((congrArg E.symm hh).trans (E.symm_apply_apply _))
  rw [heq]
  exact hopen.preimage E.continuous
def d0e {X : Type*} [Qa X] {B : Set X}
    (c : ↥(Q ×ˢ I) ≃ₜ B) : C(Q, B) where
  toFun x := c ⟨(x, 0), x.property, by norm_num⟩
  continuous_toFun := c.continuous.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
theorem abV7
    {X : Type*} [Qa X] {N T B : Set X}
    (E : ↥(frontier N) ≃ₜ ↥(frontier T)) (hB : B ⊆ frontier T)
    (c : ↥(Q ×ˢ I) ≃ₜ B) (x : Q) :
    (E ⟨d0e (eEr E hB c) x,
      gXL E
        (d0e (eEr E hB c) x).property⟩ : X) =
      d0e c x :=
  abV6 E hB c _
theorem abV8
    {X α : Type*} [Qa X] [T2Space X]
    (e : α → Qb X V3) {N T B : Set X}
    (hN : j3 e N)
    (hinj : ∀ x : N, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) x))
    (E : ↥(frontier N) ≃ₜ ↥(frontier T))
    (hom : (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier N, X)).Homotopic
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier T, X)).comp ⟨E, E.continuous⟩))
    (hB : B ⊆ frontier T) (c : ↥(Q ×ˢ I) ≃ₜ B)
    (hopen : IsOpen ((Subtype.val : frontier T → X) ⁻¹' dvj c))
    (ejq : C(D, T))
    (fq : ∀ x : Q,
      (ejq ⟨x, sphere_subset_closedBall x.property⟩ : X) = d0e c x)
    (r : C(frontier T, Q))
    (aAx : ∀ x : Q ×ˢ I, r ⟨c x, hB (c x).property⟩ =
      ⟨x.val.1, x.property.1⟩) :
    ∃ (j : V2 → X)
      (rim : C(Q, dvj (eEr E hB c))),
      e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧
      MapsTo j D N ∧ (∀ x : Q, j x = (rim x : X)) ∧
      (∀ x : D, j x ∈ frontier N ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map rim.continuous).map
          (ContinuousMap.inclusion
            (gXJ (eEr E hB c))).continuous)) ≠ 1 := by
  let C := eEr E hB c
  let F := dvj C
  have hFB : F ⊆ gXK E B := gXJ C
  have hFN : F ⊆ frontier N := hFB.trans (gXL E)
  let gamma : C(Q, F) := {
    toFun := fun x => ⟨d0e C x,
      ⟨⟨(x, 0), x.property, by norm_num⟩, by norm_num, rfl⟩⟩
    continuous_toFun :=
      (continuous_subtype_val.comp (d0e C).continuous).subtype_mk _ }
  have hmark (x : Q) : (E (Set.inclusion hFN (gamma x)) : X) =
      d0e c x := abV7 E hB c x
  have hleft (x : Q) : r (E (Set.inclusion hFN (gamma x))) = x := by
    have heq : E (Set.inclusion hFN (gamma x)) =
        ⟨d0e c x, hB (d0e c x).property⟩ :=
      Subtype.ext (hmark x)
    rw [heq]
    exact aAx ⟨(x, 0), x.property, by norm_num⟩
  obtain ⟨j, rim, hj, hi, lU, lW, kZ, aze⟩ :=
    roc e hN hinj E hom F hFN
      (roa E hB c hopen) gamma ejq
      (fun x => (fq x).trans (hmark x).symm) r hleft
  refine ⟨j, rim, hj, hi, lU, lW, kZ, ?_⟩
  let u : C(gXK E B, Q) :=
    (r.comp ⟨E, E.continuous⟩).comp (ContinuousMap.inclusion (gXL E))
  intro aag
  apply aze
  have hh := (Path.Homotopic.Quotient.eq.mp aag).map u
  apply Path.Homotopic.Quotient.eq.mpr
  convert hh using 1 <;> rfl
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun x : P2 => depth 8 x = -1 ∨ depth 8 x = 1)
variable {U M ι : Type*} [Qc U] [Qf ℝ U]
  [Qa M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
structure a8u (s : Stage e S f r C)
    (R : Set M) (F : Bool → Set M) where
  map : P2 → s.Carrier
  original : C(Ann, R)
  bKi : ∀ x : Ann, (original x : M) = s.projection (map x)
  afd : e5 s.charts map Ann
  proper : ∀ x ∈ Ann, map x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim
  mark : ∀ b z, s.projection (map (ab3 b z)) ∈ F b
  essential : ∀ b, ¬ (a2h original b).Nullhomotopic
  ksL : Qd (aac map Ann)
  crossings : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → map x = map y →
    Nonempty (arZ s.charts map Ann (s.projection ⁻¹' R) x y)
  unique : ∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
    x ≠ y → x ≠ z → map x = map y → map x = map z → y = z
theorem bVl.acyD
    {s t : Stage e S f r C} (step : Step s t)
    {R : Set M} {F : Bool → Set M} (A : bVl t R F)
    (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    Nonempty (a8u s R F) := by
  obtain ⟨p, original, hp, hv, _, kZ, hmark, aze, _, hc, mD, hu, _⟩ :=
    A.acyE step he hF hopen hdis
  exact ⟨⟨p, original, hv, hp, kZ, hmark, aze, hc, mD, hu⟩⟩
namespace a8u
variable {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
  (A : a8u s R F)
theorem region : MapsTo A.map Ann (s.projection ⁻¹' R) := by
  intro x hx
  change s.projection (A.map x) ∈ R
  rw [← A.bKi ⟨x, hx⟩]
  exact (A.original ⟨x, hx⟩).property
theorem nf8 :
    Nonempty (aH5 s.charts A.map Ann Rim (s.projection ⁻¹' R)) := by
  obtain ⟨K, hK, hKs⟩ := duB
  have hh := krY s.compatible K hK Rim
    (show e5 s.charts A.map K.space by simpa only [hKs] using A.afd)
    (show MapsTo A.map K.space (s.projection ⁻¹' R) by simpa only [hKs] using A.region)
    (show IsClosed (aac A.map K.space) by simpa only [hKs] using A.ksL.isClosed)
    (by simpa only [hKs] using A.proper)
    (by simpa only [hKs] using A.crossings)
    (by simpa only [hKs] using A.unique)
  simpa only [hKs] using hh
noncomputable def bVm : ℕ := aQS A.map Ann Rim
theorem acyF (he : j3 e R)
    (hzero : A.bVm = 0) : Nonempty (bVl s R F) := by
  obtain ⟨D⟩ := A.nf8
  obtain ⟨B, _, _⟩ := s.acyG he A.map A.original
    A.afd A.bKi A.proper A.mark A.essential A.ksL
    A.crossings A.unique (D.acyH.mp hzero)
  exact ⟨B⟩
end a8u
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cW4.acqF
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    (hS₀ : Qd S₀) (hS₁ : Qd S₁)
    (hf₀ : ContinuousOn f₀ S₀) (hf₁ : ContinuousOn f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (himage : f₀ '' C₀ = f₁ '' C₁) :
    ∃ O : Set X, IsOpen O ∧ f₀ '' C₀ ⊆ O ∧
      (∀ z ∈ O, z ∈ f₀ '' S₀ ↔ z ∈ f₀ '' D.first.space) ∧
      (∀ z ∈ O, z ∈ f₁ '' S₁ ↔ z ∈ f₁ '' D.second.space) := by
  let A := f₀ '' (S₀ \ interior D.first.space)
  let B := f₁ '' (S₁ \ interior D.second.space)
  have hA : IsClosed A :=
    ((hS₀.diff isOpen_interior).image_of_continuousOn (hf₀.mono sdiff_subset)).isClosed
  have hB : IsClosed B :=
    ((hS₁.diff isOpen_interior).image_of_continuousOn (hf₁.mono sdiff_subset)).isClosed
  have hsub₀ := D.neX.trans interior_subset
  have hsub₁ := D.neY.trans interior_subset
  refine ⟨(A ∪ B)ᶜ,(hA.union hB).isOpen_compl,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ (h | h)
    · obtain ⟨y,hy,hyx⟩ := h
      have hxy := bZb (hsub₀ (interior_subset (D.gZd hx))) hy.1 hyx.symm
      exact hy.2 (hxy ▸ D.gZd hx)
    · obtain ⟨z,hz,hzx⟩ := himage.subset ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := h
      have hzy := hf₁i (hsub₁ (interior_subset (D.gec hz))) hy.1 (hzx.trans hyx.symm)
      exact hy.2 (hzy ▸ D.gec hz)
  · intro z hz
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxi : x ∈ interior D.first.space := by
        by_contra hh
        exact hz (Or.inl ⟨x,⟨hx,hh⟩,rfl⟩)
      exact ⟨x,interior_subset hxi,rfl⟩
    · exact fun h => image_mono hsub₀ h
  · intro z hz
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxi : x ∈ interior D.second.space := by
        by_contra hh
        exact hz (Or.inr ⟨x,⟨hx,hh⟩,rfl⟩)
      exact ⟨x,interior_subset hxi,rfl⟩
    · exact fun h => image_mono hsub₁ h
theorem cW4.acqi
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R) (he : j3 e R)
    (hS₀ : Qd S₀) (hS₁ : Qd S₁)
    (hf₀ : ContinuousOn f₀ S₀) (hf₁ : ContinuousOn f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (hC₀ : Qd C₀) (hC₁ : Qd C₁) (hc₀ : IsConnected C₀)
    (himage : f₀ '' C₀ = f₁ '' C₁)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    ∃ (i : D.decomposition.Index)
      (T : cWa (e := e) (R := R) D.decomposition i L d),
      D.decomposition.pieces i = C₀ ∧
      D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁ ∧
      (∀ z ∈ T.iG '' _root_.dO.aeU L d,
        z ∈ f₀ '' S₀ ↔ z ∈ f₀ '' D.first.space) ∧
      (∀ z ∈ T.iG '' _root_.dO.aeU L d,
        z ∈ f₁ '' S₁ ↔ z ∈ f₁ '' D.second.space) := by
  obtain ⟨i,hi,hmi,hm⟩ := D.acqs hC₀ hC₁ hc₀ himage
  obtain ⟨O,hO,hCO,fO,kJ⟩ :=
    D.acqF hS₀ hS₁ hf₀ hf₁ bZb hf₁i himage
  have ne2 : D.map '' D.decomposition.pieces i ⊆ interior R := by
    rintro _ ⟨x,hx,rfl⟩
    exact D.rzS (D.decomposition.aDw i hx)
  have ne3 : D.map '' D.decomposition.pieces i ⊆ O := by
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [D.e2i (interior_subset (D.gZd hx))]
    exact hCO ⟨x,hx,rfl⟩
  have cW : Disjoint (D.map '' D.decomposition.pieces i)
      (D.map '' frontier D.source.space) := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hyS : y ∈ D.source.space :=
      (D.source.adC D.a9B).isClosed.frontier_subset hy
    have hyD : y ∈ aac D.map D.source.space := by
      by_cases hxy : x = y
      · exact hxy ▸ D.decomposition.aDw i hx
      · exact ⟨hyS,x,D.decomposition.e2O i hx,hyz.trans hxz.symm,Ne.symm hxy⟩
    exact disjoint_interior_frontier.notMem_of_mem_left (D.rzR hyD) hy
  obtain ⟨T,hTO⟩ := acqC
    D.source D.a9B rfl D.decomposition D.dX5 he D.crossings i hm
    ne2 cW O hO ne3 hd oT
  exact ⟨i,T,hi,hmi,fun z hz => fO z (hTO hz),fun z hz => kJ z (hTO hz)⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem acpq
    {S T : Set P2} (hS : IsClosed S) (hT : IsClosed T) (hdis : Disjoint S T)
    (c : Bool → P2 → P2)
    (hc : ∀ j, ContinuousOn (c j) source)
    (hsub : ∀ j, MapsTo (c j) source (S ∪ T))
    (cAQ : c false (0,0) ∈ S) (bIb : c true (0,0) ∈ T) :
    MapsTo (c false) source S ∧ MapsTo (c true) source T := by
  have hsrc : IsConnected source :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hzero : ((0,0) : P2) ∈ source := by
    constructor <;> norm_num
  have hcases (j : Bool) : c j '' source ⊆ S ∨ c j '' source ⊆ T :=
    isPreconnected_iff_subset_of_disjoint_closed.mp
      (hsrc.image (c j) (hc j)).isPreconnected S T hS hT
      (image_subset_iff.mpr (hsub j)) (by rw [hdis.inter_eq,inter_empty])
  constructor
  · exact image_subset_iff.mp ((hcases false).resolve_right
      (fun h => disjoint_left.mp hdis cAQ (h ⟨(0,0),hzero,rfl⟩)))
  · exact image_subset_iff.mp ((hcases true).resolve_left
      (fun h => disjoint_left.mp hdis (h ⟨(0,0),hzero,rfl⟩) bIb))
end PoincareMT.aY.dO.Annuli
end
