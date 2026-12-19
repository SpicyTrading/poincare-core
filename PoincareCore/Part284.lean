/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part281
import PoincareCore.Part280
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => IsCompact
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => DifferentiableOn
local notation:max "Qq" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.baL
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qi M] [Ql M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  {X : Set M} {cap : nJ g} {iG : auu g X}
  {side : Bool}
theorem vub (A : baL cap iG side) :
    ∃ q : ℝ, 0 < q ∧ q < cap.epsilon⁻¹ ∧
      Qj (closure (cap.vQ ∪
        cap.j9.region (-cap.epsilon⁻¹) q)) ∧
      closure (cap.vQ ∪ cap.j9.region (-cap.epsilon⁻¹) q) ⊆
        cap.carrier ∧
      ∃ et1 : Bool, A.b1q.tail et1 (1 / 2) ⊆
        closure (cap.vQ ∪ cap.j9.region (-cap.epsilon⁻¹) q) := by
  let E := A.b1q
  obtain ⟨q₀, hq₀, lpb, agG⟩ := cap.oSa
    E.idC (E.oWL.trans inter_subset_left)
  obtain ⟨s, hs, htail⟩ := A.cl8
  obtain ⟨q, c7X, hqL⟩ := exists_between (max_lt lpb hs.2)
  have vug : q₀ < q := (le_max_left _ _).trans_lt c7X
  have hsq : s < q := (le_max_right _ _).trans_lt c7X
  have hq : 0 < q := hq₀.trans vug
  obtain ⟨q', hqq', oWX⟩ := exists_between hqL
  have hq' : 0 < q' := hq.trans hqq'
  have hL : 0 < cap.epsilon⁻¹ := inv_pos.mpr cap.epsilon_pos
  let Outer := cap.j9.region q cap.epsilon⁻¹
  have hOuter : Outer ⊆ cap.carrier ∩ iG.carrier := by
    intro x hx
    exact ⟨cap.aoh hx.1, htail ⟨hx.1, hsq.trans hx.2.1, hx.2.2⟩⟩
  have hconn : IsPreconnected Outer := cap.j9.dRx
    (by rw [cap.afa]; linarith)
    (by rw [cap.afa])
  have afe : Qh (fun x => (E.inverse x).2) Outer :=
    (continuous_snd.comp_continuousOn E.yF.continuousOn).mono hOuter
  have hneq : ∀ x ∈ Outer, (E.inverse x).2 ≠ 1 / 2 := by
    intro x hx heq
    have fPj := (E.ihc (hOuter hx)).mpr heq
    rcases agG fPj with aj8 | cX5
    · rw [cap.al8] at aj8
      exact aj8.2 hx.1
    · linarith [cX5.2.2, hx.2.1]
  let W := cap.vQ ∪ cap.j9.region (-cap.epsilon⁻¹) q'
  obtain ⟨_, biE, dma⟩ := cap.gyl
    ((neg_neg_of_pos hL).trans hq') oWX
  have abY {x : M} (hx : x ∈ cap.carrier ∩ iG.carrier)
      (hxW : x ∉ W) : x ∈ Outer := by
    have arW : x ∈ cap.j9.carrier := by
      by_contra h
      apply hxW
      apply Or.inl
      rw [cap.al8]
      exact ⟨hx.1, h⟩
    have hlo : -cap.epsilon⁻¹ < (cap.j9.dD x).2 := by
      simpa only [cap.afa] using
        (cap.j9.aa3 x arW).2.1
    have hhi : (cap.j9.dD x).2 < cap.epsilon⁻¹ := by
      simpa only [cap.afa] using
        (cap.j9.aa3 x arW).2.2
    have hq'x : q' ≤ (cap.j9.dD x).2 := by
      by_contra h
      exact hxW (Or.inr ⟨arW, hlo, lt_of_not_ge h⟩)
    exact ⟨arW, hqq'.trans_le hq'x, hhi⟩
  refine ⟨q', hq', oWX, biE, dma, ?_⟩
  rcases hconn.mapsTo_Ioi_or_Iio afe hneq with tW | nW
  · refine ⟨false, ?_⟩
    intro x hx
    have hx' := (E.aIl false (by norm_num) (by norm_num)).mp hx
    by_cases hxW : x ∈ W
    · exact subset_closure hxW
    · exact False.elim ((not_lt_of_ge (tW (abY hx'.1 hxW)).le) hx'.2)
  · refine ⟨true, ?_⟩
    intro x hx
    have hx' := (E.aIl true (by norm_num) (by norm_num)).mp hx
    by_cases hxW : x ∈ W
    · exact subset_closure hxW
    · exact False.elim ((not_lt_of_ge hx'.2.le) (nW (abY hx'.1 hxW)))
end PoincareMT.baL
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
private theorem vtK {k : ℕ} (hk : k ≤ 2)
    (a : Fin (2 + k) → Fin 3) : (1 / 16 : ℝ) ≤ cAN 0 a := by
  have hprod : (1 / 2 : ℝ) ^ (2 + k) ≤ cAN 0 a := by
    have h := Finset.prod_le_prod
      (fun _ (_ : _ ∈ (Finset.univ : Finset (Fin (2 + k)))) =>
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2 + k)))) =>
        show (1 / 2 : ℝ) ≤ (a6L 0 (a i))⁻¹ by
          generalize a i = j
          fin_cases j <;> norm_num [a6L])
    simpa [cAN] using h
  have cQ : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 + k) := by
    interval_cases k <;> norm_num
  exact cQ.trans hprod
theorem jEm
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {B : abl}
    (hB : acF epsilon 0 B)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {k : ℕ} (hk : k ≤ 2) (horder : k ≤ ⌊epsilon⁻¹⌋₊)
    (a : Fin (2 + k) → Fin 3) :
    |abt 0
      (chartAt (Qa ℝ (Fin 2)) z.1) B k (0, z.2) a| ≤ 4 * epsilon := by
  classical
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt 0 c B k (0, z.2)
  obtain ⟨bound, hbound, zQ⟩ := hB.2
  have vfY : akP 0 c (0, z.2) T < epsilon ^ 2 := by
    have af9 := Finset.single_le_sum
      (f := fun j => akP 0 c (c z.1, z.2)
        (abt 0 c B j (c z.1, z.2)))
      (fun j _ => cl6 (by norm_num) z _)
      (Finset.mem_range.mpr (by omega : k < ⌊epsilon⁻¹⌋₊ + 1))
    have h := af9.trans_lt ((zQ z hz).trans_lt hbound)
    rw [show c z.1 = 0 from aLa z.1] at h
    exact h
  have aek : cAN 0 a * T a ^ 2 ≤
      akP 0 c (0, z.2) T := by
    have h := fOx (by norm_num : (0 : ℝ) < 1) z T
    rw [aLa] at h
    rw [h]
    exact Finset.single_le_sum
      (fun b _ => mul_nonneg (ePD (by norm_num) b).le
        (sq_nonneg _)) (Finset.mem_univ a)
  have jG := mul_le_mul_of_nonneg_right (vtK hk a)
    (sq_nonneg (T a))
  have hsq : |T a| ^ 2 ≤ (4 * epsilon) ^ 2 := by
    rw [sq_abs]
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
theorem jCK (a : Fin 3) :
    ‖oK a‖ = 1 := by
  fin_cases a <;> simp [oK]
theorem vtE
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {B : abl}
    (hB : acF epsilon 0 B)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (horder : 1 ≤ ⌊epsilon⁻¹⌋₊) (a : Fin 2 → Fin 3) (i : Fin 3) :
    |fderiv ℝ (fun p => abt 0
      (chartAt (Qa ℝ (Fin 2)) z.1) B 0 p a)
      (0, z.2) (oK i)| ≤ 4 * epsilon := by
  have h := jEm hepsilon hB hz (by omega : 1 ≤ 2)
    horder (Fin.cons i a)
  change |awk 0
      (chartAt (Qa ℝ (Fin 2)) z.1)
      (abt 0
        (chartAt (Qa ℝ (Fin 2)) z.1) B 0)
      (0, z.2) (Fin.cons i a)| ≤ 4 * epsilon at h
  rw [ePF] at h
  exact h
theorem vtC :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ B : abl, acF epsilon 0 B →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      2 ≤ ⌊epsilon⁻¹⌋₊ → ∀ (a : Fin 2 → Fin 3) (i j : Fin 3),
        |fderiv ℝ (fun p => fderiv ℝ (fun y =>
          abt 0
            (chartAt (Qa ℝ (Fin 2)) z.1) B 0 y a) p
          (oK i)) (0, z.2) (oK j)| ≤
          L * epsilon := by
  obtain ⟨C, hC, hG⟩ := PoincareMT.nF.iG.oSx
  refine ⟨4 + 24 * C, by positivity, ?_⟩
  intro epsilon hepsilon B hB z hz horder a i j
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt 0 c B 0
  have hp : (0, z.2) ∈ c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    rw [← aLa z.1]
    exact c.map_source (mem_chart_source _ z.1)
  have hT (b : Fin 2 → Fin 3) : ContDiffAt ℝ ∞ (fun p => T p b) (0, z.2) :=
    (fhe (by norm_num) hB.1 z.1 0 b).contDiffAt
      ((c.open_target.prod isOpen_Ioo).mem_nhds hp)
  have hzero (b : Fin 2 → Fin 3) : |T (0, z.2) b| ≤ 4 * epsilon :=
    jEm (k := 0) hepsilon hB hz (by omega) (by omega) b
  have kJ := jEm hepsilon hB hz
    (by omega : 2 ≤ 2) horder (Fin.cons j (Fin.cons i a))
  change |awk 0 c
      (awk 0 c T) (0, z.2) (Fin.cons j (Fin.cons i a))| ≤
    4 * epsilon at kJ
  have c9N (b : Fin 2) (d : Fin 3) :
      |fderiv ℝ (fun p => akc 0 c p d i (a b))
        (0, z.2) (oK j)| ≤ C := by
    calc
      _ = ‖fderiv ℝ (fun p => akc 0 c p d i (a b))
          (0, z.2) (oK j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun p => akc 0 c p d i (a b))
          (0, z.2)‖ * ‖oK j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C := by
        rw [jCK, mul_one]
        exact hG 0 (by norm_num) z.1 z.2 d i (a b)
  let P := fun (b : Fin 2) (d : Fin 3) =>
    fderiv ℝ (fun p => akc 0 c p d i (a b))
      (0, z.2) (oK j) * T (0, z.2) (Function.update a b d)
  have hP (b : Fin 2) (d : Fin 3) : ‖P b d‖ ≤ C * (4 * epsilon) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (c9N b d) (hzero _) (abs_nonneg _) hC
  have hsum : |∑ b : Fin 2, ∑ d : Fin 3, P b d| ≤ 6 * (C * (4 * epsilon)) := by
    calc
      _ = ‖∑ b : Fin 2, ∑ d : Fin 3, P b d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ b : Fin 2, ‖∑ d : Fin 3, P b d‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Fin 2, ∑ _d : Fin 3, C * (4 * epsilon) := by
        apply Finset.sum_le_sum
        intro b _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => hP b d))
      _ = _ := by simp; ring
  change |fderiv ℝ (fun p => fderiv ℝ (fun y => T y a) p
    (oK i)) (0, z.2) (oK j)| ≤ _
  rw [oSy z.1 z.2 T hT]
  have h := (abs_add_le
    (awk 0 c (awk 0 c T)
      (0, z.2) (Fin.cons j (Fin.cons i a)))
    (∑ b : Fin 2, ∑ d : Fin 3, P b d)).trans (add_le_add kJ hsum)
  calc
    _ ≤ 4 * epsilon + 6 * (C * (4 * epsilon)) := h
    _ = (4 + 24 * C) * epsilon := by ring
end PoincareMT.Proofs.nF.aUz
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E₃ M]
  {U : TopologicalSpace.Opens M}
theorem oWG
    (T : ae2 (U : Set M)) {H : ℝ × aZ → M}
    (hH : Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H)
    (sO : ∀ t : ℝ,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => H (t, q)) ∧
        range (fun q => H (t, q)) ⊆ U) :
    ∃ (dnQ : Set E₃) (e : E₃ ≃ₜ E₃),
      Qj dnQ ∧ dnQ ⊆ bhv ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ q : aZ,
        e (b6a (T.inverse (H (0, q)))) =
          b6a (T.inverse (H (1, q)))) ∧
      ∀ x : E₃, x ∉ dnQ → e x = x := by
  let F : ℝ × aZ → E₃ := fun p => b6a (T.inverse (H p))
  have hHU (p : ℝ × aZ) : H p ∈ U :=
    (sO p.1).2 (mem_range_self p.2)
  have hF : Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F :=
    lsJ.comp (T.yF.comp_contMDiff hH hHU)
  have hFA (p : ℝ × aZ) : F p ∈ bhv :=
    jEk (T.auh (H p) (hHU p)).2
  have hBF (p : ℝ × aZ) : T.cAW (F p) = H p := by
    let x : U := ⟨H p, hHU p⟩
    change T.cAW (T.btB x) = (x : M)
    rw [T.et0
      ⟨T.btB x, T.gzm x⟩]
    exact T.jEi x
  have hlocal (t : ℝ) (q : aZ) :
      ∃ (W : Set E₃) (r' : E₃ → aZ),
        IsOpen W ∧ F (t, q) ∈ W ∧ W ⊆ bhv ∧
        Qe (𝓡 3) (𝓡 2) ∞ r' W ∧
        ∀ z : aZ, F (t, z) ∈ W → r' (F (t, z)) = z := by
    obtain ⟨V, r, hVo, hVq, _hVU, hr, hret⟩ :=
      vjq (sO t).1 q U.isOpen (hHU (t, q))
    let W : Set E₃ := (bhv : Set E₃) ∩ T.cAW ⁻¹' V
    have hWo : IsOpen W :=
      T.ihh.continuousOn.isOpen_inter_preimage
        bhv.isOpen hVo
    have hqW : F (t, q) ∈ W := ⟨hFA (t, q), by
      change T.cAW (F (t, q)) ∈ V
      rw [hBF]
      exact hVq⟩
    refine ⟨W, r ∘ T.cAW, hWo, hqW, inter_subset_left,
      hr.comp (T.ihh.mono inter_subset_left)
        inter_subset_right, ?_⟩
    intro z hz
    change r (T.cAW (F (t, z))) = z
    rw [hBF]
    apply hret z
    have hzV := hz.2
    change T.cAW (F (t, z)) ∈ V at hzV
    rwa [hBF] at hzV
  exact vjl hF (bhv : Set E₃)
    (fun t _ => hlocal t)
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] {U : Set M}
theorem vtn (T : ae2 U) :
    ∃ T' : ae2 U,
      T'.coordinate = (fun z => T.coordinate (z.1, 1 - z.2)) ∧
      T'.inverse = (fun x => ((T.inverse x).1, 1 - (T.inverse x).2)) ∧
      T'.asu = T.asu := by
  have hmem : MapsTo (fun s : ℝ => 1 - s) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hinv : LeftInvOn (fun s : ℝ => 1 - s) (fun s : ℝ => 1 - s)
      (Ioo (0 : ℝ) 1) := by intro s _hs; dsimp; ring
  obtain ⟨T', hc, hv⟩ := T.lsS subset_rfl
    (V := U) (fun x => ⟨fun hx => ⟨hx, (T.auh x hx).2⟩, fun hx => hx.1⟩)
    (fun s => 1 - s) (fun s => 1 - s)
    (contDiff_const.sub contDiff_id).contDiffOn
    (contDiff_const.sub contDiff_id).contDiffOn hmem hmem hinv hinv
  refine ⟨T', hc, hv, ?_⟩
  have agG (q : aZ) :
      T'.coordinate (q, 1 / 2) = T.coordinate (q, 1 / 2) := by
    rw [hc]
    norm_num
  ext x
  constructor
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = 1 / 2 := hs
    subst s
    exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, (agG q).symm⟩
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = 1 / 2 := hs
    subst s
    exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, agG q⟩
theorem oWV (T : ae2 U) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    ∃ T' : ae2 (T.tail true a),
      T'.coordinate = (fun z => T.coordinate (z.1, a + (1 - a) * z.2)) ∧
      T'.inverse =
        (fun x => ((T.inverse x).1, ((T.inverse x).2 - a) / (1 - a))) := by
  have hpos : 0 < 1 - a := sub_pos.mpr ha'
  have hV (x : M) : x ∈ T.tail true a ↔ x ∈ U ∧ (T.inverse x).2 ∈ Ioo a 1 := by
    rw [T.aIl true ha ha']
    constructor
    · intro hx
      exact ⟨hx.1, hx.2, (T.auh x hx.1).2.2⟩
    · intro hx
      exact ⟨hx.1, hx.2.1⟩
  apply T.lsS
    (fun _ hs => ⟨ha.trans hs.1, hs.2⟩) hV
    (fun s => a + (1 - a) * s) (fun s => (s - a) / (1 - a))
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  · exact ((contDiff_id.sub contDiff_const).div_const (1 - a)).contDiffOn
  · intro s hs
    change a < a + (1 - a) * s ∧ a + (1 - a) * s < 1
    constructor
    · linarith [mul_pos hpos hs.1]
    · nlinarith [mul_pos hpos (sub_pos.mpr hs.2)]
  · intro s hs
    exact ⟨div_pos (sub_pos.mpr hs.1) hpos,
      (div_lt_one hpos).mpr (sub_lt_sub_right hs.2 a)⟩
  · intro s _hs
    dsimp
    field_simp [hpos.ne']
    ring
  · intro s _hs
    dsimp
    field_simp [hpos.ne']
    ring
end PoincareMT.ae2
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
open nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qi M] [Ql M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vri (N : nJ g)
    (hepsilon : N.epsilon ≤ bqP)
    {U : Set M} (hNU : N.carrier ⊆ U)
    {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (lP : γ t ∈ N.vQ)
    (ha : γ a ∉ N.carrier) (hb : γ b ∉ N.carrier) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 +
          ENNReal.ofReal (N.j9.scale * N.epsilon⁻¹ / 8) ≤
        g.pathELength γ a b := by
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have fPp : -N.epsilon⁻¹ < 0 := neg_neg_of_pos hinv
  let W : Set M := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) 0
  have dma : W ⊆ N.carrier :=
    subset_closure.trans (N.gyl fPp hinv).2.2
  have haW : γ a ∉ W := fun h => ha (dma h)
  have hbW : γ b ∉ W := fun h => hb (dma h)
  have hleft : Qh γ (Icc a t) :=
    hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)
  have bmt : Qh (fun s => γ (a + t - s)) (Icc a t) := by
    apply hleft.comp (continuous_const.sub continuous_id).continuousOn
    intro s hs
    change a ≤ a + t - s ∧ a + t - s ≤ t
    exact ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  obtain ⟨s₀, hs₀, jfd⟩ :=
    N.oV3 fPp hinv ht.1 bmt
      (by simpa only [add_sub_cancel_left] using lP)
      (by simpa only [add_sub_cancel_right] using haW)
  let c : ℝ := a + t - s₀
  have hac : a ≤ c := by dsimp only [c]; linarith only [hs₀.2]
  have hct : c ≤ t := by dsimp only [c]; linarith only [hs₀.1]
  have hc : γ c ∈ N.j9.lK := by
    rw [N.j9.amF]
    exact jfd
  obtain ⟨d, hd, vrj⟩ :=
    N.oV3 fPp hinv ht.2
      (hγ.continuousOn.mono (Icc_subset_Icc ht.1 le_rfl)) lP hbW
  have igA : γ d ∈ N.j9.lK := by
    rw [N.j9.amF]
    exact vrj
  let q : ℝ := -N.epsilon⁻¹ / 2
  have eQf : -N.epsilon⁻¹ < q := by dsimp only [q]; linarith only [hinv]
  have ajO : q < 0 := by dsimp only [q]; linarith only [hinv]
  obtain ⟨v, w, hcv, hvw, hwt, lrV, vrk, abC⟩ :=
    N.vrl eQf ajO hct
      (hγ.continuousOn.mono (Icc_subset_Icc hac ht.2)) hc lP
  have hqN : q ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa]
    exact ⟨eQf, ajO.trans hinv⟩
  have lqb : MapsTo γ (Icc v w) N.j9.carrier := by
    intro s hs
    obtain ⟨z, hz, bLH⟩ := abC hs
    rw [← bLH]
    apply N.j9.btu z
    exact ⟨hqN.1.trans_le hz.2.1, hz.2.2.trans_lt
      (by simpa only [N.afa] using hinv)⟩
  have aom : (N.j9.dD (γ v)).2 = 0 :=
    (N.j9.bqW
      (N.j9.abQ lrV)).mp lrV
  have hwq : (N.j9.dD (γ w)).2 = q := by
    obtain ⟨z, hz, bLH⟩ := vrk
    have hzq : z.2 = q := hz.2
    rw [← bLH, N.j9.b1l z (hzq.symm ▸ hqN)]
    exact hzq
  have ju : N.j9.epsilon⁻¹ / 2 ≤
      |(N.j9.dD (γ w)).2 -
        (N.j9.dD (γ v)).2| := by
    rw [hwq, aom, sub_zero, abs_of_neg ajO, N.afa]
    dsimp only [q]
    exact le_of_eq (by ring)
  have lrW : N.j9.lK ⊆ U :=
    N.j9.abQ.trans (N.aoh.trans hNU)
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, fPq⟩ :=
    oV4 N.j9
      (by simpa only [N.afa] using hepsilon) lrW
      (hac.trans hcv) le_rfl hvw.le (hwt.trans hd.1) hd.2
      hγ hγU lrV igA lqb ju
  refine ⟨σ, hσ0, hσ1, hσ, hσU, ?_⟩
  simpa only [N.afa] using fPq
theorem lqS (N : nJ g)
    (hepsilon : N.epsilon ≤ bqP)
    {U : Set M} (hNU : N.carrier ⊆ U)
    {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (lP : γ t ∈ N.vQ) : γ a ∈ N.carrier ∨ γ b ∈ N.carrier := by
  by_contra h
  push Not at h
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, fPq⟩ :=
    N.vri hepsilon hNU ht hγ hγU lP h.1 h.2
  have vrm : g.pathELength γ a b ≤ g.pathELength σ 0 1 := by
    rw [hmin]
    simpa only [hσ0, hσ1] using
      bIS g zero_le_one hσ hσU
  have hcancel : ENNReal.ofReal (N.j9.scale * N.epsilon⁻¹ / 8) ≤ 0 := by
    apply (ENNReal.add_le_add_iff_left hfinite).mp
    simpa only [add_zero] using
      (add_le_add vrm (le_refl
        (ENNReal.ofReal (N.j9.scale * N.epsilon⁻¹ / 8)))).trans fPq
  have hpos : 0 < N.j9.scale * N.epsilon⁻¹ / 8 := by
    simpa only [N.afa] using lrX N.j9
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hpos)) hcancel
end PoincareMT.nJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem vsy
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) {a t0 : ℝ} {gamma sigma : ℝ → U},
      t0 ∈ Ioo (0 : ℝ) a →
      sigma 0 = gamma t0 →
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) →
      (∀ s ∈ Ico (0 : ℝ) (a - t0), ∀ t ∈ Ico (0 : ℝ) (a - t0),
        dist (sigma s) (sigma t) = |s - t|) →
      (∀ s ∈ Ico (0 : ℝ) a,
        dist (gamma s : UniformSpace.Completion U) E = a - s) →
      (∀ s ∈ Ico (0 : ℝ) (a - t0),
        dist (sigma s : UniformSpace.Completion U) E = a - t0 - s) →
      ∀ s ∈ Ico (0 : ℝ) (a - t0), sigma s = gamma (t0 + s) := by
  let := aD6 g U hfinite
  intro E a t0 gamma sigma ht0 hstart kN oO da9 lsr
  let tau : ℝ → U := fun t => if t ≤ t0 then gamma t else sigma (t - t0)
  have hleft (t : ℝ) (ht : t ≤ t0) : tau t = gamma t := by
    simp only [tau, if_pos ht]
  have hright (t : ℝ) (ht : t0 < t) : tau t = sigma (t - t0) := by
    simp only [tau, if_neg (not_le.mpr ht)]
  have vsz : t0 ∈ Ico (0 : ℝ) a := ⟨ht0.1.le, ht0.2⟩
  have hzero : (0 : ℝ) ∈ Ico (0 : ℝ) (a - t0) :=
    ⟨le_rfl, sub_pos.mpr ht0.2⟩
  have hshift (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) (fhR : t0 < t) :
      t - t0 ∈ Ico (0 : ℝ) (a - t0) :=
    ⟨(sub_pos.mpr fhR).le, sub_lt_sub_right ht.2 t0⟩
  have vsA (x y : U) :
      dist (x : UniformSpace.Completion U) E -
        dist (y : UniformSpace.Completion U) E ≤ dist x y := by
    have h := dist_triangle (x : UniformSpace.Completion U)
      (y : UniformSpace.Completion U) E
    rw [UniformSpace.Completion.dist_eq] at h
    linarith
  have mD (s : ℝ) (hs : s ∈ Ico (0 : ℝ) a)
      (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) (fPB : s ≤ t0) (fhR : t0 < t) :
      dist (tau s) (tau t) = |s - t| := by
    have lss := hshift t ht fhR
    have vsB : dist (gamma s) (gamma t0) = t0 - s := by
      simpa only [abs_of_nonpos (sub_nonpos.mpr fPB), neg_sub] using
        kN s hs t0 vsz
    have vsC : dist (gamma t0) (sigma (t - t0)) = t - t0 := by
      simpa only [hstart, zero_sub, abs_neg, abs_of_nonneg lss.1] using
        oO 0 hzero (t - t0) lss
    have j4 := dist_triangle (gamma s) (gamma t0) (sigma (t - t0))
    rw [vsB, vsC] at j4
    have jG := vsA (gamma s) (sigma (t - t0))
    rw [da9 s hs, lsr (t - t0) lss] at jG
    rw [hleft s fPB, hright t fhR,
      abs_of_nonpos (sub_nonpos.mpr (fPB.trans fhR.le)), neg_sub]
    linarith
  have kB : ∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
      dist (tau s) (tau t) = |s - t| := by
    intro s hs t ht
    by_cases fPB : s ≤ t0
    · by_cases ig2 : t ≤ t0
      · rw [hleft s fPB, hleft t ig2]
        exact kN s hs t ht
      · exact mD s hs t ht fPB (lt_of_not_ge ig2)
    · have ig3 : t0 < s := lt_of_not_ge fPB
      by_cases ig2 : t ≤ t0
      · rw [dist_comm, abs_sub_comm]
        exact mD t ht s hs ig2 ig3
      · have fhR : t0 < t := lt_of_not_ge ig2
        rw [hright s ig3, hright t fhR,
          oO (s - t0) (hshift s hs ig3) (t - t0) (hshift t ht fhR)]
        congr 1
        ring
  have feT := (jD6 g U hfinite kN).1
  have vsD := (jD6 g U hfinite kB).1
  have hmid : t0 / 2 ∈ Ioo (0 : ℝ) a :=
    ⟨half_pos ht0.1, (half_lt_self ht0.1).trans ht0.2⟩
  have iJ : gamma =ᶠ[𝓝 (t0 / 2)] tau := by
    filter_upwards [Ioo_mem_nhds (half_pos ht0.1) (half_lt_self ht0.1)] with t ht
    exact (hleft t ht.2.le).symm
  have heq := feT.eok vsD
    (convex_Ioo (0 : ℝ) a).isPreconnected hmid iJ
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    simpa only [add_zero] using hstart
  · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have htime : t0 + s ∈ Ioo (0 : ℝ) a := by
      constructor <;> linarith [ht0.1, hs.2]
    have h := heq htime
    rw [hright (t0 + s) (by linarith), add_sub_cancel_left] at h
    exact h.symm
end PoincareMT.nF
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vr7 (A B : d9 g)
    (f : aZ → ℝ) (hf : Continuous f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {b s : ℝ} (hb : b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hbq : b < -A.epsilon⁻¹ / 2) (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2))
    (U L K S : Set M) (hAU : A.carrier ⊆ U) (hK : IsCompact K)
    (cW : frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)))
    (hdecomp : U = (L ∪ K) ∪ A.region b A.epsilon⁻¹)
    (kO : Disjoint B.carrier S) (dRV : Disjoint B.carrier L)
    (j4 : Disjoint (A.region b A.epsilon⁻¹) K)
    (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
      b - r < t → t ≤ b → A.cO (q, t) ∈ K) :
    let K' := K ∪ A.cIx (fun _ => b) f
    (∀ q, b < f q) ∧
    IsCompact K' ∧
    (frontier K' ⊆ S ∪ range (fun q : aZ => B.cO (q, s))) ∧
    U ∪ B.carrier = (L ∪ K') ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint K' (B.region s B.epsilon⁻¹) ∧
    U ∪ B.carrier = (U \ A.aOA f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (U \ A.aOA f) (B.region s B.epsilon⁻¹) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B.carrier,
      s - δ < (B.dD x).2 →
      (B.dD x).2 ≤ s → x ∈ K' := by
  let K' := K ∪ A.cIx (fun _ => b) f
  have hbf (q : aZ) : b < f q := by
    have hz : (q, f q) ∈ A.acG := ⟨mem_univ _, hdom q⟩
    have hxB : A.cO (q, f q) ∈ B.carrier := by
      have hx : A.cO (q, f q) ∈
          range (fun q : aZ => B.cO (q, s)) := r7.symm ▸ mem_range_self q
      obtain ⟨p, hp⟩ := hx
      rw [← hp]
      exact B.acj ⟨mem_univ _, hs⟩
    have h := (ars ⟨A.acj hz, hxB⟩).1.2.1
    rw [A.aib hz] at h
    exact hbq.trans h
  obtain ⟨kH, hpair, _⟩ := A.lsf B f hf hdom hs hsq r7 hneg ars
  obtain ⟨hK', arA, d, hd, cgE⟩ :=
    A.vrO (fun _ => b) f continuous_const hf
      (fun _ => hb) hdom hbf K S hK cW r hr ad6
  have a6D : frontier K' ⊆ S ∪
      range (fun q : aZ => B.cO (q, s)) := by
    rw [r7]
    exact arA
  have bp0 : Disjoint (A.aOA f) K' := by
    apply disjoint_left.mpr
    intro x hx hmem
    rcases hmem with hxK | fPx
    · exact disjoint_left.mp j4
        ⟨hx.1, (hbf _).trans hx.2, (A.aa3 x hx.1).2.2⟩ hxK
    · exact fPx.2.2.not_gt hx.2
  have fPy := A.vr8 B f hs hsq hneg kH
    K' S hK' a6D kO bp0
  have hKU : K ⊆ U := by rw [hdecomp]; exact subset_union_right.trans subset_union_left
  have hLU : L ⊆ U := by rw [hdecomp]; exact subset_union_left.trans subset_union_left
  have lsk : A.cIx (fun _ => b) f ⊆ U := fun x hx => hAU hx.1
  have hnew : U ∪ B.carrier = (L ∪ K') ∪ B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro (hxU | hxB)
      · rw [hdecomp] at hxU
        rcases hxU with (hxL | hxK) | hxA
        · exact Or.inl (Or.inl hxL)
        · exact Or.inl (Or.inr (Or.inl hxK))
        · have hx : x ∈ (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ := by
            rw [← hpair]
            exact Or.inl hxA.1
          rcases hx with hx | hx
          · exact Or.inl (Or.inr (Or.inr ⟨hx.1, hxA.2.1.le,
              le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)⟩))
          · exact Or.inr hx
      · have hx : x ∈ (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ := by
          rw [← hpair]
          exact Or.inr hxB
        rcases hx with hx | hx
        · exact Or.inl (Or.inr (Or.inr ⟨hx.1,
            (hbq.trans (ars ⟨hx.1, hxB⟩).1.2.1).le,
            le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)⟩))
        · exact Or.inr hx
    · rintro ((hxL | hxK | fPx) | hxB)
      · exact Or.inl (hLU hxL)
      · exact Or.inl (hKU hxK)
      · exact Or.inl (lsk fPx)
      · exact Or.inr hxB.1
  have hAH : A.aOA f ⊆ B.region s B.epsilon⁻¹ := by
    intro x hx
    have hx' : x ∈ (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ := by
      rw [← hpair]
      exact Or.inl hx.1
    exact hx'.elim (fun h => False.elim (h.2 hx)) id
  have j8 : U ∪ B.carrier = (U \ A.aOA f) ∪ B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have hcov : x ∈ U ∪ B.region s B.epsilon⁻¹ := by
        rcases hx with hx | hx
        · exact Or.inl hx
        · have hx' : x ∈ (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ := by
            rw [← hpair]
            exact Or.inr hx
          exact hx'.elim (fun h => Or.inl (hAU h.1)) Or.inr
      rcases hcov with hx | hx
      · by_cases ha : x ∈ A.aOA f
        · exact Or.inr (hAH ha)
        · exact Or.inl ⟨hx, ha⟩
      · exact Or.inr hx
    · exact fun hx => hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hsep : Disjoint (U \ A.aOA f) (B.region s B.epsilon⁻¹) := by
    apply disjoint_left.mpr
    rintro x ⟨hxU, lsl⟩ hxB
    rw [hdecomp] at hxU
    rcases hxU with (hxL | hxK) | hxA
    · exact disjoint_left.mp dRV hxB.1 hxL
    · exact disjoint_left.mp fPy (Or.inl hxK) hxB
    · exact lsl ⟨hxA.1, (kH x ⟨hxA.1, hxB.1⟩).mp hxB.2.1⟩
  refine ⟨hbf, hK', a6D, hnew, fPy, j8, hsep, ?_⟩
  apply A.vr3 B f hf hdom hs r7 kH K' d hd
  intro x hx nW tW
  have h := cgE (A.dD x).1 (A.dD x).2
    (A.aa3 x hx).2 nW tW
  simpa only [Prod.mk.eta, A.aif hx] using h
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem oPT
    (N : d9 g) (U : TopologicalSpace.Opens M)
    (hNU : N.carrier ⊆ (U : Set M))
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      ∀ x : U, (x : M) ∈ N.lK →
        N.scale * N.epsilon⁻¹ / 8 ≤ dist (x : UniformSpace.Completion U) E ∧
          N.scale / 4 < dist (x : UniformSpace.Completion U) E := by
  let := aD6 g U hfinite
  intro E abY x hx
  let rho : ℝ := N.scale * N.epsilon⁻¹ / 8
  have jD : 0 < rho := lrX N
  obtain ⟨hcompact, hclosure⟩ := N.gyr hx
  have gyK : closure (g.ball (x : M) rho) ⊆ (U : Set M) :=
    hclosure.trans hNU
  have b5u : g.ball (x : M) rho ⊆ (U : Set M) :=
    subset_closure.trans gyK
  have d8R : IsCompact (closure ((ag0 g U).ball x rho)) := by
    rw [gxM g U x b5u]
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
      (fun z hz => ⟨⟨z, gyK hz⟩, rfl⟩)
  have hball : Metric.ball x rho = (ag0 g U).ball x rho := by
    ext q
    change dist q x < rho ↔ (ag0 g U).edist x q < ENNReal.ofReal rho
    have hed : (ag0 g U).edist x q = ENNReal.ofReal (dist x q) := by
      change edist x q = _
      exact edist_dist x q
    rw [hed, ENNReal.ofReal_lt_ofReal_iff jD, dist_comm]
  have jG : rho ≤ dist (x : UniformSpace.Completion U) E :=
    UniformSpace.Completion.vdh E abY x
      (hball.symm ▸ d8R)
  have hinv : (2 : ℝ) < N.epsilon⁻¹ := by
    have h := one_div_lt_one_div_of_lt N.epsilon_pos N.aiJ
    norm_num [one_div] at h
    exact h
  have jg : N.scale / 4 < rho := by
    have hmul := mul_lt_mul_of_pos_left hinv N.iO
    dsimp only [rho]
    linarith only [hmul]
  exact ⟨jG, jg.trans_le jG⟩
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
open nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem lpH (N : d9 g) {p : M}
    (hp : p ∈ N.carrier) {r : ℝ} (hr : 0 < r)
    (hrA : r < N.epsilon⁻¹ - |(N.dD p).2|) :
    g.ball p ((N.scale * Real.sqrt (1 - N.epsilon)) * r) ⊆
      N.region ((N.dD p).2 - r)
        ((N.dD p).2 + r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let h : ℝ := (N.dD p).2
  let W : Set M := N.region (h - r) (h + r)
  let K : Set M := N.cO '' (univ ×ˢ Icc (h - r) (h + r))
  have hlo : -N.epsilon⁻¹ < h - r := by
    have habs := neg_abs_le h
    change r < N.epsilon⁻¹ - |h| at hrA
    linarith
  have hhi : h + r < N.epsilon⁻¹ := by
    have habs := le_abs_self h
    change r < N.epsilon⁻¹ - |h| at hrA
    linarith
  have hW : IsOpen W := N.aKS _ _
  have hK : Qj K := N.cIn hlo hhi
  have hKN : K ⊆ N.carrier := N.ctQ hlo hhi
  have hWK : W ⊆ K := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  have hclosure : closure W ⊆ K := closure_minimal hWK hK.isClosed
  have hpW : p ∈ W := by
    change p ∈ N.carrier ∧ h - r < h ∧ h < h + r
    exact ⟨hp, by linarith, by linarith⟩
  intro x hx
  obtain ⟨γ, h0, h1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hx
  change x ∈ W
  by_contra hxW
  let T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Wᶜ
  have hT : Qj T := isCompact_Icc.of_isClosed_subset
    (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl)
    inter_subset_left
  obtain ⟨t, ht, asM⟩ := hT.exists_isLeast
    ⟨1, right_mem_Icc.mpr zero_le_one, by
      change γ 1 ∉ W
      simpa only [h1] using hxW⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro heq
    apply ht.2
    simpa only [← heq, h0] using hpW)
  have hprefix : MapsTo γ (Ico 0 t) W := by
    intro s hs
    by_contra hsW
    have hts : t ≤ s := asM ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hsW⟩
    exact (not_lt_of_ge hts) hs.2
  have vuN : Qh γ (closure (Ico 0 t)) := by
    rw [closure_Ico ht0.ne]
    exact hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht.1.2)
  have jEu : MapsTo γ (Icc 0 t) (closure W) := by
    simpa only [closure_Ico ht0.ne] using hprefix.closure_of_continuousOn vuN
  have ls7 : MapsTo γ (Icc 0 t) N.carrier :=
    fun s hs => hKN (hclosure (jEu hs))
  have tO : g.pathELength γ 0 t <
      ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) * r) :=
    (Manifold.pathELength_mono le_rfl ht.1.2).trans_lt uj
  have lU := vuz N ht0.le
    (hγ.mono (Icc_subset_Icc le_rfl ht.1.2)) ls7 hr
    (by simpa only [h0] using hrA) tO
  apply ht.2
  simpa only [h0] using lU
theorem vma (N : d9 g) {p : M}
    (hp : p ∈ N.carrier) {r : ℝ}
    (hr : r < (N.scale * Real.sqrt (1 - N.epsilon)) *
      (N.epsilon⁻¹ - |(N.dD p).2|)) :
    Qj (closure (g.ball p r)) ∧ closure (g.ball p r) ⊆ N.carrier := by
  by_cases hr0 : r ≤ 0
  · have hball : g.ball p r = ∅ := by
      ext x
      simp [RiemannianMetric.ball, ENNReal.ofReal_eq_zero.mpr hr0]
    rw [hball, closure_empty]
    exact ⟨isCompact_empty, empty_subset _⟩
  have hrpos : 0 < r := lt_of_not_ge hr0
  let c : ℝ := N.scale * Real.sqrt (1 - N.epsilon)
  let h : ℝ := (N.dD p).2
  have hc : 0 < c := mul_pos N.iO
    (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hratio : r / c < N.epsilon⁻¹ - |h| := by
    apply (div_lt_iff₀ hc).mpr
    change r < c * (N.epsilon⁻¹ - |h|) at hr
    nlinarith only [hr]
  obtain ⟨w, hrw, hw⟩ := exists_between hratio
  have hw0 : 0 < w := (div_pos hrpos hc).trans hrw
  have vuO : r < c * w := by
    have hmul := (div_lt_iff₀ hc).mp hrw
    nlinarith only [hmul]
  have hlo : -N.epsilon⁻¹ < h - w := by
    have habs := neg_abs_le h
    linarith
  have hhi : h + w < N.epsilon⁻¹ := by
    have habs := le_abs_self h
    linarith
  let K : Set M := N.cO '' (univ ×ˢ Icc (h - w) (h + w))
  have hK : Qj K := N.cIn hlo hhi
  have bSx : g.ball p r ⊆ K := by
    intro x hx
    have lU := N.lpH hp hw0 hw
      (hx.trans_le (ENNReal.ofReal_le_ofReal vuO.le))
    exact ⟨N.dD x,
      ⟨mem_univ _, lU.2.1.le, lU.2.2.le⟩,
      N.aif lU.1⟩
  have hclosure : closure (g.ball p r) ⊆ K := closure_minimal bSx hK.isClosed
  exact ⟨hK.of_isClosed_subset isClosed_closure hclosure,
    hclosure.trans (N.ctQ hlo hhi)⟩
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem ifC
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    {K : Set M} (hK : Qj K) (hKU : K ⊆ (U : Set M))
    {p q : M} (N : Bool → d9 g)
    (cQ : ∀ i, (N i).epsilon ≤ bqP)
    (aaW : ∀ i, (N i).lK ⊆ (U : Set M))
    (mD : ∀ γ : ℝ → M, γ 0 = p → γ 1 = q →
      Qh γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
        ∃ (i : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
          γ c ∈ (N i).lK ∧ γ d ∈ (N i).lK ∧
          γ t ∉ (N i).region (-((N i).epsilon⁻¹ / 2)) ((N i).epsilon⁻¹ / 2))
    {η : ℝ → M} {L : ℝ} (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hη : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc (0 : ℝ) 1))
    (hηU : MapsTo η (Icc (0 : ℝ) 1) (U : Set M))
    (hηL : g.pathELength η 0 1 < ENNReal.ofReal L) :
    ∃ paths : ℕ → ℝ → M,
      (∀ k, paths k 0 = p ∧ paths k 1 = q ∧
        Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (paths k) (Icc (0 : ℝ) 1) ∧
        MapsTo (paths k) (Icc (0 : ℝ) 1) K ∧
        g.pathELength (paths k) 0 1 < ENNReal.ofReal L) ∧
      Tendsto (fun k => g.pathELength (paths k) 0 1) atTop
        (𝓝 (adk g (U : Set M) p q)) ∧
      ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
        Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) ∧
        g.pathELength γ 0 1 = adk g (U : Set M) p q ∧
        g.pathELength γ 0 1 ≠ ⊤ ∧ g.pathELength γ 0 1 < ENNReal.ofReal L := by
  let d := adk g (U : Set M) p q
  let saving (i : Bool) := (N i).scale * (N i).epsilon⁻¹ / 8
  let delta := min (saving false) (saving true)
  have oWE (i : Bool) : 0 < saving i :=
    div_pos (mul_pos (N i).iO (inv_pos.mpr (N i).epsilon_pos)) (by norm_num)
  have hdelta : 0 < delta := lt_min (oWE false) (oWE true)
  have lsE (i : Bool) : delta ≤ saving i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hdL : d < ENNReal.ofReal L := by
    simpa only [hη0, hη1] using
      (bIS g zero_le_one hη hηU).trans_lt hηL
  have jBs : d ≠ ⊤ := ne_top_of_lt (hdL.trans_le le_top)
  have iJ : d < ENNReal.ofReal (d.toReal + delta) := by
    apply (ENNReal.toReal_lt_toReal jBs ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    linarith only [hdelta]
  let ceiling := min L (d.toReal + delta)
  have aR9 : d < ENNReal.ofReal ceiling := by
    change d < ENNReal.ofReal (min L (d.toReal + delta))
    rw [ENNReal.ofReal_min]
    exact lt_min hdL iJ
  obtain ⟨α, hα0, hα1, hα, hαU, hαL⟩ := dRK g aR9
  obtain ⟨paths, arf, htendsto⟩ :=
    lph g zero_le_one hα hαU hαL
  rw [hα0, hα1] at htendsto
  have erW (k : ℕ) : paths k 0 = p ∧ paths k 1 = q ∧
      Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (paths k) (Icc (0 : ℝ) 1) ∧
      MapsTo (paths k) (Icc (0 : ℝ) 1) K ∧
      g.pathELength (paths k) 0 1 < ENNReal.ofReal L := by
    obtain ⟨h0, h1, hsmooth, hU, uj⟩ := arf k
    have hp : paths k 0 = p := h0.trans hα0
    have hq : paths k 1 = q := h1.trans hα1
    refine ⟨hp, hq, hsmooth, ?_,
      uj.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
    intro t ht
    by_contra hnot
    obtain ⟨i, c, e, hc, hct, hte, he, ifF, vti, bqV⟩ :=
      mD (paths k) hp hq hsmooth.continuousOn hU t ht hnot
    obtain ⟨σ, hσ0, hσ1, hσ, hσU, tO⟩ :=
      vtj (N i) (cQ i) (aaW i)
        hc hct hte he hsmooth hU ifF vti bqV
    have hdσ : d ≤ g.pathELength σ 0 1 := by
      simpa only [hσ0, hσ1, hp, hq] using
        bIS g zero_le_one hσ hσU
    have fPq : d + ENNReal.ofReal delta ≤ g.pathELength (paths k) 0 1 :=
      (add_le_add hdσ (ENNReal.ofReal_le_ofReal (lsE i))).trans tO
    have hbound : g.pathELength (paths k) 0 1 < d + ENNReal.ofReal delta := by
      have hh := uj.trans_le (ENNReal.ofReal_le_ofReal
        (show ceiling ≤ d.toReal + delta from min_le_right _ _))
      simpa only [ENNReal.ofReal_add ENNReal.toReal_nonneg hdelta.le,
        ENNReal.ofReal_toReal jBs] using hh
    exact (not_lt_of_ge fPq) hbound
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bxq, cl7⟩ :=
    lpl g U hK hKU
      (fun k => (erW k).2.2.1) (fun k => (erW k).1)
      (fun k => (erW k).2.1) (fun k => (erW k).2.2.2.1)
      (fun k => (erW k).2.2.2.2) htendsto
  exact ⟨paths, erW, htendsto, γ, hγ0, hγ1, hγ, hγU, bxq, cl7,
    bxq ▸ hdL⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF.iG
open PoincareMT.abq PoincareMT.ah8
section Algebra
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
theorem vi3
    (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (hsymm : ∀ u v w, A u v w = A u w v)
    (hdiag : ∀ u, A u u u = 0) (u v w : E) :
    (3 : ℝ) • A u v w =
      (A u v w - A v u w) + (A u w v - A w u v) := by
  have bFz : A u v w + A v u w + A w u v = 0 := by
    apply ext_inner_right ℝ
    intro z
    have h₁ := congrArg (fun a => inner ℝ a z) (hdiag (u + v + w))
    have h₂ := congrArg (fun a => inner ℝ a z) (hdiag (u + v))
    have h₃ := congrArg (fun a => inner ℝ a z) (hdiag (u + w))
    have h₄ := congrArg (fun a => inner ℝ a z) (hdiag (v + w))
    have h₅ := congrArg (fun a => inner ℝ a z) (hdiag u)
    have h₆ := congrArg (fun a => inner ℝ a z) (hdiag v)
    have h₇ := congrArg (fun a => inner ℝ a z) (hdiag w)
    simp only [map_add, add_apply, inner_add_left, inner_zero_left] at *
    rw [hsymm u w v, hsymm v w u, hsymm w v u] at h₁
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  apply ext_inner_right ℝ
  intro z
  have hc := congrArg (fun a => inner ℝ a z) bFz
  rw [hsymm u w v]
  simp only [real_inner_smul_left, inner_add_left, inner_sub_left,
    inner_zero_left] at *
  linarith only [hc]
theorem vi4
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : DifferentiableAt ℝ Γ 0)
    (hsymm : ∀ x v w, Γ x v w = Γ x w v)
    (ads : ∀ (x : E) (t : ℝ), Γ (t • x) x x = 0)
    (hzero : Γ 0 = 0) (u v w : E) :
    (3 : ℝ) • fderiv ℝ Γ 0 u v w =
      aWd Γ 0 u v w + aWd Γ 0 u w v := by
  have happ (a b c : E) :
      fderiv ℝ (fun y => Γ y b c) 0 a = fderiv ℝ Γ 0 a b c := by
    rw [fderiv_clm_apply (hΓ.clm_apply (differentiableAt_const (c := b)))
      (differentiableAt_const (c := c)),
      fderiv_clm_apply hΓ (differentiableAt_const (c := b))]
    simp
  have hsym (a b c : E) : fderiv ℝ Γ 0 a b c = fderiv ℝ Γ 0 a c b := by
    rw [← happ a b c, ← happ a c b]
    exact congrArg (fun L : E →L[ℝ] E => L a)
      (congrArg (fun f => fderiv ℝ f 0) (funext fun y => hsymm y b c))
  have hdiag (a : E) : fderiv ℝ Γ 0 a a a = 0 := by
    have abf : HasDerivAt (fun t : ℝ => Γ (t • a)) (fderiv ℝ Γ 0 a) 0 := by
      have hΓ' : HasFDerivAt Γ (fderiv ℝ Γ 0) ((0 : ℝ) • a) := by
        simpa using hΓ.hasFDerivAt
      convert! hΓ'.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).smul_const a) using 1
      simp
    have hd := (abf.clm_apply (hasDerivAt_const 0 a)).clm_apply
      (hasDerivAt_const 0 a)
    have heq : (fun t : ℝ => Γ (t • a) a a) = fun _ => (0 : E) :=
      funext (ads a)
    rw [heq] at hd
    simpa using hd.unique (hasDerivAt_const 0 (0 : E))
  simpa [aWd, hzero] using
    vi3 (fderiv ℝ Γ 0) hsym hdiag u v w
theorem vi5
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (hΓ : DifferentiableAt ℝ Γ 0)
    (hsymm : ∀ x v w, Γ x v w = Γ x w v)
    (ads : ∀ (x : E) (t : ℝ), Γ (t • x) x x = 0)
    (hzero : Γ 0 = 0) {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ u v w, ‖aWd Γ 0 u v w‖ ≤
      K * ‖u‖ * ‖v‖ * ‖w‖) (u : E) :
    ‖fderiv ℝ Γ 0 u‖ ≤ K * ‖u‖ := by
  have hpoint (v w : E) :
      ‖fderiv ℝ Γ 0 u v w‖ ≤ K * ‖u‖ * ‖v‖ * ‖w‖ := by
    have aGy := congrArg norm
      (vi4 hΓ hsymm ads hzero u v w)
    have hsum := (norm_add_le (aWd Γ 0 u v w)
      (aWd Γ 0 u w v)).trans
      (add_le_add (kq u v w) (kq u w v))
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 3)] at aGy
    have hn : 0 ≤ K * ‖u‖ * ‖v‖ * ‖w‖ := by positivity
    nlinarith only [aGy, hsum, hn]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact hpoint v w
end Algebra
section vi6
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem oTI
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {R : ℝ} (hR : 0 < R)
    (e : ModelE → N.model.carrier)
    (he : Qe (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (u : ModelE) :
    ‖fderiv ℝ (aaZ
      (N.afY.c7 e)) 0 u‖ ≤ 2 * ‖u‖ := by
  let B := N.afY.c7 e
  let r := R / 3
  let s := 2 * R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by dsimp [r, s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hB : Qm ℝ ∞ B (ball 0 R) := by
    intro y hy
    exact (N.afY.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds hy))).contDiffWithinAt
  have hsymm : ∀ y ∈ ball (0 : ModelE) R, ∀ v w, B y v w = B y w v := by
    intro y _hy v w
    exact N.afY.symm (e y) _ _
  have hpos : ∀ y ∈ ball (0 : ModelE) R, ∀ v, v ≠ 0 → 0 < B y v v := by
    intro y hy v hv
    apply N.afY.pos (e y)
    intro hz
    apply hv
    apply (hi y hy).injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨gE, DE, heq, ePS⟩ :=
    fa2 hr hrs hsR B hB hsymm hpos afr
  have hcoeff : B =ᶠ[𝓝 (0 : ModelE)] gE.jd := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact (heq y (ball_subset_closedBall hy)).symm
  have hg7 : aaZ B =ᶠ[𝓝 (0 : ModelE)]
      aaZ gE.jd := by
    filter_upwards [hcoeff.eventually_nhds] with y hy
    have hy' : B =ᶠ[𝓝 y] gE.jd := hy
    unfold aaZ
    rw [hy'.self_of_nhds, hy'.fderiv_eq]
  have h0 : ∀ v w : ModelE, gE.inner 0 v w = inner ℝ v w := by
    intro v w
    have hc := congrArg (fun K => K v w) hcoeff.self_of_nhds
    exact hc.symm.trans (hcenter v w)
  have d7 : ∀ᶠ y in 𝓝 (0 : ModelE), ∀ v w : ModelE,
      gE.inner y v w = N.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) := by
    filter_upwards [hcoeff] with y hy v w
    exact (congrArg (fun K => K v w) hy).symm
  have hi' : ∀ᶠ y in 𝓝 (0 : ModelE),
      (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy
    exact hi y hy
  have he0 := he.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have oq (v w : ModelE) : N.afY.inner (e 0)
      (mfderiv (𝓡 3) (𝓡 3) e 0 v) (mfderiv (𝓡 3) (𝓡 3) e 0 w) =
      inner ℝ v w := hcenter v w
  have kq (a b c : ModelE) : DE.curvature 0 a b c =
      inner ℝ b c • a - inner ℝ a c • b := by
    apply ext_inner_right ℝ
    intro z
    have hc := DE.cqU N.aCP
      he0 hi' d7 a b z c
    rw [vi7 N] at hc
    simp only [oq] at hc
    change gE.inner 0 (DE.curvature 0 a b c) z = _ at hc
    rw [h0] at hc
    simp only [inner_sub_left, real_inner_smul_left]
    calc
      _ = inner ℝ a z * inner ℝ b c - inner ℝ b z * inner ℝ a c := hc
      _ = _ := by ring
  let Γ := aaZ gE.jd
  have hΓ : ContDiff ℝ ∞ Γ :=
    contDiff_iff_contDiffAt.mpr fun y => aOg
      (gE.afL y) (gE.akx y)
  have hΓd : DifferentiableAt ℝ Γ 0 := hΓ.contDiffAt.differentiableAt (by simp)
  have bHS (y a b : ModelE) : Γ y a b = Γ y b a :=
    cqW ((gE.afL y).differentiableAt
      (by simp)) (Filter.Eventually.of_forall fun x v w => gE.symm x v w) a b
  have vi8 (a : ModelE) (t : ℝ) : Γ (t • a) a a = 0 :=
    fE8
      (contDiff_iff_contDiffAt.mpr gE.afL)
      (fun y => gE.akx y) (fun y a b => gE.symm y a b) ePS a t
  have bsF : Γ 0 = 0 := by
    exact oTJ
      (contDiff_iff_contDiffAt.mpr gE.afL)
      (fun y => gE.akx y) (fun y a b => gE.symm y a b) ePS
  have vi9 (a b c : ModelE) : ‖aWd Γ 0 a b c‖ ≤
      2 * ‖a‖ * ‖b‖ * ‖c‖ := by
    rw [← dxM hΓd,
      fa4 DE, kq]
    calc
      ‖inner ℝ b c • a - inner ℝ a c • b‖ ≤
          ‖inner ℝ b c • a‖ + ‖inner ℝ a c • b‖ := norm_sub_le _ _
      _ = |inner ℝ b c| * ‖a‖ + |inner ℝ a c| * ‖b‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖b‖ * ‖c‖) * ‖a‖ + (‖a‖ * ‖c‖) * ‖b‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm b c) (norm_nonneg a))
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a c) (norm_nonneg b))
      _ = 2 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
  rw [hg7.fderiv_eq]
  exact vi5 hΓd bHS vi8 bsF
    (by norm_num) vi9 u
theorem viO
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {R : ℝ} (hR : 0 < R)
    (e : ModelE → N.model.carrier)
    (he : Qe (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (u : ModelE) :
    ‖fderiv ℝ (fhl
      (N.afY.c7 e)) 0 u‖ ≤
      (‖cl9‖ * 2) * ‖u‖ := by
  apply vja
  · exact N.afY.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR)))
  · exact N.afY.aVi
      (hi 0 (mem_ball_self hR)).injective
  · norm_num
  · exact oTI N hR e he hi hcenter afr
end vi6
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5V
    (jo : kD.{u})
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    (omega T0 : ℝ) (a5f : 0 < omega) (hT0 : 0 < T0) :
    ∃ kappa : ℝ, 0 < kappa ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [T3Space M] [SecondCountableTopology M] [Qi M] [Ql M]
        [CompactSpace M] [Qn M]
        (T : ℝ) (F : bY 3 M (Icc 0 T))
        (D : gxp M T F omega T0),
        1 / (32 * (3 : ℝ) ^ 6) ≤ D.t₀ →
        jAQ D kappa := by
  obtain ⟨l0, hl0, uj⟩ := u6k jo
  obtain ⟨V, hV, z9⟩ := u6n 3 (by decide) omega a5f
  obtain ⟨U⟩ := oN7 jo 3 j5 acC bPo T0 l0 V hT0 hl0 hV
  refine ⟨U.kappa / 8, div_pos U.aqS (by norm_num), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ T F D aIB
  let delta : ℝ := 1 / (32 * (3 : ℝ) ^ 6)
  have hdelta : 0 < delta := by norm_num [delta]
  change delta ≤ D.t₀ at aIB
  have ht0 : 0 < D.t₀ := hdelta.trans_le aIB
  let I : mO := {
    domain := Icc 0 T
    ordConnected := F.interval
    nontrivial := F.nontrivial
  }
  obtain ⟨P⟩ := j5.dno M F.metric I F.smooth
  let G := a4j (I := I) F P
  let t : I.domain := ⟨D.t₀, D.fNC⟩
  let x : (G.slices D.t₀).Point := P.product.ag2 t D.p
  have hx : G.e9.rW x.val = D.t₀ := x.property
  obtain ⟨H⟩ := bPo.conclusion (I.domain × M) (fun q => q.1.val) I G
  obtain ⟨capture⟩ := oOy (I := I) j5 F P D.t₀ D.t₀ D.fNC
  have ko : Icc (D.t₀ - D.t₀) D.t₀ ⊆ I.domain := by
    intro s hs
    exact ⟨by simpa only [sub_self] using hs.1, hs.2.trans D.fNB⟩
  have hcomplete := u5X F isCompact_Icc ko
  obtain ⟨out, _, _, _⟩ := H.d7W cH9 M I P.product.amx
    (dRa (I := I) F P) F D.t₀ D.t₀ D.fNC ht0 ko hcomplete capture
  obtain ⟨E⟩ := H.exponential.family D.t₀ x.val hx
  let b := D.t₀ - delta / 4
  have hb : 0 < b := sub_pos.mpr ((div_lt_self hdelta (by norm_num : (1 : ℝ) < 4)).trans_le aIB)
  have hbt : b < D.t₀ := by dsimp only [b]; linarith
  have aar : D.t₀ - b = delta / 4 := by dsimp only [b]; ring
  have aBW : delta / 4 ∈ Icc 0 (min T delta) := by
    refine ⟨by positivity, le_min ?_ ?_⟩
    · exact (by linarith : delta / 4 ≤ D.t₀).trans D.fNB
    · linarith
  have htime : D.t₀ - b ∈ I.domain := by
    rw [aar]
    exact ⟨aBW.1, aBW.2.trans (min_le_left _ _)⟩
  obtain ⟨S⟩ := oOB (I := I) F P H capture out hb hbt.le x.val hx E
  have oC (q : M) : (F.connection 0).iQ q ≤ 1 :=
    (le_abs_self _).trans (D.jAO q)
  obtain ⟨q0, hq0⟩ := uj M T D.T_pos F oC D.t₀ D.fNB aIB
    (capture.point_map x.val) out.L out.V
  have idr : ENNReal.ofReal V ≤
      m7 (F.metric (D.t₀ - b)) ((F.metric 0).ball q0 1) := by
    rw [aar]
    exact z9 M T D.T_pos F oC D.jAP
      (delta / 4) aBW q0
  obtain ⟨W, amu, hWS, fNG, idt⟩ := oOA
    (I := I) j5 F P capture out hbt htime hx S ((F.metric 0).ball q0 1)
      (aaH.bcl (F.metric 0) q0 1) hq0 idr
  let r := D.r / 2
  have hr : 0 < r := half_pos D.radius_pos
  have bxh : r ≤ D.r := half_le_self D.radius_pos.le
  have hr2 : r ^ 2 ≤ D.r ^ 2 := (sq_le_sq₀ hr.le D.radius_pos.le).mpr bxh
  have hrb : r ^ 2 ≤ b := by
    calc
      r ^ 2 = D.r ^ 2 / 4 := by dsimp only [r]; ring
      _ ≤ D.t₀ / 4 := div_le_div_of_nonneg_right D.jAN (by norm_num)
      _ ≤ D.t₀ - D.t₀ / 4 := by linarith only [ht0]
      _ ≤ b := sub_le_sub_left (div_le_div_of_nonneg_right aIB (by norm_num)) _
  let K : mO := {
    domain := Icc (D.t₀ - r ^ 2) D.t₀
    ordConnected := ordConnected_Icc
    nontrivial := ⟨D.t₀ - r ^ 2,
      ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩,
      D.t₀, ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩,
      ne_of_lt (sub_lt_self _ (sq_pos_of_pos hr))⟩
  }
  have hKI : K.domain ⊆ I.domain := by
    intro s hs
    change s ∈ Icc (D.t₀ - r ^ 2) D.t₀ at hs
    exact D.cRl ⟨by linarith [hs.1], hs.2⟩
  have ahJ : (F.metric D.t₀).ball D.p r ⊆ (F.metric D.t₀).ball D.p D.r := by
    intro q hq
    exact hq.trans_le (ENNReal.ofReal_le_ofReal bxh)
  have kq : ∀ s ∈ K.domain, ∀ q ∈ (F.metric t.val).ball D.p r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2 := by
    intro s hs q hq
    change s ∈ Icc (D.t₀ - r ^ 2) D.t₀ at hs
    have hs' : s ∈ Icc (D.t₀ - D.r ^ 2) D.t₀ :=
      ⟨by linarith [hs.1], hs.2⟩
    apply (le_abs_self _).trans ((D.apC s hs' q (ahJ hq)).trans ?_)
    exact (sq_le_sq₀ (inv_nonneg.mpr D.radius_pos.le) (inv_nonneg.mpr hr.le)).mpr
      ((inv_le_inv₀ D.radius_pos hr).mpr bxh)
  obtain ⟨C, ⟨B⟩⟩ :=
    oOz (I := I) j5 acC F P t D.p hr K rfl hKI kq
  let : CompactSpace (G.slices D.t₀).Point :=
    (P.product.ag2 t).toHomeomorph.compactSpace
  let configuration : dBu G D.t₀ x E T0 l0 V r K C B := {
    caU := b
    fgg := hb
    fgi := hbt.le.trans (D.fNB.trans D.lkT)
    fNv := hrb
    bhj := htime
    dBv := isClosed_closure.isCompact
    stable := S
    W := W
    W_open := amu
    fgj := hWS
    fNw := fNG
    fgk := idt
  }
  have hbound := U.estimate (I.domain × M) (fun q => q.1.val) I G D.t₀ x E r K C B configuration
  have aJ9 := lk0 (I := I) acC F P t
  have hball : P.product.ag2 t '' (F.metric D.t₀).ball D.p r =
      (G.slices D.t₀).abN.ball x r := by
    simpa only [Real.sqrt_one, one_mul] using! aJ9.ceW D.p r
  have hvol : m7 (G.slices D.t₀).abN
      ((G.slices D.t₀).abN.ball x r) =
        m7 (F.metric D.t₀) ((F.metric D.t₀).ball D.p r) := by
    rw [← hball]
    simpa using!
      aJ9.b4V ((F.metric D.t₀).ball D.p r)
  change ENNReal.ofReal (U.kappa * r ^ 3) ≤
    m7 (G.slices D.t₀).abN
      ((G.slices D.t₀).abN.ball x r) at hbound
  rw [hvol] at hbound
  change ENNReal.ofReal (U.kappa / 8 * D.r ^ 3) ≤ _
  have jg : U.kappa / 8 * D.r ^ 3 = U.kappa * r ^ 3 := by dsimp only [r]; ring
  rw [jg]
  exact hbound.trans (measure_mono ahJ)
end PoincareMT.Generalized.asS
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.k6
open Proofs.M09
variable {E : Type*} [Qg E] [Qk ℝ E]
theorem o0b {F : ℝ → E} {a b : ℝ} (hab : a < b)
    (hF : IntervalIntegrable F volume a b) :
    Tendsto (fun d => ∫ s in (b - 2 * d)..b, F s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : IntegrableOn F (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hF
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hab.le] at hcont
  have hmap : Tendsto (fun d : ℝ => b - 2 * d) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Continuous (fun d : ℝ => b - 2 * d) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      simpa only [mul_zero, sub_zero] using
        (h.continuousAt (x := 0)).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (b - a) / 2)] with d hd
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hlim : Tendsto (fun t => ∫ s in t..b, F s) (𝓝[Icc a b] b) (𝓝 0) := by
    simpa only [ContinuousWithinAt, intervalIntegral.integral_same] using hcont b ⟨hab.le, le_rfl⟩
  exact hlim.comp hmap
variable [CompleteSpace E]
theorem vEb {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : Qh f (Icc a b)) (hg : Qh g (Icc a b))
    (hdf : Qp ℝ f (Ioo a b)) (hdg : Qp ℝ g (Ioo a b))
    (hEf : MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hEg : MemLp (deriv g) 2 (volume.restrict (Icc a b)))
    (heq : f b = g b) :
    Tendsto (fun d => ∫ s in (b - 2 * d)..(b - d),
      ‖deriv (bAF f g (b - 3 * d / 2) (d / 2)) s‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hIf : IntervalIntegrable (fun s => ‖deriv f s‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((memLp_two_iff_integrable_sq_norm hEf.aestronglyMeasurable).mp hEf)
  have hIg : IntervalIntegrable (fun s => ‖deriv g s‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((memLp_two_iff_integrable_sq_norm hEg.aestronglyMeasurable).mp hEg)
  obtain ⟨K, hK, hKb⟩ := jFR
  have hbound : Tendsto (fun d => (12 + 48 * K ^ 2) *
      ((∫ s in (b - 2 * d)..b, ‖deriv f s‖ ^ 2) +
        ∫ s in (b - 2 * d)..b, ‖deriv g s‖ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((o0b hab hIf).add
        (o0b hab hIg)).const_mul (12 + 48 * K ^ 2)
  apply squeeze_zero' ?_ ?_ hbound
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact intervalIntegral.integral_nonneg (by change 0 < d at hd; linarith)
      (fun _ _ => sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < (b - a) / 2)] with d hd
    have hleft : a ≤ b - 2 * d := by linarith [hd.2]
    have hsub : Icc (b - 2 * d) b ⊆ Icc a b := Icc_subset_Icc hleft le_rfl
    exact (oZ9 hd.1 hK hKb (hf.mono hsub) (hg.mono hsub)
      (hdf.mono (Ioo_subset_Ioo hleft le_rfl)) (hdg.mono (Ioo_subset_Ioo hleft le_rfl))
      (hEf.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hEg.mono_measure (Measure.restrict_mono hsub le_rfl)) heq).2
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {P F : Type*} [Qg P] [Qk ℝ P]
  [Qg F] [Qk ℝ F] [CompleteSpace F] {a b : ℝ}
theorem vE0 (t₀ : Icc a b) (φ ψ : C(Icc a b, F))
    (hd : ∀ r : Icc a b, Qq
      (fun s => φ (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (ψ r) (Icc a b) r.val) :
    φ = ContinuousMap.const _ (φ t₀) + clc t₀ ψ := by
  let f : ℝ × F → F := fun z => ψ (projIcc a b (t₀.property.1.trans t₀.property.2) z.1)
  have hf : Qh f (Icc a b ×ˢ univ) :=
    (ψ.continuous.comp (continuous_projIcc.comp continuous_fst)).continuousOn
  have hpost : b9R f hf φ = ψ := by
    ext r
    change ψ (projIcc a b (t₀.property.1.trans t₀.property.2) r.val) = ψ r
    rw [projIcc_of_mem (t₀.property.1.trans t₀.property.2) r.property]
  have h := o0f t₀ f hf φ (fun r => by
    dsimp only [f]
    rw [projIcc_of_mem (t₀.property.1.trans t₀.property.2) r.property]
    exact hd r)
  rwa [hpost] at h
theorem vE1 (t₀ : Icc a b)
    (φ ψ : C(Icc a b, F)) (c : F)
    (heq : φ = ContinuousMap.const _ c + clc t₀ ψ) (r : Icc a b) :
    Qq
      (fun s => φ (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (ψ r) (Icc a b) r.val := by
  have h := (hasDerivWithinAt_const r.val (Icc a b) c).add
    (o0h t₀ r ψ)
  rw [zero_add] at h
  apply h.congr_of_mem _ r.property
  intro s _
  exact congrArg (fun v : C(Icc a b, F) =>
    v (projIcc a b (t₀.property.1.trans t₀.property.2) s)) heq
theorem vE2 (t₀ : Icc a b) {U : Set P} (hU : IsOpen U)
    (Φ Ψ : P → C(Icc a b, F)) (hΦ : Qp ℝ Φ U)
    (hΨ : Qp ℝ Ψ U)
    (ht : ∀ x ∈ U, ∀ r : Icc a b, Qq
      (fun s => Φ x (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (Ψ x r) (Icc a b) r.val) {x : P} (hx : x ∈ U) (v : P) (r : Icc a b) :
    Qq
      (fun s => fderiv ℝ Φ x v (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (fderiv ℝ Ψ x v r) (Icc a b) r.val := by
  let C₀ : F →L[ℝ] C(Icc a b, F) := ContinuousLinearMap.const ℝ (Icc a b)
  let ev : C(Icc a b, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ t₀
  let L := clc (E := F) t₀
  have hdΦ := ((hΦ x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hdΨ := ((hΨ x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have heq : ∀ᶠ y in 𝓝 x, Φ y = C₀ (ev (Φ y)) + L (Ψ y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact vE0 t₀ (Φ y) (Ψ y) (ht y hy)
  have hd := ((C₀.hasFDerivAt.comp x (ev.hasFDerivAt.comp x hdΦ)).add
    (L.hasFDerivAt.comp x hdΨ)).congr_of_eventuallyEq heq
  have abf : fderiv ℝ Φ x v = ContinuousMap.const _ (fderiv ℝ Φ x v t₀) +
      clc t₀ (fderiv ℝ Ψ x v) :=
    congrArg (fun A : P →L[ℝ] C(Icc a b, F) => A v) (hdΦ.unique hd)
  exact vE1 t₀ _ _ _ abf r
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
noncomputable def cua (E : acB G T x)
    (q : G.Point) : G.Horizontal x × ℝ := by
  classical
  exact if h : ∃ z : G.Horizontal x × ℝ, z ∈ aFx G E ∧ E.gamma z.1 z.2 = q then
    h.choose else 0
theorem fP3 (E : acB G T x) {q : G.Point}
    (hq : q ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :
    cua E q ∈ aFx G E ∧
      E.gamma (cua E q).1 (cua E q).2 = q := by
  classical
  have h : ∃ z : G.Horizontal x × ℝ, z ∈ aFx G E ∧ E.gamma z.1 z.2 = q := by
    obtain ⟨z, rfl⟩ := hq
    exact ⟨z.val, z.property, rfl⟩
  simpa only [cua, dif_pos h] using h.choose_spec
theorem lwS (E : acB G T x)
    (z : aFx G E) : cua E (E.gamma z.1.1 z.1.2) = z.val := by
  have h := fP3 E (mem_range_self z)
  exact lwW E h.1.1 z.property.1 h.2
theorem eQw (E : acB G T x) :
    IsOpen (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨z, rfl⟩
  obtain ⟨O, hO, hpO, inv, _, hmem, hright⟩ := o0V E z.property
  exact mem_of_superset (hO.mem_nhds hpO) (fun q hq => ⟨⟨inv q, hmem q hq⟩, hright q hq⟩)
theorem luq (E : acB G T x) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ContMDiffOn (gI n) (𝓘(ℝ, G.Horizontal x × ℝ)) ∞ (cua E)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  change ContMDiffOn (gI n) (𝓘(ℝ, G.Horizontal x × ℝ)) ∞ (cua E) _
  rintro q ⟨z, rfl⟩
  obtain ⟨O, hO, hpO, inv, hsm, hmem, hright⟩ := o0V E z.property
  have hagree : cua E =ᶠ[𝓝 (E.gamma z.1.1 z.1.2)] inv := by
    filter_upwards [hO.mem_nhds hpO] with q hq
    have hi := fP3 E
      (show q ∈ range (fun w : aFx G E => E.gamma w.1.1 w.1.2) from
        ⟨⟨inv q, hmem q hq⟩, hright q hq⟩)
    exact lwW E hi.1.1 (hmem q hq).1 (hi.2.trans (hright q hq).symm)
  exact ((hsm.contMDiffAt (hO.mem_nhds hpO)).congr_of_eventuallyEq hagree).contMDiffWithinAt
theorem o0W (E : acB G T x) :
    Qh (cua E)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qg (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  exact (luq E).continuousOn
theorem vGV (E : acB G T x) :
    IsOpenMap (fun z : aFx G E => E.gamma z.1.1 z.1.2) := by
  intro S hS
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hS
  have heq : (fun z : aFx G E => E.gamma z.1.1 z.1.2) ''
      (Subtype.val ⁻¹' U) =
      range (fun z : aFx G E => E.gamma z.1.1 z.1.2) ∩ cua E ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, by simpa only [mem_preimage, lwS E z] using hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, by simpa only [mem_preimage, lwS E z] using hz, rfl⟩
  rw [heq]
  exact (o0W E).isOpen_inter_preimage (eQw E) hU
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
theorem vFz (V : aoo G p R) {s : ℝ}
    (hs : s ∈ nU a b) (j : G.jN.index)
    (t : (G.oZ.interval (G.jN.interval j)).Point)
    (q : G.jN.wA j) (w : Qa ℝ (Fin n))
    (h : (fun u => V.wJ s u) =ᶠ[𝓝 0] fun u =>
      (G.jN.cylinder j).tol9 (t, (G.jN.wA j).bCZ q (u • w))) :
    (axO V s).val = ((G.jN.metric j).abS t q w).val := by
  have h0 : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hv := (cIK (V.a0M s) (cmw V s 0)).trans
    (fh5 V hs h0)
  rw [h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n)] at hv
  exact hv.trans (luF R j (fun _ => (t, q)) (fun _ => w) s)
namespace cbk
variable {f : ℝ × ℝ → G.Point} {U : Set ℝ} {B c : ℝ}
  {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j}
  (D : cbk f U T 0 B c 0 j lift)
theorem vFy (V : aoo G p R)
    (hc : c ∈ nU a b)
    (z d : ℝ × Qa ℝ (Fin n)) (hz : z ∈ D.parameters)
    (u7 : ∀ u ∈ V.afZ, z + u • d ∈ D.parameters)
    (hV : ∀ u, V.wJ c u = D.family (c, z + u • d)) :
    ∃ hy : z.2 ∈ G.jN.wA j,
      (axO V c).val = ((G.jN.metric j).abS
        (lift (f (c, 0))).1 ⟨z.2, hy⟩ d.2).val := by
  obtain ⟨hy, _⟩ := D.marked z hz
  refine ⟨hy, vFz V hc j (lift (f (c, 0))).1 ⟨z.2, hy⟩ d.2 ?_⟩
  have h0 : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  filter_upwards [hP.mem_nhds h0] with u hu
  obtain ⟨hyu, hmark⟩ := D.marked _ (u7 u hu)
  have hshift : (⟨(z + u • d).2, hyu⟩ : G.jN.wA j) =
      (G.jN.wA j).bCZ ⟨z.2, hy⟩ (u • d.2) :=
    Subtype.ext ((G.jN.wA j).dCm
      (x := ⟨z.2, hy⟩) (v := u • d.2) hyu).symm
  exact (hV u).trans (hmark.trans
    (congrArg (fun q => (G.jN.cylinder j).tol9 ((lift (f (c, 0))).1, q)) hshift))
theorem vFw (V : aoo G p R)
    (z d : ℝ × Qa ℝ (Fin n))
    (u7 : ∀ u ∈ V.afZ, z + u • d ∈ D.parameters)
    (hV : ∀ u, V.wJ 0 u = D.family (0, z + u • d))
    (hleft : ∀ r ∈ U, f (0, r) = x) : axO V 0 = 0 := by
  have nT (u : ℝ) (hu : u ∈ V.afZ) : V.wJ 0 u = x :=
    (hV u).trans ((D.initial _ (u7 u hu)).trans
      (hleft _ (D.gz7 _ (u7 u hu))))
  have h0 : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  apply fif V
  intro u hu
  exact (nT u hu).trans (nT 0 h0).symm
end cbk
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  [T3Space C] [Qn C] [SecondCountableTopology C]
  [Qi C] [Ql C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include v8
theorem vJW
    (A : apa F t₀.val iE c₀) (W : Qc (𝓡 n) c₀)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hmin : aEx F t₀.val 0 τ (A.path W τ hτ hmax)) :
    ∃ y : G.Point, ∃ p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y,
      ajV p ∧
      ∃ hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9,
        EqOn (D.bqN 0 τ _ y p hc).curve (A.gamma W) (Icc 0 τ) := by
  let q := A.path W τ hτ hmax
  let t : (G.oZ.interval K).Point := ⟨t₀.val - τ, q.agF τ ⟨hτ.le, le_rfl⟩⟩
  let y := e.tol9 (t, q.curve τ)
  have hx : e.tol9 (t₀, c₀) ∈ range e.tol9 := mem_range_self _
  have hy : y ∈ range e.tol9 := mem_range_self _
  obtain ⟨p, hc, hpq⟩ := lxP D hx hy
    (by simpa only [sub_zero] using e.asE (t₀, c₀)) (e.asE (t, q.curve τ)) q
    (by rw [D.cIc, A.aFA, A.bfQ])
    (D.cIc t (q.curve τ)).symm
  refine ⟨y, p, (gAH D v8 hmax.le hx p hc).mpr
    (M10.eQ0 hmin hpq.symm), hc, ?_⟩
  simpa only [q, A.aFA] using hpq
theorem vJX
    {τ : ℝ} {y : G.Point} (A : apa F t₀.val iE c₀)
    (W : Qc (𝓡 n) c₀) (huniq : A.dCG W τ)
    (p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y)
    (hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9)
    (aak : EqOn (D.bqN 0 τ _ y p hc).curve (A.gamma W) (Icc 0 τ))
    (q : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y)
    (hq : ajV q) : EqOn q.curve p.curve (Icc 0 τ) := by
  obtain ⟨hτ, hmax, _, hunique⟩ := huniq
  have hx : e.tol9 (t₀, c₀) ∈ range e.tol9 := mem_range_self _
  let hqc := D.eOW 0 τ _ y hmax.le hx q
  have aKC := (gAH D v8 hmax.le hx q hqc).mp hq
  have ijU : (D.bqN 0 τ _ y q hqc).curve 0 = c₀ :=
    (D.esP 0 τ _ y q hqc).trans (D.cIc t₀ c₀)
  have eLv : (D.bqN 0 τ _ y q hqc).curve τ = A.gamma W τ :=
    (D.dRb 0 τ _ y q hqc).trans
      ((D.dRb 0 τ _ y p hc).symm.trans (aak ⟨hτ.le, le_rfl⟩))
  have ih9 := hunique (D.bqN 0 τ _ y q hqc) ijU eLv aKC
  intro s hs
  apply o2b D (hqc s hs) (hc s hs)
    ((q.ay6 s hs).trans (p.ay6 s hs).symm)
  exact (D.fgp 0 τ _ y q hqc s hs).trans
    ((ih9 hs).trans ((aak hs).symm.trans (D.fgp 0 τ _ y p hc s hs).symm))
theorem o14
    (bPC : d8V G)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : apa F t₀.val iE c₀) (W : Qc (𝓡 n) c₀)
    {τ : ℝ} (huniq : A.dCG W τ) :
    caV G t₀.val τ (e.tol9 (t₀, c₀)) E
        (g.abS t₀ c₀ W) ∧
      E.gamma (g.abS t₀ c₀ W) (Real.sqrt τ) ∈ range e.tol9 ∧
      D.point_map (E.gamma (g.abS t₀ c₀ W) (Real.sqrt τ)) = A.gamma W τ := by
  obtain ⟨hτ, hmax, hmin, hunique⟩ := huniq
  obtain ⟨y, p, hp, hc, aak⟩ :=
    vJW t₀ c₀ D v8 A W hτ hmax hmin
  obtain ⟨hdom, heq⟩ := o2a t₀ c₀ D
    bPC E A W p hp hmax hc aak
  have hy : y = E.gamma (g.abS t₀ c₀ W) (Real.sqrt τ) :=
    p.aQy.symm.trans (heq ⟨hτ.le, le_rfl⟩)
  have w7 : y ∈ range e.tol9 := by
    simpa only [p.aQy] using hc τ ⟨hτ.le, le_rfl⟩
  have hpoint : D.point_map y = A.gamma W τ :=
    (D.dRb 0 τ _ y p hc).symm.trans (aak ⟨hτ.le, le_rfl⟩)
  cases hy
  refine ⟨⟨hdom, p, heq, hp, ?_⟩, w7, hpoint⟩
  exact vJX t₀ c₀ D v8 A W
    ⟨hτ, hmax, hmin, hunique⟩ p hc aak
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
  (α β : ℝ → G.Point)
theorem vIy {A B c r d : ℝ} (hr : 0 < r) (θ : ℝ → ℝ)
    (hα : ∀ s ∈ Icc A c, G.e9.rW (α s) = θ s)
    (hβ : ∀ s ∈ Icc (c - r) B, G.e9.rW (β s) = θ s)
    (eQA : ∀ s ∈ Icc (c - r) c,
      (G.jN.cylinder b).tol9 (lift (β s)) = β s)
    {s : ℝ} (hs : s ∈ Icc A B) :
    G.e9.rW (cmF b lift α β c r d s) = θ s := by
  by_cases hl : s < c - r
  · rw [cmF, if_pos hl]
    exact hα s ⟨hs.1, by linarith⟩
  have hleft : c - r ≤ s := le_of_not_gt hl
  by_cases hh : c ≤ s
  · rw [cmF, if_neg hl, if_pos hh]
    exact hβ s ⟨hleft, hs.2⟩
  have hsc : s < c := lt_of_not_ge hh
  rw [ijP b lift α β ⟨hleft, hsc⟩,
    vIF b lift α β _ _ _ (eQA s ⟨hleft, hsc.le⟩)]
  exact hβ s ⟨hleft, hs.2⟩
theorem vIx {A B c r d : ℝ} (hr : 0 < r)
    (hA : A < c - r) (hB : c < B)
    (hα : Qh α (Icc A c)) (hβ : Qh β (Icc (c - r) B))
    (hreg : Qh (cmF b lift α β c r d) (Ioo A B)) :
    Qh (cmF b lift α β c r d) (Icc A B) := by
  intro s hs
  rcases hs.1.eq_or_lt with heq | hAs
  · subst s
    have hAc : A < c := by linarith
    have iJ : Icc A c ∈ 𝓝[Icc A B] A := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hAc)] with t ht htc
      exact ⟨ht.1, htc.le⟩
    have hcont := (hα A ⟨le_rfl, hAc.le⟩).mono_of_mem_nhdsWithin iJ
    have hEq : cmF b lift α β c r d =ᶠ[𝓝 A] α := by
      filter_upwards [gt_mem_nhds hA] with t ht
      simp only [cmF, if_pos ht]
    exact hcont.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
  rcases hs.2.eq_or_lt with heq | hsB
  · subst s
    have hBc : c - r < B := by linarith
    have iJ : Icc (c - r) B ∈ 𝓝[Icc A B] B := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hBc)] with t ht htc
      exact ⟨htc.le, ht.2⟩
    have hcont := (hβ B ⟨hBc.le, le_rfl⟩).mono_of_mem_nhdsWithin iJ
    have hEq : cmF b lift α β c r d =ᶠ[𝓝 B] β := by
      filter_upwards [lt_mem_nhds hB] with t ht
      have hn : ¬t < c - r := by linarith
      simp only [cmF, if_neg hn, if_pos ht.le]
    exact hcont.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
  exact (hreg.continuousAt (isOpen_Ioo.mem_nhds ⟨hAs, hsB⟩)).continuousWithinAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vCX
    (j5 : aaM.{u} n) (V : aoo G p R)
    {s v : ℝ} (hs : s ∈ nU τ₁ τ₂) (hv : v ∈ V.afZ)
    (E : ahK G (fun u => V.wJ s u) V.afZ
      (b6d V s)) :
    HasDerivAt (fun u => aME V (s, u))
      (2 * s ^ 2 * aKR G (V.wJ s v)
          (cmw V s v).val +
        G.e9.q8.inner (V.wJ s v)
          (b6d V s v)
          (as7 G (fun u => V.wJ s u)
            V.afZ (b6d V s) E v)) v := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hγ := ((lui V hs v hv).contMDiffAt
    (hP.mem_nhds hv)).mdifferentiableAt (by simp)
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hR := (H.bdO.mdifferentiable (by simp) (V.wJ s v)).hasMFDerivAt
  have hscalar := (hR.comp v hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun u => afA G.wC (V.wJ s u))
    (aKR G (V.wJ s v)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => V.wJ s u) v 1)) v
    at hscalar
  rw [← fh5 V hs hv] at hscalar
  have d7 := iiA E E hv
    (hP.uniqueDiffOn v hv) hγ.mdifferentiableWithinAt
  have lB : (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
      (V.wJ s v)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (fun u => V.wJ s u)
        V.afZ v (1 : ℝ))) = 0 := by
    simpa only [mfderivWithin_of_mem_nhds (hP.mem_nhds hv)] using
      oYq V hs hv
  rw [lB, mul_zero, zero_mul, sub_zero,
    G.e9.q8.symm (V.wJ s v)
      (as7 G (fun u => V.wJ s u)
        V.afZ (b6d V s) E v)] at d7
  have h := (hscalar.const_mul (2 * s ^ 2)).add
    ((d7.hasDerivAt (hP.mem_nhds hv)).const_mul (1 / 2 : ℝ))
  convert! h using 1
  ring
private theorem gAb {q r : G.Point} (h : q = r)
    {a b : G.Horizontal q} {c d : G.Horizontal r} (ha : HEq a c) (hb : HEq b d) :
    G.e9.q8.inner q a b = G.e9.q8.inner r c d := by
  cases h
  cases ha
  cases hb
  rfl
private theorem lvH {q r : G.Point} (h : q = r)
    {a : G.Horizontal q} {b : G.Horizontal r} (ha : HEq a b) :
    aKR G q a.val = aKR G r b.val := by
  cases h
  cases ha
  rfl
private theorem gAa {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : HEq (h.symm ▸ v : G.Horizontal r) v := by
  cases h
  rfl
theorem vCV
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    HasDerivAt (fun u => aME V (s, u))
      (2 * s ^ 2 * aKR G (R.curve s) (axO V s).val +
        G.e9.q8.inner (R.curve s) (R.zP s)
          (as7 G R.curve (nU τ₁ τ₂)
            (axO V) D.aD9 s)) 0 := by
  have hsC : s ∈ nU τ₁ τ₂ := Ioo_subset_Icc_self hs
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  obtain ⟨E⟩ := vCy V hsC
  have h := vCX j5 V hsC hzero E
  have hY : HEq (cmw V s 0) (axO V s) :=
    (gAa (V.a0M s) _).symm
  have hA : HEq (b6d V s 0) (R.zP s) := by
    rw [oYr V hsC]
    exact gAa (V.a0M s).symm _
  have hD := (vCA v8 V D hs E).symm
  rw [lvH (V.a0M s) hY,
    gAb (V.a0M s) hA hD] at h
  exact h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
private noncomputable def vAk (s : ℝ) :
    Qa ℝ (Fin n) ≃ G.Horizontal (R.curve s) :=
  (VectorBundle.continuousLinearEquivAt ℝ (Qa ℝ (Fin n))
    G.Horizontal (R.curve s)).symm.toEquiv
theorem vAl
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P₀ : G.Horizontal (R.curve (Real.sqrt τ₁))) :
    ∃ P : ∀ s, G.Horizontal (R.curve s),
      bFV R (Real.sqrt τ₁) (Real.sqrt τ₂) P ∧
        P (Real.sqrt τ₁) = P₀ := by
  classical
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨m, t, b, l, r, β, hm, ht, hta, htb, hp⟩ := luO R
  let W := fun i => Classical.choice (cmy (b i) v8)
  apply oYF (bFV R)
    (vAm R) (vAk R)
    (Real.sqrt_lt_sqrt p.akW p.ad4) hm t l r ht hta htb ?_ ?_ ?_ P₀
  · intro i
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact ⟨hal, hlr, hrb, hlt, htr, iJ⟩
  · intro i s hs P₀
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact vAn R (b i) v8 (W i) jo (β i s).2
      hlr (Icc_subset_Icc hal hrb) hβ hrec lB hs P₀
  · intro i c d hlc hcd hdr P Q hP hQ s hs oC
    exact vAo j5 hP hQ hs oC
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem vCu
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : ContMDiff (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ r ∈ Icc a c, (G.jN.cylinder b).tol9 (β r) = R.curve r)
    (lB : ∀ r ∈ Icc a c, (β r).1.val = T - r ^ 2)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    {s : ℝ} (hs : s ∈ Ioo a c)
    (atM : ∀ Z : G.Horizontal (R.curve s), aCy G R E s Z = 0) :
    let q := fun r => (β r).2.val
    HasDerivAt (fun r => (q r, deriv q r))
      (Proofs.M09.aWu
        (M08.ac9 W.flow T x₀) (cA4 W.flow T x₀)
        (s, (q s, deriv q s))) s := by
  let q := fun r => (β r).2.val
  have hsC : s ∈ Icc a c := ⟨hs.1.le, hs.2.le⟩
  have iJ : Icc a c ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have htime (r : ℝ) (hr : r ∈ Icc a c) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  have htarget : q s ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ (β s).2 = q s := by
      rw [extChartAt_coe]
      rfl
    rw [← hval]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have hacc := vBc W.flow T x₀ jo htime hsC iJ
    q htarget (fun w => by
      let Z := eQL b hrec (fun _ => w) s
      have hres := lu0 R b v8 hscalar W jo x₀
        hac hsub hβ hrec lB E hsC w
        (fig b hrec (fun _ => w) hsC)
      exact hres.symm.trans (atM Z))
  have hq : ContDiffOn ℝ ∞ q (Icc a c) := dou b hβ
  have hqd := ((hq.contDiffAt iJ).differentiableAt (by simp)).hasDerivAt
  have jqW := ((((hq.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo
    (m := ∞) (by simp)).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
  rw [hacc] at jqW
  exact hqd.prodMk jqW
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
private theorem vAW
    {z z' : (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hz : z = z') {v w : Qa ℝ (Fin n)}
    (hv : HEq ((G.jN.metric b).abS z.1 z.2 v)
      ((G.jN.metric b).abS z'.1 z'.2 w)) : v = w := by
  cases hz
  exact ((G.jN.metric b).abS z.1 z.2).injective (eq_of_heq hv)
theorem vAX
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {T τ₁ τ₂ σ₁ σ₂ : ℝ} {x₁ y₁ x₂ y₂ : G.Point}
    {p₁ : zH G T τ₁ τ₂ x₁ y₁} {p₂ : zH G T σ₁ σ₂ x₂ y₂}
    (R₁ : agU G p₁) (R₂ : agU G p₂)
    {a c s₀ : ℝ} (hac : a < c)
    (hsub₁ : Icc a c ⊆ nU τ₁ τ₂)
    (cmA : Icc a c ⊆ nU σ₁ σ₂)
    {β₁ β₂ : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ₁ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β₁ (Icc a c))
    (hβ₂ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β₂ (Icc a c))
    (jFq : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β₁ s) = R₁.curve s)
    (jFr : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β₂ s) = R₂.curve s)
    (lu7 : ∀ s ∈ Icc a c, (β₁ s).1.val = T - s ^ 2)
    (oYZ : ∀ s ∈ Icc a c, (β₂ s).1.val = T - s ^ 2)
    (E₁ : ahK G R₁.curve (nU τ₁ τ₂)
      R₁.zP)
    (E₂ : ahK G R₂.curve (nU σ₁ σ₂)
      R₂.zP)
    (iiF : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₁.curve s),
      aCy G R₁ E₁ s Z = 0)
    (iiG : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₂.curve s),
      aCy G R₂ E₂ s Z = 0)
    (hs₀ : s₀ ∈ Icc a c) (heq : R₁.curve s₀ = R₂.curve s₀)
    (abx : HEq (R₁.zP s₀) (R₂.zP s₀)) :
    EqOn R₁.curve R₂.curve (Icc a c) := by
  let q₁ := fun s => (β₁ s).2.val
  let q₂ := fun s => (β₂ s).2.val
  let B := M08.ac9 W.flow T x₀
  let P₁ := fun s => M08.aPc (B (s, q₁ s)) (derivWithin q₁ (Icc a c) s)
  let P₂ := fun s => M08.aPc (B (s, q₂ s)) (derivWithin q₂ (Icc a c) s)
  have hbase : β₁ s₀ = β₂ s₀ := (G.jN.cylinder b).embedding.injective
    ((jFq s₀ hs₀).trans (heq.trans (jFr s₀ hs₀).symm))
  have hq₀ : q₁ s₀ = q₂ s₀ := congrArg (fun z => z.2.val) hbase
  have hv₁ := fii b R₁ hsub₁ hβ₁ jFq hs₀
    (uniqueDiffOn_Icc hac s₀ hs₀)
  have hv₂ := fii b R₂ cmA hβ₂ jFr hs₀
    (uniqueDiffOn_Icc hac s₀ hs₀)
  have hv₀ : derivWithin q₁ (Icc a c) s₀ = derivWithin q₂ (Icc a c) s₀ :=
    vAW b hbase (hv₁.symm.trans (abx.trans hv₂))
  have hP₀ : P₁ s₀ = P₂ s₀ := by dsimp only [P₁, P₂]; rw [hq₀, hv₀]
  have iiH := jFm R₁ b v8 hscalar W jo x₀ hac hsub₁
    hβ₁ jFq lu7 E₁ iiF
  have vAY := jFm R₂ b v8 hscalar W jo x₀ hac cmA
    hβ₂ jFr oYZ E₂ iiG
  have htime (s : ℝ) (hs : s ∈ Icc a c) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lu7 s hs]
    exact (β₁ s).1.property
  have hsrc (s : ℝ) (_hs : s ∈ Icc a c) : q₁ s ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ (β₁ s).2 = q₁ s := by rw [extChartAt_coe]; rfl
    rw [← hval]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have aQt := oY0 W.flow jo T x₀ hac htime hsrc
    iiH vAY hs₀ (Prod.ext hq₀ hP₀)
  intro s hs
  have hqs : q₁ s = q₂ s := congrArg Prod.fst (aQt hs)
  have hβs : β₁ s = β₂ s := Prod.ext
    (Subtype.ext ((lu7 s hs).trans (oYZ s hs).symm)) (Subtype.ext hqs)
  exact (jFq s hs).symm.trans ((congrArg (G.jN.cylinder b).tol9 hβs).trans
    (jFr s hs))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
theorem vAi {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hη : Qm ℝ ∞ η (nU τ₁ τ₂))
    {P : Set ℝ} (hP : P ⊆ V.afZ) {z : ℝ × ℝ}
    (hz : z ∈ nU τ₁ τ₂ ×ˢ P)
    (hsrc : V.wJ z.1 z.2 ∈ U)
    (hshift : (lift (V.wJ z.1 z.2)).2.val + (c * z.2) • η z.1 ∈
      G.jN.wA b) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (dR5 V b lift η c) (nU τ₁ τ₂ ×ˢ P) z := by
  have hV := (V.azM.mono
    (fun _ hw => V.aA2 ⟨hw.1, hP hw.2⟩)) z hz
  have hL := ((hlift _ hsrc).contMDiffAt (hU.mem_nhds hsrc)).comp_contMDiffWithinAt z hV
  have hη' : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun w : ℝ × ℝ => η w.1)
      (nU τ₁ τ₂ ×ˢ P) z :=
    (hη z.1 hz.1).contMDiffWithinAt.comp z contMDiffWithinAt_fst
      (fun w (hw : w ∈ nU τ₁ τ₂ ×ˢ P) => hw.1)
  have hv : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun w : ℝ × ℝ => (c * w.2) • η w.1)
      (nU τ₁ τ₂ ×ˢ P) z :=
    (contMDiffWithinAt_const.mul contMDiffWithinAt_snd).smul hη'
  have hS := (((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).comp_contMDiffWithinAt
      z (hL.snd.prodMk hv)
  exact (G.jN.cylinder b).smooth.contMDiffAt.comp_contMDiffWithinAt z
    (hL.fst.prodMk hS)
theorem vz4 {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qm ℝ ∞ η (nU τ₁ τ₂))
    {P : Set ℝ} (hP : P ⊆ V.afZ)
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, ∀ v ∈ P,
      V.wJ s v ∈ U)
    (hshift : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, ∀ v ∈ P,
      (lift (V.wJ s v)).2.val + (c * v) • η s ∈ G.jN.wA b) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (bPy V b lift η c) (nU τ₁ τ₂ ×ˢ P) := by
  have hbase := V.azM.mono
    (show nU τ₁ τ₂ ×ˢ P ⊆ V.awH from
      fun _ hz => V.aA2 ⟨hz.1, hP hz.2⟩)
  intro z hz
  by_cases hs : z.1 ∈ tsupport η
  · have hmem := hsrc z.1 ⟨hz.1, hs⟩ z.2 hz.2
    have heq : bPy V b lift η c
        =ᶠ[𝓝[nU τ₁ τ₂ ×ˢ P] z] dR5 V b lift η c := by
      filter_upwards [(hbase z hz).continuousWithinAt.preimage_mem_nhdsWithin
        (hU.mem_nhds hmem)] with w hw
      exact fQc V b lift η c (hright _ hw)
    exact (vAi V b lift η c hU hlift hη hP hz hmem
      (hshift _ ⟨hz.1, hs⟩ _ hz.2)).congr_of_eventuallyEq heq
        (fQc V b lift η c (hright _ hmem))
  · have heq : bPy V b lift η c =ᶠ[𝓝 z]
        fun w => V.wJ w.1 w.2 := by
      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds
        hs] with w hw
      exact dR3 V b lift η c hw
    exact (hbase z hz).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
theorem vz5 {P : Set ℝ} (hP : P ⊆ V.afZ)
    (hrec : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, ∀ v ∈ P,
      (G.jN.cylinder b).tol9 (lift (V.wJ s v)) = V.wJ s v)
    {s v : ℝ} (hs : s ∈ nU τ₁ τ₂) (hv : v ∈ P) :
    G.e9.rW (bPy V b lift η c (s, v)) = T - s ^ 2 := by
  by_cases ht : s ∈ tsupport η
  · rw [fQc V b lift η c (hrec s ⟨hs, ht⟩ v hv)]
    have lB := ((G.jN.cylinder b).asE (lift (V.wJ s v))).symm.trans
      (congrArg G.e9.rW (hrec s ⟨hs, ht⟩ v hv))
    simp only [dR5, (G.jN.cylinder b).asE, lB,
      eQF V hs (hP hv)]
  · rw [dR3 V b lift η c ht,
      eQF V hs (hP hv)]
theorem vz6
    (hrec : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η,
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    bPy V b lift η c (s, 0) = R.curve s := by
  by_cases ht : s ∈ tsupport η
  · have h := hrec s ⟨hs, ht⟩
    have vAj : (G.jN.cylinder b).tol9 (lift (V.wJ s 0)) =
        V.wJ s 0 := by rwa [V.a0M]
    rw [fQc V b lift η c vAj]
    simp only [dR5, mul_zero, zero_smul, TopologicalSpace.Opens.cIL,
      Prod.mk.eta, V.a0M, h]
  · rw [dR3 V b lift η c ht, V.a0M]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
theorem oYu {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hη : ContDiff ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ V.radius ∧ ∀ s ∈ tsupport η, ∀ v ∈ Ioo (-r) r,
      V.wJ s v ∈ U ∧
        (lift (V.wJ s v)).2.val + (c * v) • η s ∈ G.jN.wA b := by
  let α : ℝ × ℝ → G.Point := fun z => V.wJ z.1 z.2
  let A := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ×ˢ V.afZ
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hA : IsOpen A := isOpen_Ioo.prod hP
  have hα : Qh α A := V.azM.continuousOn.mono
    (fun _ hz => V.aA2 ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  let J := A ∩ α ⁻¹' U
  have hJ : IsOpen J := hα.isOpen_inter_preimage hA hU
  have hL : Qh (lift ∘ α) J :=
    hlift.continuousOn.comp (hα.mono inter_subset_left) (fun _ hz => hz.2)
  let shift := fun z : ℝ × ℝ => (lift (α z)).2.val + (c * z.2) • η z.1
  have hshift : Qh shift J :=
    (continuous_subtype_val.comp_continuousOn hL.snd).add
      ((continuousOn_const.mul continuousOn_snd).smul
        (hη.continuous.comp continuous_fst).continuousOn)
  let Ω := J ∩ shift ⁻¹' (G.jN.wA b : Set (Qa ℝ (Fin n)))
  have hΩ : IsOpen Ω := hshift.isOpen_inter_preimage hJ (G.jN.wA b).isOpen
  have hK : Qj (tsupport η) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport η) (hsupport.trans Ioo_subset_Icc_self)
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have a0F : tsupport η ×ˢ {(0 : ℝ)} ⊆ Ω := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    subst v
    refine ⟨⟨⟨hsupport hs, hzero⟩, ?_⟩, ?_⟩
    · change V.wJ s 0 ∈ U
      rw [V.a0M]
      exact hsrc s hs
    · change (lift (V.wJ s 0)).2.val + (c * 0) • η s ∈ G.jN.wA b
      simpa only [mul_zero, zero_smul, add_zero] using (lift (V.wJ s 0)).2.property
  obtain ⟨r, hr, hrv, hKr⟩ := M08.gzP hK hΩ a0F V.radius_pos
  refine ⟨r, hr, hrv, ?_⟩
  intro s hs v hv
  have h := hKr (show (s, v) ∈ tsupport η ×ˢ Ioo (-r) r from ⟨hs, hv⟩)
  exact ⟨h.1.2, h.2⟩
theorem vzW (j5 : aaM.{u} n)
    (hfix : b1C V) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : ContDiff ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) :
    ∃ W : aoo G p R, b1C W ∧
      ∀ s v, W.wJ s v = bPy V b lift η c (s, v) := by
  obtain ⟨r, hr, hrv, hshift⟩ := oYu V b lift η c hU hlift hη
    hsupport hsrc
  have u7 : Ioo (-r) r ⊆ V.afZ := by
    rw [V.afZ_eq]
    exact Ioo_subset_Ioo (neg_le_neg hrv) hrv
  have hH := vzX V b lift η c hU hlift hright hη
    hsupport u7 (fun s hs v hv => (hshift s hs v hv).1)
    (fun s hs v hv => (hshift s hs v hv).2)
  have lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (bPy V b lift η c (s, v)) = T - s ^ 2 :=
    fun s hs v hv => vzY V b lift η c u7
      (fun t ht u hu => hright _ (hshift t ht u hu).1) hs hv
  have hzero := vzZ V b lift η c
    (fun s hs => hright _ (hsrc s hs))
  refine ⟨gzQ j5 R (bPy V b lift η c) r hr hH lB hzero,
    ?_, fun _ _ => rfl⟩
  apply oYv
  · intro v hv
    have hs : Real.sqrt τ₁ ∉ tsupport η := fun hs => lt_irrefl _ (hsupport hs).1
    rw [dR3 V b lift η c hs,
      V.azL _ ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩ v (u7 hv),
      Real.sq_sqrt p.akW]
    exact V.dbI.mp hfix.1 v (u7 hv)
  · intro v hv
    have hs : Real.sqrt τ₂ ∉ tsupport η := fun hs => lt_irrefl _ (hsupport hs).2
    rw [dR3 V b lift η c hs,
      V.azL _ ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩ v (u7 hv),
      Real.sq_sqrt (p.akW.trans p.ad4.le)]
    exact V.fia.mp hfix.2 v (u7 hv)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem vBi (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    {Y P DP Z : ∀ s, G.Horizontal (R.curve s)}
    (hY : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Y s)) (Icc a c))
    (hP : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (P s)) (Icc a c))
    (hDP : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (DP s)) (Icc a c))
    (hZ : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Z s)) (Icc a c)) :
    Qm ℝ ∞ (fun s => dCq R s (Y s) (P s) (DP s) (Z s))
      (Icc a c) := by
  obtain ⟨f, hf, hfY⟩ := dR8 b hβ hrec Y hY
  obtain ⟨g, hg, hgP⟩ := dR8 b hβ hrec P hP
  obtain ⟨d, hd, vBj⟩ := dR8 b hβ hrec DP hDP
  obtain ⟨w, hw, hwZ⟩ := dR8 b hβ hrec Z hZ
  let C := Icc a c
  let q := fun s => (β s).2.val
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc hac
  have hq : Qm ℝ ∞ q C := dou b hβ
  have htime (s : ℝ) (hs : s ∈ C) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  have hpoint := contDiffOn_id.prodMk hq
  have hmap : MapsTo (fun s => (s, q s)) C (C ×ˢ (extChartAt (𝓡 n) x₀).target) := by
    intro s hs
    refine ⟨hs, ?_⟩
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  have hA := hq.derivWithin hC (m := ∞) (by simp)
  have hG := (M08.btE W.flow T x₀ htime).comp hpoint hmap
  have hV := (M08.jFx W.flow jo T x₀ hC htime).comp
    (hpoint.prodMk hA) (fun s hs => ⟨hmap hs, mem_univ _⟩)
  have hH := (M08.dOY hC (isOpen_extChartAt_target (I := 𝓡 n) x₀)
    (M08.ac9 W.flow T x₀)
    (M08.btE W.flow T x₀ htime)).comp hpoint hmap
  apply ((((hG.clm_apply hd).clm_apply hw).sub ((hV.clm_apply hf).clm_apply hw)).add
    ((hH.clm_apply hg).clm_apply hw)).congr
  intro s hs
  exact jFy R b v8 hscalar W jo x₀ hac hsub
    hβ hrec lB hs (f s) (g s) (d s) (w s) (hfY s hs) (hgP s hs) (vBj s hs) (hwZ s hs)
theorem vBk
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {Y P DP Z : ∀ s, G.Horizontal (R.curve s)}
    (hY : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Y s))
        (nU τ₁ τ₂))
    (hP : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (P s))
        (nU τ₁ τ₂))
    (hDP : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (DP s))
        (nU τ₁ τ₂))
    (hZ : Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Z s))
        (nU τ₁ τ₂)) :
    Qm ℝ ∞ (fun s => dCq R s (Y s) (P s) (DP s) (Z s))
      (nU τ₁ τ₂) := by
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  intro s hs
  obtain ⟨b, N, β, hN, hsN, hβ, hrec, lB⟩ := gz3 R hs
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨l, r, hal, hlr, hrb, hls, hsr, cZx, iJ⟩ :=
    M08.eue hab hs.1 le_rfl hs.2 hN
      (by simpa only [Icc_self, singleton_subset_iff] using hsN)
  have hsub : Icc l r ⊆ nU τ₁ τ₂ := Icc_subset_Icc hal hrb
  have hsub' : Icc l r ⊆ nU τ₁ τ₂ ∩ N :=
    fun _ hv => ⟨hsub hv, cZx hv⟩
  obtain ⟨W⟩ := cmy b v8
  have hlocal := vBi R b v8 hscalar W jo
    (β s).2 hlr hsub (hβ.mono hsub') (fun v hv => hrec v (hsub' hv))
    (fun v hv => lB v (hsub' hv)) (hY.mono hsub) (hP.mono hsub) (hDP.mono hsub)
    (hZ.mono hsub)
  exact (hlocal s ⟨hls, hsr⟩).mono_of_mem_nhdsWithin (iJ s ⟨le_rfl, le_rfl⟩)
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (p : M)
  {E : Type*} [Qg E] [Qk ℝ E]
theorem vDw
    (jo : kD.{u}) {C : Set ℝ} (hC : UniqueDiffOn ℝ C)
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {U : Set E} (hU : IsOpen U)
    (f : ℝ × E → EuclideanSpace ℝ (Fin n))
    (hf : ContDiffOn ℝ ∞ f (C ×ˢ U))
    (hmap : ∀ r ∈ C, ∀ y ∈ U, f (r, y) ∈ (extChartAt (𝓡 n) p).target)
    {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s) {x : E} (hx : x ∈ U) (v : E)
    (azn : ∀ y ∈ U, HasDerivAt
      (fun r => (f (r, y), deriv (fun t => f (t, y)) r))
      (Proofs.M09.aWu
        (M08.ac9 F T p) (cA4 F T p)
        (s, (f (s, y), deriv (fun t => f (t, y)) s))) s)
    (W : EuclideanSpace ℝ (Fin n)) :
    let q : ℝ → EuclideanSpace ℝ (Fin n) := fun r => f (r, x)
    let Y : ℝ → EuclideanSpace ℝ (Fin n) := fun r => fderiv ℝ (fun y => f (r, y)) x v
    let A := derivWithin q C
    let d := fun r => derivWithin Y C r +
      M08.aEa F T p C (r, q r) (A r) (Y r)
    M08.ac9 F T p (s, q s)
        (derivWithin d C s + M08.aEa F T p C (s, q s) (A s) (d s)) W -
      M08.cgI F T p C (s, q s) (A s) (Y s) W +
      M08.aYK C (extChartAt (𝓡 n) p).target
        (M08.ac9 F T p) (s, q s) (d s) W = 0 := by
  let B := Proofs.M09.aWu
    (M08.ac9 F T p) (cA4 F T p)
  let q : ℝ → EuclideanSpace ℝ (Fin n) := fun r => f (r, x)
  let Y : ℝ → EuclideanSpace ℝ (Fin n) := fun r => fderiv ℝ (fun y => f (r, y)) x v
  let Ω := interior C ×ˢ (extChartAt (𝓡 n) p).target
  have hΩ : IsOpen Ω := isOpen_interior.prod (isOpen_extChartAt_target (I := 𝓡 n) p)
  have hsub : Ω ⊆ C ×ˢ (extChartAt (𝓡 n) p).target :=
    prod_mono interior_subset Subset.rfl
  have hB : ContDiffAt ℝ ∞ B (s, (q s, deriv q s)) :=
    (Proofs.M09.euj
      (M08.ac9 F T p) (cA4 F T p) Ω hΩ
      ((M08.btE F T p htime).mono hsub)
      ((jFp F T p jo htime).mono hsub)
      (fun _ hz => jFs F T p hz.2)).contDiffAt
        ((hΩ.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds
          ⟨mem_interior_iff_mem_nhds.mpr iJ, hmap s hs x hx⟩)
  have aj7 := vDx isOpen_interior hU f
    (hf.mono (prod_mono interior_subset Subset.rfl)) B
    (mem_interior_iff_mem_nhds.mpr iJ) hx v
    (hB.differentiableAt (by simp)) azn
  have zW : deriv (deriv q) s = (B (s, (q s, deriv q s))).2 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, ContinuousLinearMap.coe_snd'] using
      ((azn x hx).hasFDerivAt.snd).hasDerivAt.deriv
  have hq : ContDiffOn ℝ ∞ q C := hf.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, hx⟩)
  have hY : ContDiffOn ℝ ∞ Y C := vDy hC hU f hf hx v
  exact vDz F T p jo hC htime q Y hq hY
    (fun r hr => hmap r hr x hx) hs iJ zW aj7 W
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (b : G.jN.index)
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
    (afA G.wC))
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (jo : kD.{0}) (x₀ : G.jN.wA b)
  {a c : ℝ}
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
  (hβ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
  (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
  (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
include v8 hscalar W jo x₀ hβ hrec lB
theorem bC1.oZ1
    {z : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (hz : bC1 R a c z)
    (f g : ℝ → Qa ℝ (Fin n))
    (hf : Qm ℝ ∞ f (Icc a c)) (hg : Qm ℝ ∞ g (Icc a c))
    (hY : ∀ s ∈ Icc a c,
      HEq (z s).1 ((G.jN.metric b).abS (β s).1 (β s).2 (f s)))
    (hP : ∀ s ∈ Icc a c,
      HEq (z s).2 ((G.jN.metric b).abS (β s).1 (β s).2 (g s))) :
    ∀ s ∈ Icc a c, Qq (fun r => (f r, g r))
      (ii5 W.flow T x₀ (Icc a c)
        (fun r => (β r).2.val) s (f s, g s)) (Icc a c) s := by
  obtain ⟨EY, EP, fO, kJ⟩ := hz.equations
  intro s hs
  let C := Icc a c
  let q := fun r => (β r).2.val
  let A := derivWithin q C s
  let j : Qa ℝ (Fin n) ≃L[ℝ]
      G.Horizontal ((G.jN.cylinder b).tol9 (β s)) :=
    (G.jN.metric b).abS (β s).1 (β s).2
  have hDY := dR7 b v8 W T x₀ hβ hrec
    lB EY f hY hs (uniqueDiffOn_Icc hz.ordered s hs)
  rw [fO s hs] at hDY
  have hdf : derivWithin f C s =
      g s - M08.aEa W.flow T x₀ C (s, q s) A (f s) := by
    apply eq_sub_iff_add_eq.mpr
    exact j.injective (eq_of_heq (hDY.symm.trans (hP s hs)))
  have hDP := dR7 b v8 W T x₀ hβ hrec
    lB EP g hP hs (uniqueDiffOn_Icc hz.ordered s hs)
  have hdp (w : Qa ℝ (Fin n)) :
      M08.ac9 W.flow T x₀ (s, q s)
        (derivWithin g C s + M08.aEa W.flow T x₀ C (s, q s) A (g s)) w =
      M08.cgI W.flow T x₀ C (s, q s) A (f s) w -
        M08.aYK C (extChartAt (𝓡 n) x₀).target
          (M08.ac9 W.flow T x₀) (s, q s) (g s) w := by
    let Z := eQL b hrec (fun _ => w) s
    have hZ := fig b hrec (fun _ => w) hs
    have hres := kJ s hs Z
    rw [jFy R b v8 hscalar W jo x₀ hz.ordered
      hz.adn hβ hrec lB hs (f s) (g s) _ w (hY s hs) (hP s hs) hDP hZ] at hres
    linarith
  have hmem : q s ∈ (extChartAt (𝓡 n) x₀).target := by
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  have heq := M08.lvP
    (M08.dow W.flow T x₀ (s, q s))
    (M08.ac9 W.flow T x₀ (s, q s))
    (fun v => M08.fQh W.flow T x₀ hmem v)
    (M08.aEa W.flow T x₀ C (s, q s) A)
    (M08.cgI W.flow T x₀ C (s, q s) A)
    (M08.aYK C (extChartAt (𝓡 n) x₀).target
      (M08.ac9 W.flow T x₀) (s, q s))
    (f s) (g s) (derivWithin f C s) (derivWithin g C s) hdf hdp
  have hd := ((hf s hs).differentiableWithinAt (by simp)).hasDerivWithinAt.prodMk
    ((hg s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
  exact heq ▸ hd
theorem lvQ
    {z z' : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (hz : bC1 R a c z) (hz' : bC1 R a c z')
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a c) (oC : z t₀ = z' t₀) :
    ∀ s ∈ Icc a c, z s = z' s := by
  obtain ⟨f, hf, hY⟩ := dR8 b hβ hrec
    (fun s => (z s).1) hz.bWC
  obtain ⟨g, hg, hP⟩ := dR8 b hβ hrec
    (fun s => (z s).2) hz.caB
  obtain ⟨f', hf', hY'⟩ := dR8 b hβ hrec
    (fun s => (z' s).1) hz'.bWC
  obtain ⟨g', hg', hP'⟩ := dR8 b hβ hrec
    (fun s => (z' s).2) hz'.caB
  have htime (s : ℝ) (hs : s ∈ Icc a c) : T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB s hs]
    exact (β s).1.property
  have hmem : MapsTo (fun s => (β s).2.val) (Icc a c) (extChartAt (𝓡 n) x₀).target := by
    intro s hs
    have hsrc : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) x₀).map_source hsrc
  let j₀ := (G.jN.metric b).abS (β t₀).1 (β t₀).2
  have hf₀ : f t₀ = f' t₀ := j₀.injective (eq_of_heq ((hY t₀ ht₀).symm.trans
    ((heq_of_eq (congrArg Prod.fst oC)).trans (hY' t₀ ht₀))))
  have hg₀ : g t₀ = g' t₀ := j₀.injective (eq_of_heq ((hP t₀ ht₀).symm.trans
    ((heq_of_eq (congrArg Prod.snd oC)).trans (hP' t₀ ht₀))))
  have heq := vDq W.flow T x₀ jo hz.ordered htime
    (dou b hβ) hmem ht₀
    (bC1.oZ1 b v8 hscalar W jo x₀ hβ hrec lB
      hz f g hf hg hY hP)
    (bC1.oZ1 b v8 hscalar W jo x₀ hβ hrec lB
      hz' f' g' hf' hg' hY' hP') (Prod.ext hf₀ hg₀)
  intro s hs
  let j : Qa ℝ (Fin n) ≃L[ℝ]
      G.Horizontal ((G.jN.cylinder b).tol9 (β s)) :=
    (G.jN.metric b).abS (β s).1 (β s).2
  exact Prod.ext
    (eq_of_heq ((hY s hs).trans ((heq_of_eq (congrArg j (congrArg Prod.fst (heq hs)))).trans
      (hY' s hs).symm)))
    (eq_of_heq ((hP s hs).trans ((heq_of_eq (congrArg j (congrArg Prod.snd (heq hs)))).trans
      (hP' s hs).symm)))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
private theorem vCG {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : HEq (h.symm ▸ v : G.Horizontal r) v := by
  cases h
  rfl
theorem luA
    (V : aoo G p R) (D : a0L V)
    (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) {S P : Set ℝ}
    (hS : S ⊆ nU τ₁ τ₂) (hP : IsOpen P)
    (hzero : (0 : ℝ) ∈ P) (aFO : P ⊆ V.afZ)
    {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (S ×ˢ P))
    (hrec : ∀ r ∈ S, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    (lB : ∀ r ∈ S, ∀ u ∈ P, (β (r, u)).1.val = T - r ^ 2)
    {s : ℝ} (hs : s ∈ S) :
    HEq (d8Z V D s (hS hs))
      ((G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
        (deriv (deriv (fun v => (β (s, v)).2.val)) 0 +
          M08.aEa W.flow T x₀ S (s, (β (s, 0)).2.val)
            (deriv (fun v => (β (s, v)).2.val) 0)
            (deriv (fun v => (β (s, v)).2.val) 0))) := by
  let γ := fun u => (G.jN.cylinder b).tol9 (β (s, u))
  let Y : ∀ u, G.Horizontal (γ u) := fun u =>
    (G.jN.metric b).abS (β (s, u)).1 (β (s, u)).2
      (deriv (fun v => (β (s, v)).2.val) u)
  let E := bXg (D.c1o s (hS hs)) aFO
  have hγ : EqOn (fun u => V.wJ s u) γ P :=
    fun u hu => (hrec s hs u hu).symm
  have hY : ∀ u ∈ P, HEq (cmw V s u) (Y u) :=
    fun u hu => oZI V b hP hβ hrec hs hu
  let E' := d89 E hγ hY
  have aak := hβ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
    (fun _ hr => ⟨hs, hr⟩)
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  have hc := oZp b v8 W T x₀ htime
    (β := fun u => β (s, u)) E' hzero (hP.uniqueDiffOn 0 hzero)
    ((aak 0 hzero).mdifferentiableWithinAt (by simp)) hs (lB s hs 0 hzero)
  have zF : as7 G γ P Y E' 0 =
      (G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
        (deriv (deriv (fun v => (β (s, v)).2.val)) 0 +
          M08.aEa W.flow T x₀ S (s, (β (s, 0)).2.val)
            (deriv (fun v => (β (s, v)).2.val) 0)
            (deriv (fun v => (β (s, v)).2.val) 0)) := by
    apply ((G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2).symm.injective
    simpa only [Y, ContinuousLinearEquiv.symm_apply_apply,
      derivWithin_of_mem_nhds (hP.mem_nhds hzero)] using hc
  exact (vCG (V.a0M s) _).trans
    ((heq_of_eq (lu9
      (D.c1o s (hS hs)) aFO (hP.mem_nhds hzero))).trans
      ((eQO E hγ hY hzero).trans (heq_of_eq zF)))
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {J : Set ℝ}
  {F : bY n M J} {O : M}
lemma bd4.fTu
    (S : bd4 F O) (ε A t : ℝ) (x : M) :
    HasDerivAt (fun s => ε * Real.exp (A * s) * S.toFun x)
      (A * (ε * Real.exp (A * t) * S.toFun x)) t := by
  simpa only [id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    (((hasDerivAt_id t).const_mul A).exp.const_mul ε).mul_const (S.toFun x)
lemma bd4.phB
    (S : bd4 F O) {ε A t : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (ht : 0 ≤ t) (x : M) :
    ε ≤ ε * Real.exp (A * t) * S.toFun x := by
  have he : 1 ≤ Real.exp (A * t) := Real.one_le_exp (mul_nonneg hA ht)
  calc
    ε ≤ ε * Real.exp (A * t) := by nlinarith
    _ ≤ ε * Real.exp (A * t) * S.toFun x := by
      nlinarith [S.one_le x, mul_nonneg hε (Real.exp_nonneg (A * t))]
lemma bd4.phG
    (S : bd4 F O) {ε C A t : ℝ}
    (hε : 0 < ε) (hA : C + (n : ℝ) * S.bound < A)
    (ht : t ∈ J) (x : M) :
    C * (ε * Real.exp (A * t) * S.toFun x) <
      deriv (fun s => ε * Real.exp (A * s) * S.toFun x) t -
        (F.connection t).laplacian
          (fun y => ε * Real.exp (A * t) * S.toFun y) x := by
  rw [(S.fTu ε A t x).deriv,
    PoincareMT.aO.beZ]
  have hL : 0 ≤ (n : ℝ) * S.bound := mul_nonneg (Nat.cast_nonneg _) S.bound_nonneg
  have o8 : 0 < A - C := by linarith
  have hstrict : C * S.toFun x <
      A * S.toFun x - (F.connection t).laplacian S.toFun x := by
    have hh := mul_le_mul_of_nonneg_left (S.one_le x) o8.le
    linarith [S.wmM ht x]
  have h := mul_lt_mul_of_pos_left hstrict (mul_pos hε (Real.exp_pos (A * t)))
  nlinarith
lemma bd4.wmN
    (S : bd4 F O) {K : Set M} (hK : Qj K)
    {η : ℝ} (hη : 0 < η) (A T : ℝ) (hA : 0 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      ε * Real.exp (A * t) * S.toFun x ≤ η := by
  obtain ⟨L, hL⟩ := hK.bddAbove_image S.smooth.continuous.continuousOn
  let B := max L 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := η / (Real.exp (A * T) * B)
  have hε : 0 < ε := div_pos hη (mul_pos (Real.exp_pos _) hB)
  refine ⟨ε, hε, ?_⟩
  intro t ht x hx
  have hh : S.toFun x ≤ B := (hL (mem_image_of_mem S.toFun hx)).trans (le_max_left _ _)
  have he : Real.exp (A * t) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)
  calc
    ε * Real.exp (A * t) * S.toFun x ≤ ε * Real.exp (A * T) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left he hε.le) hh
        (by linarith [S.one_le x]) (by positivity)
    _ = η := by dsimp [ε]; field_simp
lemma bd4.wmO
    (S : bd4 F O) {ε δ C A t : ℝ}
    (hε : 0 < ε) (hA : C + (n : ℝ) * S.bound < A)
    (ht : t ∈ J) (htpos : 0 < t) (hδ : C * δ ≤ ε) (x : M) :
    let φ := fun y s => ε * Real.exp (A * s) * S.toFun y
    let ψ := δ * Real.exp (A * t)
    C * (φ x t / t) + C * ψ / t ^ 2 <
      deriv (fun s => φ x s / s) t -
        (F.connection t).laplacian (fun y => φ y t / t) x +
          2 / t * (φ x t / t) := by
  let φ := fun y s => ε * Real.exp (A * s) * S.toFun y
  have hd := (S.fTu ε A t x).div (hasDerivAt_id t) htpos.ne'
  have alz := S.phG hε hA ht x
  have cQ : C * (δ * Real.exp (A * t)) ≤ φ x t := by
    calc
      C * (δ * Real.exp (A * t)) ≤ ε * Real.exp (A * t) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hδ (Real.exp_nonneg (A * t))
      _ ≤ φ x t := by
        dsimp only [φ]
        exact le_mul_of_one_le_right (by positivity) (S.one_le x)
  have cZc := div_lt_div_of_pos_right alz htpos
  have aEn := div_le_div_of_nonneg_right cQ (sq_nonneg t)
  dsimp only at ⊢
  have hd' : HasDerivAt (fun s => ε * Real.exp (A * s) * S.toFun x / s)
      ((A * (ε * Real.exp (A * t) * S.toFun x) * t -
        ε * Real.exp (A * t) * S.toFun x * 1) / t ^ 2) t := by
    simpa only [Pi.div_apply, id_eq] using! hd
  rw [hd'.deriv]
  rw [(S.fTu ε A t x).deriv] at cZc
  have ab7 : (F.connection t).laplacian
      (fun y => ε * Real.exp (A * t) * S.toFun y / t) x =
      (F.connection t).laplacian (fun y => ε * Real.exp (A * t) * S.toFun y) x / t := by
    simp only [div_eq_mul_inv, mul_comm _ t⁻¹,
      PoincareMT.aO.beZ]
  rw [ab7]
  have heq (r l : ℝ) : (A * r * t - r * 1) / t ^ 2 - l / t +
      2 / t * (r / t) = (A * r - l) / t + r / t ^ 2 := by
    field_simp
    ring
  rw [heq]
  dsimp only [φ] at aEn
  rw [← mul_div_assoc]
  linarith only [cZc, aEn]
lemma bd4.wmP
    (S : bd4 F O) {ε δ C A t u w : ℝ}
    (hε : 0 < ε) (hδpos : 0 < δ) (hA : C + (n : ℝ) * S.bound < A)
    (ht : t ∈ J) (htpos : 0 < t) (hδ : C * δ ≤ ε)
    (hnonzero : u ≠ 0 ∨ w ≠ 0) (x : M) :
    let α := fun y s => ε * Real.exp (A * s) * S.toFun y / s
    let ψ := fun s => δ * Real.exp (A * s)
    0 < (deriv (α x) t - (F.connection t).laplacian (fun y => α y t) x +
        2 / t * α x t - C * α x t - C * ψ t / t ^ 2) * w ^ 2 +
      (deriv ψ t - C * ψ t) * u ^ 2 := by
  have hw := S.wmO hε hA ht htpos hδ x
  have hd : HasDerivAt (fun s => δ * Real.exp (A * s))
      (A * (δ * Real.exp (A * t))) t := by
    simpa only [id_eq, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_id t).const_mul A).exp.const_mul δ
  have hAC : C < A := lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) S.bound_nonneg)) hA
  have hu : 0 < deriv (fun s => δ * Real.exp (A * s)) t -
      C * (δ * Real.exp (A * t)) := by
    rw [hd.deriv]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hAC (mul_pos hδpos (Real.exp_pos _)))
  dsimp only at hw ⊢
  have hw' : 0 < deriv (fun s => ε * Real.exp (A * s) * S.toFun x / s) t -
      (F.connection t).laplacian (fun y => ε * Real.exp (A * t) * S.toFun y / t) x +
        2 / t * (ε * Real.exp (A * t) * S.toFun x / t) -
        C * (ε * Real.exp (A * t) * S.toFun x / t) -
        C * (δ * Real.exp (A * t)) / t ^ 2 := by linarith only [hw]
  rcases hnonzero with hn | hn
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hw'.le (sq_nonneg _))
      (mul_pos hu (sq_pos_of_ne_zero hn))
  · exact add_pos_of_pos_of_nonneg (mul_pos hw' (sq_pos_of_ne_zero hn))
      (mul_nonneg hu.le (sq_nonneg _))
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] {J : Set ℝ} {F : bY n M J} {O : M}
theorem bd4.wyj
    (S : bd4 F O) {t : ℝ} (ht : t ∈ J)
    (hcomplete : mC (F.metric t)) (r : ℝ) :
    Qj {x | S.toFun x ≤ r ∧ (F.metric t).edist O x ≠ ⊤} := by
  let g := F.metric t
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hclosed : IsClosed {x | S.toFun x ≤ r ∧ g.edist O x ≠ ⊤} := by
    apply (isClosed_le S.smooth.continuous continuous_const).inter
    change IsClosed {x | g.edist O x ≠ ⊤}
    have heq : {x | g.edist O x ≠ ⊤} = Metric.eball O ⊤ := by
      ext x
      simp only [Metric.mem_eball, edist_comm x O, lt_top_iff_ne_top]
      rfl
    rw [heq]
    exact Metric.isClosed_eball_top
  apply (g.aEl hcomplete O r).of_isClosed_subset hclosed
  intro x hx
  change S.toFun x ≤ r ∧ g.edist O x ≠ ⊤ at hx
  change g.edist O x ≤ ENNReal.ofReal r
  have hbound : (g.edist O x).toReal ≤ r := by
    have nW := S.fGT t ht x
    change (g.edist O x).toReal + 1 ≤ S.toFun x at nW
    linarith [hx.1]
  rw [← ENNReal.ofReal_toReal hx.2]
  exact ENNReal.ofReal_le_ofReal hbound
theorem bd4.lGW [PreconnectedSpace M]
    (S : bd4 F O) {t : ℝ} (ht : t ∈ J)
    (hcomplete : mC (F.metric t)) (r : ℝ) :
    Qj {x | S.toFun x ≤ r} := by
  have heq : {x | S.toFun x ≤ r ∧ (F.metric t).edist O x ≠ ⊤} =
      {x | S.toFun x ≤ r} := by
    ext x
    exact and_iff_left ((F.metric t).edist_ne_top O x)
  rw [← heq]
  exact S.wyj ht hcomplete r
theorem phC
    [PreconnectedSpace M] [NoncompactSpace M]
    (F : bY n M J) (t₀ T k₀ : ℝ) (ht₀ : t₀ ∈ J)
    (hT : ∀ t ∈ J, |t - t₀| ≤ T)
    (hcomplete : ∀ t ∈ J, mC (F.metric t))
    (hk₀ : 0 ≤ k₀)
    (hRm : ∀ t ∈ J, ∀ x, (F.connection t).iQ x ≤ k₀)
    (cg7 : ∀ t ∈ J, ∀ x (u v w : Qc (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ k₀ * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w) :
    ∃ C : ℝ, 0 < C ∧ ∀ O : M, ∃ S : bd4 F O,
      S.bound = C ∧ ∀ r : ℝ, Qj {x | S.toFun x ≤ r} := by
  obtain ⟨C, hC, hS⟩ := F.wm3 t₀ T k₀
    ht₀ hT hcomplete hk₀ hRm cg7
  refine ⟨C, hC, ?_⟩
  intro O
  obtain ⟨S, hSb⟩ := hS O
  obtain ⟨t, ht⟩ := F.nontrivial.nonempty
  refine ⟨S, hSb, ?_⟩
  intro r
  exact S.lGW ht (hcomplete t ht) r
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y9g (F : bY n M J) (T s : ℝ)
    (q x : M) (hx : x ∈ (chartAt Q q).source)
    (v : Qc (𝓡 n) x) (w : Q) :
    aqy F T q (s, (chartAt Q q) x)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt Q q) x v) w =
    (F.metric (T - s ^ 2)).inner x v
      (mfderiv (𝓡 n) (𝓡 n) (chartAt Q q).symm ((chartAt Q q) x) w) := by
  have hinv : (mfderiv (𝓡 n) (𝓡 n) (chartAt Q q).symm ((chartAt Q q) x))
      ((mfderiv (𝓡 n) (𝓡 n) (chartAt Q q) x) v) = v := by
    exact congrArg (fun L : Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x ↦ L v)
      ((mdifferentiable_chart (I := 𝓡 n) q).symm_comp_deriv hx)
  change (F.metric (T - s ^ 2)).inner ((chartAt Q q).symm ((chartAt Q q) x))
    ((mfderiv (𝓡 n) (𝓡 n) (chartAt Q q).symm ((chartAt Q q) x))
      ((mfderiv (𝓡 n) (𝓡 n) (chartAt Q q) x) v))
    ((mfderiv (𝓡 n) (𝓡 n) (chartAt Q q).symm ((chartAt Q q) x)) w) = _
  rw [hinv, (chartAt Q q).left_inv hx]
noncomputable def mlB (A : apa F T iE p)
    (Z W : Qc (𝓡 n) p) (c r : ℝ) : Q →L[ℝ] ℝ :=
  aqy F T (A.wJ Z (Real.sqrt c))
    (Real.sqrt c, cct A Z W c r)
    (eXC A Z W (A.wJ Z (Real.sqrt c)) (Real.sqrt c, r)).2
set_option backward.isDefEq.respectTransparency false in
theorem cKG.y74 [Qn M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {A : apa F T iE p} {Z W : Qc (𝓡 n) p} {c b : ℝ}
    (D : cKG A Z W c b) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (r : ℝ) (hr : (r, cct A Z W c r) ∈ D.parameters) (w : ℝ × Q) :
    fderiv ℝ D.cue (r, cct A Z W c r) w =
      mlB A Z W c r w.2 := by
  let q := A.wJ Z (Real.sqrt c)
  let e := chartAt Q q
  let a := cct A Z W c
  have ahG (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.sqrt c)) : ((r, a r), s) ∈ D.domain :=
    D.iFG ⟨hr, hs.1, hs.2.trans (Real.sqrt_le_sqrt hcb.le)⟩
  have hcenter (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.sqrt c)) :
      D.family ((r, a r), s) = A.wJ (Z + r • W) s :=
    D.recovery (r, a r) hr s ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt hcb.le)⟩
  have fO := mlG jo hL aaJ ko
    A (Z + r • W) c hc (hcb.trans hmax) D.family D.domain D.aHN D.smooth
    (r, a r) w ahG hcenter
  have hleft : (fun u : ℝ ↦ D.family ((r, a r) + u • w, 0)) = fun _ : ℝ ↦ p := by
    funext u
    exact D.left _ _
  have hv0 : (jV (n := n) (fun u : ℝ ↦ D.family ((r, a r) + u • w, 0)) 0 : Q) = 0 := by
    rw [hleft]
    simp only [jV, mfderiv_const, ContinuousLinearMap.zero_apply]
  have hmark : (fun u : ℝ ↦ D.family ((r, a r) + u • w, Real.sqrt c)) =
      fun u : ℝ ↦ e.symm (a r + u • w.2) := by
    funext u
    exact D.marked _ _
  have htarget : a r ∈ e.target := D.target_mem (r, a r) hr
  have lC : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have he : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (a r) :=
    (lC.contMDiffAt (e.open_target.mem_nhds htarget)).mdifferentiableAt (by simp)
  have hvm : (jV (n := n)
      (fun u : ℝ ↦ D.family ((r, a r) + u • w, Real.sqrt c)) 0 : Q) =
      mfderiv (𝓡 n) (𝓡 n) e.symm (a r) w.2 := by
    rw [hmark]
    exact d6j e.symm (a r) w.2 he
  have hbase : e.symm (a r) = A.wJ (Z + r • W) (Real.sqrt c) :=
    (D.marked r (a r)).symm.trans (hcenter (Real.sqrt c) ⟨Real.sqrt_nonneg c, le_rfl⟩)
  have hsource : A.wJ (Z + r • W) (Real.sqrt c) ∈ e.source :=
    hbase ▸ e.map_target htarget
  have hpair := y9g F T (Real.sqrt c) q
    (A.wJ (Z + r • W) (Real.sqrt c)) hsource
    (jV (A.wJ (Z + r • W)) (Real.sqrt c)) w.2
  rw [Real.sq_sqrt hc.le] at hpair
  rw [hv0, hvm, map_zero, sub_zero] at fO
  exact fO.trans hpair.symm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => Fin n → ℝ
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y75 {J : Set ℝ} (F : bY n M J)
    (T c : ℝ) (hc : 0 < c) (α : ℝ → M)
    (P : Fin n → ∀ s, Qc (𝓡 n) (α s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hP : ∀ i, Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, P i s⟩ : TangentBundle (𝓡 n) M)) U)
    (hpair : ∀ i j, (F.metric (T - c ^ 2)).inner (α c) (P i c) (P j c) =
      if i = j then 1 else 0) :
    ∃ (f : V × ℝ → M) (Ω : Set (V × ℝ)) (N : Set V),
      IsOpen Ω ∧ IsOpen N ∧ (0 : V) ∈ N ∧ N ×ˢ Set.Icc 0 c ⊆ Ω ∧
      Qe (𝓘(ℝ, V × ℝ)) (𝓡 n) ∞ f Ω ∧
      (∀ s, f (0, s) = α s) ∧ (∀ x, f (x, 0) = α 0) ∧
      (∀ s ∈ Set.Icc 0 c, ∀ x : V,
        (jV (n := n) (fun r : ℝ ↦ f (r • x, s)) 0 : E) =
          ∑ i, x i • ((s / c) • P i s)) ∧
      Function.Bijective (mfderiv (𝓘(ℝ, V)) (𝓡 n) (fun x ↦ f (x, c)) 0) := by
  classical
  let Y : ∀ s, V →L[ℝ] Qc (𝓡 n) (α s) := fun s ↦
    ∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℝ ((s / c) • P i s)).comp
      (ContinuousLinearMap.proj i)
  have j3h (s : ℝ) (x : V) : Y s x = ∑ i, x i • ((s / c) • P i s) := by
    simp only [Y, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have hY (x : V) : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, Y s x⟩ : TangentBundle (𝓡 n) M)) U := by
    have hi (i : Fin n) : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun s ↦ (⟨α s, x i • ((s / c) • P i s)⟩ : TangentBundle (𝓡 n) M)) U := by
      simpa only [smul_smul] using f1U α (P i) (fun s ↦ x i * (s / c))
        U hU hα (contDiffOn_const.mul (contDiffOn_id.div_const c)) (hP i)
    simpa only [j3h] using qey α (fun i s ↦ x i • ((s / c) • P i s))
      U hU hα hi
  obtain ⟨g, W, N, hW, hN, h0N, hKN, hg, hcenter, nT, aev⟩ :=
    j2M α Y U (Set.Icc 0 c)
      hU isCompact_Icc hKU hα hY
  let f : V × ℝ → M := fun z ↦ g (z.2, z.1)
  let Ω : Set (V × ℝ) := Prod.swap ⁻¹' W
  have hΩ : IsOpen Ω := hW.preimage continuous_swap
  have hf : Qe (𝓘(ℝ, V × ℝ)) (𝓡 n) ∞ f Ω :=
    hg.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hNΩ : N ×ˢ Set.Icc 0 c ⊆ Ω := fun z hz ↦ hKN ⟨hz.2, hz.1⟩
  have d6g : Y 0 = 0 := by
    ext x
    simp only [j3h, zero_div, zero_smul, smul_zero, Finset.sum_const_zero,
      ContinuousLinearMap.zero_apply]
  refine ⟨f, Ω, N, hΩ, hN, h0N, hNΩ, hf, hcenter,
    (fun x ↦ nT 0 d6g x), (fun s hs x ↦ (aev s hs x).trans (j3h s x)), ?_⟩
  have hcK : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have hfc : ContMDiffAt (𝓘(ℝ, V)) (𝓡 n) ∞ (fun x ↦ f (x, c)) 0 :=
    (hf.contMDiffAt (hΩ.mem_nhds (hNΩ ⟨h0N, hcK⟩))).comp 0
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hder (x : V) :
      (mfderiv (𝓘(ℝ, V)) (𝓡 n) (fun y ↦ f (y, c)) 0 x : E) = ∑ i, x i • P i c := by
    have hchain := d6j (fun y ↦ f (y, c)) 0 x
      (hfc.mdifferentiableAt (by simp))
    have aak : (fun r : ℝ ↦ f (0 + r • x, c)) = (fun r ↦ g (c, r • x)) := by
      funext r
      change g (c, 0 + r • x) = g (c, r • x)
      rw [zero_add]
    have hcv := congrArg (fun γ : ℝ → M ↦ (jV γ 0 : E)) aak
    have hv := (aev c hcK x).trans (j3h c x)
    simpa only [div_self hc.ne', one_smul] using hchain.symm.trans (hcv.trans hv)
  have hbase : f (0, c) = α c := hcenter c
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - c ^ 2)).toRiemannianMetric⟩
  have y76 (i j : Fin n) :
      (F.metric (T - c ^ 2)).inner (f (0, c)) (P i c) (P j c) =
        if i = j then 1 else 0 := by
    rw [hbase]
    exact hpair i j
  obtain ⟨e, he⟩ := iFf
    (F.metric (T - c ^ 2)) (f (0, c)) (fun i ↦ P i c) y76
  have hmap : (fun x : V ↦ (mfderiv (𝓘(ℝ, V)) (𝓡 n) (fun y ↦ f (y, c)) 0 x : E)) =
      (fun x : V ↦ (e.toBasis.equivFun.symm x : E)) := by
    funext x
    rw [hder, e.toBasis.equivFun_symm_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun v : E ↦ x i • v) (he i).symm)
  change Function.Bijective (fun x : V ↦
    (mfderiv (𝓘(ℝ, V)) (𝓡 n) (fun y ↦ f (y, c)) 0 x : E))
  rw [hmap]
  exact e.toBasis.equivFun.symm.bijective
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [T3Space M] [SecondCountableTopology M]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y4G {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (z : M × ℝ) (hz : z ∈ Set.univ ×ˢ Set.Ioo 0 iE) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ z ∈ N ∧ N ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ N,
        ∃ B : cKD F T p w.1 w.2,
          |deriv (fun s ↦ B.representative (w.1, s)) w.2| ≤ C ∧
          aTL F T B.representative w.2 w.1 ≤ C ∧
          ∀ v : Qc (𝓡 n) w.1,
            (F.connection (T - w.2)).k8 (fun q ↦ B.representative (q, w.2)) w.1 v v ≤
              C * (F.metric (T - w.2)).inner w.1 v v := by
  classical
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  obtain ⟨Q, mkV, hQt, hQ⟩ := local_compact_nhds
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  let S := {a : Qc (𝓡 n) p × ℝ |
    ∃ (ht : 0 < a.2) (hm : a.2 < iE), (A.gamma a.1 a.2, a.2) ∈ Q ∧
      aEx F T 0 a.2 (A.path a.1 a.2 ht hm)}
  have hS : Qj S := qfg F jo T iE
    aaJ ko acn hL p A Q hQ hQt
  have htime (a : S) : 0 < a.val.2 ∧ a.val.2 < iE := by
    obtain ⟨ht, hm, _⟩ := a.property
    exact ⟨ht, hm⟩
  choose U hU haU hUt D hD hbound using fun a : S ↦
    y7T jo hL aaJ ko A
      a.val.1 a.val.2 (htime a).1 (htime a).2
  obtain ⟨K, hK⟩ := hS.elim_finite_subcover U hU (by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, haU ⟨a, ha⟩⟩)
  let C := ∑ a ∈ K, D a
  have hC : 0 ≤ C := Finset.sum_nonneg (fun a _ ↦ hD a)
  have hDC (a : S) (ha : a ∈ K) : D a ≤ C :=
    Finset.single_le_sum (fun b _ ↦ hD b) ha
  refine ⟨interior Q, isOpen_interior, mem_interior_iff_mem_nhds.mpr mkV,
    fun w hw ↦ hQt (interior_subset hw), C, hC, ?_⟩
  intro w hw
  have hwt := (hQt (interior_subset hw)).2
  obtain ⟨Z, hZ, hmin⟩ := gMI jo hL
    aaJ ko A w.2 hwt.1 hwt.2 w.1
  have hZS : (Z, w.2) ∈ S := ⟨hwt.1, hwt.2, by
    change (A.gamma Z w.2, w.2) ∈ Q
    rw [hZ]
    exact interior_subset hw, hmin⟩
  obtain ⟨a, haK, hUa⟩ := Set.mem_iUnion₂.mp (hK hZS)
  obtain ⟨B, hBt, hBg, hBh⟩ := hbound a (Z, w.2) hUa hwt.1 hwt.2 hmin
  have hBd : ∃ B : cKD F T p w.1 w.2,
      |deriv (fun s ↦ B.representative (w.1, s)) w.2| ≤ D a ∧
      aTL F T B.representative w.2 w.1 ≤ D a ∧
      ∀ v : Qc (𝓡 n) w.1,
        (F.connection (T - w.2)).k8 (fun q ↦ B.representative (q, w.2)) w.1 v v ≤
          D a * (F.metric (T - w.2)).inner w.1 v v := by
    rw [← hZ]
    exact ⟨B, hBt, hBg, hBh⟩
  obtain ⟨B, hBt, hBg, hBh⟩ := hBd
  refine ⟨B, hBt.trans (hDC a haK), hBg.trans (hDC a haK), ?_⟩
  intro v
  have hv : 0 ≤ (F.metric (T - w.2)).inner w.1 v v := by
    rcases eq_or_ne v 0 with rfl | hne
    · simp
    · exact ((F.metric (T - w.2)).pos w.1 v hne).le
  exact (hBh v).trans (mul_le_mul_of_nonneg_right (hDC a haK) hv)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T3Space M] [SecondCountableTopology M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y4B {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T)) (p : M) :
    Nonempty (apa F T iE p) := by
  classical
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qc (𝓡 n) p
  let f : E × ℝ → M := fun z ↦ cUc F T iE p z.1 z.2
  have hex := fun (Z : E) (b : ℝ) (hb : 0 < b) (hbmax : b < iE) ↦
    y9o F jo T iE aaJ ko acn p Z b hb hbmax
  choose paths arf y9E using hex
  have an4 : Set.univ ×ˢ Set.Ico 0 (Real.sqrt iE) ⊆
      eza (n := n) f :=
    y9z F jo T iE aaJ
      ko acn p
  let U : Set (E × ℝ) := Set.univ ×ˢ Set.Ioo 0 iE
  have yT : Qm ℝ ∞ (fun z : E × ℝ ↦ Real.sqrt z.2) U :=
    contDiff_snd.contDiffOn.sqrt (fun z hz ↦ hz.2.1.ne')
  have hmap : Qe (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞
      (fun z : E × ℝ ↦ (z.1, Real.sqrt z.2)) U :=
    (contDiff_fst.contDiffOn.prodMk yT).contMDiffOn
  have hγ : Qe (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ gMR F T iE p z.1 z.2) U := by
    apply (qgs (n := n) f).comp hmap
    intro z hz
    exact an4 ⟨Set.mem_univ _, Real.sqrt_nonneg z.2,
      Real.sqrt_lt_sqrt hz.2.1.le hz.2.2⟩
  refine ⟨{
    gamma := gMR F T iE p
    bfQ := ?_
    path := paths
    aFA := arf
    cKE := fun Z b hb hbmax ↦ Classical.choice (y9E Z b hb hbmax)
    wJ := cUc F T iE p
    awH := eza (n := n) f
    aKW := qgr (n := n) f
    aA2 := an4
    azM := ?_
    azL := ?_
    bFX := qgt F jo T iE aaJ ko p
    doj := ?_
    bwt := ?_
  }⟩
  · intro Z
    simpa only [gMR, Real.sqrt_zero] using
      qgt F jo T iE aaJ ko p Z
  · convert! (qgs (n := n) f) using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  · intro Z s hs
    simp only [gMR, Real.sqrt_sq hs.1]
  · intro Z
    have hcast (x y : M) (h : x = y) (v : Qc (𝓡 n) x) :
        (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
      cases h
      rfl
    rw [hcast]
    exact congrArg (fun q : TangentBundle (𝓡 n) M ↦ (q.2 : V))
      (qgu F jo T iE aaJ ko p Z)
  · convert! hγ using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T3Space M] [SecondCountableTopology M]
theorem y6p {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (Z0 : Qc (𝓡 n) p) (t0 : ℝ) (hunique : A.dCG Z0 t0)
    (U : Set (Qc (𝓡 n) p × ℝ)) (hU : IsOpen U) (hzU : (Z0, t0) ∈ U) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ (A.gamma Z0 t0, t0) ∈ N ∧
      N ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∀ Z τ (ht : 0 < τ) (hm : τ < iE), (A.gamma Z τ, τ) ∈ N →
        aEx F T 0 τ (A.path Z τ ht hm) → (Z, τ) ∈ U := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  obtain ⟨ht0, hm0, _, huniq⟩ := hunique
  let y0 : M × ℝ := (A.gamma Z0 t0, t0)
  obtain ⟨Q, mkV, hQt, hQ⟩ := local_compact_nhds
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show y0 ∈ Set.univ ×ˢ Set.Ioo 0 iE from ⟨Set.mem_univ _, ht0, hm0⟩))
  let S := {z : Qc (𝓡 n) p × ℝ |
    ∃ (ht : 0 < z.2) (hm : z.2 < iE), (A.gamma z.1 z.2, z.2) ∈ Q ∧
      aEx F T 0 z.2 (A.path z.1 z.2 ht hm)}
  have hS : Qj S := qfg F jo T iE
    aaJ ko acn hL p A Q hQ hQt
  let Φ : Qc (𝓡 n) p × ℝ → M × ℝ := fun z ↦ (A.gamma z.1 z.2, z.2)
  have hΦ : Qh Φ S :=
    (A.bwt.continuousOn.mono (by
      rintro z ⟨ht, hm, _⟩
      exact ⟨Set.mem_univ _, ht, hm⟩)).prodMk continuous_snd.continuousOn
  let C := Φ '' (S ∩ Uᶜ)
  have hC : Qj C := (hS.inter_right hU.isClosed_compl).image_of_continuousOn
    (hΦ.mono Set.inter_subset_left)
  have hyC : y0 ∉ C := by
    rintro ⟨⟨Z, τ⟩, ⟨⟨ht, hm, hmem, abf⟩, hout⟩, heq⟩
    have htime : τ = t0 := congrArg Prod.snd heq
    subst τ
    have j6 : A.gamma Z t0 = A.gamma Z0 t0 := congrArg Prod.fst heq
    have aak := huniq (A.path Z t0 ht hm)
      ((congrFun (A.aFA Z t0 ht hm) 0).trans (A.bfQ Z))
      ((congrFun (A.aFA Z t0 ht hm) t0).trans j6) abf
    rw [A.aFA] at aak
    have hZ := j2W A Z Z0 t0 ht hm aak
    exact hout (hZ.symm ▸ hzU)
  refine ⟨interior Q ∩ Cᶜ, isOpen_interior.inter hC.isClosed.isOpen_compl,
    ⟨mem_interior_iff_mem_nhds.mpr mkV, hyC⟩,
    (fun w hw ↦ hQt (interior_subset hw.1)), ?_⟩
  intro Z τ ht hm hmem abf
  by_contra hout
  apply hmem.2
  exact ⟨(Z, τ), ⟨⟨ht, hm, interior_subset hmem.1, abf⟩, hout⟩, rfl⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6n
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax)) :
    A.dCG Z c := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hb : 0 < b := hc.trans hcb
  have aNQ : c < iE := hcb.trans hmax
  have hprefix := y6b jo aaJ ko hL
    A Z c b hc hcb hmax hmin
  apply (mkU jo hL aaJ ko A Z c hc aNQ).mpr
  refine ⟨hprefix, ?_⟩
  intro W j6 eXE
  have hstart : (A.path W c hc aNQ).curve 0 = (A.path Z c hc aNQ).curve 0 := by
    simp only [A.aFA, A.bfQ]
  have bvD : (A.path W c hc aNQ).curve c = (A.path Z c hc aNQ).curve c := by
    simpa only [A.aFA] using j6
  have afT : A.action W c = A.action Z c := by
    apply le_antisymm
    · simpa only [apa.action, A.aFA] using
        eXE (A.path Z c hc aNQ) hstart.symm bvD.symm
    · simpa only [apa.action, A.aFA] using
        hprefix (A.path W c hc aNQ) hstart bvD
  have hsc : Real.sqrt c ∈ Set.Ico 0 (Real.sqrt iE) :=
    ⟨Real.sqrt_nonneg c, Real.sqrt_lt_sqrt hc.le aNQ⟩
  have hsb : Real.sqrt b ∈ Set.Ico 0 (Real.sqrt iE) :=
    ⟨Real.sqrt_nonneg b, Real.sqrt_lt_sqrt hb.le hmax⟩
  have hpoint : A.wJ W (Real.sqrt c) = A.wJ Z (Real.sqrt c) := by
    rw [A.azL W _ hsc, A.azL Z _ hsc, Real.sq_sqrt hc.le]
    exact j6
  let q := A.wJ Z (Real.sqrt c)
  let e := chartAt Q q
  let y0 := e q
  let D : Qc (𝓡 n) p → Set ℝ :=
    fun Y ↦ (fun s : ℝ ↦ (Y, s)) ⁻¹' A.awH
  have hD (Y : Qc (𝓡 n) p) : IsOpen (D Y) :=
    A.aKW.preimage (continuous_const.prodMk continuous_id)
  have hDI (Y : Qc (𝓡 n) p) : Set.Icc 0 (Real.sqrt b) ⊆ D Y := by
    intro s hs
    exact A.aA2 ⟨Set.mem_univ _, hs.1, hs.2.trans_lt hsb.2⟩
  have cQa : Qe (𝓘(ℝ, Qc (𝓡 n) p × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have sO (Y : Qc (𝓡 n) p) :
      Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Y) (D Y) :=
    cQa.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hs ↦ hs)
  have qfl : Real.sqrt c ∈ Set.Ioo 0 (Real.sqrt b) :=
    ⟨Real.sqrt_pos.mpr hc, Real.sqrt_lt_sqrt hc.le hcb⟩
  have hpair (v : Q) :
      (F.metric (T - c)).inner q (jV (n := n) (A.wJ W) (Real.sqrt c))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y0 v) =
        (F.metric (T - c)).inner q (jV (n := n) (A.wJ Z) (Real.sqrt c))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y0 v) := by
    obtain ⟨f, Uf, ρf, hUf, hρf, hIf, hf, ewJ, fmA, _, aZ8, hfv⟩ :=
      qeX (A.wJ W) (D W) (hD W) (sO W)
        (Real.sqrt b) (Real.sqrt c) qfl (hDI W) v
    obtain ⟨g, Ug, ρg, hUg, hρg, hIg, hg, f12, gMM, j27, a5U, hgv⟩ :=
      qeX (A.wJ Z) (D Z) (hD Z) (sO Z)
        (Real.sqrt b) (Real.sqrt c) qfl (hDI Z) v
    let ρ := min ρf ρg
    have hρ : 0 < ρ := lt_min hρf hρg
    have mkX : Set.Ioo (-ρ) ρ ⊆ Set.Ioo (-ρf) ρf := by
      intro u hu
      exact ⟨(neg_le_neg (min_le_left ρf ρg)).trans_lt hu.1,
        hu.2.trans_le (min_le_left ρf ρg)⟩
    have mkY : Set.Ioo (-ρ) ρ ⊆ Set.Ioo (-ρg) ρg := by
      intro u hu
      exact ⟨(neg_le_neg (min_le_right ρf ρg)).trans_lt hu.1,
        hu.2.trans_le (min_le_right ρf ρg)⟩
    have hI : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ Uf ∩ Ug :=
      fun z hz ↦ ⟨hIf ⟨hz.1, mkX hz.2⟩, hIg ⟨hz.1, mkY hz.2⟩⟩
    have hp := y6x jo hL aaJ ko A Z W
      c b hc hcb hmax hmin afT f g (Uf ∩ Ug) (hUf.inter hUg)
      (hf.mono Set.inter_subset_left) (hg.mono Set.inter_subset_right) ρ hρ hI
      ewJ f12 (fun u _ ↦ (fmA u).trans (A.bFX W))
      (fun u _ ↦ (gMM u).trans (A.bFX Z))
      (fun u _ ↦ (j27 u).trans (by rw [A.azL Z _ hsb, Real.sq_sqrt hb.le]))
      (fun u _ ↦ by rw [aZ8, a5U, hpoint])
    rw [hfv, hgv, hpoint] at hp
    exact hp
  let vW : Q := jV (n := n) (A.wJ W) (Real.sqrt c)
  let vZ : Q := jV (n := n) (A.wJ Z) (Real.sqrt c)
  have hv : vW = vZ := by
    obtain ⟨v, hv⟩ := (epy q y0
      (e.map_source (mem_chart_source Q q))).surjective (vW - vZ)
    have hp := hpair v
    rw [hv] at hp
    have hzero : (F.metric (T - c)).inner q (vW - vZ) (vW - vZ) = 0 := by
      have hsub := congrArg (fun L : Qc (𝓡 n) q →L[ℝ] ℝ ↦ L (vW - vZ))
        (((F.metric (T - c)).inner q).map_sub (vW : Qc (𝓡 n) q) vZ)
      exact hsub.trans (sub_eq_zero.mpr hp)
    by_contra hne
    exact (ne_of_gt ((F.metric (T - c)).pos q (vW - vZ) (sub_ne_zero.mpr hne))) hzero
  apply y6y jo aaJ ko A W Z b hb hmax
    (Real.sqrt c) ⟨Real.sqrt_nonneg c, (Real.sqrt_le_sqrt hcb.le)⟩
  exact Bundle.TotalSpace.ext hpoint (heq_of_eq hv)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
open aaE.Variation.Frame
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
theorem mlZ (K : oz 2 M)
    {τ m : ℝ} (hτ : 0 < τ) (q : adA K.flow 0 0 τ)
    (S : a1F q)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (hmin : ∀ r : adA K.flow 0 0 τ, r.curve 0 = q.curve 0 →
      ag4 K.flow 0 0 τ q.curve ≤ ag4 K.flow 0 0 τ r.curve)
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (afT : ag4 K.flow 0 0 τ q.curve = 2 * Real.sqrt τ * m) :
    τ * (K.flow.connection (-τ)).aF (S.curve (Real.sqrt τ)) + m ≤ 2 := by
  have hCS : Icc 0 (Real.sqrt τ) ⊆ S.domain := by
    simpa only [abF, Real.sqrt_zero] using S.adn
  obtain ⟨U, P, hU, _, hCU, hUS, hP, horth⟩ :=
    zao K.flow S.curve S.domain
      S.acq S.smooth (Real.sqrt τ) (Real.sqrt_nonneg τ) hCS
  exact K.zap hτ q S E hmin atM
    yP afT U hU hCU (S.smooth.mono hUS) P hP
      (fun s hs ↦ horth s (hCU hs))
end PoincareMT.oz
end
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem mkH
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∃ (D : Set ℝ) (P : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s)),
      IsOpen D ∧ IsPreconnected D ∧ Set.Icc 0 (Real.sqrt b) ⊆ D ∧
        D ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ∧
        Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) D ∧
        (∀ i, aL5 F T (A.wJ Z) (P i) D) ∧
        ∀ s ∈ D, ∀ i j, (F.metric (T - s ^ 2)).inner (A.wJ Z s)
          (P i s) (P j s) = if i = j then 1 else 0 := by
  let W := ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hW : IsOpen W := (A.aKW.preimage
    (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  have hKW : Set.Icc 0 (Real.sqrt b) ⊆ W := by
    intro s hs
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1, aJh⟩
  let U := connectedComponentIn W 0
  have hU : IsOpen U := hW.connectedComponentIn
  have hconn : IsPreconnected U := isPreconnected_connectedComponentIn
  have hKU : Set.Icc 0 (Real.sqrt b) ⊆ U :=
    isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, Real.sqrt_nonneg b⟩ hKW
  have hUW : U ⊆ W := connectedComponentIn_subset W 0
  have htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    fun _ hs ↦ (hUW hs).2
  have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U :=
    (eTZ A Z).mono (fun _ hs ↦ (hUW hs).1)
  obtain ⟨e, he⟩ := y53 (F.metric (T - (0 : ℝ) ^ 2))
    (A.wJ Z 0)
  obtain ⟨D, P, hD, mkI, hKD, hDU, _, hP, hpair⟩ :=
    qfa F T iE aaJ ko (A.wJ Z) U hU
      hconn htime hα 0 (Real.sqrt b) 0 hKU ⟨le_rfl, Real.sqrt_nonneg b⟩ e he
  exact ⟨D, P, hD, mkI, hKD, hDU.trans htime, hα.mono hDU, hP, hpair⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem mka
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (P : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : abF 0 b ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hP : ∀ i, aL5 F T (A.wJ Z) (P i) U)
    (hpair : ∀ s ∈ U, ∀ i j, (F.metric (T - s ^ 2)).inner (A.wJ Z s)
      (P i s) (P j s) = if i = j then 1 else 0)
    (HP : ∀ i, agB (n := n) (abF 0 b)
      (A.wJ Z) (P i))
    (HY : ∀ i, agB (n := n) (abF 0 b)
      (A.wJ Z) (fun s ↦ (s / Real.sqrt b) • P i s))
    (V : Fin n → b2D F T 0 b (A.path Z b hb hmax))
    (hbase : ∀ i, (V i).toaqx.ac1 = A.wJ Z)
    (aaL : ∀ i, ∀ s ∈ abF 0 b,
      (atq (V i).toaqx s : E) = (s / Real.sqrt b) • P i s)
    (D : ∀ i, aHY (V i).toaqx) :
    (∑ i, by1 (V i).toaqx (D i)) =
      (n : ℝ) / Real.sqrt b - 2 * Real.sqrt b *
        (F.connection (T - (Real.sqrt b) ^ 2)).aF (A.wJ Z (Real.sqrt b)) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (Real.sqrt b) ^ 2 := by
  classical
  let c := Real.sqrt b
  let K := abF 0 b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hKd : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl 0) hb)
  have aiL : Qm ℝ ∞ (fun s : ℝ ↦ s / c) U := contDiffOn_id.div_const c
  have y4V (s : ℝ) : deriv (fun t : ℝ ↦ t / c) s = 1 / c :=
    ((hasDerivAt_id s).div_const c).deriv
  have hpoint (i : Fin n) (s : ℝ) (hs : s ∈ K) :
      bDB (V i).toaqx (D i) s =
        b7d F T (A.wJ Z s) s
          (jV (A.wJ Z) s) ((s / c) • P i s)
          ((1 / c : ℝ) • P i s - (2 * s * (s / c)) •
            cmz jo (F.connection (T - s ^ 2)) (A.wJ Z s) (P i s)) := by
    rw [qeF A Z b hb hmax _ (HY i) (V i).toaqx
      (hbase i) (aaL i) (D i) s hs]
    rw [aL5.qeG F jo T iE aaJ ko
      (A.wJ Z) (P i) (fun t ↦ t / c) K U hU hα aiL (hP i) (HP i) (HY i)
      s hs (hKU hs) (hKd s hs) (htime (hKU hs)), y4V]
  have hsum (s : ℝ) (hs : s ∈ K) :
      (∑ i, bDB (V i).toaqx (D i) s) =
        fp1 F T (A.wJ Z) c s := by
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    obtain ⟨e, he⟩ := iFf (F.metric (T - s ^ 2))
      (A.wJ Z s) (fun i ↦ P i s) (hpair s (hKU hs))
    calc
      _ = ∑ i, b7d F T (A.wJ Z s) s
          (jV (A.wJ Z) s) ((s / c) • P i s)
          ((1 / c : ℝ) • P i s - (2 * s * (s / c)) •
            cmz jo (F.connection (T - s ^ 2)) (A.wJ Z s) (P i s)) :=
        Finset.sum_congr rfl (fun i _ ↦ hpoint i s hs)
      _ = ∑ i, b7d F T (A.wJ Z s) s
          (jV (A.wJ Z) s) ((s / c) • e i)
          ((1 / c : ℝ) • e i - (2 * s * (s / c)) •
            cmz jo (F.connection (T - s ^ 2)) (A.wJ Z s) (e i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he i]
      _ = _ := y4W F jo T iE aaJ
        ko (A.wJ Z) c hc s (htime (hKU hs)) e
  have hi (i : Fin n) := mkb jo aaJ ko
    hb hmax (V i).toaqx (D i)
  change (∑ i, ∫ s in Real.sqrt 0..c, bDB (V i).toaqx (D i) s) = _
  rw [Real.sqrt_zero, ← intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
  calc
    _ = ∫ s in 0..c, fp1 F T (A.wJ Z) c s := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hsK : s ∈ K := by
        simpa only [K, abF, Real.sqrt_zero,
          Set.uIcc_of_le (Real.sqrt_nonneg b)] using hs
      exact hsum s hsK
    _ = _ := (y4X jo aaJ ko
      A Z b hb hmax).2
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
def gKA {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Ql M] [T2Space M] [T3Space M] [SecondCountableTopology M]
    {G : uO.{u}} {T : ℝ}
    (H : zX G T M) (horn : btY H)
    (rho : ℝ) : Set M :=
  {y | y ∈ H.reference.anV ∧
    ∃ z : (horn.limit.extension.extended.slice T).carrier,
      horn.limit.bek z = y ∧ horn.limit.arD z ≤ rho⁻¹ ^ 2}
namespace bfZ
variable {S : afB.{u}} (A : bfZ S)
  {p : afC S.constants} {F : kW.{u}}
  {O : adG F} (hp : S.avL p)
  (old : apF p F O)
  {Q : cbO.{u} p} {N : bMu p Q}
  (controls : dcK p F O Q N)
  (hstart : wO p.i ≤ O.H)
  (j6 : O.H < wO (p.i + 1))
  (hdomain : F.vO = Ico 0 O.H)
  {L : aRq F O.H} {R : dFO L}
  (reference : edA L R.history)
  (H : zX R.history.generalized O.H (F.slice L.start).carrier)
  (href : H.reference = reference.reference)
  (hr : H.r₀ = A.ch5 N.nO)
  (he : H.epsilon = S.setup.epsilon) (hC : H.constant = S.setup.C)
  (hA : H.awW = S.aiz.awW)
  (limit : bjx H) (horn : btY H)
  (abE : horn.limit = limit)
noncomputable def ys5 :
    aGO H limit horn
      (A.gKz hp old controls hstart j6 hdomain L
        (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H))) := by
  let D : edA L R.history := {
    reference := H.reference
    edB := by rw [href]; exact reference.edB
    ahN := by rw [href]; exact reference.ahN
    a9U := by rw [href]; exact reference.a9U
    maS := by simpa only [href] using reference.maS }
  let I := A.gKz hp old controls hstart j6 hdomain L
    (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H))
  have hstd : F.n5 = S.n5 :=
    old.alW.trans
      ((congrArg a76.n5 hp.ayk).trans
        S.brb)
  refine {
    cKf := S.aiz.cKf
    eV3 := by simpa only [he] using S.ysG
    l6P := by rw [hC]; exact S.setup.eca
    history := R.history.history
    cvk := D.edB
    aL3 := D.identify
    pU4 := D.ys8
    pU5 := D.amg
    pU6 := D.aBH
    pU7 := D.ea3
    x9Q := congrArg arM.extension abE
    fZB := by rw [hr]; exact I.fZB
    bhE := id
    l6Q := fun x => (D.p1z _ x).symm
    fUx := by exact Set.image_id _
    pU8 := Iff.rfl
    x9R := he.trans
      (old.aaX.trans (congrArg a76.epsilon hp.ayk)).symm
    pU9 := hC.trans
      (old.C_eq.trans (congrArg a76.C hp.ayk)).symm
    l6J := hr
    pVa := ?_
    pVb := ?_ }
  · have hK : S.apM.dTO.constants = F.aj5 :=
      S.gH8.trans old.aZ0.symm
    have operation : ∀ J : aPV F.aj5
        (horn.limit.extension.extended.metric O.H),
        Nonempty (aCQ S.n5 J) :=
      hK ▸ (S.apM.dTO.operation
        (g := horn.limit.extension.extended.metric O.H))
    simpa only [hstd] using operation
  · intro ys9 fq
    have hh : F.parameters.h O.H = S.aiz.fZA.h
        (F.parameters.delta O.H * F.parameters.r O.H) (F.parameters.delta O.H) := by
      simpa only [hp.ayk, S.aiz.jXe] using
        controls.fUm O.H ⟨hstart, j6⟩
    exact S.aiz.fZA.gIM _ _ _ I.rho_pos
      (F.parameters.avI O.H O.bMv.le) (F.parameters.h_pos O.H O.bMv.le)
      hh.le H (by rw [hr]; exact I.fZB) he hC hA horn.limit ys9 fq
end bfZ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pMU
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale top : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {mu A h c ell theta : ℝ}
    (aar : (ap5 origin scale e.iO J).domain = Ioo origin top)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c)
    (lX : theta < 1) (oT : top - origin ≤ h ^ 2)
    (kH : ell < mu * A ^ 2 / 4)
    (htop : ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qc (𝓡 3) z.val),
      scale * (mu * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (hscalar : ∀ w : (G.realization.oZ.interval
        (ap5 origin scale e.iO J)).Point × U,
      c / (2 * (1 - (w.1.val - origin) / h ^ 2) * h ^ 2) ≤
        afA G.toacL.wC (ato G.realization e w))
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (A * h))
    {T tau a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (yjt : top = T ∨ top = origin + theta * h ^ 2 ∨
      ∀ v : G.toacL.Point, G.realization.e9.rW v = top →
        v ∉ closure (range (ato G.realization e)))
    (ha : 0 < a) (hab : a < b) (a8a : b ≤ tau)
    (hout : p.curve a ∉ range (ato G.realization e))
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (j6 : p.curve b = ato G.realization e z)
    (hinner : z.2.val ∈ aMI.ball center (A * h / 2))
    (fnE : (z.1.val - origin) / h ^ 2 ≤ 1 / 2) :
    ∃ r ∈ Ico a b, ell < ∫ t in r..b, bwk p t := by
  by_cases kL : top = origin + theta * h ^ 2
  · exact yjf G j5 e hI aMI
      (aar.trans (congrArg (Ioo origin) kL)) hmu hA hh hc lX kH htop
      hbound hscalar center hsource p ha hab a8a hout z j6 hinner fnE
  obtain ⟨r, hr, _, _, hclosure, hcase⟩ :=
    pYL G j5 e hI aar aMI hmu hA hh oT
      hbound center hsource p ha hab a8a hout z j6 hinner
  refine ⟨r, hr, ?_⟩
  rcases hcase with l9g | jYu
  · exact kH.trans_le l9g
  exfalso
  rcases yjt with af3 | b4q | ecC
  · have htime := p.ay6 r ⟨ha.le.trans hr.1, hr.2.le.trans a8a⟩
    change G.realization.e9.rW (p.curve r) = T - r at htime
    rw [jYu, af3] at htime
    linarith [hr.1]
  · exact kL b4q
  · exact ecC (p.curve r) jYu (hclosure ⟨le_rfl, hr.2.le⟩)
end PoincareMT.Proofs.wI
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M32
variable {M N : Type u}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qi M] [Ql M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ N] [T3Space N] [Qi N] [Ql N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
noncomputable def xX4 (K : nJ h)
    (he : ame g h e 1) (a9k : aI5 g h e 1)
    (D : aO g) : nJ g where
  epsilon := K.epsilon
  epsilon_pos := K.epsilon_pos
  aBZ := K.aBZ
  aan := K.aan
  axN := K.axN
  carrier := e ⁻¹' K.carrier
  rO := K.rO.preimage e.continuous
  vQ := e ⁻¹' K.vQ
  aCB := e.toHomeomorph.isCompact_preimage.mpr K.aCB
  core := e ⁻¹' K.core
  aA1 := by
    obtain ⟨x, hx⟩ := K.aA1
    exact ⟨e.symm x, by simpa using hx⟩
  ar6 := by
    rw [K.ar6]
    exact e.toHomeomorph.preimage_interior _
  puncture := K.puncture
  aqJ := K.aqJ
  aIN := xXP e K.aIN
  connection := D
  j9 := l37 K.j9 he a9k D
  afa := K.afa
  aoh := fun _ hx => K.aoh hx
  baK := rfl
  al8 := by
    change e ⁻¹' K.vQ = e ⁻¹' K.carrier \ e ⁻¹' K.j9.carrier
    rw [K.al8, preimage_sdiff]
  aa4 := e ⁻¹' K.aa4
  tZ := l37 K.tZ he a9k D
  aA0 := K.aA0
  aEz := fun _ hx => K.aEz hx
  bq1 := rfl
  ar5 := congrArg (fun U => e ⁻¹' U) K.ar5
  a87 := by
    change e ⁻¹' K.aa4 = e ⁻¹' K.carrier ∩ frontier (e ⁻¹' K.j9.carrier)
    rw [K.a87, preimage_inter]
    erw [e.toHomeomorph.preimage_frontier]
    rfl
  aUy := by
    rw [xXZ]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono K.aUy
  aoY := fun _ hx => K.aoY hx
  aFw := by
    erw [← e.toHomeomorph.preimage_frontier]
    rw [K.aFw]
    rfl
  bdR := by
    intro x hx
    obtain ⟨U, φ, hU, hxU, hUK, lP, hzero, hsmooth, d, hd, hderiv⟩ :=
      K.bdR (e x) hx
    let L := e.mfderivToContinuousLinearEquiv (by simp) x
    refine ⟨e ⁻¹' U, φ ∘ e, hU.preimage e.continuous, hxU, fun _ hy => hUK hy,
      fun y hy => lP (e y) hy, hzero,
      hsmooth.comp e.contMDiff.contMDiffOn (fun _ hy => hy), L.symm d, ?_, ?_⟩
    · intro hz
      apply hd
      have hi := congrArg L hz
      simpa only [L.apply_symm_apply, map_zero] using hi
    · have hi := mvfderiv_comp_apply x
        ((hsmooth.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiable (by simp) _) (L.symm d)
      change mvfderiv (𝓡 3) (φ ∘ e) x (L.symm d) =
        mvfderiv (𝓡 3) φ (e x) (L (L.symm d)) at hi
      rw [L.apply_symm_apply] at hi
      exact hi ▸ hderiv
  ahx := by
    intro x hx
    rw [eVJ a9k D K.connection]
    exact K.ahx (e x) hx
  aPT := by
    rw [l30 a9k, jV8 a9k D K.connection]
    exact K.aPT
  aKj := by
    obtain ⟨b, hb, hbound⟩ := K.aKj
    refine ⟨b, hb, fun x hx y hy => ?_⟩
    rw [eVJ a9k D K.connection, eVJ a9k D K.connection]
    exact hbound (e x) hx (e y) hy
  aUB := by
    rw [pRk a9k, jV8 a9k D K.connection]
    exact K.aUB
  ajj := K.ajj ∘ e
  aOC := fun y hy => K.aOC (e y) hy
  a28 := by
    intro y hy
    change aem g D (g.ball y (K.ajj (e y))) = _
    rw [jWb a9k, jV8 a9k D K.connection]
    exact K.a28 (e y) hy
  aZP := by
    intro y hy
    change closure (g.ball y (K.ajj (e y))) ⊆ e ⁻¹' K.carrier
    rw [jWb a9k]
    erw [← e.toHomeomorph.preimage_closure]
    exact preimage_mono (K.aZP (e y) hy)
  boL := by
    intro y hy
    change IsCompact (closure (g.ball y (K.ajj (e y))))
    rw [jWb a9k]
    erw [← e.toHomeomorph.preimage_closure]
    exact e.toHomeomorph.isCompact_preimage.mpr (K.boL (e y) hy)
  bkV := by
    obtain ⟨b, hb, hbound⟩ := K.bkV
    refine ⟨b, hb, fun y hy => ?_⟩
    change ENNReal.ofReal (b * K.ajj (e y) ^ 3) ≤
      m7 g (g.ball y (K.ajj (e y)))
    rw [jWb a9k, pRk a9k]
    exact hbound (e y) hy
  aND := by
    obtain ⟨b, hb, hbound⟩ := K.aND
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [xX6 a9k he D K.connection,
      eVJ a9k D K.connection]
    exact hbound (e x) hx
  aUC := by
    obtain ⟨b, hb, hbound⟩ := K.aUC
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [xX7 a9k he D K.connection,
      eVJ a9k D K.connection]
    exact hbound (e x) hx
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g0 : RiemannianMetric 3 cZ}
theorem wVj (e : ahQ g0)
    (j : ℕ) (H : ℝ) {z : e8} (hz : 0 < z.2 + (H - j)) :
    ebE e H =ᶠ[𝓝 z]
      (amH e j ∘ e.coordinate) ∘ bk9 (H - j) := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_snd.add continuous_const)).mem_nhds hz] with y hy
  change e.coordinate (y.1, y.2 + H) =
    amH e j (e.coordinate (y.1, y.2 + (H - j)))
  rw [bPY e j (show 0 ≤ y.2 + (H - j) from hy.le)]
  congr 1
  apply Prod.ext
  · rfl
  · dsimp
    ring
theorem wVk (e : ahQ g0)
    (j : ℕ) (H : ℝ) (g : RiemannianMetric 3 cZ)
    {z : e8} (hz : 0 < z.2 + (H - j)) :
    oP g (ebE e H) z =
      cS8 (H - j)
        (oP g (amH e j ∘ e.coordinate)) z := by
  have hs := (pvg e j).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds
      (show bk9 (H - j) z ∈ univ ×ˢ Ioi (0 : ℝ) from
        ⟨mem_univ _, hz⟩))
  exact (wVl g
    (wVj e j H hz)).trans
    (wVm g _ _ z (hs.mdifferentiableAt (by simp)))
theorem wVn (e : ahQ g0)
    (j : ℕ) (H : ℝ) (g : RiemannianMetric 3 cZ)
    (c : OpenPartialHomeomorph aZ (Qa ℝ (Fin 2)))
    {p : n6} (hp : 0 < p.2 + (H - j)) (a b : Fin 3) :
    (fun y => vh
      (oP g (ebE e H)) c y a b) =ᶠ[𝓝 p]
    (fun y => vh (cS8 (H - j)
      (oP g (amH e j ∘ e.coordinate))) c y a b) := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_snd.add continuous_const)).mem_nhds hp] with y hy
  have h := wVk e j H g
    (z := (c.symm y.1, y.2)) hy
  exact congrFun (congrFun h _) _
theorem wU7 (e : ahQ g0)
    (j : ℕ) (H : ℝ) (g : RiemannianMetric 3 cZ)
    (t : ℝ) (m : ℕ) {z : e8} (hz : 0 < z.2 + (H - j)) :
    ah1 t (oP g (ebE e H)) m z =
      ah1 t
        (oP g (amH e j ∘ e.coordinate)) m
        (bk9 (H - j) z) :=
  (wVo t m z (fun a b =>
    wVn e j H g _ hz a b)).trans
      (wVp (H - j) t _ m z)
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.nD
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem wSl {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (beta : ℝ → M) (s : ℝ) {L R v : ℝ}
    (hR : 0 ≤ R) (hs : s ^ 2 ≤ L)
    (hscalar : (F.connection (T - s ^ 2)).aF (beta s) ≤ R)
    (oM : (F.metric (T - s ^ 2)).cV (beta s)
      (jV beta s) ≤ v) :
    aM7 F T beta s ≤ 2 * L * R + v ^ 2 / 2 := by
  let g := F.metric (T - s ^ 2)
  let w := jV (n := n) beta s
  have hnonneg : 0 ≤ g.inner (beta s) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos (beta s) w hw).le
  have zQ : blb F T beta s ≤ v ^ 2 := by
    change g.inner (beta s) w w ≤ v ^ 2
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (g.inner (beta s) w w)) oM 2
    simpa only [RiemannianMetric.cV, Real.sq_sqrt hnonneg] using h
  have kq : 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (beta s) ≤
      2 * L * R := calc
    _ ≤ 2 * s ^ 2 * R := mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  dsimp only [aM7]
  linarith
theorem wSm {J : Set ℝ} (F : bY n M J)
    (P : kD.{u}) (T aUx : ℝ) (hmax : 0 < aUx)
    (ko : Icc (T - aUx) T ⊆ J) {tau a B : ℝ}
    (kB : 0 < tau) (wSn : tau < aUx) (ha : 0 ≤ a)
    (hat : a ≤ Real.sqrt tau) (beta : ℝ → M)
    (aam : Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ beta)
    (hbound : ∀ s ∈ Icc a (Real.sqrt tau), aM7 F T beta s ≤ B) :
    (∫ s in a..Real.sqrt tau, aM7 F T beta s) ≤
      B * (Real.sqrt tau - a) := by
  have hi := fVB F P T aUx hmax ko
    tau kB wSn beta univ isOpen_univ (subset_univ _) aam.contMDiffOn
  have hi' : IntervalIntegrable (aM7 F T beta) volume
      a (Real.sqrt tau) := hi.mono_set (by
    rw [uIcc_of_le hat, uIcc_of_le (Real.sqrt_nonneg tau)]
    exact Icc_subset_Icc ha le_rfl)
  have h := intervalIntegral.integral_mono_on hat hi'
    (intervalIntegrable_const (c := B)) hbound
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
theorem wNC
    {g0 : k5} (F : ao0 g0)
    (P : byI) (E0 : aHV g0)
    (R : asF F.flow.metric (aST F))
    {epsilon C A dpV : ℝ} (hA : 0 < A) (hL : F.lifetime < 1)
    (adX : ∀ p : (aza (I := aST F)
      (F := F.flow) R).point,
      dpV ≤ (aza (I := aST F)
        (F := F.flow) R).scalar p →
      dT3 (aza (I := aST F)
        (F := F.flow) R) epsilon C A p) :
    ∃ B : ℝ, 0 < B ∧ dpV ≤ B ∧ ∃ T0 ∈ Ioo 0 F.lifetime,
      ∃ X : Set cZ, Qj X ∧
        ∀ t ∈ Ico T0 F.lifetime, ∀ x ∉ X,
          0 ≤ (F.flow.connection t).aF x ∧
          (F.flow.connection t).aF x ≤ 2 * B ∧
          (F.flow.connection t).iQ x ≤ 2 * B := by
  let G := aza (I := aST F) (F := F.flow) R
  obtain ⟨K, _hK, oC⟩ := wNP P.curvature E0 F hL
  let B := max 1 (max dpV (9 * K))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRB : dpV ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hKB : 9 * K ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let delta := min (F.lifetime / 2) (1 / (16 * A * B))
  have hden : 0 < 16 * A * B := by positivity
  have hdelta : 0 < delta := lt_min (half_pos F.ayl) (div_pos zero_lt_one hden)
  have kF : delta ≤ F.lifetime / 2 := min_le_left _ _
  have cQ : delta * (16 * A * B) ≤ 1 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  let T0 := F.lifetime - delta
  have hT0 : T0 ∈ Ioo 0 F.lifetime := by
    dsimp [T0]
    constructor <;> linarith [F.ayl]
  have htime : 4 * A * B * (F.lifetime - T0) < 1 := by
    dsimp [T0]
    nlinarith
  obtain ⟨X, hX, wNQ⟩ := oC T0 hT0
  refine ⟨B, hB, hRB, T0, hT0, X, hX, ?_⟩
  intro t ht x hx
  let f : ℝ → ℝ := fun s => (F.flow.connection s).aF x
  have hsub : Icc T0 t ⊆ Ico 0 F.lifetime :=
    fun s hs => ⟨hT0.1.le.trans hs.1, hs.2.trans_lt ht.2⟩
  have cgJ : Ioo T0 t ⊆ Ico 0 F.lifetime :=
    fun _ hs => hsub ⟨hs.1.le, hs.2.le⟩
  have hc : Qh f (Icc T0 t) :=
    (F.flow.gws x).continuousOn.mono hsub
  have hd : Qp ℝ f (Ioo T0 t) :=
    ((F.flow.gws x).differentiableOn (by simp)).mono cgJ
  have anG : ∀ s ∈ Ioo T0 t, dpV ≤ f s → deriv f s ≤ A * (f s) ^ 2 := by
    intro s hs tW
    have lMW := cgJ hs
    let b : G.alS := ⟨()⟩
    let p : G.point := ⟨s, (G.box b).forward s lMW x⟩
    have he := prL (I := aST F)
      (F := F.flow) R (flF F P R) b lMW x
    have hp : dpV ≤ G.scalar p := tW.trans_eq he.symm
    obtain ⟨d, hderiv, hbound⟩ := (adX p hp).doq b lMW x rfl
    change HasDerivWithinAt f d (Ico 0 F.lifetime) s at hderiv
    have hn : Ico 0 F.lifetime ∈ 𝓝 s := Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨hT0.1.trans hs.1, hs.2.trans ht.2⟩) Ioo_subset_Ico_self
    calc
      deriv f s = d := (hderiv.hasDerivAt hn).deriv
      _ ≤ |d| := le_abs_self _
      _ ≤ A * (f s) ^ 2 := hbound
  have aI4 : 4 * A * B * (t - T0) < 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le T0) (by positivity)).trans_lt htime
  have hscalar : (F.flow.connection t).aF x < 2 * B :=
    hc.wNR hd hA.le hB hRB
      (((le_abs_self _).trans (wNQ x hx)).trans hKB) anG aI4 t ⟨ht.1, le_rfl⟩
  have hnorm := (F.flow.connection t).prS x
    (fU0 P.curvature E0 F t
      ⟨hT0.1.le.trans ht.1, ht.2⟩ x)
  have hnonneg : 0 ≤ (F.flow.connection t).iQ x := Real.sqrt_nonneg _
  exact ⟨hnonneg.trans hnorm, hscalar.le, hnorm.trans hscalar.le⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbD :
    Qg (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbE :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbF :
    Qg (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbG :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem aSi.pqM
    {g0 : k5} {F : kW.{u}} {a : ℝ}
    {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
    {i : Fin (F.event a ha).w6} (D : aSi g0 F a ha i)
    {x : E} (hx : x ∈ D.chart.source) :
    D.coefficients (0, x) = D.dEd.a0U x := by
  dsimp only [aSi.dEd]
  rw [jNS D.alW D.comparison]
  exact D.iqz hx
theorem wKG
    {g0 : k5} (estimate : aHV g0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (F : kW.{u}) (a : ℝ)
      (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier]
      (i : Fin (F.event a ha).w6) (D : aSi g0 F a ha i),
      D.eta ≤ 1 / 4 → ∀ y, (D.ordinary.flow.connection 0).aF y ≤ M := by
  obtain ⟨M, hM, hscalar⟩ := pqE.{u, u} estimate
  refine ⟨M, hM, ?_⟩
  intro F a ha _ i D jh
  have hsub : D.chart.source ⊆ g0.metric.ball 0 D.eta⁻¹ := by
    rw [D.source_eq]
    exact fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal D.bgR.le)
  have ace : EqOn ((D.ordinary.flow.metric 0).c7
      (eTI D.chart D.bre))
      D.dEd.a0U D.chart.source :=
    fun _ hx => D.pqM hx
  exact fun y => hscalar _ _ _ _ _ D.dEd jh
    (D.ordinary.flow.metric 0) (D.ordinary.flow.connection 0)
    (eTI D.chart D.bre) hsub ace y (mem_univ y)
theorem wKH (P : aqZ.{u})
    {g0 : k5} {F : kW.{u}} {a : ℝ}
    {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
    {i : Fin (F.event a ha).w6} (D : aSi g0 F a ha i)
    (hU : IsOpen D.region) (cQ : F.parameters.h a ^ 2 ≤ 1)
    (ab5 : ai7 F) {M : ℝ}
    (hscalar : ∀ y, (D.ordinary.flow.connection 0).aF y ≤ M) :
    ∀ y, (D.ordinary.flow.connection 0).iQ y ≤
      13 * max M (Real.exp 4) := by
  intro y
  have hzero : (0 : ℝ) ∈ Ico 0 D.lifetime := ⟨le_rfl, D.ayl⟩
  have htime := D.cylinder.afN (mem_image_of_mem _ hzero)
  have hR : (((F.parameters.h a)⁻¹ ^ 2) : ℝ)⁻¹ *
      (F.connection (a + 0 / ((F.parameters.h a)⁻¹ ^ 2))).aF
        (a4x D.cylinder D.chart 0 hzero y) ≤ M := by
    simpa only [D.ordinary.scalar_eq hU D.cC9_subset 0 hzero y,
      div_eq_mul_inv, mul_comm] using hscalar y
  have aiA : (((F.parameters.h a)⁻¹ ^ 2) : ℝ)⁻¹ ≤ 1 := by
    simpa only [inv_pow, inv_inv] using cQ
  have h := (ab5 _ htime).jOA P
    (mem_univ (a4x D.cylinder D.chart 0 hzero y))
    (inv_pos.mpr D.cylinder.iO).le aiA hR
  simpa only [D.ordinary.dyg hU D.cC9_subset 0 hzero y,
    div_eq_mul_inv, mul_comm] using h
theorem wFJ (P : aqZ.{u})
    (g0 : k5) (estimate : aHV g0)
    (C0 : ℝ) (x u v : E)
    (ad6 : aax g0.metric.jd x ∈ bk6 C0 u v)
    {R0 : ℝ} (hR0 : 2 < R0) (hx : x ∈ g0.metric.ball 0 (R0 - 2)) :
    ∃ delta tau K : ℝ, 0 < delta ∧ 0 < tau ∧ 0 < K ∧
      ∀ (F : kW.{u}) (birth : ℝ) (ahL : birth ∈ F.lG)
        [Nonempty (F.slice birth).carrier] (i : Fin (F.event birth ahL).w6),
      ∀ D : aSi g0 F birth ahL i,
      R0 ≤ D.radius → D.eta ≤ delta → IsOpen D.region →
      F.parameters.h birth ^ 2 ≤ 1 →
      ∀ q : ℝ, F.parameters.h birth ^ 2 * q ≤ 1 →
      (∀ s (_hs : s ∈ Ico (0 : ℝ) D.lifetime),
        ∀ y : (F.slice (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).carrier,
        q ≤ (F.connection (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).aF y →
        ajR F (birth + s / ((F.parameters.h birth)⁻¹ ^ 2)) y
          F.parameters.epsilon C0) → ai7 F →
      ∀ s ∈ Ico (0 : ℝ) (min D.lifetime tau), ∀ y,
        (D.ordinary.flow.connection s).iQ y ≤ K := by
  obtain ⟨M, hM, hscalar⟩ := wKG.{u} estimate
  let J := aax g0.metric.jd x
  obtain ⟨d0, tau, hd0, kB, bql⟩ := lLZ P g0 C0 x u v
    (model := {J}) isCompact_singleton
    (by intro z hz; obtain rfl : z = J := hz; exact ad6)
    hR0 hx (zero_lt_one.trans_le hM) (cni := 13 * max M (Real.exp 4))
    (H := 1) zero_lt_one
  obtain ⟨d1, hd1, iJ⟩ :=
    lLR.{u} g0 (isCompact_singleton (x := x)) hd0
  refine ⟨min d0 (min d1 (1 / 4)), min 1 tau, 13 * max (2 * M) (Real.exp 4),
    lt_min hd0 (lt_min hd1 (by norm_num)), lt_min zero_lt_one kB, by positivity, ?_⟩
  intro F birth ahL _ i D hR jh hU cQ q hq ae8 ab5
  have dEj := hscalar F birth ahL i D
    (jh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have aya : ∀ s ∈ Icc (0 : ℝ) 0, ∀ y,
      (D.ordinary.flow.connection s).iQ y ≤ 13 * max M (Real.exp 4) := by
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    exact wKH P D hU cQ ab5 dEj
  have ax7 : x ∈ D.chart.source := by
    rw [D.source_eq]
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have heq : (fun y => D.coefficients (0, y)) =ᶠ[𝓝 x]
      D.dEd.a0U :=
    eventually_of_mem (D.chart.open_source.mem_nhds ax7)
      (fun _ hy => D.pqM hy)
  have htwo : aax (fun y => D.coefficients (0, y)) x =
      aax D.dEd.a0U x := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  have dkQ : ‖aax (fun y => D.coefficients (0, y)) x - J‖ ≤ d0 := by
    rw [htwo]
    exact (iJ _ _ _ _ _ D.dEd
      (jh.trans ((min_le_right _ _).trans (min_le_left _ _)))).2 x (mem_singleton x)
  intro s hs y
  obtain ⟨T, hsT, pqN⟩ := exists_between hs.2
  have hT : 0 < T := hs.1.trans_lt hsT
  have hTB : T < D.lifetime := pqN.trans_le (min_le_left _ _)
  have b2c : T ≤ min 1 tau := pqN.le.trans (min_le_right _ _)
  have tO : T - 0 ≤ tau := by
    simpa only [sub_zero] using b2c.trans (min_le_right 1 tau)
  have h := bql F birth ahL i D hR (jh.trans (min_le_left _ _)) hU cQ
    q (hq.trans hM) ae8 ab5 0 T le_rfl hT hTB
    (b2c.trans (min_le_left _ _)) tO dEj aya J (mem_singleton J) dkQ
  exact (h.2 s ⟨hs.1, hsT.le⟩ y).2
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
variable {constants : agd} {setup : a76 constants}
  {start nO A eta theta cutoff cbS : ℝ}
structure flc
    (X : dEc.{u} setup start nO A eta theta cutoff cbS)
    (R T K : ℝ) where
  outer : c2w setup.n5 X.data.flow X.data.time
    X.data.cuL X.data.cap X.data.fld
  chf : outer.radius = R
  fUB : outer.eta = X.sample.eta
  ev5 : outer.comparison.map = X.sample.comparison.map
  iqo : min X.sample.lifetime T ≤ outer.lifetime
  curvature : ∀ t ∈ Ico (0 : ℝ) (min X.sample.lifetime T), ∀ y,
    (outer.ordinary.flow.connection t).iQ y ≤ K
namespace flc
variable {X : dEc.{u} setup start nO A eta theta cutoff cbS}
  {R T K : ℝ}
noncomputable def restricted (D : flc X R T K) (hT : 0 < T) :
    aSi setup.n5 X.data.flow X.data.time
      X.data.cuL X.data.cap :=
  D.outer.toaSi.wFb
    (lt_min X.sample.ayl hT) D.iqo
def mono (D : flc X R T K) {T' K' : ℝ}
    (hT : T' ≤ T) (hK : K ≤ K') : flc X R T' K' where
  outer := D.outer
  chf := D.chf
  fUB := D.fUB
  ev5 := D.ev5
  iqo := (min_le_min_left _ hT).trans D.iqo
  curvature t ht y := (D.curvature t
    ⟨ht.1, ht.2.trans_le (min_le_min_left _ hT)⟩ y).trans hK
end flc
def cnh {aA4 : ℕ → ℝ}
    (X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) cbS)
    (R0 T K : ℝ) : Prop :=
  ∀ R : ℝ, R0 ≤ R → ∀ᶠ n in atTop, Nonempty (flc (X n) R T K)
namespace cnh
variable {aA4 : ℕ → ℝ}
  {X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) cbS}
  {R0 T K : ℝ}
theorem subsequence (h : cnh X R0 T K) {sigma : ℕ → ℕ}
    (oO : StrictMono sigma) :
    cnh (fun n => X (sigma n)) R0 T K :=
  fun R hR => oO.tendsto_atTop.eventually (h R hR)
theorem mono (h : cnh X R0 T K) {R1 T1 K1 : ℝ}
    (hR : R0 ≤ R1) (hT : T1 ≤ T) (hK : K ≤ K1) :
    cnh X R1 T1 K1 := by
  intro R hRR
  filter_upwards [h R (hR.trans hRR)] with n hn
  exact hn.map fun D => D.mono hT hK
theorem diagonal (h : cnh X R0 T K) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      Nonempty (∀ n, flc (X (sigma n)) (R0 + (n : ℝ) + 1) T K) := by
  have nT (n : ℕ) : ∀ᶠ k in atTop,
      Nonempty (flc (X k) (R0 + (n : ℝ) + 1) T K) :=
    h _ (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  obtain ⟨sigma, oO, bE4⟩ := extraction_forall_of_eventually nT
  exact ⟨sigma, oO, ⟨fun n => Classical.choice (bE4 n)⟩⟩
end cnh
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.rH
private theorem wFN
    {g0 g1 : k5} (hg : g0 = g1)
    (S : anL g0) (T : anL g1)
    (h : HEq S T) : S.metric = T.metric := by
  cases hg
  exact congrArg anL.metric (eq_of_heq h)
private theorem wFO
    {g0 g1 : k5} (hg : g0 = g1)
    (S : anL g0) (T : anL g1)
    (h : HEq S T) : S.base.lifetime = T.base.lifetime := by
  cases hg
  exact congrArg (fun F => F.base.lifetime) (eq_of_heq h)
namespace c2y
variable {constants : agd} {setup : a76 constants}
  {start nO A eta theta cutoff : ℝ}
theorem wFo
    (X : c2y.{u} setup start nO A eta theta cutoff) :
    X.observation.anT.base.lifetime = 1 :=
  (wFO X.cBO.alW
    X.observation.anT setup.anT X.poE).trans
      setup.poF
theorem wFm
    (X : c2y.{u} setup start nO A eta theta cutoff)
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    X.observation.anT.metric t = standard.flow.metric t :=
  (congrFun (wFN X.cBO.alW
    X.observation.anT setup.anT X.poE) t).trans
      (unique.poG setup.anT ht).symm
end c2y
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afcv :
    Qg (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcw :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem wJl
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ S : ao0 g0,
      S.lifetime = T ∧ aCh
        (fun k => (D (sigma k)).coefficients)
        (fun p => (S.flow.metric p.1).jd p.2) atTop
        (Ioo 0 T ×ˢ univ) := by
  apply wMS g0 hT (fun k => (D k).coefficients)
  · exact fun R _ => wM5 D hR bcr R
  · intro R aja C _hC hCU m
    obtain ⟨B, _hB, hbound⟩ :=
      wNg P D hR jh hT hK bcr kq aja m
    exact ⟨B, hbound.mono fun _ hk p hp => hk p (hCU hp)⟩
  · exact fun p _ => Eventually.of_forall fun k => (D k).wM8 p
  · exact fun _ hp =>
      wNh P D hR jh hT hK bcr kq hp
  · exact fun _ hp => wNi D hR bcr hp
  · intro m x
    exact (lL5 D hR jh m
      (isCompact_singleton (x := x))).tendsto_at (mem_singleton x)
  · intro m C hC
    obtain ⟨L, hL, hmod⟩ :=
      prB P D hR jh hT hK bcr kq m hC
    exact ⟨L, hL, fun t ht x hx => hmod.mono fun _ hk => hk t ht x hx⟩
  · intro T0 _hT0 dpT
    refine ⟨K, hK.le, ?_⟩
    intro R _hRpos
    exact (wNj D hR kq R).mono
      fun _ hk t ht x hx => hk t ⟨ht.1, ht.2.trans dpT.le⟩ x hx
theorem wJm
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma) (S : ao0 g0)
    (hconv : aCh
      (fun k => (D (sigma k)).coefficients)
      (fun p => (S.flow.metric p.1).jd p.2) atTop
      (Ioo 0 T ×ˢ univ))
    {T0 : ℝ} (hT0 : 0 ≤ T0) (dpT : T0 < T)
    (m : ℕ) {C : Set E} (hC : Qj C) :
    TendstoUniformlyOn
      (fun k p => iteratedFDeriv ℝ m
        (fun y => (D (sigma k)).coefficients (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ m (S.flow.metric p.1).jd p.2)
      atTop (Icc 0 T0 ×ˢ C) := by
  apply wMZ S hT0 dpT hconv m hC
  · intro W hW
    exact oO.tendsto_atTop.eventually
      (lL5 D hR jh m hC W hW)
  · obtain ⟨L, hL, hmod⟩ :=
      prB P D hR jh hT hK bcr kq m hC
    exact ⟨L, hL, oO.tendsto_atTop.eventually hmod⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae9X :
    Qg (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9Y :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9Z :
    Qg (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae90 :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem wIA
    (P : aqZ.{u})
    {g0 : k5} (standard : agj g0)
    {C r A H M cni : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hH : 0 < H) (hH1 : H < 1) (hM : 0 < M) :
    ∃ R0 tau accuracy : ℝ, ∃ compact : Set E,
      A < R0 ∧ 2 < R0 ∧ 0 < tau ∧ 0 < accuracy ∧ Qj compact ∧
      compact ⊆ g0.metric.ball 0 (R0 - 2) ∧
      ∀ R : ℝ, R0 ≤ R → ∃ adu aeY : ℝ, 0 < adu ∧ 0 < aeY ∧
      ∀ (F : kW.{u}) (O : adG F)
        {constants : agd} (setup : a76 constants)
        {start nO aKn : ℝ},
      cbR setup F O start nO aKn → aKn ≤ aeY →
      ∀ (birth : ℝ) (ahL : birth ∈ F.lG)
        [Nonempty (F.slice birth).carrier] (i : Fin (F.event birth ahL).w6)
        {B : ℝ}, B ≤ H →
      (∀ s ∈ Ico 0 B,
        birth + s / ((F.parameters.h birth)⁻¹ ^ 2) ∈ abg O ∩ Ici start) →
      ∀ D : c2w g0 F birth ahL i B,
      D.radius = R → D.eta ≤ adu → F.parameters.h birth ^ 2 ≤ 1 →
      F.parameters.h birth ^ 2 * (r⁻¹ ^ 2) ≤ M → F.parameters.C = C →
      apl F (abg O) r → ai7 F →
      ∀ a : ℝ, 0 ≤ a → a < D.lifetime →
      (∀ y, (D.ordinary.flow.connection a).aF y ≤ M) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ y,
        (D.ordinary.flow.connection s).iQ y ≤ cni) →
      (∀ x ∈ compact,
        ‖aax (fun y => D.toaSi.coefficients (a, y)) x -
          aax (standard.flow.metric a).jd x‖ ≤ accuracy) →
      ∀ {V : Set (F.slice birth).carrier}, V ⊆ D.region → V.Nonempty →
      ∀ {d : ℝ}, d ≤ B →
      ∀ inner : rJ F (F.slice birth) birth ((F.parameters.h birth)⁻¹ ^ 2)
        (Ico 0 d) V,
      (∀ hs x, x ∈ V → HEq (inner.forward 0 hs x) x) →
        min d (a + tau) ≤ D.lifetime := by
  obtain ⟨x, u, v, oq, ad6⟩ := jNP standard hC hH.le hH1
  let model := (fun t => aax (standard.flow.metric t).jd x) ''
    Icc (0 : ℝ) H
  have aby : model ⊆ bk6 C u v := by
    rintro _ ⟨t, ht, rfl⟩
    exact ad6 t ht
  obtain ⟨length, center, N, dTU, iqw, wIB⟩ :=
    jNQ standard hH.le hH1
  let compact := range (ah5.azv N) ∪ {x}
  have hcompact : Qj compact :=
    (isCompact_range (ah5.azv N).continuous).union isCompact_singleton
  obtain ⟨S, _hS, hAS, hsub⟩ := iqx g0 hcompact A
  let R0 := S + 3
  have hR0 : 2 < R0 := by
    have hS : 0 < S := hA.trans hAS
    dsimp [R0]
    linarith only [hS]
  have fUE : A < R0 := by dsimp [R0]; linarith
  have lU : compact ⊆ g0.metric.ball 0 (R0 - 2) := by
    intro y hy
    exact (hsub hy).trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R0]; linarith))
  have hx : x ∈ g0.metric.ball 0 (R0 - 2) := lU (Or.inr (mem_singleton x))
  obtain ⟨d1, biY, hd1, btj, bql⟩ :=
    lLZ P g0 C x u v oq aby hR0 hx hM hH
      (cni := cni)
  let K := max cni (13 * max (2 * M) (Real.exp 4))
  have hK : 0 < K :=
    (mul_pos (by norm_num : (0 : ℝ) < 13)
      ((by linarith : 0 < 2 * M).trans_le (le_max_left _ _))).trans_le (le_max_right _ _)
  obtain ⟨d2, alpha, Z0, L, hd2, _halpha, _hZ0, hL, hest⟩ :=
    jOk P g0 2 hR0 hH hK
  let tau := min biY (dTU / (2 * (L + 1)))
  let accuracy := min d1 (dTU / 2)
  have hden : 0 < 2 * (L + 1) := by positivity
  have kB : 0 < tau := lt_min btj (div_pos iqw hden)
  have aHs : 0 < accuracy := lt_min hd1 (half_pos iqw)
  refine ⟨R0, tau, accuracy, compact, fUE, hR0, kB, aHs, hcompact, lU, ?_⟩
  intro R hR
  have aja : 0 < R := by linarith
  let closedBall := {y : E | g0.metric.edist 0 y ≤ ENNReal.ofReal R}
  have hclosed : Qj closedBall := M36.byJ g0 aja.le
  obtain ⟨d3, ae91, Z, hd3, _halpha3, hZ, hcoeff⟩ :=
    jNR.{u} g0 hclosed 0
  have cSX : 0 < Z := zero_lt_one.trans_le hZ
  have hk : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨min d1 (min d2 d3), iqy.{u} g0 (H := H) aja hK cSX hk,
    lt_min hd1 (lt_min hd2 hd3), lK8.{u} g0 (H := H) aja hK cSX hk,
    ?_⟩
  intro F O constants setup start nO aKn aSb hdelta birth ahL _ i B hBH
    lB D hDR jh cQ ap3 hconstant ae8 ab5 a ha hac
    hscalar aya iJ V hVU hV d hdB inner iqY
  by_contra hnot
  have csA : D.lifetime < min d (a + tau) := lt_of_not_ge hnot
  have hcd : D.lifetime < d := csA.trans_le (min_le_left _ _)
  have dSh : D.lifetime < a + tau := csA.trans_le (min_le_right _ _)
  have hcB : D.lifetime < B := hcd.trans_le hdB
  have hcH : D.lifetime ≤ H := D.cSU.trans hBH
  have haH : a ∈ Icc (0 : ℝ) H := ⟨ha, hac.le.trans hcH⟩
  have hR' : R0 ≤ D.radius := by rwa [hDR]
  have dEg (s : ℝ) (hs : s ∈ Ico (0 : ℝ) D.lifetime)
      (y : (F.slice (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).carrier)
      (hy : r⁻¹ ^ 2 ≤
        (F.connection (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).aF y) :
      ajR F (birth + s / ((F.parameters.h birth)⁻¹ ^ 2)) y
        F.parameters.epsilon C := by
    rw [← hconstant]
    exact ae8 _ (lB s ⟨hs.1, hs.2.trans hcB⟩).1
      (D.cylinder.afN (mem_image_of_mem _ hs)) y hy
  have wIC : ‖aax
      (fun y => D.toaSi.coefficients (a, y)) x -
      aax (standard.flow.metric a).jd x‖ ≤ d1 :=
    (iJ x (Or.inr (mem_singleton x))).trans (min_le_left _ _)
  have kq (s : ℝ) (hs : s ∈ Ico (0 : ℝ) D.lifetime) (y) :
      (D.ordinary.flow.connection s).iQ y ≤ K := by
    rcases le_total s a with hsa | has
    · exact (aya s ⟨hs.1, hsa⟩ y).trans (le_max_left _ _)
    · let T := (s + D.lifetime) / 2
      have haT : a < T := by dsimp [T]; linarith only [has, hs.2]
      have hTc : T < D.lifetime := by dsimp [T]; linarith only [hs.2]
      have hsT : s ≤ T := by dsimp [T]; linarith only [hs.2]
      have tO : T - a ≤ biY := by
        have h := min_le_left biY (dTU / (2 * (L + 1)))
        change tau ≤ biY at h
        linarith only [hTc, dSh, h]
      have h := bql F birth ahL i D.toaSi hR'
        (jh.trans (min_le_left _ _)) D.aKS cQ (r⁻¹ ^ 2) ap3
        dEg ab5 a T ha haT hTc (hTc.le.trans hcH) tO hscalar aya
        _ (mem_image_of_mem _ haH) wIC
      exact ((h.2 s ⟨has, hsT⟩ y).2).trans (le_max_right _ _)
  have lLa : ∀ y ∈ D.chart.source,
      ‖(D.ordinary.flow.metric 0).c7
        (atK D.chart D.bre) y‖ ≤ Z := by
    intro y hy
    have hyR : y ∈ g0.metric.ball 0 R := by
      rwa [D.toaSi.source_eq, hDR] at hy
    have hyK : y ∈ closedBall := by
      change g0.metric.edist 0 y ≤ ENNReal.ofReal R
      exact le_of_lt hyR
    have hb := ((hcoeff _ _ _ _ _ D.toaSi.dEd
      (jh.trans ((min_le_right _ _).trans (min_le_right _ _)))).2 y hyK).2 0 le_rfl
    dsimp only [aSi.dEd] at hb
    rw [jNS D.alW D.comparison] at hb
    change ‖D.toaSi.coefficients (0, y)‖ ≤ Z
    rw [D.toaSi.iqz hy]
    simpa only [norm_iteratedFDeriv_zero] using hb
  have hball (z : aZ) : ah5.azv N z ∈ g0.metric.ball 0 R :=
    (lU (Or.inl (mem_range_self z))).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have wID (s : ℝ) (hs : s ∈ Ico (0 : ℝ) D.lifetime) (has : a ≤ s)
      (z : aZ) :
      ‖aax ((D.ordinary.flow.metric s).c7
        (atK D.chart D.bre)) (ah5.azv N z) -
        aax (standard.flow.metric a).jd
          (ah5.azv N z)‖ ≤ dTU := by
    let T := (s + D.lifetime) / 2
    have hT : 0 < T := by dsimp [T]; linarith only [hs.1, D.ayl]
    have hTc : T < D.lifetime := by dsimp [T]; linarith only [hs.2]
    have hsT : s ≤ T := by dsimp [T]; linarith only [hs.2]
    have haT : a ≤ T := has.trans hsT
    have hbounds := hest F D.alW birth ahL i hR' D.bgR
      D.ayl D.comparison (jh.trans ((min_le_right _ _).trans (min_le_left _ _)))
      D.image_ball D.chart D.bxG D.chart_eq D.cylinder D.cC9_subset
      D.cSV D.ordinary D.bre T hT hTc (hTc.le.trans hcH)
      (fun t ht => kq t ⟨ht.1, ht.2.trans_lt hTc⟩)
      (ah5.azv N z)
      (by rw [D.alW]; exact lU (Or.inl (mem_range_self z)))
    have hmod := ppV
      (fun t => (D.ordinary.flow.metric t).c7
        (atK D.chart D.bre))
      (ah5.azv N z)
      (fun j hj => (hbounds.2 j hj).2 a ⟨ha, haT⟩ s ⟨hs.1, hsT⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr has)] at hmod
    have hLt : L * (s - a) ≤ dTU / 2 := by
      have htime : s - a ≤ dTU / (2 * (L + 1)) := by
        have h3Z : tau ≤ dTU / (2 * (L + 1)) := min_le_right _ _
        linarith only [hs.2, dSh, h3Z]
      have hmul := (le_div_iff₀ hden).mp htime
      have hsa : 0 ≤ s - a := sub_nonneg.mpr has
      nlinarith only [hmul, hsa]
    calc
      _ ≤ ‖aax ((D.ordinary.flow.metric s).c7
          (atK D.chart D.bre)) (ah5.azv N z) -
          aax ((D.ordinary.flow.metric a).c7
          (atK D.chart D.bre)) (ah5.azv N z)‖ +
        ‖aax ((D.ordinary.flow.metric a).c7
          (atK D.chart D.bre)) (ah5.azv N z) -
          aax (standard.flow.metric a).jd
          (ah5.azv N z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ dTU / 2 + dTU / 2 :=
        add_le_add (hmod.trans hLt)
          ((iJ _ (Or.inl (mem_range_self z))).trans (min_le_right _ _))
      _ = dTU := by ring
  have hh := F.parameters.h_pos birth (F.ao7 (F.aiI ahL))
  have hsource : D.chart.source = g0.metric.ball 0 R := by
    rw [D.toaSi.source_eq, hDR]
  have a3i := lLb P aja hK cSX hk ab5 O setup
    aSb hdelta hh D.cylinder D.ayl hcB hcH lB D.cSV D.maximal
    D.chart hsource D.target_eq D.ordinary D.bre kq lLa N hball
    (fun z => aax (standard.flow.metric a).jd
      (ah5.azv N z)) hac (wIB a haH) wID
  exact lL0 D.cylinder inner D.ayl hcd hVU hV
    iqY a3i.2
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.lN
theorem bqQ
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (U : Set M) (x y : M) :
    g.edist x y ≤ adk g U x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_sInf
  rintro L ⟨gamma, hsmooth, hstart, j6, _, rfl⟩
  exact Manifold.riemannianEDist_le_pathELength hsmooth hstart j6 zero_le_one
end PoincareMT.lN
namespace PoincareMT.nJ
private theorem w7f {X : Type*} [Qb X]
    {f : X → ℝ} {U : Set X} {B : ℝ} (hf : Continuous f)
    (hratio : ∀ x ∈ U, ∀ y ∈ U, f y ≤ B * f x) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, f y ≤ B * f x := by
  have hleft (y : X) (hy : y ∈ U) : closure U ⊆ {x | f y ≤ B * f x} :=
    closure_minimal (fun x hx => hratio x hx y hy)
      (isClosed_le continuous_const (continuous_const.mul hf))
  intro x hx
  exact closure_minimal (fun y hy => hleft y hy hx)
    (isClosed_le hf continuous_const)
theorem isCompact_closure
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Ql M] [T3Space M] [Qn M]
    {g : RiemannianMetric 3 M} (N : nJ g) (hcomplete : mC g) :
    Qj (closure N.carrier) := by
  obtain ⟨x, hx⟩ := N.aA1
  have hxU : x ∈ N.carrier := by
    have hc := N.ar6 ▸ hx
    exact (N.al8 ▸ interior_subset hc).1
  let r := N.aan * aem g N.connection N.carrier ^ (-1 / 2 : ℝ)
  have hball : N.carrier ⊆ g.ball x r := by
    intro y hy
    have hdiam : adk g N.carrier x y ≤ aog g N.carrier :=
      le_sSup ⟨(⟨x, hxU⟩, ⟨y, hy⟩), rfl⟩
    exact ((lN.bqQ g N.carrier x y).trans hdiam).trans_lt
      N.aPT
  exact (Proofs.M09.bri g hcomplete x r).of_isClosed_subset
    isClosed_closure (closure_mono hball)
theorem pzq
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Ql M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    (hR : Continuous N.connection.aF) :
    ∃ B : ℝ, 0 < B ∧ B < N.aan ∧
      ∀ x ∈ closure N.carrier, ∀ y ∈ closure N.carrier,
        N.connection.aF y ≤ B * N.connection.aF x := by
  obtain ⟨B, hBC, hratio⟩ := N.aKj
  obtain ⟨x, hx⟩ := N.aA1
  have hxU : x ∈ N.carrier := by
    have hc := N.ar6 ▸ hx
    exact (N.al8 ▸ interior_subset hc).1
  have hB : 0 < B := by
    have hpos := N.ahx x hxU
    have hself := hratio x hxU x hxU
    nlinarith
  exact ⟨B, hB, hBC, w7f hR hratio⟩
theorem lSn
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Ql M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    (hR : Continuous N.connection.aF) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ closure N.carrier,
      a ≤ N.connection.aF x ∧ N.connection.aF x ≤ b := by
  obtain ⟨B, hB, _, hratio⟩ := N.pzq hR
  obtain ⟨y, hy⟩ := N.aA1
  have hyU : y ∈ N.carrier := by
    have hc := N.ar6 ▸ hy
    exact (N.al8 ▸ interior_subset hc).1
  have hpos := N.ahx y hyU
  refine ⟨N.connection.aF y / B, B * N.connection.aF y,
    div_pos hpos hB, mul_pos hB hpos, ?_⟩
  intro x hx
  refine ⟨(div_le_iff₀ hB).mpr ?_, hratio y (subset_closure hyU) x hx⟩
  simpa only [mul_comm] using hratio x hx y (subset_closure hyU)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
theorem itY
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (v : Qc (𝓡 3) x) (hv : g.inner x v v = 1) :
    |mvfderiv (𝓡 3) D.aF x v| ≤ aje g D x := by
  unfold aje
  refine le_csSup (s := range (fun w : {w // g.inner x w w = 1} =>
    |mvfderiv (𝓡 3) D.aF x w.val|)) ?_ ⟨⟨v, hv⟩, rfl⟩
  refine ⟨g.cV x (D.gradient D.aF x), ?_⟩
  rintro z ⟨⟨w, hw⟩, rfl⟩
  have h := D.b4x D.aF x w
  have hn : g.cV x w = 1 := by
    change Real.sqrt (g.inner x w w) = 1
    rw [hw, Real.sqrt_one]
  simpa only [hn, mul_one] using h
end PoincareMT.aO
namespace PoincareMT.bm4
end PoincareMT.bm4
namespace PoincareMT.lN
theorem w6E
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Ql M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : nJ g) {x : M} (hx : x ∈ N.core) :
    (∀ v : Qc (𝓡 3) x, g.inner x v v = 1 →
      |mvfderiv (𝓡 3) N.connection.aF x v| ≤
        N.aan * N.connection.aF x ^ (3 / 2 : ℝ)) ∧
    |N.connection.laplacian N.connection.aF x +
        2 * N.connection.z6 x| ≤
      N.aan * (N.connection.aF x) ^ 2 := by
  have hxU : x ∈ N.carrier := by
    rw [N.ar6] at hx
    have hclosed := interior_subset hx
    rw [N.al8] at hclosed
    exact hclosed.1
  obtain ⟨B, hB, oR⟩ := N.aND
  obtain ⟨D, hD, htime⟩ := N.aUC
  constructor
  · intro v hv
    exact (N.connection.itY x v hv).trans
      ((oR x hxU).trans (mul_le_mul_of_nonneg_right hB.le
        (Real.rpow_nonneg (N.ahx x hxU).le _)))
  · exact (htime x hxU).trans (mul_le_mul_of_nonneg_right hD.le (sq_nonneg _))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
theorem aLa (q : aZ) :
    chartAt (Qa ℝ (Fin 2)) q q = 0 := by
  change stereographic' 2 (-q) q = 0
  simp only [stereographic', OpenPartialHomeomorph.trans_apply]
  rw [stereographic_neg_apply]
  change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (-q))).repr 0 = 0
  exact map_zero _
theorem bVK (q : aZ) :
    (chartAt (Qa ℝ (Fin 2)) q).target = univ :=
  stereographic'_target (-q)
theorem w5t (q : aZ)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm 0)
        (mfderiv (𝓡 2) (𝓡 2) c.symm 0 v))
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm 0)
        (mfderiv (𝓡 2) (𝓡 2) c.symm 0 w)) = inner ℝ v w := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (-q))).repr
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := by
    rw [bVK]
    trivial
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm 0 := by
    exact (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) 0 hzero).contMDiffAt
      (c.open_target.mem_nhds hzero)
  have hinc : MDifferentiableAt (𝓡 2) (𝓡 3)
      (fun z : aZ => z.1) (c.symm 0) :=
    (contMDiff_coe_sphere (m := ∞) (c.symm 0)).mdifferentiableAt (by simp)
  have hd : HasFDerivAt
      (stereoInvFunAux (-q : EuclideanSpace ℝ (Fin 3)) ∘
        (Subtype.val : (ℝ ∙ (-q : EuclideanSpace ℝ (Fin 3)))ᗮ →
          EuclideanSpace ℝ (Fin 3)))
      (ℝ ∙ (-q : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL (U.symm 0) := by
    convert! hasFDerivAt_stereoInvFunAux_comp_coe (-q : EuclideanSpace ℝ (Fin 3)) using 1
    rw [show U.symm 0 = 0 from map_zero U.symm]
    rfl
  have hcomp := (hd.comp 0 U.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have hfun : (fun p : EuclideanSpace ℝ (Fin 2) => (c.symm p).1) =
      (stereoInvFunAux (-q : EuclideanSpace ℝ (Fin 3)) ∘ Subtype.val) ∘ U.symm := by
    funext p
    rfl
  have hmf := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 3)
    0 hinc (hc.mdifferentiableAt (by simp))
  have hderiv : (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm 0)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm 0) =
        (ℝ ∙ (-q : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← hmf]
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (c.symm p).1) 0 = _
    rw [hfun]
    exact hcomp
  change inner ℝ
    (((mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm 0)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm 0)) v)
    (((mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm 0)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm 0)) w) = _
  rw [hderiv]
  exact U.symm.inner_map_map v w
theorem fWh (u : ℝ) (q : aZ) (s : ℝ) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q)
      (chartAt (Qa ℝ (Fin 2)) q q, s) =
      Matrix.diagonal ![2 * (1 - u), 2 * (1 - u), 1] := by
  rw [aLa]
  ext i j
  have hcoeff : ab6 u (chartAt (Qa ℝ (Fin 2)) q) (0, s) i j =
      2 * (1 - u) * inner ℝ (oK i).1
        (oK j).1 +
        (oK i).2 * (oK j).2 :=
    congrArg (fun a : ℝ => 2 * (1 - u) * a +
      (oK i).2 * (oK j).2)
      (w5t q _ _)
  rw [hcoeff]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal,
      EuclideanSpace.inner_single_left]
theorem jRf {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q)
      (chartAt (Qa ℝ (Fin 2)) q q, s))⁻¹ =
      Matrix.diagonal ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] := by
  rw [fWh]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h : 1 - u ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal] <;> field_simp [h]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.abI
theorem mfderiv_injective {F : uO}
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C a Q I U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) {z : C.carrier} (hz : z ∈ U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) z) := by
  have hu := hU.uniqueMDiffOn (I := 𝓡 3) z hz
  have hf := ((e.aa6 s hs).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have hg := (e.yF s hs) (e.forward s hs z) ⟨z, hz, rfl⟩
  have hd := mfderivWithin_comp z
    (hg.mdifferentiableWithinAt (by simp))
    (hf.mdifferentiableWithinAt (s := U))
    (fun y hy => ⟨y, hy, rfl⟩) hu
  have hc : mfderivWithin (𝓡 3) (𝓡 3) (e.inverse s hs ∘ e.forward s hs) U z =
      mfderivWithin (𝓡 3) (𝓡 3) id U z :=
    mfderivWithin_congr_of_mem (fun y hy => e.tA s hs hy) hz
  rw [hc, mfderivWithin_id hu, mfderivWithin_eq_mfderiv hu hf] at hd
  apply Function.LeftInverse.injective
    (g := mfderivWithin (𝓡 3) (𝓡 3) (e.inverse s hs) (e.forward s hs '' U)
      (e.forward s hs z))
  intro v
  exact (congrArg (fun L => L v) hd).symm
end PoincareMT.abI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
private theorem w5w {epsilon : ℝ} {B B' : abl}
    (h : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = B' z v w) (u : ℝ)
    (c : OpenPartialHomeomorph aZ (Qa ℝ (Fin 2)))
    (k : ℕ) (p : n6) (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin (2 + k) → Fin 3) :
    abt u c B k p a =
      abt u c B' k p a := by
  induction k generalizing p with
  | zero =>
    exact congrArg (fun r : ℝ => r - ab6 u c p (a 0) (a 1))
      (h (c.symm p.1, p.2) hp _ _)
  | succ k ih =>
    have hf : (fun q => abt u c B k q (fun i => a i.succ)) =ᶠ[𝓝 p]
        (fun q => abt u c B' k q (fun i => a i.succ)) := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hp] with q hq
      exact ih q hq _
    change fderiv ℝ _ p _ - _ = fderiv ℝ _ p _ - _
    apply congrArg₂ (fun r s : ℝ => r - s)
    · exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (a 0))) (hf.fderiv_eq (𝕜 := ℝ))
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun r : ℝ => akc u c p j (a 0) (a i.succ) * r)
        (ih p hp _)
theorem lR0 {epsilon : ℝ} {B B' : abl}
    (h : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = B' z v w) (u : ℝ) (k : ℕ)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ah1 u B k z = ah1 u B' k z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro j _
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  have heq := funext (w5w h u c j (c z.1, z.2) hz)
  rw [heq]
theorem lR1 {epsilon : ℝ} {B B' : abl}
    (h : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = B' z v w)
    (hsmooth : akJ epsilon B) :
    akJ epsilon B' := by
  intro q a b
  apply (hsmooth q a b).congr
  intro p hp
  exact (h _ hp.2 _ _).symm
theorem jRh {epsilon : ℝ} {I : Set ℝ}
    {B B' : ℝ → abl}
    (h : ∀ u ∈ I, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B u z v w = B' u z v w)
    (lZ : aiP epsilon I B) :
    aiP epsilon I B' := by
  obtain ⟨hsmooth, b, hb, nQ⟩ := lZ
  refine ⟨fun u hu => lR1 (h u hu) (hsmooth u hu), b, hb, ?_⟩
  intro u hu z hz
  exact (lR0 (h u hu) u _ z hz) ▸ nQ u hu z hz
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable def aOF (q₀ : aZ) (x : cZ) :
    amy :=
  if hx : x = 0 then (q₀, -1) else
    (⟨‖x‖⁻¹ • x, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩, ‖x‖ - 1)
theorem lRZ (q₀ q : aZ) :
    aOF q₀ q.val = (q, 0) := by
  have hnorm : ‖q.val‖ = 1 := norm_eq_of_mem_sphere q
  have hq : q.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  apply Prod.ext
  · apply Subtype.ext
    simp [aOF, hq, hnorm]
  · simp [aOF, hq, hnorm]
theorem jRg (q₀ : aZ) {x : cZ} (hx : x ≠ 0) :
    aOF q₀ (-x) = (-(aOF q₀ x).1, (aOF q₀ x).2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [aOF, hx, neg_ne_zero.mpr hx]
  · simp [aOF, hx, neg_ne_zero.mpr hx]
theorem itR (q₀ : aZ)
    {x : cZ} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (aOF q₀) x := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : Opens cZ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hU (y : U) : y.val ≠ 0 := y.property
  have z8 : Qo (𝓡 3) (𝓡 3) ∞ (fun y : U => ‖y.val‖⁻¹ • y.val) := by
    intro y
    apply (contMDiffAt_subtype_iff (U := U)
      (f := fun z : cZ => ‖z‖⁻¹ • z) (x := y)).mpr
    exact (((contDiffAt_norm ℝ (hU y)).inv (norm_ne_zero_iff.mpr (hU y))).smul
      contDiffAt_id).contMDiffAt
  have hnorm (y : U) : ‖y.val‖⁻¹ • y.val ∈ Metric.sphere (0 : cZ) 1 := by
    simp [norm_smul, norm_ne_zero_iff.mpr (hU y)]
  have hdir := z8.codRestrict_sphere (n := 2) hnorm
  have htime : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : U => ‖y.val‖ - 1) := by
    intro y
    apply (contMDiffAt_subtype_iff (U := U)
      (f := fun z : cZ => ‖z‖ - 1) (x := y)).mpr
    exact ((contDiffAt_norm ℝ (hU y)).sub contDiffAt_const).contMDiffAt
  have hprod := hdir.prodMk htime
  have heq : (fun y : U => aOF q₀ y.val) =
      (fun y : U => (⟨‖y.val‖⁻¹ • y.val, hnorm y⟩, ‖y.val‖ - 1)) := by
    funext y
    simp only [aOF, dif_neg (hU y)]
  have hp : Qo (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : U => aOF q₀ y.val) := heq.symm ▸ hprod
  exact (contMDiffAt_subtype_iff (U := U) (f := aOF q₀)
    (x := ⟨x, hx⟩)).mp (hp ⟨x, hx⟩)
theorem w5v (q₀ : aZ)
    {x : cZ} (hx : x ≠ 0) :
    Function.Injective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (aOF q₀) x) := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let r : amy → cZ := fun p => (p.2 + 1) • p.1.val
  have hr : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ r :=
    (contMDiff_snd.add contMDiff_const).smul
      ((contMDiff_coe_sphere (n := 2) (E := cZ)).comp contMDiff_fst)
  have hleft : r ∘ aOF q₀ =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    change y ≠ 0 at hy
    simp [r, aOF, hy, smul_smul, norm_ne_zero_iff.mpr hy]
  have hd := mfderiv_comp x (hr.mdifferentiable (by simp) _)
    ((itR q₀ hx).mdifferentiableAt (by simp))
  rw [hleft.mfderiv_eq, mfderiv_id] at hd
  apply Function.LeftInverse.injective
    (g := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) r (aOF q₀ x))
  intro v
  exact (congrArg (fun L => L v) hd).symm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.lN
open RiemannianMetric
private theorem w6Q
    {E F : Type*} [Qg E] [Qk ℝ E]
    [Qg F] [Qk ℝ F]
    {B : ℝ × E → F} {J I : Set ℝ} {U : Set E}
    (hB : ∀ x ∈ U, ∀ t ∈ J, ContDiffWithinAt ℝ ∞ B (J ×ˢ univ) (t, x))
    (a Q : ℝ) (htime : MapsTo (fun s : ℝ => a + s / Q) I J) :
    Qm ℝ ∞ (fun p : ℝ × E => Q • B (a + p.1 / Q, p.2)) (I ×ˢ U) := by
  intro p hp
  have lB : ContDiffAt ℝ ∞ (fun z : ℝ × E => (a + z.1 / Q, z.2)) p :=
    (contDiffAt_const.add (contDiffAt_fst.div_const Q)).prodMk contDiffAt_snd
  have hmaps : MapsTo (fun z : ℝ × E => (a + z.1 / Q, z.2))
      (I ×ˢ U) (J ×ˢ univ) := fun _ hz => ⟨htime hz.1, mem_univ _⟩
  exact ((hB p.2 hp.2 _ (htime hp.1)).comp p lB.contDiffWithinAt hmaps).const_smul Q
theorem pzj
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) {t : ℝ} (ht : t ∈ J) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ univ) (t, x) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  have hid : ContMDiffWithinAt 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2)) (J ×ˢ univ) (t, x) :=
    contDiffWithinAt_fst.contMDiffWithinAt.prodMk contDiffWithinAt_snd.contMDiffWithinAt
  convert! (hc.comp (t, x) hid (fun _ hp => hp)).contDiffWithinAt using 1
  funext p
  exact (dNh (n := n)
    (M := Qa ℝ (Fin n)) (fun _ _ => rfl) x p.2
    ((g p.1).c7 f p.2)).symm
theorem w6R
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J I : Set ℝ}
    (hg : ahF g J)
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hf : ∀ x ∈ U, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (a Q : ℝ) (htime : MapsTo (fun s : ℝ => a + s / Q) I J) :
    Qm ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      Q • (g (a + p.1 / Q)).c7 f p.2) (I ×ˢ U) := by
  exact w6Q (fun x hx _ ht =>
    pzj hg (hf x hx) ht) a Q htime
theorem pze
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J) (q : M) (i j : Fin n) :
    Qm ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      (g p.1).c7 (extChartAt (𝓡 n) q).symm p.2
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
      (J ×ˢ (extChartAt (𝓡 n) q).target) := by
  intro p hp
  have hc := pzj hg
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hp.2)) hp.1
  have fO := hc.clm_apply
    (contDiffWithinAt_const (c := EuclideanSpace.basisFun (Fin n) ℝ i))
  have kJ := fO.clm_apply
    (contDiffWithinAt_const (c := EuclideanSpace.basisFun (Fin n) ℝ j))
  exact kJ.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.ah5
noncomputable def pzG {epsilon : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) : axX epsilon ≃ₜ N.carrier where
  toFun z := ⟨N.coordinate (z.1, z.2.val), by
    rw [← N.baW]
    exact ⟨(z.1, z.2.val), ⟨mem_univ _, z.2.property⟩, rfl⟩⟩
  invFun y := ((N.inverse y.val).1, ⟨(N.inverse y.val).2, N.inverse_domain y.val y.property⟩)
  left_inv z := by
    have h := N.aZ1 (show (z.1, z.2.val) ∈
      univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, z.2.property⟩)
    apply Prod.ext
    · change (N.inverse (N.coordinate (z.1, z.2.val))).1 = z.1
      exact congrArg (fun p : amy => p.1) h
    · apply Subtype.ext
      change (N.inverse (N.coordinate (z.1, z.2.val))).2 = z.2.val
      exact congrArg (fun p : amy => p.2) h
  right_inv y := Subtype.ext (N.aZ2 y.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact N.av5.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩)
  continuous_invFun := by
    have h := N.yF.continuousOn.comp_continuous continuous_subtype_val
      (fun y : N.carrier => y.property)
    exact h.fst.prodMk (h.snd.subtype_mk _)
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Set
open scoped ContDiff Topology
namespace PoincareMT.lN
open aF4
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def lSB :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let d4a :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toLinearIsometry.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
    (E →L[ℝ] E →L[ℝ] ℝ) flipL
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + d4a.comp C - C.comp d4a)
noncomputable def w79 :
    ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E)).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
namespace PoincareMT.lN
theorem w6h
    (f : Qa ℝ (Fin 3) → Qa ℝ (Fin 3))
    (hsmooth : ∀ x ∈ Metric.sphere (0 : Qa ℝ (Fin 3)) 1,
      ContDiffAt ℝ 1 f x)
    (heven : ∀ x, f (-x) = f x) :
    ∃ x ∈ Metric.sphere (0 : Qa ℝ (Fin 3)) 1,
      ¬Function.Injective (fderiv ℝ f x) := by
  let d := fun x => (fderiv ℝ f x).det
  have bS9 (x : Qa ℝ (Fin 3))
      (hx : x ∈ Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :
      -x ∈ Metric.sphere (0 : Qa ℝ (Fin 3)) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hx
  have afe : Qh d (Metric.sphere 0 1) := by
    intro x hx
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hsmooth x hx).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have hodd (x : Qa ℝ (Fin 3)) (hx : x ∈ Metric.sphere 0 1) :
      d (-x) = -d x := by
    have hdf := (hsmooth (-x) (bS9 x hx)).differentiableAt (by norm_num)
    have hc := hdf.hasFDerivAt.comp x (hasFDerivAt_id x).neg
    have heq : f ∘ Neg.neg = f := funext heven
    rw [heq] at hc
    have hd : -(fderiv ℝ f (-x)) = fderiv ℝ f x := by
      simpa only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using hc.fderiv.symm
    have hd' : fderiv ℝ f (-x) = -(fderiv ℝ f x) := neg_eq_iff_eq_neg.mp hd
    change (fderiv ℝ f (-x)).det = -(fderiv ℝ f x).det
    rw [hd']
    change LinearMap.det (-(fderiv ℝ f x).toLinearMap) =
      -LinearMap.det (fderiv ℝ f x).toLinearMap
    rw [← neg_one_smul ℝ, LinearMap.det_smul]
    norm_num [finrank_euclideanSpace_fin]
  have hconnected : IsPreconnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1)
  have hxs : x ∈ Metric.sphere (0 : Qa ℝ (Fin 3)) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hzero : 0 ∈ d '' Metric.sphere (0 : Qa ℝ (Fin 3)) 1 := by
    rcases le_total (d x) 0 with hx0 | hx0
    · exact hconnected.intermediate_value hxs (bS9 x hxs) afe
        ⟨hx0, by rw [hodd x hxs]; linarith⟩
    · exact hconnected.intermediate_value (bS9 x hxs) hxs afe
        ⟨by rw [hodd x hxs]; linarith, hx0⟩
  obtain ⟨y, hy, hdy⟩ := hzero
  refine ⟨y, hy, ?_⟩
  intro hinj
  have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdy
  exact hker (LinearMap.ker_eq_bot.mpr hinj)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
def lSk (J : Set ℝ) (t : ℝ) : Opens cZ :=
  ⟨{_x : cZ | t ∈ J}, by
    by_cases ht : t ∈ J
    · simpa only [ht, ofPred_true] using isOpen_univ (X := cZ)
    · simpa only [ht, ofPred_false] using isOpen_empty (X := cZ)⟩
noncomputable def slice (J : Set ℝ) (t : ℝ) : l5 where
  carrier := lSk J t
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
def ase {J : Set ℝ} {t : ℝ} (ht : t ∈ J) :
    Diffeomorph (𝓡 3) (𝓡 3) (slice J t).carrier cZ ∞ where
  toFun := Subtype.val
  invFun x := ⟨x, ht⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff (lSk J t) (fun x => ⟨x, ht⟩)).mp contMDiff_id
theorem w63 (J : Set ℝ) (t : ℝ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Subtype.val : (slice J t).carrier → cZ) := by
  intro x
  exact (ase x.property).isLocalDiffeomorph x
noncomputable def metric {J : Set ℝ} (F : bY 3 cZ J) (t : ℝ) :
    RiemannianMetric 3 (slice J t).carrier :=
  (F.metric t).atF Subtype.val (w63 J t)
noncomputable def connection {J : Set ℝ} (F : bY 3 cZ J) (t : ℝ) :
    aO (metric F t) :=
  (metric F t).fFD (lSk J t)
theorem aXf (J : Set ℝ) (t : ℝ) :
    Nonempty (slice J t).carrier ↔ t ∈ J := by
  constructor
  · rintro ⟨x⟩
    exact x.property
  · intro ht
    exact ⟨⟨0, ht⟩⟩
theorem amg {J : Set ℝ} (F : bY 3 cZ J)
    {t : ℝ} (ht : t ∈ J) (x : cZ) (u v : Qc (𝓡 3) x) :
    (metric F t).inner ((ase ht).symm x)
      (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x u)
      (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x v) =
        (F.metric t).inner x u v := by
  let e := ase ht
  have hcomp (w : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm x)
        (mfderiv (𝓡 3) (𝓡 3) e.symm x w) = w := by
    have hd := mfderiv_comp_apply x (e.contMDiff.mdifferentiable (by simp) _)
      (e.symm.contMDiff.mdifferentiable (by simp) _) w
    have heq : (e : (slice J t).carrier → cZ) ∘ e.symm = id :=
      funext e.apply_symm_apply
    have hid : mfderiv (𝓡 3) (𝓡 3) (fun z : cZ => z) x w = w := by
      exact congrArg (fun L : Qc (𝓡 3) x →L[ℝ] Qc (𝓡 3) x => L w)
        (mfderiv_id (I := 𝓡 3) (x := x))
    exact hd.symm.trans ((congrArg
      (fun f : cZ → cZ => mfderiv (𝓡 3) (𝓡 3) f x w) heq).trans hid)
  change (F.metric t).inner (e (e.symm x))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm x) (mfderiv (𝓡 3) (𝓡 3) e.symm x u))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm x) (mfderiv (𝓡 3) (𝓡 3) e.symm x v)) = _
  rw [hcomp u, hcomp v, e.apply_symm_apply]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
theorem cSF
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T2Space M] {g : RiemannianMetric n M} (D : aO g) (x : M)
    (b : Module.Basis (Fin n) ℝ (Qc (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact cew (M13.a9V D x) b (g.orthonormalBasis x)
theorem lSc
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (nQ : ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).aF x) l (𝓝 (D.aF x)) := by
  obtain ⟨hzero, _, _⟩ :=
    RiemannianMetric.em9 x b nQ
  let bvd : α → Matrix (Fin n) (Fin n) ℝ := fun a i j => (aa1 a).inner x (b i) (b j)
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => g.inner x (b i) (b j)
  have a7E : Tendsto bvd l (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have heval : Continuous (fun B : Qa ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => B (b i) (b j)) := by fun_prop
    exact heval.continuousAt.tendsto.comp hzero
  have hdet : G.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)
      from b)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hinv : Tendsto (fun a => (bvd a)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  simp_rw [cSF _ x b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul
    (aO.fDk aiq D x (b i) (b j) b nQ)
theorem jQ7
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T2Space M] {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {h : RiemannianMetric n M} (D : aO g) (D' : aO h)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v)) :
    D.aF x = D'.aF (f x) := by
  let : Bundle.RiemannianBundle
      (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  obtain ⟨e, he⟩ := hinv.self_of_nhds
  let e' : Qc (𝓡 n) x ≃ₗᵢ[ℝ] Qc (𝓡 n) (f x) :=
    e.toLinearEquiv.isometryOfInner (fun u v => by
      change h.inner (f x) (e u) (e v) = g.inner x u v
      exact (congrArg₂ (fun a b => h.inner (f x) a b)
        (congrArg (fun A => A u) he) (congrArg (fun A => A v) he)).trans
          (d7.self_of_nhds u v).symm)
  rw [M13.fFH D' (f x) ((g.orthonormalBasis x).map e')]
  change (∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = _
  apply Finset.sum_congr rfl
  intro i _
  exact (D.ewE D' hf hinv d7 _ _).trans
    (congrArg₂ (D'.e4 (f x))
      (congrArg (fun A => A (g.orthonormalBasis x i)) he).symm
      (congrArg (fun A => A (g.orthonormalBasis x i)) he).symm)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def d9.iuh (N : d9 g)
    (D : aO g) : d9 g :=
  { N with
    connection := D
    aiy := by
      rw [← N.connection.aMm D]
      exact N.aiy
    aye := N.aye.trans
      (congrArg (fun r : ℝ => r ^ (-1 / 2 : ℝ))
        (N.connection.aMm D N.center)) }
variable [Qi M] [Ql M] [T3Space M]
noncomputable def nJ.iuh (N : nJ g)
    (D : aO g) : nJ g := by
  have hR : D.aF = N.connection.aF :=
    funext (D.aMm N.connection)
  have hsup (U : Set M) : aem g D U =
      aem g N.connection U := by
    unfold aem
    rw [hR]
  have oR (x : M) : aje g D x =
      aje g N.connection x := by
    unfold aje
    rw [hR]
  refine { N with
    connection := D
    j9 := N.j9.iuh D
    baK := rfl
    tZ := N.tZ.iuh D
    bq1 := rfl
    ahx := ?_
    aPT := ?_
    aKj := ?_
    aUB := ?_
    a28 := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [hR] using N.ahx
  · simpa only [hsup] using N.aPT
  · simpa only [hR] using N.aKj
  · simpa only [hsup] using N.aUB
  · simpa only [hsup] using N.a28
  · simpa only [oR, hR] using N.aND
  · obtain ⟨B, hB, hbound⟩ := N.aUC
    refine ⟨B, hB, ?_⟩
    intro x hx
    rw [hR, D.kKl N.connection, D.kKm N.connection]
    exact hbound x hx
theorem nJ.gCW (N : nJ g)
    {h : RiemannianMetric 3 M} (heq : g = h) (D : aO h) :
    ∃ C : nJ h, C.epsilon = N.epsilon ∧
      C.aan = N.aan ∧ C.connection = D ∧
      C.carrier = N.carrier ∧ C.core = N.core ∧ C.vQ = N.vQ ∧
      C.aa4 = N.aa4 ∧ C.aqJ = N.aqJ := by
  subst h
  exact ⟨N.iuh D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local instance afdf : Qg (V →L[ℝ] ℝ) := inferInstance
local instance afdg : Qk ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afdh : Qg (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
local instance afdi : Qk ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem xau
    {g : RiemannianMetric n V} (D : aO g)
    {Z : V → V} {x : V} (hZ : ContDiffAt ℝ ∞ Z x)
    (aum : ∀ᶠ y in 𝓝 x, ∀ v : V, D.connection Z y v = 0)
    (u v : V) : D.curvature x u v (Z x) = 0 := by
  have hc (a b : V) : D.connection (fun y => D.connection Z y a) x b = 0 := by
    have he : (fun y => D.connection Z y a) =ᶠ[𝓝 x] (fun _ : V => (0 : V)) :=
      aum.mono fun y hy => hy a
    have hd : DifferentiableAt ℝ (fun y => D.connection Z y a) x :=
      (differentiableAt_const (c := (0 : V))).congr_of_eventuallyEq he
    have hz := congrArg (fun c : V => D.aeZ b c x) he.self_of_nhds
    have hzero : D.aeZ b (0 : V) x = 0 := by
      simp [aO.aeZ, D.bbL,
        asL]
    rw [D.buP hd, he.fderiv_eq]
    simpa only [fderiv_const_apply, zero_apply, zero_add] using!
      hz.trans hzero
  have h := D.kIG
    (contDiffAt_const (c := u)) (contDiffAt_const (c := v)) hZ
  rw [aO.abO] at h
  change D.connection (fun y => D.connection Z y v) x u -
      D.connection (fun y => D.connection Z y u) x v -
        D.connection Z x (mlieBracket (𝓡 n) (fun _ : V => u) (fun _ : V => v) x) =
    D.curvature x u v (Z x) at h
  rw [hc, hc, aum.self_of_nhds] at h
  simpa using h.symm
theorem xav
    {g : RiemannianMetric n V} (D : aO g)
    {Z : V → V} {x : V} (hZ : ContDiffAt ℝ ∞ Z x)
    (aum : ∀ᶠ y in 𝓝 x, ∀ v : V, D.connection Z y v = 0)
    (u v w : V) : D.jW x u v w (Z x) = 0 := by
  rw [aO.jW, xau D hZ aum]
  simp
end
end PoincareMT.lN
end
