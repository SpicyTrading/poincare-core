/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.DiscreteSubset
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import PoincareCore.Part361
import PoincareCore.Part362
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ContDiffOn
local notation:max "Qf" => Continuous
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => AddCircle
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => ContDiff
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => IsCompact
local notation:max "Qq" => MDifferentiableAt
local notation:max "Qr" => NormedAddCommGroup
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => IntervalIntegrable
local notation:max "Qy" => ContMDiffAt
local notation:max "Qz" => HasDerivWithinAt
local notation:max "Ja" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
private theorem srU
    {n : ℕ} {M P : Type*} [Qb M] [Qb P]
    [T3Space M] [T3Space P] [Qm M] [Qv M]
    [Qm P] [Qv P] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    [Qc (Qa ℝ (Fin (n+1))) P] [Qd (𝓡 (n+1)) ∞ P]
    (g : RiemannianMetric n M) (G : RiemannianMetric (n+1) P)
    (e : (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n+1)⟯ P)
    (d7 : ∀ (z : M × ℝ) (v w : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      G.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e z w) =
        g.inner z.1 v.1 w.1 + v.2 * w.2)
    (u : P → ℝ) (v : M → ℝ) (hvalue : ∀ z : M × ℝ, u (e z) = v z.1)
    (S : Set M) :
    (∫ z in e '' (S ×ˢ Ioo (-(1/2 : ℝ)) (1/2)), u z ∂G.e6) =
      ∫ x in S, v x ∂g.e6 := by
  rw [(g.g6n G e d7).setIntegral_image_emb
    e.toHomeomorph.measurableEmbedding]
  simp_rw [hvalue]
  have hh := setIntegral_prod_mul (μ := g.e6) (ν := volume)
    v (fun _ : ℝ => (1 : ℝ)) S (Ioo (-(1/2 : ℝ)) (1/2))
  norm_num at hh ⊢
  exact hh
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
private theorem srV
    {M P : Type*} [Qb M] [Qb P]
    [T3Space M] [T3Space P] [Qm M] [Qv M]
    [Qm P] [Qv P] [PreconnectedSpace M] [PreconnectedSpace P]
    [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
    [Qc (Qa ℝ (Fin 3)) P] [Qd (𝓡 3) ∞ P]
    (g : RiemannianMetric 2 M) (D : aO g)
    (G : RiemannianMetric 3 P) (DG : aO G)
    (e : (M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ P)
    (d7 : ∀ (z : M × ℝ) (v w : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      G.inner (e z) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
        g.inner z.1 v.1 w.1 + v.2 * w.2)
    (hscalar : ∀ z : M × ℝ, DG.aF (e z) = D.aF z.1)
    (hc : mC g)
    (hsec : ∀ x (v w : Qh (𝓡 2) x), -1 ≤ D.oH x v w)
    (cX2 : ∀ x (v w : Qh (𝓡 3) x), -1 ≤ DG.oH x v w)
    (p : M) {C : ℝ}
    (hbound : (∫ z in G.ball (e (p,0)) 1, DG.aF z ∂G.e6) ≤ C) :
    (∫ x in g.ball p (1/2), max 0 (D.aF x) ∂g.e6) ≤
      C + 2 * akE 3 1 1 := by
  let : SecondCountableTopology M := g.secondCountableTopology
  have hcG := g.kGA G e d7 hc
  have hiP := G.cx5 hcG
    ((continuous_const (y := (0 : ℝ))).sup DG.ayr) (e (p,0)) 1
  have hiR := G.cx5 hcG DG.ayr (e (p,0)) 1
  have hiC := G.cx5 hcG (continuous_const (y := (2 : ℝ))) (e (p,0)) 1
  have hshift (z : P) : max 0 (DG.aF z) ≤ DG.aF z + 2 := by
    have hs := D.g6o
      (e.symm z).1 1 (hsec (e.symm z).1)
    have hid := hscalar (e.symm z)
    rw [e.apply_symm_apply] at hid
    norm_num at hs
    rw [hid]
    exact max_le (by linarith) (by linarith)
  have hP := integral_mono hiP (hiR.add hiC) hshift
  dsimp only [Pi.add_apply] at hP
  rw [integral_add hiR hiC, integral_const] at hP
  simp only [smul_eq_mul, measureReal_restrict_apply_univ] at hP
  have hv := G.gkG
    (e (p,0)) (by norm_num : 1 ≤ 3) hcG DG cX2 (by norm_num : (0 : ℝ) < 1)
  have hvol : (∫ z in G.ball (e (p,0)) 1, max 0 (DG.aF z) ∂G.e6) ≤
      C + 2 * akE 3 1 1 := by nlinarith
  rw [← srU g G e d7
    (fun z => max 0 (DG.aF z)) (fun x => max 0 (D.aF x))
    (fun z => by rw [hscalar z])]
  exact (setIntegral_mono_set hiP (Filter.Eventually.of_forall (fun _ => le_max_left _ _))
    (Filter.Eventually.of_forall (g.srW G e d7 p))).trans hvol
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
private theorem srX
    {M : Type*} [Qb M] [T3Space M] [Qm M] [Qv M]
    [PreconnectedSpace M] [Qc (Qa ℝ (Fin 2)) M]
    [Qd (𝓡 2) ∞ M] (g : RiemannianMetric 2 M) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x (v w : Qh (𝓡 2) x), -1 ≤ D.oH x v w)
    {C : ℝ}
    (kF : ∀ q : M, (∫ x in g.ball q (1/2), max 0 (D.aF x) ∂g.e6) ≤ C)
    (p : M) :
    (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤
      (⌈akE 2 1 3 / akE 2 1 (1/4)⌉₊ : ℝ) * C := by
  have hP := (continuous_const (y := (0 : ℝ))).sup D.ayr
  obtain ⟨q, _, hq⟩ := g.srY p
    (by norm_num : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) hc D hsec hP (fun _ => le_max_left _ _)
  have hiR := g.cx5 hc D.ayr p 1
  have hiP := g.cx5 hc hP p 1
  have hle := (integral_mono hiR hiP (fun _ => le_max_right _ _)).trans hq
  norm_num at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (kF q) (Nat.cast_nonneg _))
end PoincareMT.RiemannianMetric
universe u
theorem PoincareMT.srH :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [Qm M] [Qv M]
        [T3Space M] [Qc (Qa ℝ (Fin 2)) M]
        [Qd (𝓡 2) ∞ M]
        (g : PoincareMT.RiemannianMetric 2 M) (D : PoincareMT.aO g),
        PoincareMT.mC g →
        (∀ (x : M) (v w : Qh (𝓡 2) x),
          -1 ≤ D.oH x v w) →
        ∀ p : M,
          (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  classical
  obtain ⟨C₃, hC₃, aGy⟩ := PoincareMT.nMy.{0}
  let B : ℝ := C₃ + 2 * PoincareMT.RiemannianMetric.akE 3 1 1
  let N : ℕ := ⌈PoincareMT.RiemannianMetric.akE 2 1 3 /
    PoincareMT.RiemannianMetric.akE 2 1 (1/4)⌉₊
  have hB : 0 < B := by
    have hv := PoincareMT.RiemannianMetric.bl1
      (by norm_num : 1 ≤ 3) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1)
    dsimp [B]
    linarith
  refine ⟨(N : ℝ) * B + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ g D hc hsec p
  apply g.kGy D hc hsec ((N : ℝ) * B + 1) ?_ p
  intro Q _ _ _ _ _ _ _ h E hcQ kGB q
  let := PoincareMT.RiemannianMetric.aAN (n := 2) (M := Q)
  let := PoincareMT.RiemannianMetric.aKB (n := 2) (M := Q)
  let G := h.c69
  let DG := G.abj
  let e := PoincareMT.RiemannianMetric.bN9 (n := 2) (M := Q)
  have d7 := h.eHa
  have hcG := h.kGA G e d7 hcQ
  have hsG := h.srZ E kGB
  have hscalar := h.sr0 E
  have kF (z : Q) :
      (∫ x in h.ball z (1/2), max 0 (E.aF x) ∂h.e6) ≤ B := by
    exact h.srV E G DG e d7 hscalar hcQ kGB hsG z
      (aGy (Q × ℝ) G DG hcG hsG (e (z,0)))
  have hunit := h.srX E hcQ kGB kF q
  exact hunit.trans (le_add_of_nonneg_right (by norm_num))
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {k : ℕ} {N : Type*} [Qb N]
  [Qc (Qa ℝ (Fin k)) N] [Qd (𝓡 k) ∞ N]
  {a b : ℝ}
omit [Qd (𝓡 n) ∞ M] in
theorem uu6 (F : bY k N (Icc a b))
    (time : ℝ) {T : Set ℝ} (hT : IsOpen T) {O : Set M} (hO : IsOpen O)
    (dQ : ℝ × M → N)
    (aaV : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O))
    (r : ℝ) {f : aW → M}
    (hf : Qg (𝓡 2) (𝓡 n) 1 f pJ)
    (hfO : MapsTo f pJ O) {s : ℝ} (hs : s ∈ T) :
    (fun p => guV (n := n) F time dQ r f (s, p))
      =ᵐ[volume.restrict pJ]
        aE9 (F.metric (time + s)) r (fun p => dQ (s, f p)) := by
  rw [dAh]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  exact oAQ F time hT hO dQ aaV r hf hfO hs hp
theorem oAU (F : bY k N (Icc a b))
    (time : ℝ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hTF : ∀ s ∈ Ioo (-epsilon) epsilon, time + s ∈ Ioo a b)
    {O : Set M} (hO : IsOpen O) (dQ : ℝ × M → N)
    (aaV : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ
      (Ioo (-epsilon) epsilon ×ˢ O))
    (r : ℝ) {f : aW → M}
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) 1 f pJ)
    (hfO : MapsTo f pJ O) :
    let E := fun s p => aE9 (F.metric (time + s)) r
      (fun z => dQ (s, f z)) p
    IntegrableOn (fun p => deriv (fun s => E s p) 0) pJ volume ∧
      HasDerivAt (fun s => ∫ p in pJ, E s p)
        (∫ p in pJ, deriv (fun s => E s p) 0) 0 := by
  let E := fun s p => aE9 (F.metric (time + s)) r
    (fun z => dQ (s, f z)) p
  let H := guV (n := n) F time dQ r f
  let H' := lav (n := n) F time dQ r f
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  obtain ⟨hE, hD⟩ := uuX F time isOpen_Ioo hO hTF
    dQ aaV r hf hfO
  obtain ⟨hI, hder⟩ := uda
    (F := fun s p => H (s, p)) (F' := fun s p => H' (s, p)) hepsilon
    (fun s hs => hE.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hp => ⟨hs, hp⟩)) hD
    (fun s hs p hp => oAS F time isOpen_Ioo hO hTF
      dQ aaV r f hs p (hfO hp))
  have nQ : (fun p => H' (0, p)) =ᵐ[volume.restrict pJ]
      fun p => deriv (fun s => E s p) 0 := by
    rw [dAh]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    have hd : HasDerivAt (fun s => E s p) (H' (0, p)) 0 := by
      apply (oAS F time isOpen_Ioo hO hTF
        dQ aaV r f hzero p (hfO (interior_subset hp))).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
      exact (oAQ F time isOpen_Ioo hO dQ aaV r hf hfO hs hp).symm
    exact hd.deriv.symm
  refine ⟨hI.congr nQ, ?_⟩
  apply (hder.congr_deriv (integral_congr_ae nQ)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
  exact (integral_congr_ae
    (uu6 F time isOpen_Ioo hO dQ aaV r hf hfO hs)).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uhs
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    {r : ℝ} (hr : 0 < r)
    (hAc : Qg (𝓡 2) (𝓡 (n + 1)) 1 A.map pJ)
    (hAi : Qg (𝓡 2) (𝓡 (n + 1)) ∞ A.map ay3)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (P.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (P.flow.metric t) A.map p 1 1 ∧
        xZ (P.flow.metric t) A.map p 0 1 = 0)
    {c : ℝ} (hc : c ≠ 0) (zW : ∀ p ∈ pJ,
      (A.map p).2 = P.circle.quotient (c * p 1)) :
    ∀ p ∈ pJ,
      0 < cHF (P.flow.metric t) A.map p 0 0 ∧
      0 < cHF (P.flow.metric t) A.map p 1 1 ∧
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 (n + 1)) A.map pJ p) := by
  have ads := uuS P t hAc hAi hc zW
  have abP := oAL A r hAc hAi aD2
  intro p hp
  let d := mfderivWithin (𝓡 2) (𝓡 (n + 1)) A.map pJ p
  let e0 : aW := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 : aW := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let G := (P.flow.metric t).inner (A.map p)
  have h11 : 0 < G (d e1) (d e1) := (P.flow.metric t).pos _ _ (ads p hp)
  have hdiag := (abP p hp).1
  have h00 : 0 < G (d e0) (d e0) := by
    have hpos := mul_pos (inv_pos.mpr hr) h11
    change 0 < r⁻¹ * cHF (P.flow.metric t) A.map p 1 1 at hpos
    rw [← hdiag] at hpos
    exact (mul_pos_iff_of_pos_left hr).mp hpos
  have h01 : G (d e0) (d e1) = 0 := (abP p hp).2
  have h10 : G (d e1) (d e0) = 0 :=
    ((P.flow.metric t).symm _ _ _).trans h01
  refine ⟨h00, h11, ?_⟩
  have hdecomp (v : aW) : v = v 0 • e0 + v 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hd (v : aW) : d v = v 0 • d e0 + v 1 • d e1 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hdecomp]
  have hker (v : aW) (hv : d v = 0) : v = 0 := by
    have h0 := congrArg (fun w => G w (d e0)) hv
    have h1 := congrArg (fun w => G w (d e1)) hv
    rw [hd v] at h0 h1
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      h10, h01, mul_zero, zero_add, add_zero, map_zero, zero_apply] at h0 h1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_right h00.ne'
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_right h11.ne'
    rw [hdecomp v, hv0, hv1, zero_smul, zero_smul, add_zero]
  intro v w hvw
  exact sub_eq_zero.mp (hker (v - w) (by rw [map_sub, hvw, sub_self]))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT
theorem ovH {M : Type*} (f g : aW → M)
    (c : ℝ → M) (hc : Function.Periodic c c9) (y : ℝ)
    (hf : ∀ x : ℝ, f (g8 x y) = c x)
    (hg : ∀ x : ℝ, g (g8 x y) = c (x + c9 / 2)) :
    ∀ x ∈ Icc (0 : ℝ) c9,
      cZV f g (g8 x y) = c x := by
  intro x hx
  have hh : c9 / 2 + c9 / 2 = c9 := by ring
  by_cases hx0 : x = 0
  · subst x
    rw [(h6Y f g y).1, hg, hh]
    simpa only [zero_add] using hc 0
  by_cases hxP : x = c9
  · subst x
    rw [(h6Y f g y).2, hg, hh]
  · have hxi : (g8 x y) 0 ∈ Ioo (0 : ℝ) c9 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxP⟩
    rw [juL f g hxi, hf]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem uo0 {m : ℕ} {O : Set aW} (hO : IsOpen O)
    {u v : aW → Qa ℝ (Fin m)}
    {W V : Fin 2 → aW → Qa ℝ (Fin m)}
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) O)
    (hv : ∀ i j, aaK i (fun p => V i p j) (fun p => v p j) O)
    (heq : u =ᵐ[volume.restrict O] v) :
    ∀ i, W i =ᵐ[volume.restrict O] V i := by
  intro i
  have jU (j : Fin m) : (fun p => W i p j) =ᵐ[volume.restrict O]
      (fun p => V i p j) := by
    have h := bWv
      (heq.mono fun p hp => congrArg (fun x : Qa ℝ (Fin m) => x j) hp)
      (Eventually.of_forall fun _ => rfl) (hw i j)
    exact aaK.ae_eq hO h (hv i j)
      (((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hW i)).locallyIntegrable (by norm_num))
      (((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hV i)).locallyIntegrable (by norm_num))
  filter_upwards [ae_all_iff.mpr jU] with p hp
  exact PiLp.ext hp
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
theorem oyD
    (g : RiemannianMetric n M) (e : M → Qa ℝ (Fin m))
    (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (Q : M → Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hQ : ∀ (q : M) (v : Qh (𝓡 n) q),
      Q q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) =
        g.inner q v v)
    (b : M) {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) b).target)
    (v : Qa ℝ (Fin n)) :
    Q ((extChartAt (𝓡 n) b).symm y)
        (fderiv ℝ (e ∘ (extChartAt (𝓡 n) b).symm) y v)
        (fderiv ℝ (e ∘ (extChartAt (𝓡 n) b).symm) y v) =
      g.c7 (extChartAt (𝓡 n) b).symm y v v := by
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) b y hy).contMDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hy)
  have hd := mfderiv_comp y ((he _).mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  rw [hd]
  exact hQ _ _
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
local notation "D" => Set.ofPred (fun p : aW =>
  p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1)
local notation "half" => c9 / 2
local notation "v" => g8 (c9 / 2) 0
theorem ovG
    {f g : aW → M}
    (hf : Qg (𝓡 2) (𝓡 n) 1 f D) (hg : Qg (𝓡 2) (𝓡 n) 1 g D)
    (hleft : EqOn f (fun p => g (p + v))
      {p : aW | p 0 ∈ Ioo (0 : ℝ) half ∧ p 1 ∈ Icc (0 : ℝ) 1})
    (hright : EqOn f (fun p => g (p - v))
      {p : aW | p 0 ∈ Ioo half c9 ∧ p 1 ∈ Icc (0 : ℝ) 1}) :
    Qg (𝓡 2) (𝓡 n) 1 (cZV f g) pJ := by
  have hP : 0 < c9 := by unfold c9; positivity
  intro p hp
  by_cases hp0 : p 0 = 0
  · let O : Set aW := {q | q 0 < half}
    have hO : O ∈ 𝓝 p := (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by change p 0 < half; rw [hp0]; exact half_pos hP)
    have hm : MapsTo (fun q : aW => q + v) (pJ ∩ O) D := by
      intro q hq
      change (q + v) 0 ∈ Ioo (0 : ℝ) c9 ∧ (q + v) 1 ∈ Icc (0 : ℝ) 1
      simp only [PiLp.add_apply, g8, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_zero]
      have hqx : q 0 < half := hq.2
      exact ⟨⟨by linarith [hq.1.1], by linarith⟩, hq.1.2.2⟩
    have hpO : p ∈ pJ ∩ O := ⟨hp, mem_of_mem_nhds hO⟩
    have hs : Qn (𝓡 2) (𝓡 2) 1 (fun q : aW => q + v) :=
      (contDiff_id.add contDiff_const).contMDiff
    have hc := (hg (p + v) (hm hpO)).comp p (hs p).contMDiffWithinAt hm
    have hc' := hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hO))
    apply hc'.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqO
    change cZV f g q = g (q + v)
    by_cases hq0 : q 0 = 0
    · simp only [cZV, if_pos hq0]
    · have hqP : q 0 ≠ c9 := by intro h; change q 0 < half at hqO; linarith
      simp only [cZV, if_neg hq0, if_neg hqP]
      exact hleft ⟨⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hqO⟩, hq.2.2⟩
  by_cases hpP : p 0 = c9
  · let O : Set aW := {q | half < q 0}
    have hO : O ∈ 𝓝 p := (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (by change half < p 0; rw [hpP]; linarith)
    have hm : MapsTo (fun q : aW => q - v) (pJ ∩ O) D := by
      intro q hq
      change (q - v) 0 ∈ Ioo (0 : ℝ) c9 ∧ (q - v) 1 ∈ Icc (0 : ℝ) 1
      simp only [PiLp.sub_apply, g8, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero]
      have hqx : half < q 0 := hq.2
      exact ⟨⟨by linarith, by linarith [hq.1.2.1]⟩, hq.1.2.2⟩
    have hpO : p ∈ pJ ∩ O := ⟨hp, mem_of_mem_nhds hO⟩
    have hs : Qn (𝓡 2) (𝓡 2) 1 (fun q : aW => q - v) :=
      (contDiff_id.sub contDiff_const).contMDiff
    have hc := (hg (p - v) (hm hpO)).comp p (hs p).contMDiffWithinAt hm
    have hc' := hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hO))
    apply hc'.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqO
    change cZV f g q = g (q - v)
    have hq0 : q 0 ≠ 0 := by intro h; change half < q 0 at hqO; linarith
    by_cases hqP : q 0 = c9
    · simp only [cZV, if_neg hq0, if_pos hqP]
    · simp only [cZV, if_neg hq0, if_neg hqP]
      exact hright ⟨⟨hqO, lt_of_le_of_ne hq.2.1 hqP⟩, hq.2.2⟩
  · have hx : p 0 ∈ Ioo (0 : ℝ) c9 :=
      ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), lt_of_le_of_ne hp.2.1 hpP⟩
    have hO : {q : aW | q 0 ∈ Ioo (0 : ℝ) c9} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage (by fun_prop)).mem_nhds hx
    have hc : ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 f pJ p :=
      (hf p ⟨hx, hp.2.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqx
        exact ⟨hqx, hq.2.2⟩)
    apply hc.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO] with q hq
    exact juL f g hq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory Topology
namespace PoincareMT
theorem upE {m : ℕ} {M : Type*} [Qb M]
    (e : M → Qa ℝ (Fin m)) (hei : IsEmbedding e)
    (Q : M → Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hQ : Qf Q) {bound : ℝ} (hb : ∀ q, ‖Q q‖ ≤ bound)
    {K : Set aW} (f : aW → M)
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (hf : MemLp (e ∘ f) 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K)) :
    (∫ z in K, (Q (f z) (V 0 z) (V 0 z) + Q (f z) (V 1 z) (V 1 z)) / 2) ≤
      (bound / 2) * ∫ z in K, ∑ i : Fin 2, ‖V i z‖ ^ 2 := by
  let : TopologicalSpace.PseudoMetrizableSpace M := hei.isInducing.pseudoMetrizableSpace
  have hfm : AEStronglyMeasurable f (volume.restrict K) :=
    hei.aestronglyMeasurable_comp_iff.mp hf.aestronglyMeasurable
  have zQ := ouH Q hQ hb f hfm V hV
  have hnorm : IntegrableOn (fun z => ∑ i : Fin 2, ‖V i z‖ ^ 2) K := by
    simp only [Fin.sum_univ_two]
    exact (hV 0).norm.integrable_sq.add (hV 1).norm.integrable_sq
  rw [← integral_const_mul]
  apply integral_mono_ae zQ (hnorm.const_mul (bound / 2))
  exact ae_of_all _ fun z => by
    have hcol (i : Fin 2) : Q (f z) (V i z) (V i z) ≤ bound * ‖V i z‖ ^ 2 := by
      have hop := (Q (f z)).le_opNorm₂ (V i z) (V i z)
      have hbound := mul_le_mul_of_nonneg_right (hb (f z)) (sq_nonneg ‖V i z‖)
      rw [Real.norm_eq_abs] at hop
      nlinarith [le_abs_self (Q (f z) (V i z) (V i z))]
    simp only [Fin.sum_univ_two]
    nlinarith [hcol 0, hcol 1]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "S" => interior pJ
theorem oAz {x r : ℝ}
    (hr0 : 0 ≤ r) (hx : r < x) (hP : x + r < c9) (hr : r < 1)
    (u v dP6 dP7 : aW → ℝ) (cz1 cz2 : ℝ → ℝ) (i : Fin 2)
    (ho : Qj cz1 (Icc (0 : ℝ) c9))
    (hn : Qj cz2 (Icc (0 : ℝ) c9))
    (heq : EqOn cz1 cz2 (Icc 0 c9 \ Icc (x - r) (x + r)))
    (alh : ∀ (test : aW → ℝ), Ql ℝ 1 test →
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        v z * test z + u z * fderiv ℝ test z (basis i)) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        dP7 (z + g8 x 0) * test z +
          dP6 (z + g8 x 0) * fderiv ℝ test z (basis i)) +
      (basis 1) i *
        ((∫ s in (-r)..r, cz1 (s + x) * test (s • basis 0)) -
          ∫ s in (-r)..r, cz2 (s + x) * test (s • basis 0)))
    (phi : aW → ℝ) (jw : Ql ℝ 1 phi) :
    (∫ p in closedBall (g8 x 0) r ∩ S,
      v (p - g8 x 0) * phi p +
        u (p - g8 x 0) * fderiv ℝ phi p (basis i)) =
      (∫ p in closedBall (g8 x 0) r ∩ S,
        dP7 p * phi p + dP6 p * fderiv ℝ phi p (basis i)) +
      (basis 1) i *
        ((∫ y in Icc (0 : ℝ) c9, cz1 y * phi (g8 y 0)) -
          ∫ y in Icc (0 : ℝ) c9, cz2 y * phi (g8 y 0)) := by
  have hc : Qf (fun y : ℝ => phi (g8 y 0)) := by
    apply jw.continuous.comp
    have hd : Ql ℝ 1 (fun y : ℝ => g8 y 0) := by
      apply contDiff_euclidean.mpr
      intro j
      fin_cases j
      · exact contDiff_id
      · exact contDiff_const
    exact hd.continuous
  have aqc := uul hr0 (by linarith : 0 ≤ x - r) hP.le
    ((ho.mul hc.continuousOn).integrableOn_compact isCompact_Icc)
    ((hn.mul hc.continuousOn).integrableOn_compact isCompact_Icc)
    (fun y hy => congrArg (fun t => t * phi (g8 y 0)) (heq hy))
  simp only [Pi.mul_apply] at aqc
  have w8 (s : ℝ) : s • basis 0 + g8 x 0 = g8 (s + x) 0 := by
    ext j
    fin_cases j <;> simp [g8, EuclideanSpace.basisFun_apply]
  rw [k86 hx hP hr,
    k86 hx hP hr, aqc]
  simpa only [add_sub_cancel_right, fderiv_comp_add_right, w8] using
    alh (fun z => phi (z + g8 x 0))
      (jw.comp (contDiff_id.add contDiff_const))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "K" => pJ
local notation "S" => interior pJ
local notation "a" => c9 / 2
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
theorem oAc
    {X E : Type*} [Qm X] [Qr E] [NormedSpace ℝ E]
    [CompleteSpace E] {mu : Measure X} {q : X → aW}
    (hq : Measurable q) (hK : ∀ᵐ x ∂mu, q x ∈ K)
    (j8 : ∀ᵐ x ∂mu, q x 0 ≠ a) {F : X → E} (hF : Integrable F mu)
    {f g : aW → ℝ} (hf : Ql ℝ 1 f) (hg : Ql ℝ 1 g) :
    Tendsto (fun j => ∫ x, clE j f g (q x) • F x ∂mu) atTop
      (𝓝 (∫ x, cQD f g (q x) • F x ∂mu)) := by
  obtain ⟨C, -, hC⟩ := k91 hf.continuous hg.continuous
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖F x‖)
  · intro j
    have hm := (h8d hf hg j).continuous.measurable.comp hq
    exact hm.aestronglyMeasurable.smul hF.aestronglyMeasurable
  · exact hF.norm.const_mul C
  · intro j
    filter_upwards [hK] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC j (q x) hx) (norm_nonneg _)
  · filter_upwards [j8] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [jvQ hf hg hx 0] with j hj
    rw [hj.1]
theorem oAd
    {X E : Type*} [Qm X] [Qr E] [NormedSpace ℝ E]
    [CompleteSpace E] {mu : Measure X} {q : X → aW}
    (hq : Measurable q) (hK : ∀ᵐ x ∂mu, q x ∈ K)
    (j8 : ∀ᵐ x ∂mu, q x 0 ≠ a) {F : X → E} (hF : Integrable F mu)
    {f g : aW → ℝ} (hf : Ql ℝ 1 f) (hg : Ql ℝ 1 g) (i : Fin 2)
    (hmatch : i = 1 ∨
      ∀ s ∈ Icc (0 : ℝ) 1, f (g8 a s) = g (g8 a s)) :
    Tendsto (fun j => ∫ x, fderiv ℝ (clE j f g) (q x) (ei i) • F x ∂mu) atTop
      (𝓝 (∫ x, cQD (fun p => fderiv ℝ f p (ei i))
        (fun p => fderiv ℝ g p (ei i)) (q x) • F x ∂mu)) := by
  obtain ⟨C, -, hC⟩ := utM hf hg i hmatch
  apply tendsto_integral_of_dominated_convergence (fun x => C * ‖F x‖)
  · intro j
    have hc : Qf (fun p => fderiv ℝ (clE j f g) p (ei i)) :=
      ((h8d hf hg j).continuous_fderiv (by simp)).clm_apply
        continuous_const
    exact (hc.measurable.comp hq).aestronglyMeasurable.smul hF.aestronglyMeasurable
  · exact hF.norm.const_mul C
  · intro j
    filter_upwards [hK] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC j (q x) hx) (norm_nonneg _)
  · filter_upwards [j8] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [jvQ hf hg hx i] with j hj
    rw [hj.2]
theorem feF :
    (∀ᵐ p ∂volume.restrict S, p ∈ K) ∧
      ∀ᵐ p ∂volume.restrict S, p 0 ≠ a := by
  constructor
  · exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => interior_subset hp
  · apply ae_restrict_of_ae
    apply ae_iff.mpr
    simpa only [not_not] using k9T a
theorem usY {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) c9), g8 x s ∈ K) ∧
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) c9), g8 x s 0 ≠ a := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ⟨hx.1, hx.2, hs⟩
  · apply ae_restrict_of_ae
    apply ae_iff.mpr
    simp only [g8, Matrix.cons_val_zero, not_not]
    exact measure_singleton a
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
variable {E : Type*} [Qr E] [NormedSpace ℝ E]
def guN (x r : ℝ) (V : Fin 2 → aW → E) (theta : ℝ) : E :=
  (-r * Real.sin theta) • V 0 (r • lO theta + g8 x 0) +
    (r * Real.cos theta) • V 1 (r • lO theta + g8 x 0)
def fKB (x rho : ℝ) (V : Fin 2 → aW → E) (p : aW) : E :=
  guN x (rho * Real.exp (-p 1)) V (p 0 / 2)
theorem oz2 (x rho : ℝ) (V : Fin 2 → aW → E) (p : aW) :
    fKB x rho V p =
      (-rho * Real.exp (-p 1) * Real.sin (p 0 / 2)) • V 0 (bLK x rho p) +
        (rho * Real.exp (-p 1) * Real.cos (p 0 / 2)) • V 1 (bLK x rho p) := by
  simp only [fKB, guN, bLK, neg_mul, add_comm]
private theorem oz3 (f : aW → ℝ) (hf : Qf f) :
    MemLp f ∞ (volume.restrict S) := by
  obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn hf.continuousOn
  apply memLp_top_of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  exact hC p (interior_subset hp)
theorem usK (x : ℝ) {rho : ℝ} (jD : 0 < rho)
    (V : Fin 2 → aW → E)
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (cQC x rho))) :
    MemLp (fKB x rho V) 2 (volume.restrict S) := by
  have h0 := oz3
    (fun p : aW => -rho * Real.exp (-p 1) * Real.sin (p 0 / 2)) (by fun_prop)
  have h1 := oz3
    (fun p : aW => rho * Real.exp (-p 1) * Real.cos (p 0 / 2)) (by fun_prop)
  rw [show fKB x rho V = (fun p =>
    (-rho * Real.exp (-p 1) * Real.sin (p 0 / 2)) • V 0 (bLK x rho p) +
      (rho * Real.exp (-p 1) * Real.cos (p 0 / 2)) • V 1 (bLK x rho p)) from
    funext (oz2 x rho V)]
  exact (MemLp.smul (oz4 x jD (hV 0)) h0).add
      (MemLp.smul (oz4 x jD (hV 1)) h1)
theorem usL (x rho : ℝ) (V : Fin 2 → aW → E)
    (p : aW) :
    ‖fKB x rho V p‖ ^ 2 ≤
      2 * (rho * Real.exp (-p 1)) ^ 2 *
        (‖V 0 (bLK x rho p)‖ ^ 2 +
          ‖V 1 (bLK x rho p)‖ ^ 2) := by
  let r := rho * Real.exp (-p 1)
  let t := p 0 / 2
  let W := fun i => V i (bLK x rho p)
  let u := (-r * Real.sin t) • W 0
  let v := (r * Real.cos t) • W 1
  have hu : ‖u‖ ≤ |r| * ‖W 0‖ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one t)) (norm_nonneg _)
  have hv : ‖v‖ ≤ |r| * ‖W 1‖ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one t)) (norm_nonneg _)
  have hu2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hu
  have hv2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv
  simp only [mul_pow, sq_abs] at hu2 hv2
  have hs := (sq_le_sq₀ (norm_nonneg (u + v))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le u v)
  rw [oz2, neg_mul]
  change ‖u + v‖ ^ 2 ≤ 2 * r ^ 2 * (‖W 0‖ ^ 2 + ‖W 1‖ ^ 2)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
theorem usM (x rho s : ℝ) (V : Fin 2 → aW → E) :
    (∫ t in Icc (0 : ℝ) c9,
      ‖fKB x rho V (g8 t s)‖ ^ 2) =
      2 * ∫ theta in Icc (0 : ℝ) Real.pi,
        ‖guN x (rho * Real.exp (-s)) V theta‖ ^ 2 := by
  have hT : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  change (∫ t in Icc (0 : ℝ) c9,
    ‖guN x (rho * Real.exp (-s)) V (t / 2)‖ ^ 2) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_div
      (fun theta => ‖guN x (rho * Real.exp (-s)) V theta‖ ^ 2)
      (by norm_num : (2 : ℝ) ≠ 0)]
  rw [zero_div, show c9 / 2 = Real.pi by unfold c9; ring,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  rfl
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem usO
    (b q : ℝ → ℝ) (hb : Monotone b) (hq : Ql ℝ 1 q)
    {x d T D : ℝ} (hx : 0 < x) (hT : x < T) (hd : 0 < d)
    (hq0 : q 0 = 1) (hqT : q T = 1) (hqx : q x = 0)
    (hqle : ∀ t, q t ≤ 1)
    (dlH : ∀ t ∈ Icc (0 : ℝ) d, q t = 1)
    (uuA : ∀ t ∈ Icc (T - d) T, q t = 1)
    (hleft : AntitoneOn q (Icc (0 : ℝ) x)) (hright : MonotoneOn q (Icc x T))
    (p8 : b (T - d) = b (-d) + D) :
    (b d - b (-d)) ^ 2 ≤
      (D - ∫ t in Icc (0 : ℝ) T, deriv q t * b t) ^ 2 := by
  have hdc : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hI (a c : ℝ) : Qw (fun t => deriv q t * b t) volume a c :=
    hb.intervalIntegrable.continuousOn_mul hdc.continuousOn
  have avp (a c : ℝ) : (∫ t in a..c, deriv q t) = q c - q a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hq.differentiable (by simp) t).hasDerivAt) (hdc.intervalIntegrable a c)
  have h8j (t : ℝ) (ht : q t = 1) : deriv q t = 0 := by
    apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun s => by rw [ht]; exact hqle s)
  have hl (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : deriv q t ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hleft.derivWithin_nonpos
  have hr (t : ℝ) (ht : t ∈ Ioo x T) : 0 ≤ deriv q t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hright.derivWithin_nonneg
  have hL : (∫ t in (0 : ℝ)..x, deriv q t * b t) ≤ -b d := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..x, deriv q t * b d := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le (hI 0 x)
          ((hdc.intervalIntegrable 0 x).mul_const _)
        intro t ht
        by_cases htt : d ≤ t
        · exact mul_le_mul_of_nonpos_left (hb htt) (hl t ht)
        · rw [h8j t (dlH t ⟨ht.1.le, by linarith⟩)]
          simp
      _ = _ := by rw [intervalIntegral.integral_mul_const, avp, hqx, hq0]; ring
  have hR : (∫ t in x..T, deriv q t * b t) ≤ b (T - d) := by
    calc
      _ ≤ ∫ t in x..T, deriv q t * b (T - d) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le (hI x T)
          ((hdc.intervalIntegrable x T).mul_const _)
        intro t ht
        by_cases htt : t ≤ T - d
        · exact mul_le_mul_of_nonneg_left (hb htt) (hr t ht)
        · rw [h8j t (uuA t ⟨by linarith, ht.2.le⟩)]
          simp
      _ = _ := by rw [intervalIntegral.integral_mul_const, avp, hqx, hqT]; ring
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x T)
  have hn : 0 ≤ b d - b (-d) := sub_nonneg.mpr (hb (by linarith))
  have aqc : b d - b (-d) ≤ D - (∫ t in (0 : ℝ)..T, deriv q t * b t) := by
    rw [p8] at hR
    linarith
  have hsq := (sq_le_sq₀ hn (hn.trans aqc)).mpr aqc
  simpa only [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T),
    ← integral_Icc_eq_integral_Ioc] using hsq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
namespace PoincareMT
theorem k7k {n : ℕ}
    (G : Qa ℝ (Fin (n + 1)) →L[ℝ]
      Qa ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (v : Qa ℝ (Fin (n + 1))) (hv : 0 < G v v) :
    ∃ B : Qa ℝ (Fin (n + 1)) ≃L[ℝ] Qa ℝ (Fin (n + 1)),
      B (EuclideanSpace.single 0 1) = v ∧
      ∀ z, G v (B z) = G v v * z 0 := by
  let E := Qa ℝ (Fin (n + 1))
  let L : E →L[ℝ] ℝ := (G v v)⁻¹ • G v
  have hLv : L v = 1 := by
    change (G v v)⁻¹ * G v v = 1
    exact inv_mul_cancel₀ hv.ne'
  have hLs : Surjective L := by
    intro t
    refine ⟨t • v, ?_⟩
    rw [map_smul, hLv, smul_eq_mul, mul_one]
  have hdim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hLs, finrank_top, Module.finrank_self] at hdim
  have bsr : 1 + Module.finrank ℝ L.ker = n + 1 := by
    simpa only [E, finrank_euclideanSpace_fin] using hdim
  have hker : Module.finrank ℝ L.ker = Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  let K : L.ker ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq hker
  let A : (ℝ × L.ker) ≃L[ℝ] E := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr K).trans
    ((Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).trans
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))).symm)
  have hA (z : ℝ × L.ker) : A z 0 = z.1 := rfl
  have aIK (t : ℝ) : A (t, 0) = EuclideanSpace.single 0 t := by
    ext i
    change Fin.cons (α := fun _ : Fin (n + 1) => ℝ) t (K 0) i = _
    rw [map_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  let P : (ℝ × L.ker) →L[ℝ] E :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coprod L.ker.subtypeL
  have hP (z : ℝ × L.ker) : P z = z.1 • v + z.2 := rfl
  have hLP (z : ℝ × L.ker) : L (P z) = z.1 := by
    rw [hP, map_add, map_smul, hLv, smul_eq_mul, mul_one]
    have hz : L (z.2 : E) = 0 := z.2.property
    rw [hz, add_zero]
  have hPb : Bijective P := by
    constructor
    · intro z w hzw
      have fO : z.1 = w.1 := by simpa only [hLP] using congrArg L hzw
      apply Prod.ext fO
      apply Subtype.ext
      have hh := hzw
      rw [hP, hP, fO] at hh
      exact add_left_cancel hh
    · intro z
      have hz : z - L z • v ∈ L.ker := by
        change L (z - L z • v) = 0
        rw [map_sub, map_smul, hLv, smul_eq_mul, mul_one, sub_self]
      refine ⟨(L z, ⟨z - L z • v, hz⟩), ?_⟩
      rw [hP]
      dsimp only
      abel
  let Q : (ℝ × L.ker) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective P.toLinearMap hPb).toContinuousLinearEquiv
  let B := A.symm.trans Q
  have hQ (z : ℝ × L.ker) : Q z = P z := rfl
  refine ⟨B, ?_, ?_⟩
  · rw [← aIK 1]
    change Q (A.symm (A (1, 0))) = v
    rw [A.symm_apply_apply, hQ, hP]
    simp
  · intro z
    have hh := hLP (A.symm z)
    have fO : (A.symm z).1 = z 0 := by
      rw [← hA, A.apply_symm_apply]
    rw [fO] at hh
    change (G v v)⁻¹ * G v (B z) = z 0 at hh
    have he := congrArg (fun t : ℝ => G v v * t) hh
    simpa only [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul] using he
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
private theorem ut9
    (u : ℕ → aW → ℝ) (hu : ∀ j, MemLp (u j) 2 mu)
    (rho : aW → ℝ) (jD : Qf rho)
    (hpos : ∀ p ∈ S, 0 < rho p) (h01 : ∀ p, rho p ∈ Icc (0 : ℝ) 1)
    (hF : ∀ j, MemLp (fun p => rho p * u j p) 2 volume)
    {U : Lp ℝ 2 mu} {Z : Lp ℝ 2 (volume : Measure aW)}
    (hw : aLL (fun j => (hu j).toLp (u j)) U)
    (hs : Tendsto (fun j => (hF j).toLp (fun p => rho p * u j p)) atTop (𝓝 Z)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ p ∂mu, Tendsto (fun j => u (k j) p) atTop (𝓝 (U p)) := by
  have htop : MemLp rho ⊤ mu := memLp_top_of_bound jD.aestronglyMeasurable 1
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h01 p).1]
      using (h01 p).2))
  let L : Lp ℝ 2 mu →L[ℝ] Lp ℝ 2 mu :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL mu ⊤ 2 2 (htop.toLp rho)
  have hL (v : Lp ℝ 2 mu) :
      (L v : aW → ℝ) =ᵐ[mu] fun p => rho p * v p := by
    change (ContinuousLinearMap.lsmul ℝ ℝ).holder 2 (htop.toLp rho) v =ᵐ[mu] _
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (htop.toLp rho) v,
      htop.coeFn_toLp] with p hp hpr
    simp only [hp, hpr, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hmu : mu ≤ (1 : ℝ≥0∞) • volume := by
    simpa only [one_smul] using (Measure.restrict_le_self : mu ≤ volume)
  let R : Lp ℝ 2 (volume : Measure aW) →L[ℝ] Lp ℝ 2 mu :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hmu
  have hR (v : Lp ℝ 2 (volume : Measure aW)) :
      (R v : aW → ℝ) =ᵐ[mu] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hmu v
  have heq (j : ℕ) : R ((hF j).toLp (fun p => rho p * u j p)) = L ((hu j).toLp (u j)) := by
    apply Lp.ext
    filter_upwards [hR ((hF j).toLp (fun p => rho p * u j p)),
      ae_restrict_of_ae (hF j).coeFn_toLp, hL ((hu j).toLp (u j)), (hu j).coeFn_toLp]
      with p hp hpf hpl hpu
    rw [hp, hpf, hpl, hpu]
  have awx : Tendsto (fun j => L ((hu j).toLp (u j))) atTop (𝓝 (R Z)) :=
    ((R.continuous.tendsto Z).comp hs).congr' (Eventually.of_forall heq)
  have aaj : aLL (fun j => L ((hu j).toLp (u j))) (L U) :=
    fun A => hw (A.comp L)
  have hlim : L U = R Z := jis awx aaj
  have hZ : ∀ᵐ p ∂mu, Z p = rho p * U p := by
    filter_upwards [hL U, hR Z] with p hp hq
    rw [hlim] at hp
    exact hq.symm.trans hp
  obtain ⟨k, hk, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  refine ⟨k, hk, ?_⟩
  have hcoe : ∀ᵐ p ∂volume, ∀ j,
      ((hF (k j)).toLp (fun p => rho p * u (k j) p)) p = rho p * u (k j) p :=
    ae_all_iff.mpr (fun j => (hF (k j)).coeFn_toLp)
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_of_ae hcoe, hZ,
    ae_restrict_mem isOpen_interior.measurableSet] with p hp hrep hz hpS
  have hm : Tendsto (fun j => rho p * u (k j) p) atTop (𝓝 (rho p * U p)) := by
    rw [← hz]
    exact hp.congr' (Eventually.of_forall hrep)
  simpa only [mul_div_cancel_left₀ _ (hpos p hpS).ne'] using hm.div_const (rho p)
private theorem oAF (f : aW → ℝ) (hf : MemLp f 2 mu) :
    ‖hf.toLp f‖ ^ 2 = ∫ p in S, (f p) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp
  simp only [real_inner_self_eq_norm_sq, hp, Real.norm_eq_abs, sq_abs]
theorem uta
    (u : ℕ → aW → ℝ) (V : ℕ → Fin 2 → aW → ℝ)
    (hu : ∀ j, MemLp (u j) 2 mu) (hV : ∀ j i, MemLp (V j i) 2 mu)
    (hw : ∀ j i, aaK i (V j i) (u j) S)
    {A C : ℝ} (hA : ∀ j, (∫ p in S, (u j p) ^ 2) ≤ A)
    (hC : ∀ j i, (∫ p in S, (V j i p) ^ 2) ≤ C) :
    ∃ (k : ℕ → ℕ) (U : Lp ℝ 2 mu) (W : Fin 2 → Lp ℝ 2 mu),
      StrictMono k ∧ aLL (fun j => (hu (k j)).toLp (u (k j))) U ∧
      (∀ i, aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i)) ∧
      (∀ᵐ p ∂mu, Tendsto (fun j => u (k j) p) atTop (𝓝 (U p))) ∧
      ∀ i, aaK i (W i) U S := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let H (j : ℕ) : aLN 2 (u j) S :=
    { memLp := hu j
      ak8 := fun p => WithLp.toLp 2 (fun i => V j i p)
      aJC := hV j
      aWg := hw j }
  obtain ⟨rho, jD, hpos, h01, -, hF, hcompact⟩ :=
    utT u H hA hC
  obtain ⟨Z, -, k0, hk0, hZ⟩ := hcompact.isSeqCompact
    (fun j => subset_closure (mem_range_self j))
  have jhC (j : ℕ) : ‖(hu j).toLp (u j)‖ ≤ Real.sqrt (max A 0) := by
    apply Real.le_sqrt_of_sq_le
    rw [oAF]
    exact (hA j).trans (le_max_left _ _)
  have oAG (j : ℕ) (i : Fin 2) : ‖(hV j i).toLp (V j i)‖ ≤ Real.sqrt (max C 0) := by
    apply Real.le_sqrt_of_sq_le
    rw [oAF]
    exact (hC j i).trans (le_max_left _ _)
  obtain ⟨U, k1, hk1, hU⟩ := fKc
    (fun j => (hu (k0 j)).toLp (u (k0 j))) (fun j => jhC (k0 j))
  obtain ⟨W0, k2, hk2, hW0⟩ := fKc
    (fun j => (hV (k0 (k1 j)) 0).toLp (V (k0 (k1 j)) 0))
    (fun j => oAG (k0 (k1 j)) 0)
  obtain ⟨W1, k3, hk3, hW1⟩ := fKc
    (fun j => (hV (k0 (k1 (k2 j))) 1).toLp (V (k0 (k1 (k2 j))) 1))
    (fun j => oAG (k0 (k1 (k2 j))) 1)
  let k' := k0 ∘ k1 ∘ k2 ∘ k3
  have hU' : aLL (fun j => (hu (k' j)).toLp (u (k' j))) U :=
    fun L => ((hU L).comp hk2.tendsto_atTop).comp hk3.tendsto_atTop
  have hZ' : Tendsto (fun j => (hF (k' j)).toLp (fun p => rho p * u (k' j) p))
      atTop (𝓝 Z) := ((hZ.comp hk1.tendsto_atTop).comp hk2.tendsto_atTop).comp hk3.tendsto_atTop
  obtain ⟨k4, hk4, hae⟩ := ut9
    (fun j => u (k' j)) (fun j => hu (k' j)) rho jD.continuous hpos h01
    (fun j => hF (k' j)) hU' hZ'
  let k := k' ∘ k4
  let W : Fin 2 → Lp ℝ 2 mu := ![W0, W1]
  have huf : aLL (fun j => (hu (k j)).toLp (u (k j))) U :=
    fun L => (hU' L).comp hk4.tendsto_atTop
  have hVf (i : Fin 2) :
      aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i) := by
    fin_cases i
    · intro L
      exact ((hW0 L).comp hk3.tendsto_atTop).comp hk4.tendsto_atTop
    · intro L
      exact (hW1 L).comp hk4.tendsto_atTop
  refine ⟨k, U, W, (hk0.comp (hk1.comp (hk2.comp hk3))).comp hk4, huf, hVf, hae, ?_⟩
  intro i phi jw hc hs
  let azE := fun p : aW => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 mu :=
    (jw.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdp : MemLp azE 2 mu :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  have hid := h7e (hVf i) huf
    (bqv (F := ℝ) azE hdp) (bqv phi hp) (fun j => by
      simpa only [dPN, azE, smul_eq_mul, mul_comm] using hw (k j) i phi jw hc hs)
  simpa only [dmu, azE, smul_eq_mul, mul_comm] using hid
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private theorem guO (t x : ℝ) :
    ‖g8 t 0 - g8 x 0‖ = |t - x| := by
  have heq : g8 t 0 - g8 x 0 =
      EuclideanSpace.single (0 : Fin 2) (t - x) := by
    ext i
    fin_cases i <;> simp [g8]
  rw [heq]
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 (t - x)
theorem ute
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu) (hb : Monotone b)
    (eNc : ∀ phi : aW → ℝ, Ql ℝ 1 phi →
      (∀ s : ℝ, phi (g8 0 s) = 0) →
      (∀ s : ℝ, phi (g8 c9 s) = 0) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) = 0)
    (csY : ∀ phi : aW → ℝ, Ql ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    {x R : ℝ} (hR : 0 < R) (hx : R < x) (hP : x + R < c9) (hR1 : R < 1)
    {N : ℕ} (hN : 0 < N) :
    (b (x + bAg R N / 2) -
      b (x - bAg R N / 2)) ^ 2 ≤
      (2 * ((∫ p, (fderiv ℝ (bg6 0 1) p e0) ^ 2) +
        ∫ p, (fderiv ℝ (bg6 0 1) p e1) ^ 2) *
        ((∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2)) / N := by
  let a := g8 x 0
  let eta := bWA a R N
  let q : ℝ → ℝ := fun t => eta (g8 t 0)
  have jh : Ql ℝ ∞ eta := feE a R N
  have hpoint : (fun t : ℝ => g8 t 0) = (fun t : ℝ => t • e0) := by
    ext t i
    fin_cases i <;> simp [g8]
  have hq : ContDiff ℝ 1 q := (jh.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).comp
    (by rw [hpoint]; exact contDiff_id.smul contDiff_const)
  have h8b (t : ℝ) : Qs (fun t : ℝ => g8 t 0) e0 t := by
    rw [hpoint]
    simpa using (hasDerivAt_id t).smul_const e0
  have cG7 (t : ℝ) : deriv q t = fderiv ℝ eta (g8 t 0) e0 :=
    ((jh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (h8b t)).deriv
  have ajO (t : ℝ) (ht : R ≤ |t - x|) : q t = 0 :=
    fKy hR N
      ((guO t x).symm ▸ ht)
  have hq0 : q 0 = 0 := ajO 0 (by rw [zero_sub, abs_neg, abs_of_pos (hR.trans hx)]; exact hx.le)
  have hqP : q c9 = 0 := ajO c9 (by
    rw [abs_of_pos (by linarith : 0 < c9 - x)]
    linarith)
  have k99 (t : ℝ) (ht : t ∈ Icc (x - bAg R N / 2)
      (x + bAg R N / 2)) : q t = 1 := by
    apply k9M hR hN
    change ‖g8 t 0 - g8 x 0‖ ≤ _
    rw [guO, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hql : MonotoneOn q (Iic x) := by
    intro s hs t ht hst
    apply jvJ hR N
    change ‖g8 t 0 - g8 x 0‖ ≤
      ‖g8 s 0 - g8 x 0‖
    rw [guO, guO,
      abs_of_nonpos (sub_nonpos.mpr ht), abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith
  have hqr : AntitoneOn q (Ici x) := by
    intro s hs t ht hst
    apply jvJ hR N
    change ‖g8 s 0 - g8 x 0‖ ≤
      ‖g8 t 0 - g8 x 0‖
    rw [guO, guO,
      abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith
  have hmono := utk b q hb hq (hR.trans hx)
    (by linarith : x < c9) (half_pos (dmF hR N))
    hq0 hqP (fun t => k9L a R hN _) k99 hql hqr
  simp only [cG7] at hmono
  have eNd (p : aW) (hp : R ≤ ‖p - a‖) : fderiv ℝ eta p = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall (fun y => by
      change eta p ≤ eta y
      rw [show eta p = 0 from fKy hR N hp]
      exact k9K a R N y)
  have hleft (s : ℝ) : fderiv ℝ eta (g8 0 s) e1 = 0 := by
    rw [eNd]
    · rfl
    · have h := PiLp.norm_apply_le (g8 0 s - a) (0 : Fin 2)
      simp only [a, g8, PiLp.sub_apply, Matrix.cons_val_zero,
        zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos (hR.trans hx)] at h
      exact hx.le.trans h
  have hright (s : ℝ) : fderiv ℝ eta (g8 c9 s) e1 = 0 := by
    rw [eNd]
    · rfl
    · have h := PiLp.norm_apply_le (g8 c9 s - a) (0 : Fin 2)
      simp only [a, g8, PiLp.sub_apply, Matrix.cons_val_zero,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < c9 - x)] at h
      exact (by linarith : R ≤ c9 - x).trans h
  have htop (t : ℝ) : fderiv ℝ eta (g8 t 1) e0 = 0 := by
    rw [eNd]
    · rfl
    · have h := PiLp.norm_apply_le (g8 t 1 - a) (1 : Fin 2)
      simp only [a, g8, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, norm_one] at h
      exact hR1.le.trans h
  have aqc := usJ u V b hV eNc csY eta jh
    hleft hright htop
  have hcompact : Qt eta := by
    apply HasCompactSupport.intro (isCompact_closedBall a R)
    intro p hp
    apply fKy hR N
    exact le_of_lt (by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hp)
  have zQ (i : Fin 2) : (∫ p in S, (fderiv ℝ eta p (EuclideanSpace.single i 1)) ^ 2) ≤
      (∫ p, (fderiv ℝ (bg6 0 1) p (EuclideanSpace.single i 1)) ^ 2) / N := by
    have hc : Qf (fun p => fderiv ℝ eta p (EuclideanSpace.single i 1)) :=
      (jh.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs := hcompact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hi : Integrable (fun p => (fderiv ℝ eta p (EuclideanSpace.single i 1)) ^ 2) := by
      apply (hc.pow 2).integrable_of_hasCompactSupport
      simpa only [pow_two] using (hs.mul_right (f' := fun p =>
        fderiv ℝ eta p (EuclideanSpace.single i 1)))
    exact (setIntegral_le_integral hi (Eventually.of_forall (fun p => sq_nonneg _))).trans_eq
      (k9N a hR hN i)
  have eLK : 0 ≤ (∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2 :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  exact (hmono.trans aqc).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (zQ 0) (zQ 1)) (by norm_num))
      eLK).trans_eq (by ring))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.eM0
open Poincare.Analysis.Sobolev.aPG
namespace PoincareMT
theorem k94 (n : ℕ) (p : aW)
    (hp : ((n : ℝ) + 1) * p 0 < 1) :
    fderiv ℝ (aZK n) p = 0 := by
  have he : aZK n =ᶠ[𝓝 p] fun _ : aW => (0 : ℝ) := by
    have ho : IsOpen {q : aW | ((n : ℝ) + 1) * q 0 < 1} :=
      isOpen_lt (continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) continuous_const
    filter_upwards [ho.mem_nhds hp] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  simpa using he.fderiv_eq
theorem usZ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : aW),
      ‖fderiv ℝ (aZK n) p (EuclideanSpace.single 0 1)‖ ≤ C * ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hbound⟩ := oAf (d := 2)
  refine ⟨C, hC, ?_⟩
  intro n p
  have hn : 0 < (n : ℝ) + 1 := by positivity
  by_cases hp : 1 ≤ ((n : ℝ) + 1) * p 0
  · have hp0 : 0 ≤ p 0 := by nlinarith
    have hb := mul_le_mul_of_nonneg_left (hbound n p hp0) hn.le
    have hl := mul_le_mul_of_nonneg_right hp
      (norm_nonneg (fderiv ℝ (aZK n) p (EuclideanSpace.single 0 1)))
    nlinarith
  · rw [k94 n p (lt_of_not_ge hp)]
    simpa using mul_nonneg hC hn.le
theorem us0 {u : aW → ℝ} {R : ℝ}
    (hs : tsupport u ⊆ ball 0 R) (n : ℕ) :
    support (fun p => u p * fderiv ℝ (aZK n) p
      (EuclideanSpace.single 0 1)) ⊆
        fKD R (2 / ((n : ℝ) + 1)) := by
  intro p hp
  have hu : u p ≠ 0 := (mul_ne_zero_iff.mp hp).1
  have hd : fderiv ℝ (aZK n) p (EuclideanSpace.single 0 1) ≠ 0 :=
    (mul_ne_zero_iff.mp hp).2
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hl : 1 ≤ ((n : ℝ) + 1) * p 0 := by
    by_contra! hh
    exact hd (by rw [k94 n p hh]; rfl)
  have hh : ((n : ℝ) + 1) * p 0 ≤ 2 := by
    by_contra! hh
    exact hd (by rw [k95 n p hh]; rfl)
  have hball := hs (subset_tsupport u hu)
  have hnorm : ‖p‖ < R := by simpa only [mem_ball, dist_zero_right] using hball
  have jU : |p 1| < R := (PiLp.norm_apply_le p 1).trans_lt hnorm
  refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
  · exact (le_div_iff₀ hn).mpr (by linarith)
  · exact ⟨(abs_lt.mp jU).1.le, (abs_lt.mp jU).2.le⟩
theorem us1 {u : aW → ℝ}
    (hu : Qf u) (hc : Qt u)
    (hzero : ∀ p : aW, p 0 = 0 → u p = 0) :
    Tendsto (fun n => ∫ p in acT 2,
      u p * fderiv ℝ (aZK n) p (EuclideanSpace.single 0 1)) atTop (𝓝 0) := by
  obtain ⟨R, hR, hs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0 : aW)
  obtain ⟨C, hC, hbound⟩ := usZ
  apply Metric.tendsto_atTop.mpr
  intro epsilon he
  let eta := epsilon / (4 * R * C + 1)
  have hden : 0 < 4 * R * C + 1 := by positivity
  have jh : 0 < eta := div_pos he hden
  obtain ⟨delta, hd, cQ⟩ := us2 hu hc hzero jh
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / delta)
  refine ⟨N, ?_⟩
  intro n hn
  have hn0 : 0 < (n : ℝ) + 1 := by positivity
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have oT : 2 / ((n : ℝ) + 1) < delta := by
    apply (div_lt_iff₀ hn0).mpr
    have hh := (div_lt_iff₀ hd).mp hN
    nlinarith
  let f : aW → ℝ := fun p =>
    u p * fderiv ℝ (aZK n) p (EuclideanSpace.single 0 1)
  let S := fKD R (2 / ((n : ℝ) + 1))
  have hfs : support f ⊆ S := us0 hs n
  have hfh : support f ⊆ acT 2 := by
    intro p hp
    have hd' := (mul_ne_zero_iff.mp hp).2
    by_contra hp'
    have hp0 : p 0 ≤ 0 := le_of_not_gt hp'
    have hz := k94 n p
      (show ((n : ℝ) + 1) * p 0 < 1 by nlinarith)
    exact hd' (by rw [hz]; rfl)
  have hiH : (∫ p in acT 2, f p) = ∫ p, f p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      by_contra hf
      exact hp (hfh hf)
  have hiS : (∫ p in S, f p) = ∫ p, f p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      by_contra hf
      exact hp (hfs hf)
  have aWf : ‖∫ p in S, f p‖ ≤ eta * C * ((n : ℝ) + 1) * volume.real S := by
    apply norm_setIntegral_le_of_norm_le_const
      (lt_top_iff_ne_top.mpr (us3 _ _))
    intro p hp
    have hps : |p 0| < delta := by
      rw [abs_of_nonneg hp.1.1]
      exact hp.1.2.trans_lt oT
    dsimp only [f]
    rw [norm_mul]
    calc
      _ ≤ eta * (C * ((n : ℝ) + 1)) :=
        mul_le_mul (cQ p hps).le (hbound n p) (norm_nonneg _) jh.le
      _ = _ := by ring
  have hv : volume.real S = 2 * R * (2 / ((n : ℝ) + 1)) :=
    us4 hR.le (by positivity)
  change dist (∫ p in acT 2, f p) 0 < epsilon
  rw [dist_zero_right, hiH, ← hiS]
  apply aWf.trans_lt
  rw [hv]
  have heq : eta * C * ((n : ℝ) + 1) * (2 * R * (2 / ((n : ℝ) + 1))) =
      eta * (4 * R * C) := by field_simp; ring
  rw [heq]
  have heq' : eta * (4 * R * C + 1) = epsilon := div_mul_cancel₀ epsilon hden.ne'
  nlinarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.Euclidean
theorem k9h {n : ℕ}
    {u : aW → Qa ℝ (Fin n)}
    {W : Fin 2 → aW → Qa ℝ (Fin n)}
    {a : aW} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hu : Qj u (closedBall a R))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball a R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball a R))
    {K O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hK : Qp K) (hKO : K ⊆ O) (hrange : MapsTo u (closedBall a R) K)
    {F : Qa ℝ (Fin n) → ℝ} (hF : Qe ℝ 1 F O) :
    awB 2 (F ∘ u) (ball a r) := by
  let V := fun i p => fderiv ℝ F (u p) (W i p)
  have hmap : MapsTo u (closedBall a R) O := fun _ hp => hKO (hrange hp)
  have hFu : Qj (F ∘ u) (closedBall a R) := hF.continuousOn.comp hu hmap
  have h7M : Qj (fun p => fderiv ℝ F (u p)) (closedBall a R) :=
    (hF.continuousOn_fderiv_of_isOpen hO (by simp)).comp hu hmap
  obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn h7M
  have guB (i : Fin 2) : MemLp (V i) 2 (volume.restrict (ball a R)) := by
    have hmeas : AEStronglyMeasurable (fun p => fderiv ℝ F (u p))
        (volume.restrict (ball a R)) :=
      (h7M.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet
    have hm := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hmeas.prodMk (hW i).aestronglyMeasurable)
    apply ((hW i).norm.const_mul C).mono' hm
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with p hp
    exact (fderiv ℝ F (u p)).le_opNorm (W i p) |>.trans
      (mul_le_mul_of_nonneg_right (hC p (ball_subset_closedBall hp)) (norm_nonneg _))
  have hsub : ball a r ⊆ ball a R := ball_subset_ball hrR.le
  refine ⟨(eM6 hFu 2).mono_measure
    (Measure.restrict_mono hsub le_rfl), ?_⟩
  intro i
  exact ⟨V i, (guB i).mono_measure (Measure.restrict_mono hsub le_rfl),
    q6.kK9 hr hrR
      (eM6 hu 4) hW hw hO hK hKO hrange hF i⟩
theorem urh {n : ℕ}
    {u phi : aW → Qa ℝ (Fin n)}
    {W : Fin 2 → aW → Qa ℝ (Fin n)}
    {a : aW} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hu : Qj u (closedBall a R))
    (jw : Ql ℝ ∞ phi) (hc : Qt phi)
    (hs : tsupport phi ⊆ ball a r)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball a R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball a R))
    {K O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hK : Qp K) (hKO : K ⊆ O) (t : ℝ)
    (cYo : MapsTo u (closedBall a R) K)
    (h7S : MapsTo (fun p => u p + t • phi p) (closedBall a R) K)
    {F : Qa ℝ (Fin n) → ℝ} (hF : Qe ℝ 1 F O) :
    awB 2 (fun p => F (u p + t • phi p) - F (u p)) univ ∧
      ∀ p, p ∉ tsupport phi → F (u p + t • phi p) - F (u p) = 0 := by
  have h0 := k9h hr hrR hu hW hw hO hK hKO cYo hF
  obtain ⟨hut, hWt, hwt⟩ := k88 hu jw hW hw t
  have ht := k9h hr hrR hut hWt hwt hO hK hKO h7S hF
  have hdiff : ac4 1 2 (fun p => F (u p + t • phi p) - F (u p)) (ball a r) := by
    exact ac4.sub (by norm_num) isOpen_ball
      (ac4.cOY.mpr ht) (ac4.cOY.mpr h0)
  obtain ⟨oF, alb, cyv, -, dMX, eIt⟩ :=
    Poincare.Analysis.Sobolev.aOi.apg.bzR
      hc isOpen_ball hs
  have hdiff' : ac4 1 2 (fun p => F (u p + t • phi p) - F (u p))
      (ball a r ∩ univ) := by simpa only [inter_univ] using hdiff
  have ahv :=
    Poincare.Analysis.Sobolev.b9A.cfe
      1 isOpen_univ isOpen_ball hdiff' alb cyv eIt
  have hzero (p : aW) (hp : p ∉ tsupport phi) :
      F (u p + t • phi p) - F (u p) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hp, smul_zero, add_zero, sub_self]
  have heq : (fun p => oF p * (F (u p + t • phi p) - F (u p))) =
      fun p => F (u p + t • phi p) - F (u p) := by
    funext p
    by_cases hp : p ∈ tsupport phi
    · rw [dMX p hp, one_mul]
    · rw [hzero p hp, mul_zero]
  rw [heq] at ahv
  exact ⟨ac4.cOY.mp ahv, hzero⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
open Proofs.lT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem uh3 (g : RiemannianMetric n M)
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (h0 : ∀ x, H (0, center, gamma x) = center)
    {z : aW} (hz : ‖z‖ < 1 / 2) :
    agl g (bIq H center gamma) z = 0 := by
  have heq : bIq H center gamma =ᶠ[𝓝 z] (fun _ => center) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact juP H center gamma h0 hw.le
  have hd := heq.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 n)
  simp only [agl, Matrix.trace_fin_two, xZ, hd,
    mfderiv_const, zero_apply, map_zero, add_zero, mul_zero]
theorem uh4 (g : RiemannianMetric n M)
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (p8 : Function.Periodic gamma c9)
    (h0 : ∀ x, H (0, center, gamma x) = center)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (t : ℝ) {B P : ℝ}
    (kN : Qq 𝓘(ℝ, ℝ) (𝓡 n) gamma t)
    (hF : Qq (𝓡 2) (𝓡 n)
      (bIq H center gamma) (r • lO t))
    (hH : Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
      (1 - ay0 r, center, gamma t))
    (oM : g.cV (H (1 - ay0 r, center, gamma t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, center, gamma t))
        (1 - ay0 r) 1) = (g.edist center (gamma t)).toReal)
    (hlast : ∀ v : Qh (𝓡 n) (gamma t),
      g.cV (H (1 - ay0 r, center, gamma t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
          (1 - ay0 r, center, gamma t) (0, 0, v)) ≤
            B * g.cV (gamma t) v)
    (aDT : |deriv ay0 r| ≤ P) :
    r * agl g (bIq H center gamma) (r • lO t) ≤
      P ^ 2 / 2 * (g.edist center (gamma t)).toReal ^ 2 +
        2 * B ^ 2 * (g.cV (gamma t) (jV gamma t)) ^ 2 := by
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let F := bIq H center gamma
  have hn : ‖r • lO t‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
  by_cases cQ : r < 1 / 2
  · rw [uh3 g H center gamma h0 (by rwa [hn]),
      mul_zero]
    positivity
  have kF : 1 / 2 ≤ r := le_of_not_gt cQ
  have sO : Qq 𝓘(ℝ, ℝ) (𝓡 n)
      (fun s => H (s, center, gamma t)) (1 - ay0 r) := by
    have hi : Qq 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n)))
        (fun s : ℝ => (s, center, gamma t)) (1 - ay0 r) :=
      mdifferentiableAt_id.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
    exact hH.comp (1 - ay0 r) hi
  have hrad : g.cV (F (r • lO t))
      (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (lO t)) ≤
        P * (g.edist center (gamma t)).toReal := by
    dsimp only [F]
    erw [uhD H center gamma p8 hr t hF sO,
      h7a H center gamma p8 hr t]
    change ‖-deriv ay0 r • mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
      (fun s => H (s, center, gamma t)) (1 - ay0 r) 1‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    change |deriv ay0 r| * g.cV _ _ ≤ _
    rw [oM]
    exact mul_le_mul_of_nonneg_right aDT ENNReal.toReal_nonneg
  have hang : r * g.cV (F (r • lO t))
      (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (aoc t)) ≤
        B * g.cV (gamma t) (jV gamma t) := by
    have hi : g.cV (F (r • lO t))
        (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (r • aoc t)) ≤
          B * g.cV (gamma t) (jV gamma t) := by
      dsimp only [F]
      erw [uhE H center gamma p8 hr t kN hF hH,
        h7a H center gamma p8 hr t]
      exact hlast (jV gamma t)
    change ‖mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (r • aoc t)‖ ≤ _ at hi
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hi
    exact hi
  have ha : 0 ≤ g.cV (F (r • lO t))
      (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (lO t)) := Real.sqrt_nonneg _
  have hb : 0 ≤ g.cV (F (r • lO t))
      (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (aoc t)) := Real.sqrt_nonneg _
  have aTm : g.cV (F (r • lO t))
      (mfderiv (𝓡 2) (𝓡 n) F (r • lO t) (aoc t)) ≤
        2 * B * g.cV (gamma t) (jV gamma t) := by nlinarith
  have ha2 := mul_self_le_mul_self ha hrad
  have hb2 := mul_self_le_mul_self hb aTm
  have zQ := uhF g F (r • lO t) t
  have he0 : 0 ≤ agl g F (r • lO t) := by rw [zQ]; positivity
  have he : agl g F (r • lO t) ≤
      P ^ 2 / 2 * (g.edist center (gamma t)).toReal ^ 2 +
        2 * B ^ 2 * (g.cV (gamma t) (jV gamma t)) ^ 2 := by
    nlinarith [ha2, hb2]
  exact (show r * agl g F (r • lO t) ≤
      agl g F (r • lO t) by nlinarith).trans he
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PoincareMT.amP
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "O" => bWu
theorem oxN
    (A : amP (n := n) e c0 c1)
    {x0 rho K beta : ℝ}
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ O)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.column i p‖ ^ 2) ≤ K * r ^ beta) :
    ∀ i : Fin 2, ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r, ‖A.dmC i p‖ ^ 2) ≤
        (2 * K) * r ^ beta := by
  have hi (i : Fin 2) : IntegrableOn (fun p => ‖A.column i p‖ ^ 2) S :=
    (Lp.memLp (A.column i)).norm.integrable_sq
  have hsum : IntegrableOn (fun p => ∑ i : Fin 2, ‖A.column i p‖ ^ 2) S :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hone (i : Fin 2) (b : aW) (hb : b ∈ closedBall (g8 x0 0) rho)
      (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) rho) :
      (∫ p in closedBall b r ∩ S, ‖A.column i p‖ ^ 2) ≤ K * r ^ beta := by
    apply le_trans (integral_mono_ae ((hi i).mono_set inter_subset_right)
      (hsum.mono_set inter_subset_right) ?_) (zQ b hb r hr)
    exact Eventually.of_forall fun p => Finset.single_le_sum
      (fun j _ => sq_nonneg ‖A.column j p‖) (Finset.mem_univ i)
  have mJ : aPu (g8 x0 0) = g8 x0 0 := by
    ext i
    fin_cases i <;> simp [cOz, g8]
  intro i b hb r hr
  have hball : closedBall b r ⊆ O := (closedBall_subset_closedBall'
    (show r + dist b (g8 x0 0) ≤ 2 * rho from by
      linarith [mem_closedBall.mp hb, hr.2])).trans hsub
  have hRb : aPu b ∈ closedBall (g8 x0 0) rho := by
    rw [mem_closedBall, ← mJ, LinearIsometryEquiv.dist_map]
    exact hb
  have he : ‖if i = 0 then (1 : ℝ) else -1‖ = 1 := by
    split_ifs <;> norm_num
  calc
    _ = (∫ p in closedBall b r ∩ S, ‖A.column i p‖ ^ 2) +
        ∫ p in closedBall (aPu b) r ∩ S, ‖A.column i p‖ ^ 2 :=
      uhB (Lp.memLp (A.column i)) he hball
    _ ≤ K * r ^ beta + K * r ^ beta := add_le_add (hone i b hb r hr)
      (hone i _ hRb r hr)
    _ = _ := by ring
theorem umJ
    (A : amP (n := n) e c0 c1)
    {x0 rho K beta : ℝ}
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ O)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.column i p‖ ^ 2) ≤ K * r ^ beta) :
    ∀ i : Fin 2, ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in ball b r, ‖A.dmC i p‖ ^ 2) ≤ (2 * K) * r ^ beta := by
  intro i b hb r hr
  have hball : closedBall b r ⊆ O := (closedBall_subset_closedBall'
    (show r + dist b (g8 x0 0) ≤ 2 * rho from by
      linarith [mem_closedBall.mp hb, hr.2])).trans hsub
  have hi : IntegrableOn (fun p => ‖A.dmC i p‖ ^ 2) (closedBall b r) :=
    IntegrableOn.mono_set (A.eM2.2 i).norm.integrable_sq hball
  exact (setIntegral_mono_set hi (Eventually.of_forall fun p => sq_nonneg _)
    (Eventually.of_forall fun p hp => ball_subset_closedBall hp)).trans
    (A.oxN hsub zQ i b hb r hr)
theorem umK
    (A : amP (n := n) e c0 c1)
    {x0 rho K beta : ℝ}
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ O)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.column i p‖ ^ 2) ≤ K * r ^ beta) :
    ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r, ∑ i : Fin 2, ‖A.dmC i p‖ ^ 2) ≤
        (4 * K) * r ^ beta := by
  intro b hb r hr
  have hball : closedBall b r ⊆ O := (closedBall_subset_closedBall'
    (show r + dist b (g8 x0 0) ≤ 2 * rho from by
      linarith [mem_closedBall.mp hb, hr.2])).trans hsub
  have hi (i : Fin 2) : IntegrableOn
      (fun p => ‖A.dmC i p‖ ^ 2) (closedBall b r) :=
    IntegrableOn.mono_set (A.eM2.2 i).norm.integrable_sq hball
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i : Fin 2, (2 * K) * r ^ beta :=
      Finset.sum_le_sum fun i _ => A.oxN hsub zQ i b hb r hr
    _ = _ := by simp; ring
theorem umL
    (A : amP (n := n) e c0 c1)
    {x0 rho K beta : ℝ} (jD : 0 < rho)
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ O)
    (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.column i p‖ ^ 2) ≤ K * r ^ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : aW → E,
      Qj U (closedBall (g8 x0 0) (rho / 2)) ∧
      U =ᵐ[volume.restrict (ball (g8 x0 0) (rho / 2))] A.fez ∧
      ∀ x ∈ closedBall (g8 x0 0) (rho / 2),
        ∀ y ∈ closedBall (g8 x0 0) (rho / 2),
        dist (U x) (U y) ≤ C * (dist x y) ^ (beta / 2) := by
  have hball : ball (g8 x0 0) (rho * 2) ⊆ O := by
    rw [mul_comm rho 2]
    exact ball_subset_closedBall.trans hsub
  exact oxO jD
    (A.eM2.1.mono_measure (Measure.restrict_mono hball le_rfl))
    (fun i => (A.eM2.2 i).mono_measure (Measure.restrict_mono hball le_rfl))
    (fun i b => (A.oxM i b).restrict isOpen_ball hball)
    (by positivity : 0 ≤ 2 * K) aam (A.umJ hsub zQ)
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovq
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) (delta : ℝ) :
    ∃ B : agw (P.flow.metric time)
      (anB P (P.circle.quotient 0) ∘ c0)
      (anB P (P.circle.quotient delta) ∘ c1),
      B.map = cHD P A.map delta ∧
        B.area ≤ A.area + |delta| * (volume.real pJ +
          ∫ z in pJ, agl (F.metric time) A.map z) := by
  obtain ⟨B, hmap⟩ := juI P time A delta
  have hE := A.boa
  have hconst : IntegrableOn (fun _ : aW => (1 : ℝ)) pJ volume :=
    integrableOn_const dmp
  have yJ : IntegrableOn (fun z => |delta| *
      (1 + agl (F.metric time) A.map z)) pJ volume :=
    (hconst.add hE).const_mul |delta|
  have hbound : ∀ᵐ z ∂volume.restrict pJ,
      abV (P.flow.metric time) B.map z ≤
        abV (F.metric time) A.map z +
          |delta| * (1 + agl (F.metric time) A.map z) := by
    filter_upwards [ae_restrict_mem cZR,
      ae_restrict_of_ae A.beY] with z hz hdiff
    rw [hmap]
    exact ugm P time delta (hdiff hz)
  refine ⟨B, hmap, ?_⟩
  calc
    B.area ≤ ∫ z in pJ,
        (abV (F.metric time) A.map z +
          |delta| * (1 + agl (F.metric time) A.map z)) :=
      integral_mono_ae B.a2y (A.a2y.add yJ) hbound
    _ = A.area + |delta| * (volume.real pJ +
        ∫ z in pJ, agl (F.metric time) A.map z) := by
      rw [integral_add A.a2y yJ, integral_const_mul,
        integral_add hconst hE]
      simp only [integral_const, Measure.real, smul_eq_mul, mul_one,
        Measure.restrict_apply_univ, agw.area, cfH]
omit [CompactSpace M] in
theorem ugA
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) (delta : ℝ) :
    aMt (F.metric time) c0 c1 ≤
      aMt (P.flow.metric time)
        (anB P (P.circle.quotient 0) ∘ c0)
        (anB P (P.circle.quotient delta) ∘ c1) := by
  obtain ⟨B, -⟩ := juI P time A delta
  have hnonempty := juq B
  have hbounded := fJ1 (P.flow.metric time)
    (anB P (P.circle.quotient 0) ∘ c0)
    (anB P (P.circle.quotient delta) ∘ c1)
  apply (isGLB_csInf hnonempty hbounded).2
  rintro _ ⟨C, rfl⟩
  obtain ⟨-, D, -, -, -, aeW⟩ := gtV P time _ _ C
  exact (fJ2 D).trans aeW
theorem ugB
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) (delta : ℝ) :
    aMt (P.flow.metric time)
        (anB P (P.circle.quotient 0) ∘ c0)
        (anB P (P.circle.quotient delta) ∘ c1) ≤
      A.area + |delta| * (volume.real pJ +
        ∫ z in pJ, agl (F.metric time) A.map z) := by
  obtain ⟨B, -, aeW⟩ := ovq P time A delta
  exact (fJ2 B).trans aeW
theorem ugc
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) :
    Tendsto (fun delta : ℝ => aMt (P.flow.metric time)
      (anB P (P.circle.quotient 0) ∘ c0)
      (anB P (P.circle.quotient delta) ∘ c1)) (𝓝 0)
      (𝓝 (aMt (F.metric time) c0 c1)) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨C, hC⟩ := otP A (half_pos hepsilon)
  let K := volume.real pJ +
    ∫ z in pJ, agl (F.metric time) C.map z
  have hK : 0 ≤ K := add_nonneg ENNReal.toReal_nonneg
    (integral_nonneg (fun z => ckr (F.metric time) C.map z))
  have hK1 : 0 < K + 1 := by linarith
  have cQ : ∀ᶠ delta : ℝ in 𝓝 0, |delta| < (epsilon / 2) / (K + 1) := by
    have hpos := div_pos (half_pos hepsilon) hK1
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with delta hdelta
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hdelta
  filter_upwards [cQ] with delta hdelta
  have j4 := ugB P time C delta
  have jG := ugA P time A delta
  have yJ : |delta| * K < epsilon / 2 := by
    have hlt := (lt_div_iff₀ hK1).mp hdelta
    nlinarith [abs_nonneg delta]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr jG)]
  change _ ≤ C.area + |delta| * K at j4
  linarith
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uk9
    (g : RiemannianMetric n M) (e : Ja M E)
    (he : Qg (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (f : Plane → M) {O V : Set Plane} (hO : IsOpen O) (hV : IsOpen V)
    (hf : Qj f O) (hfV : MapsTo f V e.source)
    {L : ℝ≥0} (jU : LipschitzOnWith L (e ∘ f) V)
    {rho : Plane → ℝ} (jD : Ql ℝ ∞ rho)
    (hcompact : Qt rho) (hrange : ∀ x, rho x ∈ Icc 0 1)
    (hsupp : tsupport rho ⊆ V) :
    ∃ G : ℕ → Plane → M, ∃ B : ℝ≥0,
      (∀ j, Qj (G j) O) ∧
      (∀ j, LipschitzOnWith B (e ∘ G j) V) ∧
      (∀ j, MapsTo (G j) V e.source) ∧
      (∀ j x, x ∉ tsupport rho → G j =ᶠ[𝓝 x] f) ∧
      (∀ j x, Qy (𝓡 2) (𝓡 n) 1 f x → Qy (𝓡 2) (𝓡 n) 1 (G j) x) ∧
      (∀ j x, rho =ᶠ[𝓝 x] 1 → Qy (𝓡 2) (𝓡 n) 1 (G j) x) ∧
      TendstoUniformly G f atTop ∧
      (∀ j, IntegrableOn (abV g (G j)) (tsupport rho)) ∧
      Tendsto (fun j => ∫ x in tsupport rho, abV g (G j) x) atTop
        (𝓝 (∫ x in tsupport rho, abV g f x)) := by
  obtain ⟨u, hu, heq⟩ := jU.extend_finite_dimension
  have huV : MapsTo u V e.target := by
    intro x hx
    rw [← heq hx]
    exact e.map_source (hfV hx)
  have huK : MapsTo u (tsupport rho) e.target := fun _ hx => huV (hsupp hx)
  obtain ⟨v, B, hv, hvK, aHg, bs7, hsmooth, hval, -, aeW⟩ :=
    ula g e.open_target hei hu hcompact huK
      jD hcompact hrange
  let G := fun j => M40.b9c e V f (v j - u)
  have hvV (j : ℕ) : MapsTo (v j) V e.target := by
    intro x hx
    by_cases hxs : x ∈ tsupport rho
    · exact hvK j hxs
    · rw [(aHg j x hxs).self_of_nhds]
      exact huV hx
  have erf (j : ℕ) {x : Plane} (hx : x ∈ V) :
      G j =ᶠ[𝓝 x] e.symm ∘ v j := by
    filter_upwards [hV.mem_nhds hx] with y hy
    change M40.b9c e V f (v j - u) y = e.symm (v j y)
    rw [M40.c7K e V f (v j - u) hy]
    simp only [Pi.sub_apply, ← heq hy, Function.comp_apply]
    congr 1
    abel
  have ju5 (j : ℕ) (x : Plane) (hx : x ∉ tsupport rho) :
      G j =ᶠ[𝓝 x] f := by
    filter_upwards [aHg j x hx] with y hy
    exact M40.eIE e V f (v j - u) hfV
      (by simp only [Pi.sub_apply, hy, sub_self])
  have enh {x : Plane} (hx : x ∈ V) : f =ᶠ[𝓝 x] e.symm ∘ u := by
    filter_upwards [hV.mem_nhds hx] with y hy
    change f y = e.symm (u y)
    rw [← heq hy]
    exact (e.left_inv (hfV hy)).symm
  have czX (j : ℕ) {x : Plane} (hx : x ∈ V) : e (G j x) = v j x := by
    rw [(erf j hx).self_of_nhds]
    exact e.right_inv (hvV j hx)
  have hGa (j : ℕ) : EqOn (abV g (G j))
      (abV g (e.symm ∘ v j)) (tsupport rho) :=
    fun _ hx => cOx g (erf j (hsupp hx))
  have hfa : EqOn (abV g f) (abV g (e.symm ∘ u)) (tsupport rho) :=
    fun _ hx => cOx g (enh (hsupp hx))
  refine ⟨G, B, ?_, ?_, ?_, ju5, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx
    by_cases hxs : x ∈ tsupport rho
    · have hc := ((e.continuousAt_symm (hvV j (hsupp hxs))).comp
        (hv j).continuous.continuousAt).congr_of_eventuallyEq (erf j (hsupp hxs))
      exact hc.continuousWithinAt
    · have hc := (hf.continuousAt (hO.mem_nhds hx)).congr_of_eventuallyEq (ju5 j x hxs)
      exact hc.continuousWithinAt
  · intro j x hx y hy
    change edist (e (G j x)) (e (G j y)) ≤ _
    rw [czX j hx, czX j hy]
    exact hv j x y
  · intro j x hx
    rw [(erf j hx).self_of_nhds]
    exact e.map_target (hvV j hx)
  · intro j x hfx
    by_cases hxs : x ∈ tsupport rho
    · have hx := hsupp hxs
      have huc : Qy (𝓡 2) (𝓡 n) 1 u x := by
        apply ((he.contMDiffAt (e.open_source.mem_nhds (hfV hx))).comp x hfx).congr_of_eventuallyEq
        filter_upwards [hV.mem_nhds hx] with y hy
        exact (heq hy).symm
      have hvc := contMDiffAt_iff_contDiffAt.mpr (bs7 j x (contMDiffAt_iff_contDiffAt.mp huc))
      exact ((hei.contMDiffAt (e.open_target.mem_nhds (hvV j hx))).comp x hvc).congr_of_eventuallyEq
        (erf j hx)
    · exact hfx.congr_of_eventuallyEq (ju5 j x hxs)
  · intro j x hx
    have hxs : x ∈ tsupport rho := subset_tsupport rho
      (Function.mem_support.mpr (by rw [hx.self_of_nhds]; exact one_ne_zero))
    have hvc : Qy (𝓡 2) (𝓡 n) 1 (v j) x :=
      contMDiffAt_iff_contDiffAt.mpr ((hsmooth j x hx).of_le (by simp))
    have hc := (hei.contMDiffAt (e.open_target.mem_nhds (hvV j (hsupp hxs)))).comp x hvc
    exact hc.congr_of_eventuallyEq (erf j (hsupp hxs))
  · apply Metric.tendstoUniformly_iff.mpr
    intro eps oQ
    obtain ⟨delta, hdelta, adh⟩ := q6.jhL e
      (hcompact.image hu.continuous) (by rintro _ ⟨x, hx, rfl⟩; exact huK hx) oQ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hval) delta hdelta] with j hj x
    by_cases hx : x ∈ tsupport rho
    · rw [(erf j (hsupp hx)).self_of_nhds, (enh (hsupp hx)).self_of_nhds]
      exact (dist_comm _ _).trans_lt (adh (u x) (mem_image_of_mem u hx) (v j x)
        ((dist_comm _ _).trans_lt (hj x))).2
    · rw [(ju5 j x hx).self_of_nhds, dist_self]
      exact oQ
  · intro j
    apply (uj8 g e.open_target hei (hv j) hcompact (hvK j)).congr
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
    exact (hGa j hx).symm
  · have hGi (j : ℕ) := setIntegral_congr_fun (μ := volume) hcompact.measurableSet (hGa j)
    have hfi := setIntegral_congr_fun (μ := volume) hcompact.measurableSet hfa
    simpa only [hGi, hfi] using aeW
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def bSA : Set Cover := {z | z.1 ∈ Ioo (0 : ℝ) 1}
def dmy (H : Plane → ℝ) (V : Cover → ℝ) (P : ℝ)
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    ajY → bSA :=
  fun z => ⟨a1C H V P z, hrange _ (bWw z.property)⟩
theorem owv {H : Plane → ℝ} {V : Cover → ℝ}
    {P : ℝ} (hP : P ≠ 0)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    {z : Cover} (hz : z ∈ ajY) :
    a1C H V P (z + (0, 1)) =
      a1C H V P z + (0, 1) := by
  simp only [a1C, d6s, av3 z hz,
    Prod.mk_add_mk, add_zero, add_div, div_self hP]
theorem ujM {H : Plane → ℝ}
    (hHc : Qf H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1)
    {V : Cover → ℝ} (hVc : Qj V ajY) {P : ℝ} (hP : 0 < P)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P) :
    IsProperMap (dmy H V P hrange) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  constructor
  · exact ((k8e hHc hVc P).domRestrict).subtype_mk _
  · intro K hK
    have himage : Qp ((Subtype.val : bSA → Cover) '' K) :=
      hK.image continuous_subtype_val
    have htarget : (Subtype.val : bSA → Cover) '' K ⊆
        {z : Cover | z.1 ∈ Ioo (0 : ℝ) 1} := by
      rintro z ⟨y, _, rfl⟩
      exact y.property
    have hc := ujN hHc hinner o9 hVc hP
      av3 himage htarget
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hc using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, ⟨dmy H V P hrange y, hy, rfl⟩⟩
    · rintro ⟨hz, y, hy, heq⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      change dmy H V P hrange ⟨z, hz⟩ ∈ K
      have dAt : dmy H V P hrange ⟨z, hz⟩ = y :=
        Subtype.ext heq.symm
      exact dAt ▸ hy
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem jux
    {X : Type*} [Qm X] {mu : Measure X} {f0 f1 : X → ℝ}
    (hf0 : Integrable f0 mu) (hf1 : Integrable f1 mu)
    (h0 : ∀ᵐ p ∂mu, 0 ≤ f0 p) (h1 : ∀ᵐ p ∂mu, 0 ≤ f1 p)
    {r : ℝ} (hr : 0 < r) :
    (∫ p, (f0 p + f1 p) / 2 ∂mu) ≤
        max r r⁻¹ * (∫ p, (r * f0 p + r⁻¹ * f1 p) / 2 ∂mu) ∧
      (∫ p, (r * f0 p + r⁻¹ * f1 p) / 2 ∂mu) ≤
        max r r⁻¹ * (∫ p, (f0 p + f1 p) / 2 ∂mu) := by
  have hu := (hf0.add hf1).div_const 2
  have hw := ((hf0.const_mul r).add (hf1.const_mul r⁻¹)).div_const 2
  have hDr : 1 ≤ max r r⁻¹ * r := by
    simpa only [inv_mul_cancel₀ hr.ne'] using
      mul_le_mul_of_nonneg_right (le_max_right r r⁻¹) hr.le
  have dmr : 1 ≤ max r r⁻¹ * r⁻¹ := by
    simpa only [mul_inv_cancel₀ hr.ne'] using
      mul_le_mul_of_nonneg_right (le_max_left r r⁻¹) (inv_nonneg.mpr hr.le)
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae hu (hw.const_mul _)
    filter_upwards [h0, h1] with p hp0 hp1
    change (f0 p + f1 p) / 2 ≤ max r r⁻¹ * ((r * f0 p + r⁻¹ * f1 p) / 2)
    have ha := mul_le_mul_of_nonneg_right hDr hp0
    have hb := mul_le_mul_of_nonneg_right dmr hp1
    nlinarith
  · rw [← integral_const_mul]
    apply integral_mono_ae hw (hu.const_mul _)
    filter_upwards [h0, h1] with p hp0 hp1
    change (r * f0 p + r⁻¹ * f1 p) / 2 ≤ max r r⁻¹ * ((f0 p + f1 p) / 2)
    have ha := mul_le_mul_of_nonneg_right (le_max_left r r⁻¹) hp0
    have hb := mul_le_mul_of_nonneg_right (le_max_right r r⁻¹) hp1
    nlinarith
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem feh
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qf Q)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C) {K : Set aW}
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : aW → E) (hV : MemLp V 2 (volume.restrict K)) :
    IntegrableOn (fun p => Q (f p) (V p) (V p)) K volume := by
  simpa only [add_self_div_two] using
    ouH Q hQ hb f hf (fun _ => V) (fun _ => hV)
theorem ouI
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qf Q) (hei : IsEmbedding e)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C) (r : ℝ)
    (A W : amP (n := n) e c0 c1)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : MeasurableSet K) (hKS : K ⊆ S)
    (f : aW → M) (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (hmap : W.map = K.piecewise f A.map)
    (hcol : ∀ i, (W.column i : aW → E) =ᵐ[mu] K.piecewise (V i) (A.column i)) :
    W.anI Q r = A.anI Q r +
      (∫ p in K, (r * Q (f p) (V 0 p) (V 0 p) + r⁻¹ * Q (f p) (V 1 p) (V 1 p)) / 2) -
      ∫ p in K, (r * Q (A.map p) (A.column 0 p) (A.column 0 p) +
        r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2 := by
  classical
  let old := fun p => (r * Q (A.map p) (A.column 0 p) (A.column 0 p) +
    r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2
  let new := fun p => (r * Q (f p) (V 0 p) (V 0 p) + r⁻¹ * Q (f p) (V 1 p) (V 1 p)) / 2
  have heq : (fun p => (r * Q (W.map p) (W.column 0 p) (W.column 0 p) +
      r⁻¹ * Q (W.map p) (W.column 1 p) (W.column 1 p)) / 2) =ᵐ[mu] K.piecewise new old := by
    filter_upwards [hcol 0, hcol 1] with p h0 h1
    rw [h0, h1, hmap]
    by_cases hp : p ∈ K <;> simp only [piecewise, hp, if_true, if_false, new, old]
  have hi (i : Fin 2) := feh Q hQ hb f hf (V i) (hV i)
  unfold amP.anI
  rw [integral_congr_ae heq]
  exact gt4 hK hKS
    (((hi 0).const_mul r).add ((hi 1).const_mul r⁻¹) |>.div_const 2)
    (A.h6O Q hQ hei hb r)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem k8N
    (g : RiemannianMetric n M) (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      Q q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    {f : aW → M} {p : aW} (hf : Qq (𝓡 2) (𝓡 n) f p)
    (i j : Fin 2) :
    Q (f p) (fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1))
        (fderiv ℝ (e ∘ f) p (EuclideanSpace.single j 1)) +
      Q (f p) (fderiv ℝ (e ∘ f) p (EuclideanSpace.single j 1))
        (fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1)) =
          2 * xZ g f p i j := by
  let v (i : Fin 2) := mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.single i 1)
  let L := mfderiv (𝓡 n) (𝓡 m) e (f p)
  have hd := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 n) (I'' := 𝓡 m)
    p (he.mdifferentiable (by simp) _) hf
  rw [mfderiv_eq_fderiv] at hd
  have hcol (i : Fin 2) : fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1) = L (v i) :=
    congrArg (fun T => T (EuclideanSpace.single i 1)) hd
  rw [hcol i, hcol j]
  have h := hdiag (f p) (v i + v j)
  simp only [map_add, add_apply] at h
  rw [hdiag (f p) (v i), hdiag (f p) (v j), g.symm (f p) (v j) (v i)] at h
  simp only [xZ, EuclideanSpace.basisFun_apply]
  change Q (f p) (L (v i)) (L (v j)) + Q (f p) (L (v j)) (L (v i)) =
    2 * g.inner (f p) (v i) (v j)
  linarith only [h]
namespace amP
variable {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
theorem oxX
    (A : amP (n := n) e c0 c1)
    (g : RiemannianMetric n M) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      Q q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (hA : Qg (𝓡 2) (𝓡 n) 1 A.map S) (r : ℝ) :
    ∀ᵐ p ∂mu,
      r * Q (A.map p) (A.column 0 p) (A.column 0 p) -
          r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p) =
        r * xZ g A.map p 0 0 - r⁻¹ * xZ g A.map p 1 1 ∧
      r⁻¹ * (Q (A.map p) (A.column 0 p) (A.column 1 p) +
          Q (A.map p) (A.column 1 p) (A.column 0 p)) =
        2 * r⁻¹ * xZ g A.map p 0 1 := by
  have hcol := A.h6R he hA
  filter_upwards [hcol 0, hcol 1, ae_restrict_mem isOpen_interior.measurableSet]
    with p h0 h1 hp
  have hd := (hA.contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [h0, h1, eMN g e he Q hdiag hd 0,
    eMN g e he Q hdiag hd 1,
    k8N g e he Q hdiag hd 0 1]
  exact ⟨rfl, by ring⟩
theorem unc
    (A : amP (n := n) e c0 c1)
    (g : RiemannianMetric n M) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qf Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      Q q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (hA : Qg (𝓡 2) (𝓡 n) 1 A.map S) (i j : Fin 2) :
    Integrable (fun p => xZ g A.map p i j) mu := by
  have hi := ((A.fKq Q hQ hei hb i j).add
    (A.fKq Q hQ hei hb j i)).div_const 2
  apply hi.congr
  have hcol := A.h6R he hA
  filter_upwards [hcol i, hcol j, ae_restrict_mem isOpen_interior.measurableSet]
    with p hi hj hp
  change (Q (A.map p) (A.column i p) (A.column j p) +
    Q (A.map p) (A.column j p) (A.column i p)) / 2 = _
  rw [hi, hj, k8N g e he Q hdiag
    ((hA.contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt (by simp)) i j]
  ring
end amP
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
namespace amP
def b5w (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (a : aW) (r : ℝ) : ℝ :=
  ∫ p in Metric.ball a r, (Q (A.map p) (A.column 0 p) (A.column 0 p) +
    Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2
def czT (A : amP (n := n) e c0 c1)
    (a : aW) (rho s : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) c9,
    ‖cfN a rho (fun i p => A.column i p) (g8 x s)‖ ^ 2
theorem um9 (A : amP (n := n) e c0 c1)
    (a : aW) (rho s : ℝ) : 0 ≤ A.czT a rho s :=
  integral_nonneg fun _ => sq_nonneg _
theorem oxW (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qf Q) (hei : IsEmbedding e)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C) (hpos : ∀ q v, 0 ≤ Q q v v)
    (a : aW) (r : ℝ) (hball : Metric.ball a r ⊆ S) :
    A.b5w Q a r ≤ A.energy Q :=
  setIntegral_mono_set (A.boa Q hQ hei hb)
    (Eventually.of_forall fun p =>
      div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num))
    (Eventually.of_forall hball)
theorem h6W (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qf Q) (hei : IsEmbedding e)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C) (hpos : ∀ q v, 0 ≤ Q q v v)
    (a : aW) {r R : ℝ} (hrR : r ≤ R) (hball : Metric.ball a R ⊆ S) :
    A.b5w Q a r ≤ A.b5w Q a R :=
  setIntegral_mono_set ((A.boa Q hQ hei hb).mono_set hball)
    (Eventually.of_forall fun p =>
      div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num))
    (Eventually.of_forall (Metric.ball_subset_ball hrR))
end amP
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem ox9
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (W : amP (n := n) e c0 c1) (hmap : W.map = A.map)
    (hcol : ∀ i, ∀ᵐ p ∂mu, W.column i p =
      fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1)) (r : ℝ) :
    ∀ᵐ p ∂mu, (r * B (W.map p) (W.column 0 p) (W.column 0 p) +
      r⁻¹ * B (W.map p) (W.column 1 p) (W.column 1 p)) / 2 =
        (r * xZ g A.map p 0 0 + r⁻¹ * xZ g A.map p 1 1) / 2 := by
  filter_upwards [hcol 0, hcol 1, ae_restrict_of_ae A.beY,
    ae_restrict_mem isOpen_interior.measurableSet] with p h0 h1 hp hm
  rw [hmap, h0, h1,
    eMN g e he B hdiag (hp (interior_subset hm)) 0,
    eMN g e he B hdiag (hp (interior_subset hm)) 1]
theorem oxS
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qh (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (W : amP (n := n) e c0 c1) (hmap : W.map = A.map)
    (hcol : ∀ i, ∀ᵐ p ∂mu, W.column i p =
      fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1)) (r : ℝ) :
    W.anI B r = ∫ p in pJ,
      (r * xZ g A.map p 0 0 + r⁻¹ * xZ g A.map p 1 1) / 2 := by
  unfold amP.anI
  rw [dAh]
  exact integral_congr_ae
    (ox9 A e he B hdiag W hmap hcol r)
variable [CompactSpace M] [T2Space M]
theorem agw.fJ6
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) (r : ℝ) :
    IntegrableOn (fun p =>
      (r * xZ g A.map p 0 0 + r⁻¹ * xZ g A.map p 1 1) / 2)
        pJ volume := by
  obtain ⟨d, e, he, hei, yA⟩ := q6.fEa (n := n) (M := M)
  have he1 : ContMDiff (𝓡 n) (𝓡 d) 1 e := he.of_le (by simp)
  obtain ⟨B, K, hB, -, hb, -, -, acN⟩ := juM g e he1 yA
  obtain ⟨W, hmap, hcol⟩ := juK A e he1
  have hdiag := h6Z g e he1 B acN
  have hae := ox9 A e he1 B hdiag W hmap hcol r
  change Integrable _ (volume.restrict pJ)
  rw [dAh]
  exact (W.h6O B hB hei.isEmbedding hb r).congr hae
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lbV
    (N : ajz)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ v w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v : d6} (hv : v ∈ Omega) (hne : v ≠ 0) :
    ∃ g : ℝ → d6,
      Ql ℝ ∞ g ∧ N.metric.og g (Icc 0 ‖v‖) ∧
      (∀ t ∈ Icc 0 ‖v‖, N.metric.inner (g t) (deriv g t) (deriv g t) = 1) ∧
      g 0 = e 0 ∧ g ‖v‖ = e v ∧
      (∀ t ∈ Icc 0 ‖v‖, g t = e ((t / ‖v‖) • v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g (‖v‖ * t) = e (t • v)) ∧
      deriv g ‖v‖ = fderiv ℝ e v (‖v‖⁻¹ • v) := by
  let ell : ℝ := ‖v‖
  have hell : 0 < ell := norm_pos_iff.mpr hne
  let c : ℝ → d6 := fun t => (ell⁻¹ * t) • v
  let q : ℝ → d6 := fun t => e (c t)
  let I : Set ℝ := c ⁻¹' Omega
  have hc : Ql ℝ ∞ c := (contDiff_const.mul contDiff_id).smul contDiff_const
  have hI : IsOpen I := aoV.preimage hc.continuous
  have jg (t : ℝ) (ht : t ∈ Icc 0 ell) : ell⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hell.le) ht.1, ?_⟩
    calc
      ell⁻¹ * t ≤ ell⁻¹ * ell := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hell.le)
      _ = 1 := inv_mul_cancel₀ hell.ne'
  have ahM : Icc 0 ell ⊆ I := fun t ht => ab8 v hv _ (jg t ht)
  have hq : Qe ℝ ∞ q I :=
    (contMDiffOn_iff_contDiffOn.mp he).comp hc.contDiffOn (fun _ ht => ht)
  have bzO : N.metric.og q I := (ow v hv).comp_mul ell⁻¹
  obtain ⟨g, hg, hgq⟩ := lbo
    isClosed_Icc hI ahM hq
  have jwP : N.metric.og g (Icc 0 ell) := by
    intro t ht
    obtain ⟨p, u, w, hlocal⟩ := bzO t (ahM ht)
    refine ⟨p, u, w, ?_⟩
    filter_upwards [hlocal, hgq t ht] with s hs hgs
    exact ⟨hgs.trans hs.1, hs.2⟩
  have hzI : (0 : ℝ) ∈ Icc 0 ell := ⟨le_rfl, hell.le⟩
  have hg0 : g 0 = e 0 := by
    simpa only [q, c, mul_zero, zero_smul] using (hgq 0 hzI).self_of_nhds
  have hcd (t : ℝ) : Qs c (ell⁻¹ • v) t := by
    simpa only [c, mul_one] using!
      (((hasDerivAt_id t).const_mul ell⁻¹).smul_const v)
  have hqd (t : ℝ) (ht : t ∈ Icc 0 ell) :
      deriv q t = fderiv ℝ e (c t) (ell⁻¹ • v) := by
    have hed := (((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (aoV.mem_nhds (ahM ht))).differentiableAt (by simp)).hasFDerivAt
    exact (hed.comp_hasDerivAt t (hcd t)).deriv
  have hnorm : ‖ell⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hell.le)]
    exact inv_mul_cancel₀ hell.ne'
  have hqd0 : deriv q 0 = fderiv ℝ e 0 (ell⁻¹ • v) := by
    have hed : HasFDerivAt e (fderiv ℝ e 0) (c 0) := by
      simpa only [c, mul_zero, zero_smul] using
        (((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
          (aoV.mem_nhds cz8)).differentiableAt (by simp)).hasFDerivAt
    exact (hed.comp_hasDerivAt 0 (hcd 0)).deriv
  have a0A : N.metric.inner (g 0) (jV (n := 2) g 0)
      (jV (n := 2) g 0) = 1 := by
    rw [a4e, (hgq 0 hzI).deriv_eq, hqd0, hg0]
    simpa only [mfderiv_eq_fderiv,
      real_inner_self_eq_norm_sq, hnorm, one_pow] using! d7 (ell⁻¹ • v) (ell⁻¹ • v)
  have hunit (t : ℝ) (ht : t ∈ Icc 0 ell) :
      N.metric.inner (g t) (deriv g t) (deriv g t) = 1 := by
    simpa only [a4e] using
      ery N hell jwP Subset.rfl a0A t ht
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ell * t ∈ Icc 0 ell := by
    refine ⟨mul_nonneg hell.le ht.1, ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hell.le
  have hvalue (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g (ell * t) = e (t • v) := by
    simpa only [q, c, ← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul] using
      (hgq (ell * t) (htime t ht)).self_of_nhds
  refine ⟨g, hg, jwP, hunit, hg0, ?_, ?_, hvalue, ?_⟩
  · simpa only [mul_one, one_smul] using hvalue 1 ⟨zero_le_one, le_rfl⟩
  · intro t ht
    simpa only [q, c, div_eq_mul_inv, mul_comm] using (hgq t ht).self_of_nhds
  · rw [(hgq ell ⟨hell.le, le_rfl⟩).deriv_eq, hqd ell ⟨hell.le, le_rfl⟩]
    simp only [c, inv_mul_cancel₀ hell.ne', one_smul, ell]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem jwQ (w : d6) :
    ajJ w 0 = -w 1 ∧ ajJ w 1 = w 0 := by
  simp [uC1, Complex.orthonormalBasisOneI_repr_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
private theorem uC2 (u w : d6) :
    inner ℝ (-ajJ w) u = inner ℝ (ajJ u) w := by
  have hu := jwQ u
  have hw := jwQ w
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    hu.1, hu.2, hw.1, hw.2]
  ring
theorem uC3
    {gamma : ℝ → d6} (hg : Ql ℝ ∞ gamma)
    {v : d6} (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (hL : ∀ w, L w = (inner ℝ v w, inner ℝ (ajJ v) w))
    (G : Ja ℝ ℝ) {f : ℝ → ℝ}
    (hG : Qe ℝ ∞ G G.source) (hf : Qe ℝ ∞ f G.target)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    {t : ℝ} (ht : t ∈ G.source) (hpos : 0 < (L (deriv gamma t)).1)
    {w : d6} (hw : 0 < inner ℝ (ajJ (deriv gamma t)) w) :
    0 < (L w).2 - deriv f (G t) * (L w).1 ∧
      inner ℝ (-ajJ w) w = 0 ∧
      0 < inner ℝ (-ajJ w) (L.symm (1, deriv f (G t))) := by
  have aks := fK3 hg L G hG hf r7 ht
  have fO := congrArg Prod.fst aks
  simp only [Prod.smul_fst, smul_eq_mul, mul_one] at fO
  have hd : 0 < deriv G t := fO ▸ hpos
  have hv : v ≠ 0 := by
    intro hz
    simp only [hL, hz, inner_zero_left] at hpos
    exact (lt_irrefl 0) hpos
  have hdet : (L (deriv gamma t)).1 * (L w).2 -
      (L (deriv gamma t)).2 * (L w).1 =
      inner ℝ v v * inner ℝ (ajJ (deriv gamma t)) w := by
    rw [hL, hL]
    have hv' := jwQ v
    have ht' := jwQ (deriv gamma t)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, hv'.1, hv'.2, ht'.1, ht'.2]
    ring
  have mo := mul_pos (real_inner_self_pos.mpr hv) hw
  have ad7 : 0 < deriv G t * ((L w).2 - deriv f (G t) * (L w).1) := by
    rw [aks] at hdet
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at hdet
    nlinarith only [hdet, mo]
  refine ⟨(mul_pos_iff_of_pos_left hd).mp ad7, ?_, ?_⟩
  · rw [inner_neg_left, real_inner_comm, cZ9, neg_zero]
  · have bvj : deriv gamma t = deriv G t • L.symm (1, deriv f (G t)) := by
      apply L.injective
      simpa only [map_smul, L.apply_symm_apply] using aks
    have hsep : 0 < inner ℝ (-ajJ w) (deriv gamma t) := by
      rwa [uC2]
    rw [bvj, real_inner_smul_right] at hsep
    exact (mul_pos_iff_of_pos_left hd).mp hsep
theorem lb5
    {gamma : ℝ → d6} (hg : Ql ℝ ∞ gamma)
    {a b : ℝ} (hab : a < b) {v : d6}
    (hpos : ∀ t ∈ Icc a b, 0 < inner ℝ v (deriv gamma t))
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t)) :
    ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Ja ℝ ℝ) (f : ℝ → ℝ),
      Icc a b ⊆ G.source ∧ StrictMonoOn G G.source ∧
      Qe ℝ ∞ G G.source ∧ Qe ℝ ∞ f G.target ∧
      (∀ t ∈ G.source, L (gamma t) = (G t, f (G t))) ∧
      G '' Icc a b = Icc (G a) (G b) ∧ Icc (G a) (G b) ⊆ G.target ∧
      (∀ t ∈ Icc a b,
        0 < (L (d t)).2 - deriv f (G t) * (L (d t)).1 ∧
        inner ℝ (-ajJ (d t)) (d t) = 0 ∧
        0 < inner ℝ (-ajJ (d t)) (L.symm (1, deriv f (G t)))) ∧
      Nonempty (aF9 f (G a) (G b)
        (L (d a)).1 (L (d a)).2 (L (d b)).1 (L (d b)).2) := by
  obtain ⟨l, u, G, L, f, hla, hbu, hsource, axV, hL, hmono, hG,
    _, _, hf, r7, himage, htarget, _⟩ :=
    feU hg hab.le hpos
  have hI : Icc a b ⊆ G.source := by
    rw [hsource]
    exact fun _ ht => ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩
  have feV : StrictMonoOn G G.source := by
    intro x hx y hy hxy
    simpa only [axV] using hmono hx hy hxy
  have adx (t : ℝ) (ht : t ∈ Icc a b) := uC3
    hg L hL G hG hf r7 (hI ht)
    (show 0 < (L (deriv gamma t)).1 by simpa only [hL] using hpos t ht) (hd t ht)
  refine ⟨L, G, f, hI, feV, hG, hf, r7, himage, htarget, adx, ?_⟩
  have ha := hI (left_mem_Icc.mpr hab.le)
  have hb := hI (right_mem_Icc.mpr hab.le)
  exact oDv G.open_target hf G.open_target hf
    (feV ha hb hab) (G.map_source ha) (G.map_source hb)
    (adx a (left_mem_Icc.mpr hab.le)).1 (adx b (right_mem_Icc.mpr hab.le)).1
theorem uCH
    {gamma : ℝ → d6} (hg : Ql ℝ ∞ gamma)
    {a b : ℝ} (hab : a < b) (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t)) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
      (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Fin n → Ja ℝ ℝ) (f : Fin n → ℝ → ℝ),
      0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      ∀ i : Fin n,
        Icc (c i.castSucc) (c i.succ) ⊆ (G i).source ∧
        StrictMonoOn (G i) (G i).source ∧
        Qe ℝ ∞ (G i) (G i).source ∧
        Qe ℝ ∞ (f i) (G i).target ∧
        (∀ t ∈ (G i).source, L i (gamma t) = (G i t, f i (G i t))) ∧
        G i '' Icc (c i.castSucc) (c i.succ) =
          Icc (G i (c i.castSucc)) (G i (c i.succ)) ∧
        Icc (G i (c i.castSucc)) (G i (c i.succ)) ⊆ (G i).target ∧
        (∀ t ∈ Icc (c i.castSucc) (c i.succ),
          0 < (L i (d t)).2 - deriv (f i) (G i t) * (L i (d t)).1 ∧
          inner ℝ (-ajJ (d t)) (d t) = 0 ∧
          0 < inner ℝ (-ajJ (d t)) ((L i).symm (1, deriv (f i) (G i t)))) ∧
        Nonempty (aF9 (f i) (G i (c i.castSucc)) (G i (c i.succ))
          (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
          (L i (d (c i.succ))).1 (L i (d (c i.succ))).2) := by
  obtain ⟨n, c, v, hn, hc, fO, hlast, hv⟩ :=
    oDw hg hab l7
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have aiE (i : Fin n) := lb5 hg
    (hc Fin.castSucc_lt_succ) (hv i).2.2.1 d
    (fun t ht => hd t ⟨(j8 i.castSucc).1.trans ht.1, ht.2.trans (j8 i.succ).2⟩)
  choose L G f aiE using aiE
  exact ⟨n, c, L, G, f, hn, hc, fO, hlast, aiE⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uOL
    (K : ℝ) {delta alpha : ℝ} (hdelta : 0 < delta) (bov : delta < 1)
    (aal : 0 ≤ alpha) :
    ∃ R : ℝ, 0 < R ∧ R < 1 / 10 ∧
      ∀ b : ℝ, 0 < b → b ≤ R → ∀ (N : ajz) (radius : ℝ), radius ≠ 0 →
        N.aW9 K →
        ∀ (u : ℝ × ℝ → d6) (S I : Set ℝ),
          IsOpen S → IsOpen I → Icc (0 : ℝ) b ⊆ I →
          Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I) →
          (∀ s ∈ S, N.metric.og (fun t => u (s, t)) I) →
          (∀ s ∈ S, u (s, 0) = r9 radius s) →
          ∀ normal : ℝ → d6, Ql ℝ ∞ normal →
            (∀ s, N.metric.inner (r9 radius s)
              (normal s) (normal s) = 1) →
            (∀ s, N.metric.inner (r9 radius s) (normal s)
              (jV (n := 2) (r9 radius) s) = 0) →
            (∀ s ∈ S, jV (n := 2) (fun t => u (s, t)) 0 = normal s) →
            ∀ a ∈ S,
              aD1 N.metric N.connection radius a ≤ alpha →
              (∀ t ∈ Ioo (0 : ℝ) b, u (a, t) ∈ ap4) →
              ∀ t ∈ Icc (0 : ℝ) b,
                (∀ v : ℝ × ℝ,
                  (1 - delta) ^ 2 *
                    ((aot N.metric radius a) ^ 2 * v.1 ^ 2 + v.2 ^ 2) ≤
                    N.metric.inner (u (a, t))
                      (fderiv ℝ u (a, t) v) (fderiv ℝ u (a, t) v)) ∧
                Function.Injective (fderiv ℝ u (a, t)) := by
  obtain ⟨R, hR, a2H, uON⟩ :=
    uOa K hdelta bov aal
  refine ⟨R, hR, a2H, ?_⟩
  intro b hb hbR N radius aao hK u S I hS hI hsub hu ow fq
    normal hnormal hunit horth aev a ha aqn hmap
  obtain ⟨W, hW⟩ := uON b hb hbR N radius aao hK u S I hS hI hsub hu
    ow fq normal hnormal hunit horth aev a ha aqn hmap
  have a0A : N.metric.inner (u (a, 0))
      (jV (n := 2) (fun t => u (a, t)) 0)
      (jV (n := 2) (fun t => u (a, t)) 0) = 1 := by
    erw [aev a ha, fq a ha]
    exact hunit a
  have uOO := ery N hb (ow a ha) hsub a0A
  have uOP := uN9 N hS hI hu ow fq
    hnormal hunit horth aev ha hb hsub
  intro t ht
  have hdiff : Qu ℝ u (a, t) := (hu.contDiffOn.contDiffAt
    ((hS.prod hI).mem_nhds ⟨ha, hsub ht⟩)).differentiableAt (by simp)
  exact uOj N hdiff (sub_pos.mpr bov)
    (by linarith) (b5B N aao a)
    (uOO t ht) (uOP t ht) (hW t ht).2.2.2.2
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem oto
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qp (univ : Set M)) :
    k6s g D :=
  uBu hcompact
    (fun X hX _zeta axi => uBv g D hcompact X hX axi)
    (fun Gamma aag _zeta axi => uBw g D hcompact Gamma aag axi)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean bgM b9A aPG cYz
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
def cZ5 (i : Fin 2) (u : Plane → ℝ) : Plane → ℝ :=
  fun z => fderiv ℝ u z (EuclideanSpace.single i 1)
def bSI {n : ℕ} (i : Fin 2)
    (u : Plane → Qa ℝ (Fin n)) : Plane → Qa ℝ (Fin n) :=
  fun z => fderiv ℝ u z (EuclideanSpace.single i 1)
theorem oCi
    {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hu : Qe ℝ 1 u O) (i : Fin 2) :
    aaK i (cZ5 i u) u O := by
  intro phi hp hc hs
  have h := enI hO hu hp hc hs (EuclideanSpace.single i 1)
  simp only [smul_eq_mul, mul_comm (fderiv ℝ phi _ _)] at h
  have heq : (∫ z in O, phi z * fderiv ℝ u z (EuclideanSpace.single i 1)) =
      ∫ z in O, cZ5 i u z * phi z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => mul_comm _ _
  rw [heq] at h
  linarith
theorem oCj
    (k : ℕ) {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hs : Qe ℝ 1 u O) (hu : MemLp u 2 (volume.restrict O))
    (hd : ∀ i, ac4 k 2 (cZ5 i u) O) :
    ac4 (k + 1) 2 u O := by
  have hw : awB 2 u O :=
    ⟨hu, fun i => ⟨cZ5 i u, (hd i).memLp,
      oCi hO hs i⟩⟩
  refine ⟨hw, fun i => ?_⟩
  have hae := fKt hO hs
    (aXW hw i) (aMo hw i)
  exact (bu0 (by norm_num) hO hae).mpr (hd i)
theorem lba
    (k : ℕ) {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hs : Qe ℝ 1 u O) (hu : ac4 (k + 1) 2 u O) (i : Fin 2) :
    ac4 k 2 (cZ5 i u) O := by
  have hae := fKt hO hs
    (aXW hu.aDZ i)
    (aMo hu.aDZ i)
  exact (bu0 (by norm_num) hO hae).mp (hu.bO8 i)
theorem uyG
    {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hs : Qe ℝ ∞ u O) (hu : MemLp u 2 (volume.restrict O))
    (hd : ∀ i, MemLp (cZ5 i u) 2 (volume.restrict O))
    (hdd : ∀ i j, MemLp (cZ5 j (cZ5 i u))
      2 (volume.restrict O)) : ac4 2 2 u O := by
  apply oCj 1 hO (hs.of_le (by simp)) hu
  intro i
  apply oCj 0 hO
    ((hs.fderiv_of_isOpen hO (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffOn_const)
    (hd i)
  exact hdd i
theorem h8A {n : ℕ}
    {u : Plane → Qa ℝ (Fin n)} {z : Plane}
    (hu : Qu ℝ u z) (i : Fin 2) (j : Fin n) :
    cZ5 i (fun p => u p j) z =
      (fderiv ℝ u z (EuclideanSpace.single i 1)) j := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) j
  change fderiv ℝ (P ∘ u) z (EuclideanSpace.single i 1) = _
  rw [fderiv_comp z P.differentiableAt hu, P.fderiv]
  rfl
theorem fKM {n : ℕ}
    (k : ℕ) {O : Set Plane} (hO : IsOpen O)
    {u : Plane → Qa ℝ (Fin n)} (hs : Qe ℝ 1 u O)
    (hu : ∀ j, ac4 (k + 1) 2 (fun z => u z j) O) (i : Fin 2) (j : Fin n) :
    ac4 k 2 (fun z => bSI i u z j) O := by
  have hpart := lba k hO
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hs) (hu j) i
  apply (bu0 (by norm_num) hO ?_).mp hpart
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  exact h8A
    ((hs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) i j
theorem oCk {n : ℕ}
    {u : Plane → Qa ℝ (Fin n)} {z : Plane}
    (hu : Qo ℝ ∞ u z) (a b : Fin 2) (j : Fin n) :
    cZ5 b (cZ5 a (fun p => u p j)) z =
      (fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single b 1)
        (EuclideanSpace.single a 1)) j := by
  have heq : cZ5 a (fun p => u p j) =ᶠ[𝓝 z]
      (fun p => (fderiv ℝ u p (EuclideanSpace.single a 1)) j) := by
    have hu1 : ContDiffAt ℝ 1 u z := hu.of_le (by simp)
    filter_upwards [hu1.eventually (by norm_num : (1 : ℕ∞ω) ≠ (∞ : ℕ∞ω))] with p hp
    exact h8A (hp.differentiableAt (by simp)) a j
  have hs : Qo ℝ 1 (fun p => fderiv ℝ u p (EuclideanSpace.single a 1)) z :=
    (hu.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
  change fderiv ℝ _ z (EuclideanSpace.single b 1) = _
  rw [heq.fderiv_eq]
  rw [show fderiv ℝ (fun p => (fderiv ℝ u p (EuclideanSpace.single a 1)) j) z
        (EuclideanSpace.single b 1) =
      (fderiv ℝ (fun p => fderiv ℝ u p (EuclideanSpace.single a 1)) z
        (EuclideanSpace.single b 1)) j from
      h8A (hs.differentiableAt (by simp)) b j]
  rw [q6.ckt (hu.of_le (WithTop.coe_le_coe.mpr le_top))]
theorem oCh {n : ℕ}
    {O : Set Plane} (hO : IsOpen O) {u : Plane → Qa ℝ (Fin n)}
    (hs : Qe ℝ ∞ u O) (hu : MemLp u 2 (volume.restrict O))
    (hd : ∀ i : Fin 2, MemLp (fun z => fderiv ℝ u z (EuclideanSpace.single i 1))
      2 (volume.restrict O))
    (hdd : ∀ i j : Fin 2, MemLp (fun z => fderiv ℝ (fderiv ℝ u) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 2 (volume.restrict O)) :
    ∀ j : Fin n, ac4 2 2 (fun z => u z j) O := by
  intro j
  apply uyG hO
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hs) (hu.eval_piLp j)
  · intro i
    apply MemLp.ae_eq ?_ ((hd i).eval_piLp j)
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact (h8A
      ((hs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) i j).symm
  · intro a b
    apply MemLp.ae_eq ?_ ((hdd b a).eval_piLp j)
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact (oCk (hs.contDiffAt (hO.mem_nhds hz)) a b j).symm
theorem uyE {n : ℕ}
    {O : Set Plane} (hO : IsOpen O) {u : Plane → Qa ℝ (Fin n)}
    (hs : Qe ℝ ∞ u O) (hu : ∀ j, ac4 2 2 (fun z => u z j) O)
    (a b : Fin 2) :
    MemLp (fun z => fderiv ℝ (fderiv ℝ u) z
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) 2 (volume.restrict O) := by
  have hVs : Qe ℝ ∞ (bSI b u) O :=
    (hs.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hV (j : Fin n) : ac4 1 2 (fun z => bSI b u z j) O :=
    fKM 1 hO (hs.of_le (by simp)) hu b j
  have hW : MemLp (bSI a (bSI b u))
      2 (volume.restrict O) := by
    apply MemLp.of_eval_piLp
    intro j
    exact fKM 0 hO (hVs.of_le (by simp)) hV a j
  apply MemLp.ae_eq ?_ hW
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  exact q6.ckt
    ((hs.contDiffAt (hO.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top))
    (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
theorem uyH {u : Plane → ℝ}
    (hc : Qt u) (hu : ac4 1 2 u Half) :
    MemLp u 4 (volume.restrict Half) := by
  have hup : ac4 1 (ENNReal.ofReal (4 / 3)) u Half :=
    gus.h7A 1
      ayw (isClosed_tsupport u) hc.measure_lt_top.ne
      (by norm_num) (by norm_num) (subset_refl _) hu
  have h : ac4 0 4 u Half := by
    convert! dyO.k8B 0
      (by norm_num : (1 : ℝ) ≤ 4 / 3) (by norm_num : (4 / 3 : ℝ) < 2) hc hup using 1
    norm_num
  exact h
theorem uyI
    {W V : Set Plane} (hW : IsOpen W) (hV : IsOpen V)
    (hVc : Qp (closure V)) (hVW : closure V ⊆ W)
    {u : Plane → ℝ} (hu : ac4 1 2 u (W ∩ Half)) :
    MemLp u 4 (volume.restrict (V ∩ Half)) := by
  obtain ⟨oF, alb, hc, _, hone, hs⟩ :=
    aOi.apg.bzR hVc hW hVW
  have j8 : ac4 1 2 (fun z => oF z * u z) Half :=
    cfe 1 ayw hW hu alb hc hs
  have hLp := (uyH hc.mul_right j8).mono_measure
    (Measure.restrict_mono_set volume (inter_subset_right : V ∩ Half ⊆ Half))
  apply MemLp.ae_eq ?_ hLp
  filter_upwards [ae_restrict_mem (hV.inter ayw).measurableSet] with z hz
  change oF z * u z = u z
  rw [hone z (subset_closure hz.1), one_mul]
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG
open agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
private theorem uy5
    {f : Plane → ℝ} {K : Set Plane} {J : Plane → Plane →L[ℝ] ℝ}
    (hJ : Qf J) (hd : ∀ x ∈ K, HasFDerivWithinAt f (J x) K x) :
    Qe ℝ 1 f K := by
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) f K
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num : (0 : ℕ∞ω) ≠ (∞ : ℕ∞ω))]
  intro x hx
  refine ⟨K, ?_, ?_, J, hd, contDiffOn_zero.mpr hJ.continuousOn⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · intro h
    norm_num at h
theorem uy6
    {u U : Plane → ℝ} (hc : Qt u) (hu : ac4 4 2 u Half)
    {O : Set Plane} (hO : IsOpen O) (hconv : Convex ℝ O) (hOH : O ⊆ Half)
    (hUs : Qe ℝ ∞ U O) (hU : U =ᵐ[volume.restrict O] u)
    (hUc : Qj U (closure O)) :
    Qe ℝ 2 U (closure O) := by
  obtain ⟨G, hGc, hG⟩ := owm hc hu.le_succ
  let v (i : Fin 2) := bx3 2 Half (tsupport u) 1 (fun _ : Fin 1 => i) u
  have hvc (i : Fin 2) : Qt (v i) :=
    k8C hc (isClosed_tsupport u) (subset_refl _) 1 _
  have hv (i : Fin 2) : ac4 3 2 (v i) Half := by
    simpa only [v] using jvd
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) ayw (isClosed_tsupport u)
      1 4 (by omega) (fun _ : Fin 1 => i) hu (subset_refl _)
  have k8D (i : Fin 2) : v i =ᵐ[volume.restrict Half] afg 2 i u Half := by
    have h := h7B
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) ayw (isClosed_tsupport u)
      1 4 (by omega) (fun _ : Fin 1 => i) hu (subset_refl _)
    simpa only [v, cQx, dmB] using h
  have hpart (i : Fin 2) : EqOn (G i)
      (fun x => fderiv ℝ U x (EuclideanSpace.single i 1)) O := by
    have hp : MemLp (afg 2 i u Half) 2 (volume.restrict O) :=
      (aXW hu.aDZ i).mono_measure
        (Measure.restrict_mono_set volume hOH)
    have hw : aaK i (afg 2 i u Half) U O :=
      jwz hO i hU.symm
        ((aMo hu.aDZ i).restrict hO hOH)
    have alR := fKt hO
      (hUs.of_le (by simp)) hp hw
    have hae : G i =ᵐ[volume.restrict O]
        (fun x => fderiv ℝ U x (EuclideanSpace.single i 1)) := by
      have hg : afg 2 i u Half =ᵐ[volume.restrict O] G i :=
        ae_restrict_of_ae_restrict_of_subset hOH (hG i)
      exact hg.symm.trans alR
    apply Measure.eqOn_open_of_ae_eq hae hO (hGc i).continuousOn
    exact (hUs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hGs (i : Fin 2) : Qe ℝ ∞ (G i) O :=
    ((hUs.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const).congr (hpart i)
  have hGv (i : Fin 2) : G i =ᵐ[volume.restrict O] v i :=
    ae_restrict_of_ae_restrict_of_subset hOH ((k8D i).trans (hG i)).symm
  have hG1 (i : Fin 2) : Qe ℝ 1 (G i) (closure O) := by
    obtain ⟨J, hJ, _, hd⟩ := k8b
      (hvc i) (hv i) hO hconv hOH (hGs i) (hGv i) (hGc i).continuousOn
    exact uy5 hJ (fun x _ => hd x)
  let D : Plane → Plane →L[ℝ] ℝ := fun x => q6.c7F (fun i => G i x)
  have hDc : Qf D := by
    have h (i : Fin 2) :=
      (ContinuousLinearMap.smulRightL ℝ Plane ℝ (EuclideanSpace.proj i)).continuous.comp (hGc i)
    exact (h 0).add (h 1)
  have hD1 : Qe ℝ 1 D (closure O) := by
    have h (i : Fin 2) :=
      (ContinuousLinearMap.smulRightL ℝ Plane ℝ (EuclideanSpace.proj i)).contDiff.comp_contDiffOn
        (hG1 i)
    exact (h 0).add (h 1)
  have hDu : EqOn D (fderiv ℝ U) O := by
    intro x hx
    rw [← q6.kK5 (fderiv ℝ U x)]
    exact congrArg q6.c7F (funext fun i => hpart i hx)
  obtain ⟨J, hJ, hUJ, hd⟩ := k8b
    hc hu.le_succ hO hconv hOH hUs hU hUc
  have hDJ : EqOn D J (closure O) := (hDu.trans hUJ).closure hDc hJ
  change ContDiffOn ℝ ((1 : ℕ∞ω) + 1) U (closure O)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num : (1 : ℕ∞ω) ≠ (∞ : ℕ∞ω))]
  intro x hx
  refine ⟨closure O, ?_, ?_, D, ?_, hD1⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · intro h
    norm_num at h
  · intro y hy
    rw [hDJ hy]
    exact hd y
theorem uy7
    {W O : Set Plane} (hW : IsOpen W) (hO : IsOpen O)
    (hOc : Qp (closure O)) (hconv : Convex ℝ O)
    (hOH : O ⊆ Half) (hOW : closure O ⊆ W)
    {u : Plane → ℝ} (hu : ac4 4 2 u (W ∩ Half))
    (hs : Qe ℝ ∞ u O) (hc : Qj u (closure O)) :
    Qe ℝ 2 u (closure O) := by
  obtain ⟨oF, alb, cyv, _, hone, hsupp⟩ :=
    aOi.apg.bzR hOc hW hOW
  have j8 : ac4 4 2 (fun z => oF z * u z) Half :=
    b9A.cfe 4
      ayw hW hu alb cyv hsupp
  apply uy6 cyv.mul_right j8 hO hconv hOH hs
  · filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    change u z = oF z * u z
    rw [hone z (subset_closure hz), one_mul]
  · exact hc
theorem uyU
    {n : ℕ} {W O : Set Plane} (hW : IsOpen W) (hO : IsOpen O)
    (hOc : Qp (closure O)) (hconv : Convex ℝ O)
    (hOH : O ⊆ Half) (hOW : closure O ⊆ W)
    {u : Plane → Qa ℝ (Fin n)}
    (hu : ∀ i, ac4 4 2 (fun z => u z i) (W ∩ Half))
    (hs : Qe ℝ ∞ u O) (hc : Qj u (closure O)) :
    Qe ℝ 2 u (closure O) := by
  apply contDiffOn_piLp'
  intro i
  exact uy7 hW hO hOc hconv hOH hOW (hu i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hs)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hc)
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
theorem jwc
    {f g : ℝ → ℝ} (hf : Qf f) (hg : Qf g)
    {period epsilon : ℝ} (p8 : 0 < period) (hepsilon : 0 < epsilon)
    (yJ : ∀ x, |f x - g x| < epsilon / (2 * period))
    {alpha beta : ℝ} (hab : alpha ≤ beta) (aDY : beta ≤ alpha + period) :
    |(∫ x in alpha..beta, f x) - ∫ x in alpha..beta, g x| < epsilon := by
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := alpha) (b := beta) (fun x _ =>
      show ‖f x - g x‖ ≤ epsilon / (2 * period) from (yJ x).le)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable alpha beta)
    (hg.intervalIntegrable alpha beta), Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  have hlen : beta - alpha ≤ period := by linarith
  have hcoef : 0 ≤ epsilon / (2 * period) := by positivity
  have kF : epsilon / (2 * period) * period = epsilon / 2 := by
    field_simp
  exact (hbound.trans ((mul_le_mul_of_nonneg_left hlen hcoef).trans_eq kF)).trans_lt
    (half_lt_self hepsilon)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem oBH
    (P : oY.ac5 F circumference)
    {time : ℝ} (htime : time ∈ Icc a b)
    {e : P.charts.Point → W} (he : Qn (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qg 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → P.charts.Point}
    (kN : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (hp : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ sigma : ℝ → P.charts.Point, Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ sigma ∧
      Function.Periodic sigma c9 ∧ aKM P sigma time ∧
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < epsilon) ∧
      ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
        |akH P.flow (fun y _ => sigma y) time alpha beta -
          akH P.flow (fun y _ => gamma y) time alpha beta| < epsilon ∧
        |aNF P.flow (fun y _ => sigma y) time alpha beta -
          aNF P.flow (fun y _ => gamma y) time alpha beta| < epsilon := by
  have p8 : 0 < c9 := by unfold c9; positivity
  let tolerance := min epsilon (epsilon / (2 * c9))
  have a2B : 0 < tolerance := lt_min hepsilon (by positivity)
  obtain ⟨sigma, oO, dP5, fKK, iJ, oM, hdensity⟩ :=
    uxj P htime he hU heU jD hre
      kN hp a0y a2B
  have hs2 : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 sigma :=
    oO.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hsource := guZ P.flow he hU heU jD hre
    htime kN (u9.c8W P a0y)
  have htarget := guZ P.flow he hU heU jD hre
    htime hs2 (u9.c8W P fKK)
  refine ⟨sigma, oO, dP5, fKK, ?_, ?_⟩
  · intro x
    exact ⟨(iJ x).1.trans_le (min_le_left _ _),
      (iJ x).2.1.trans_le (min_le_left _ _),
      (iJ x).2.2.trans_le (min_le_left _ _)⟩
  · intro alpha beta hab aDY
    exact ⟨jwc htarget.1 hsource.1 p8 hepsilon
      (fun x => (oM x).trans_le (min_le_right _ _)) hab aDY,
      jwc htarget.2 hsource.2 p8 hepsilon
        (fun x => (hdensity x).trans_le (min_le_right _ _)) hab aDY⟩
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate SchwartzMap
namespace Complex
private theorem orI {z : ℂ} (hz : z ≠ 0) :
    aKd z = z ↔ ‖z‖ = 1 := by
  constructor
  · intro h
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hh := congrArg norm h
    simp only [aKd, norm_inv, norm_conj] at hh
    have hp : ‖z‖ * ‖z‖ = 1 := by
      calc
        _ = ‖z‖ * ‖z‖⁻¹ := congrArg (fun t : ℝ => ‖z‖ * t) hh.symm
        _ = 1 := mul_inv_cancel₀ hn
    nlinarith [norm_nonneg z]
  · intro h
    apply inv_eq_of_mul_eq_one_left
    rw [mul_conj', h]
    norm_num
private theorem t7x (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hJ : ∀ z, f (aKd z) = aKd (f z)) (z : ℂ) :
    ‖f z‖ = 1 ↔ ‖z‖ = 1 := by
  by_cases hz : z = 0
  · simp only [hz, hf0, norm_zero, zero_ne_one]
  · have hfz : f z ≠ 0 := by
      intro h
      exact hz (f.injective (h.trans hf0.symm))
    rw [← orI hfz, ← hJ, f.injective.eq_iff,
      orI hz]
private theorem orJ (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hs : ∀ z, ‖f z‖ = 1 ↔ ‖z‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 := by
  by_contra hh
  have hgt : 1 < ‖f z‖ := lt_of_not_ge hh
  let q : ℝ → ℝ := fun t => ‖f (t • z)‖
  have hq : Qf q := f.continuous.comp (continuous_id.smul continuous_const) |>.norm
  have hq0 : q 0 = 0 := by simp only [q, zero_smul, hf0, norm_zero]
  have hq1 : q 1 = ‖f z‖ := by simp only [q, one_smul]
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hq.continuousOn (show (1 : ℝ) ∈ Icc (q 0) (q 1) by rw [hq0, hq1]; exact ⟨by norm_num, hgt.le⟩)
  have htn : t ≠ 1 := by
    intro he
    subst t
    rw [hq1] at hqt
    exact (ne_of_gt hgt) hqt
  have eqJ : ‖t • z‖ = 1 := (hs _).mp hqt
  have cQ : ‖t • z‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1
      _ < 1 := by simpa only [mul_one] using lt_of_le_of_ne ht.2 htn
  exact (ne_of_lt cQ) eqJ
theorem t6Q (μ : 𝓢(ℂ, ℂ))
    (hμ : Qt (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), μ z = 0)
    (href : ∀ z ≠ 0, μ z = (z / conj z) ^ 2 * conj (μ (aKd z))) :
    ∃ f : ℂ ≃ₜ ℂ, Ql ℝ ∞ (f : ℂ → ℂ) ∧ Ql ℝ ∞ (f.symm : ℂ → ℂ) ∧
      f 0 = 0 ∧ f 1 = 1 ∧ (∀ z, ‖f z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z, ‖f z‖ < 1 ↔ ‖z‖ < 1) ∧
      ∀ z, fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
        μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I) := by
  obtain ⟨f, hf, hfi, hf0, hf1, a, ha, b5s, heq⟩ :=
    t68 μ hμ hk hbound
  have orK : AnalyticAt ℂ (f : ℂ → ℂ) 0 := by
    apply analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hzero] with z hz
    apply orF (hf.differentiable (by simp) z)
    rw [heq, hz, zero_mul]
  have k5P : f.symm 0 = 0 := f.injective (by simpa only [f.apply_symm_apply] using hf0.symm)
  have epx : deriv (f : ℂ → ℂ) 0 ≠ 0 := by
    have hh := orG f (z := 0)
      (show DifferentiableAt ℂ (f : ℂ → ℂ) (f.symm 0) by
        rw [k5P]; exact orK.differentiableAt) (hfi.differentiable (by simp) 0)
    simpa only [k5P] using hh.1
  let R := fJQ f hf0
  have hR0 : R 0 = 0 := by
    change b0G f 0 = 0
    simp only [b0G,
      aKd, map_zero, inv_zero, hf0]
  have hR1 : R 1 = 1 := by
    change b0G f 1 = 1
    simp only [b0G,
      aKd, map_one, inv_one, hf1]
  have hR := t7t f hf0 hf hfi μ hμ heq
  have bSl := t64 f hf0 hf μ hμ hzero.self_of_nhds heq href
  have ayt : f = R := t7q f R μ hf hfi hR.1
    hf0 hf1 hR0 hR1 ha b5s (t7j f hf0 orK epx)
    heq bSl
  have hJ (z : ℂ) : f (aKd z) = aKd (f z) := by
    have hh := congrArg (fun e : ℂ ≃ₜ ℂ => e (aKd z)) ayt
    change f (aKd z) =
      aKd (f (aKd (aKd z))) at hh
    simpa only [k5O] using hh
  have hs := t7x f hf0 hJ
  have hclosed (z : ℂ) : ‖f z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
    constructor
    · intro hz
      have his (y : ℂ) : ‖f.symm y‖ = 1 ↔ ‖y‖ = 1 := by
        simpa only [f.apply_symm_apply] using (hs (f.symm y)).symm
      simpa only [f.symm_apply_apply] using orJ f.symm k5P his hz
    · exact orJ f hf0 hs
  refine ⟨f, hf, hfi, hf0, hf1, hclosed, ?_, heq⟩
  intro z
  exact lt_iff_le_and_ne.trans ((hclosed z).and (not_congr (hs z))) |>.trans
    lt_iff_le_and_ne.symm
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
abbrev csE (n : ℕ) :=
  ℝ × (Qa ℝ (Fin n) × (ℝ × ℝ))
abbrev dmm (n : ℕ) :=
  csE n × csE n ×
    csE n
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (p : M)
def eMD : Set (dmm n) :=
  {z | z.1.1 ∈ Ioo a b ∧
    z.1.2.1 ∈ (chartAt (Qa ℝ (Fin n)) p).target ∧ 0 < z.1.2.2.1}
noncomputable def eME (z : dmm n) :
    Qa ℝ (Fin n) :=
  (z.1.2.2.1 ^ 2)⁻¹ •
    (z.2.2.2.1 + M04.axl (F.connection z.1.1)
      (chartAt (Qa ℝ (Fin n)) p) z.1.2.1 z.2.1.2.1 z.2.1.2.1) -
    (z.2.1.2.2.1 / z.1.2.2.1 ^ 3) • z.2.1.2.1
noncomputable def gtP (z : dmm n) : ℝ :=
  fd9 F p (z.1.1, z.1.2.1)
      ((z.1.2.2.1)⁻¹ • z.2.1.2.1) ((z.1.2.2.1)⁻¹ • z.2.1.2.1) +
    bAd F p (z.1.1, z.1.2.1)
      (eME F p z) (eME F p z) +
    (z.2.1.2.2.2 / z.1.2.2.1) ^ 2
noncomputable def d6m (z : dmm n) :
    csE n :=
  (1, (eME F p z,
    (-gtP F p z * z.1.2.2.1,
      z.2.2.2.2.2 / z.1.2.2.1 ^ 2 -
        z.2.1.2.2.1 * z.2.1.2.2.2 / z.1.2.2.1 ^ 3 +
        gtP F p z * z.1.2.2.2)))
omit [Qd (𝓡 n) ∞ M] in
theorem jue :
    IsOpen (eMD (n := n) (a := a) (b := b) p) := by
  apply IsOpen.inter
  · exact isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
  · apply IsOpen.inter
    · exact (chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.preimage (by fun_prop)
    · exact isOpen_lt continuous_const
        (show Continuous (fun z : dmm n => z.1.2.2.1) by fun_prop)
theorem ota [T2Space M] :
    Qe ℝ ∞ (eME F p)
      (eMD (a := a) (b := b) p) := by
  intro z hz
  have hpos : z.1.2.2.1 ≠ 0 := ne_of_gt hz.2.2
  have dlf : z.1.2.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 hpos
  have ua5 : z.1.2.2.1 ^ 3 ≠ 0 := pow_ne_zero 3 hpos
  have u7 : Qo ℝ ∞
      (fun w : dmm n => (w.1.1, w.1.2.1)) z := by fun_prop
  have hcoeff : Qo ℝ ∞
      (fun w : dmm n => M04.axl (F.connection w.1.1)
        (chartAt (Qa ℝ (Fin n)) p) w.1.2.1) z := by
    have ahj := (oY.h6v F p).contDiffAt
      (prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2)
        ((chartAt (Qa ℝ (Fin n)) p).open_target.mem_nhds hz.2.1))
    exact ahj.comp (f := fun w : dmm n =>
      (w.1.1, w.1.2.1)) z u7
  apply ContDiffAt.contDiffWithinAt
  unfold eME
  fun_prop
theorem ua6 [T2Space M] :
    Qe ℝ ∞ (gtP F p)
      (eMD (a := a) (b := b) p) := by
  intro z hz
  have hopen := jue (n := n) (a := a) (b := b) p
  have hpos : z.1.2.2.1 ≠ 0 := ne_of_gt hz.2.2
  have u7 : Qo ℝ ∞
      (fun w : dmm n => (w.1.1, w.1.2.1)) z := by fun_prop
  have hm : Qo ℝ ∞
      (fun w : dmm n => bAd F p (w.1.1, w.1.2.1)) z := by
    exact ((gtQ F p).contDiffAt
      ((isOpen_Ioo.prod (chartAt (Qa ℝ (Fin n)) p).open_target).mem_nhds
        ⟨hz.1, hz.2.1⟩)).comp z u7
  have hr : Qo ℝ ∞
      (fun w : dmm n => fd9 F p (w.1.1, w.1.2.1)) z := by
    exact ((otb F p).contDiffAt
      ((isOpen_Ioo.prod (chartAt (Qa ℝ (Fin n)) p).open_target).mem_nhds
        ⟨hz.1, hz.2.1⟩)).comp z u7
  have kq := (ota F p).contDiffAt (hopen.mem_nhds hz)
  apply ContDiffAt.contDiffWithinAt
  unfold gtP
  fun_prop
theorem osR [T2Space M] :
    Qe ℝ ∞ (d6m F p)
      (eMD (a := a) (b := b) p) := by
  intro z hz
  have hopen := jue (n := n) (a := a) (b := b) p
  have hpos : z.1.2.2.1 ≠ 0 := ne_of_gt hz.2.2
  have dlf : z.1.2.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 hpos
  have ua5 : z.1.2.2.1 ^ 3 ≠ 0 := pow_ne_zero 3 hpos
  have kq := (ota F p).contDiffAt (hopen.mem_nhds hz)
  have hnorm := (ua6 F p).contDiffAt (hopen.mem_nhds hz)
  apply ContDiffAt.contDiffWithinAt
  unfold d6m
  fun_prop
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M]
set_option maxHeartbeats 1600000 in
theorem tT0 [T2Space M] [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) {J : Set ℝ} (hJ : IsOpen J)
    (hJF : J ⊆ Ioo a b) (C : bFj F J) {q : ℝ} (hq : q ∈ J)
    (hinj : Function.Injective (C.loops q : q9 → M))
    (S : aAy (F.metric q) (F.connection q) (C.loops q)) :
    ∃ (E : ℝ → ℝ) (W : (p : M) → Qh (𝓡 3) p),
      Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
        (fun p => (⟨p, W p⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x : ℝ, W (qo (C.loops q) x) =
        jV (n := 3) (fun r => qo (C.loops r) x) q) ∧
      IntegrableOn (c9x (F.connection q) S.disk.map)
        n7 volume ∧
      E q = als (F.metric q) (C.loops q) ∧
      (∀ᶠ r in 𝓝 q, als (F.metric r) (C.loops r) ≤ E r) ∧
      Qs E
        (-(∫ z in n7, c9x (F.connection q) S.disk.map z) +
          ∫ theta in (-Real.pi)..Real.pi,
            (F.metric q).inner (S.disk.map (Proofs.lT.lO theta))
              (W (S.disk.map (Proofs.lT.lO theta)))
              (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
                (Proofs.lT.lO theta) (Proofs.lT.lO theta))) q := by
  obtain ⟨d, dQ, V, hd, htime, aaV, hzero, hV, azn, fq⟩ :=
    tT1 F hJ C q hq hinj
  let T := Ioo (q - d) (q + d)
  have hT : IsOpen T := isOpen_Ioo
  have hqT : q ∈ T := by constructor <;> linarith
  have hshift (r : ℝ) (hr : r ∈ T) : r - q ∈ Ioo (-d) d := by
    constructor <;> linarith [hr.1, hr.2]
  have hTF : T ⊆ Ioo a b := by
    intro r hr
    have hh := hJF (htime (r - q) (hshift r hr))
    simpa only [add_sub_cancel] using hh
  let Psi : ℝ × M → M := fun w => dQ (w.2, w.1 - q)
  have aMq : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ Psi (T ×ˢ univ) :=
    aaV.comp (contMDiff_snd.prodMk (contMDiff_fst.sub contMDiff_const)).contMDiffOn
      (fun w hw => ⟨mem_univ _, hshift w.1 hw.1⟩)
  have bWb (p : M) : Psi (q, p) = p := by
    dsimp only [Psi]
    rw [sub_self, hzero]
  have omA (r : ℝ) (hr : r ∈ T) (x : ℝ) :
      Psi (r, qo (C.loops q) x) = qo (C.loops r) x := by
    simpa only [Psi, add_sub_cancel] using fq (r - q) (hshift r hr) x
  let W := V q
  have hW : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓡 3) M)) :=
    hV.comp (contMDiff_const.prodMk contMDiff_id)
  have abx (p : M) : jV (n := 3) (fun r => Psi (r, p)) q = W (Psi (q, p)) := by
    have h0 : (0 : ℝ) ∈ Ioo (-d) d := by constructor <;> linarith
    have aak : Qq (𝓘(ℝ, ℝ)) (𝓡 3) (fun r => dQ (p, r)) (q - q) := by
      have hh : Qq (𝓘(ℝ, ℝ)) (𝓡 3) (fun r => dQ (p, r)) 0 :=
        ((aaV.contMDiffAt (x := (p, 0)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ p, h0⟩)).comp 0
          ((contMDiffAt_const (c := p)).prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      simpa only [sub_self] using hh
    have hh := fJa (phi := fun r => r - q) (x := q)
      aak ((hasDerivAt_id q).sub_const q)
    have hh' : jV (n := 3) (fun r => Psi (r, p)) q =
        jV (n := 3) (fun r => dQ (p, r)) 0 := by
      have he : (jV (n := 3) (fun r => dQ (p, r)) (q - q) : lQ) =
          (jV (n := 3) (fun r => dQ (p, r)) 0 : lQ) :=
        congrArg (fun r => (jV (n := 3) (fun s => dQ (p, s)) r : lQ))
          (sub_self q)
      have hh0 : (jV (n := 3) (fun r => Psi (r, p)) q : lQ) =
          (jV (n := 3) (fun r => dQ (p, r)) (q - q) : lQ) := by
        simpa only [one_smul, Function.comp_def, Psi] using hh
      exact hh0.trans he
    have ho : jV (n := 3) (fun r => dQ (p, r)) 0 = W (dQ (p, 0)) := by
      simpa only [add_zero, W] using azn p 0 h0
    have hp0 : Psi (q, p) = dQ (p, 0) :=
      congrArg (fun r => dQ (p, r)) (sub_self q)
    exact hh'.trans (ho.trans (congrArg (fun y => (W y : lQ)) hp0.symm))
  have hagree (x : ℝ) : W (qo (C.loops q) x) =
      jV (n := 3) (fun r => qo (C.loops r) x) q := by
    have he : (fun r => Psi (r, qo (C.loops q) x)) =ᶠ[𝓝 q]
        (fun r => qo (C.loops r) x) := by
      filter_upwards [hT.mem_nhds hqT] with r hr
      exact omA r hr x
    have hdv := congrArg (fun L : ℝ →L[ℝ]
        Qh (𝓡 3) (Psi (q, qo (C.loops q) x)) => L 1)
      (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
    change jV (n := 3) (fun r => Psi (r, qo (C.loops q) x)) q =
      jV (n := 3) (fun r => qo (C.loops r) x) q at hdv
    rw [abx, bWb] at hdv
    exact hdv
  have dPo : (fun y => Psi (q, S.disk.map y)) = S.disk.map := funext fun y => bWb _
  obtain ⟨hRI, hder⟩ := tT2 F hT hTF Psi aMq S.disk.map
    S.cQf S.clj hqT W hW abx
    (fun z hz => by rw [dPo]; exact S.dmb z hz)
    (fun z hz => by rw [dPo]; exact S.harmonic z hz)
  rw [dPo] at hRI hder
  let E := fun r => ∫ z in n7,
    agl (F.metric r) (fun y => Psi (r, S.disk.map y)) z
  have hE0 : E q = als (F.metric q) (C.loops q) := by
    dsimp only [E]
    rw [dPo]
    exact tT3 S
  have avZ : ∀ᶠ r in 𝓝 q, als (F.metric r) (C.loops r) ≤ E r := by
    filter_upwards [hT.mem_nhds hqT] with r hr
    have sO : Qn (𝓡 3) (𝓡 3) 1 (fun p => Psi (r, p)) := by
      apply contMDiffOn_univ.mp
      exact (aMq.of_le (by simp)).comp
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ _ => ⟨hr, mem_univ _⟩)
    exact tT4 S (F.metric r) (C.loops r) (fun p => Psi (r, p))
      sO (omA r hr)
  refine ⟨E, W, hW, hagree, hRI, hE0, avZ, ?_⟩
  apply hder.congr_deriv
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  let v : lQ := mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
    (Proofs.lT.lO theta) (Proofs.lT.lO theta)
  exact congrArg (fun p => (F.metric q).inner p (W p) (v : Qh (𝓡 3) p))
    (bWb (S.disk.map (Proofs.lT.lO theta)))
end PoincareMT.bSv
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.amO
open atB ak2
theorem tTt {n : ℕ} [Nonempty (Fin n)]
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ1 : ContDiffOn ℝ 1 Q (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (bb6 : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, Q z ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (dPj : MemLp (fun z => fderiv ℝ Q z 1)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im})))
    (dPk : MemLp (fun z => fderiv ℝ Q z I)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im}))) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
    let F := H ∘ e.symm
    let lam := fun z => g.inner (F z)
      (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
    IntegrableOn (fun z => -(∑ i : Fin 2, fderiv ℝ (fun y =>
      fderiv ℝ (fun w => Real.log (lam w)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2) (e.symm ⁻¹' W) volume := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let Kp := e.symm ⁻¹' K
  let Wp := e.symm ⁻¹' W
  let F := H ∘ e.symm
  let jr9 := fun z => g.jd (H z)
    (fderivWithin ℝ H K z 1) (fderivWithin ℝ H K z 1)
  let lam := jr9 ∘ e.symm
  obtain ⟨hW, _hKclosed, fI3, _hclosure⟩ := bsY hr
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const continuous_im)
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKp : IsCompact Kp := e.symm.toHomeomorph.isCompact_preimage.mpr hK
  have hWp : IsOpen Wp := hW.preimage e.symm.continuous
  have h4F : Wp ⊆ Kp := preimage_mono hWK
  have hFs : ContDiffOn ℝ ∞ F Wp := hHi.comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hFc : ContinuousOn F Kp :=
    hH.continuousOn.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have hGc : ContinuousOn (fun z => g.jd (H z)) K :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn
      hH.continuousOn
  have hDc : ContinuousOn (fun z => fderivWithin ℝ H K z 1) K :=
    (hH.continuousOn_fderivWithin fI3 le_rfl).clm_apply continuousOn_const
  have aq3 : ContinuousOn lam Kp :=
    ((hGc.clm_apply hDc).clm_apply hDc).comp e.symm.continuous.continuousOn
      (fun _ hz => hz)
  have he0 : e.symm (b 0) = (1 : ℂ) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e.symm (b 1) = I := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hF0 (z : aW) : fderiv ℝ F z (b 0) = fderiv ℝ H (e.symm z) 1 := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 0)) = _
    rw [he0]
  have hF1 (z : aW) : fderiv ℝ F z (b 1) = fderiv ℝ H (e.symm z) I := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 1)) = _
    rw [heI]
  have dzL (z : aW) (hz : z ∈ Wp) :
      lam z = g.jd (F z)
        (fderiv ℝ H (e.symm z) 1) (fderiv ℝ H (e.symm z) 1) := by
    change g.jd (H (e.symm z))
      (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1) = _
    rw [fderivWithin_of_mem_nhds (dzH hz)]
    rfl
  have hGs : ContDiffOn ℝ ∞ (fun z => g.jd (F z)) Wp :=
    (contDiff_iff_contDiffAt.mpr g.afL).comp_contDiffOn hFs
  have hDs : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (b 0)) Wp :=
    (hFs.fderiv_of_isOpen (m := ∞) hWp (by simp)).clm_apply contDiffOn_const
  have gsN : ContDiffOn ℝ ∞ lam Wp := by
    apply ((hGs.clm_apply hDs).clm_apply hDs).congr
    intro z hz
    rw [dzL z hz, hF0]
  obtain ⟨_hPC, _hPCeq, hpos, _hP1, _hPI⟩ :=
    olY g hr m hH hQ hQ1 bb6 xg abP dPj dPk
  have a99 (z : aW) (hz : z ∈ Wp) :
      0 < lam z ∧ xZ g F z = lam z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hc := abP (e.symm z) (hWK hz)
    dsimp only at hc
    rw [fderivWithin_of_mem_nhds (dzH hz)] at hc
    change g.jd (F z) (fderiv ℝ H (e.symm z) 1)
        (fderiv ℝ H (e.symm z) 1) = g.jd (F z)
          (fderiv ℝ H (e.symm z) I) (fderiv ℝ H (e.symm z) I) ∧
      g.jd (F z) (fderiv ℝ H (e.symm z) 1)
        (fderiv ℝ H (e.symm z) I) = 0 at hc
    refine ⟨by rw [dzL z hz]; exact hpos (e.symm z) hz, ?_⟩
    have hpair (a d : Fin 2) :
        g.jd (F z) (fderiv ℝ F z (b a)) (fderiv ℝ F z (b d)) =
          if a = d then lam z else 0 := by
      fin_cases a <;> fin_cases d
      · change g.jd (F z) (fderiv ℝ F z (b 0))
          (fderiv ℝ F z (b 0)) = lam z
        rw [hF0, dzL z hz]
      · change g.jd (F z) (fderiv ℝ F z (b 0))
          (fderiv ℝ F z (b 1)) = 0
        rw [hF0, hF1]
        exact hc.2
      · change g.jd (F z) (fderiv ℝ F z (b 1))
          (fderiv ℝ F z (b 0)) = 0
        rw [hF1, hF0]
        exact (g.symm _ _ _).trans hc.2
      · change g.jd (F z) (fderiv ℝ F z (b 1))
          (fderiv ℝ F z (b 1)) = lam z
        rw [hF1, dzL z hz]
        exact hc.1.symm
    ext a d
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, b] using! hpair a d
  have hN (i j : Fin 2) : IntegrableOn (fun z =>
      let B := cZH D F z (b i) (b j)
      g.inner (F z) B B / lam z) (Kp ∩ Wp) volume := by
    rw [inter_eq_right.mpr h4F]
    exact tRZ D hr m hH hHi hQ hQ1 bb6 xg
      abP dPj dPk i j
  have hh := ol3 D hKp hWp hFc hFs aq3 gsN a99 hN
  rw [inter_eq_right.mpr h4F] at hh
  exact hh
end PoincareMT.amO
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tTu (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE) (r : ℝ),
      0 < r ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      let F := H ∘ e.symm
      let lam := fun z => gE.inner (F z)
        (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ W, ahO (amD H) z =
        bfp DE H z (amD H z)) ∧
      IntegrableOn (fun z => -(∑ i : Fin 2, fderiv ℝ (fun y =>
        fderiv ℝ (fun w => Real.log (lam w)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2) (e.symm ⁻¹' W) volume := by
  obtain ⟨gE, DE, r, m, Q, hr, hmap, hsource, hH, hHi, d7, hnorm,
      heq, hQ, hQ1, bb6, xg, dPj, dPk⟩ :=
    S.tSv hinj hsmooth l7 hx
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ e ∘ awh p
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have abP (z : ℂ) (hz : z ∈ K) :
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
        gE.inner (H z) (T 1) (T I) = 0 := by
    let T := fderivWithin ℝ H K z
    have h1 := hnorm z hz 1
    have hI := hnorm z hz I
    have hsum := hnorm z hz (1 + I)
    have hs : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at h1 hI
    rw [hs, map_add] at hsum
    change gE.inner (H z) (T 1 + T I) (T 1 + T I) = _ at hsum
    simp only [map_add, add_apply] at hsum
    rw [gE.symm (H z) (T I) (T 1)] at hsum
    exact ⟨h1.trans hI.symm, by linarith⟩
  refine ⟨gE, DE, r, hr, hmap, hsource, hH, hHi, d7, hnorm, heq, ?_⟩
  exact tTt DE hr m hH hHi hQ hQ1 bb6 xg
    abP dPj dPk
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex InnerProductSpace MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
open amO atB
private theorem tTk {E : Type*} [Qr E]
    [InnerProductSpace ℝ E] {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ L : E →L[ℝ] ℝ, L v ≠ 0 ∧ L w ≠ 0 := by
  by_cases h : inner ℝ v w = 0
  · have h' : inner ℝ w v = 0 := (real_inner_comm v w).trans h
    refine ⟨innerSL ℝ (v + w), ?_, ?_⟩
    · change inner ℝ (v + w) v ≠ 0
      rw [inner_add_left, h', add_zero]
      exact (real_inner_self_pos.mpr hv).ne'
    · change inner ℝ (v + w) w ≠ 0
      rw [inner_add_left, h, zero_add]
      exact (real_inner_self_pos.mpr hw).ne'
  · exact ⟨innerSL ℝ v, (real_inner_self_pos.mpr hv).ne', h⟩
private theorem tTl
    {E : Type*} [Qr E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} {V A : ℝ → E} {m : ℕ}
    (hf : Monotone f ∨ Antitone f) (hV : ContinuousAt V 0) (hA : ContinuousAt A 0)
    (hV0 : V 0 ≠ 0) (hA0 : A 0 ≠ 0)
    (xg : ∀ᶠ t in 𝓝 (0 : ℝ), deriv f t • V t = t ^ m • A t) : Even m := by
  obtain ⟨L, hLV, hLA⟩ := tTk hV0 hA0
  let q := fun t => L (A t) / L (V t)
  have omn : ContinuousAt (fun t => L (V t)) 0 := L.continuous.continuousAt.comp hV
  have hqc : ContinuousAt q 0 :=
    (L.continuous.continuousAt.comp hA).div omn hLV
  have hq0 : q 0 ≠ 0 := div_ne_zero hLA hLV
  apply tTm hf hqc hq0
  filter_upwards [xg, omn.eventually_ne hLV] with t ht hn
  have hh := congrArg L ht
  simp only [map_smul, smul_eq_mul] at hh
  dsimp only [q]
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  exact hh
private theorem omo {n : ℕ}
    (H : ℂ → Qa ℝ (Fin n)) (r : ℝ) (z : ℂ) :
    aM2 (aEQ H r z) =
        fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z 1 ∧
      a7H (aEQ H r z) =
        fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z I := by
  let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
  simpa only [amD, T.fderiv, T, aEQ] using
    b97 T 0
private theorem tTn {n : ℕ}
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ0 : Q 0 ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0) : aM2 (Q 0) ≠ 0 := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let A := fun z => aM2 (Q z)
  let B := fun z => a7H (Q z)
  let G := fun z => g.jd (H z)
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hcl : K ⊆ closure W := by
    rw [(bsY hr).2.2.2]
  have hAc : ContinuousOn A K := aM2.continuous.comp_continuousOn hQ
  have hBc : ContinuousOn B K := a7H.continuous.comp_continuousOn hQ
  have hGc : ContinuousOn G K :=
    ((contDiff_iff_contDiffAt.mpr g.afL).continuous).comp_continuousOn
      hH.continuousOn
  have kLw : EqOn (fun z => G z (B z) (B z)) (fun z => G z (A z) (A z)) W := by
    intro z hz
    have hzne : z ≠ 0 := by
      intro he
      have hh : 0 < z.im := hz.2
      simp only [he, zero_im, lt_self_iff_false] at hh
    obtain ⟨ha, hb⟩ := omo H r z
    rw [xg z (hWK hz)] at ha hb
    have hc := abP z (hWK hz)
    change G z (fderivWithin ℝ H K z 1) (fderivWithin ℝ H K z 1) =
        G z (fderivWithin ℝ H K z I) (fderivWithin ℝ H K z I) ∧
      G z (fderivWithin ℝ H K z 1) (fderivWithin ℝ H K z I) = 0 at hc
    exact (h4G (G z) (fun v w => g.symm (H z) v w)
      (pow_ne_zero m hzne) (Q z)
      (by simpa only [ha, hb] using hc.2)
      (by simpa only [ha, hb] using hc.1.symm)).2
  have tTo := kLw.of_subset_closure ((hGc.clm_apply hBc).clm_apply hBc)
    ((hGc.clm_apply hAc).clm_apply hAc) hWK hcl
  have h0 : (0 : ℂ) ∈ K := ⟨mem_closedBall_self hr.le, by simp⟩
  have hp := eL0 (G 0) (fun v hv => g.pos (H 0) v hv)
    hQ0 (tTo h0)
  intro hzero
  rw [hzero, map_zero] at hp
  exact (lt_irrefl 0) hp
theorem tTp {n : ℕ}
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ0 : Q 0 ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 c (f 0)) (hc0 : deriv c (f 0) ≠ 0)
    (hf : ContDiff ℝ 1 f) (hmono : Monotone f ∨ Antitone f)
    (aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = c (f t)) : Even m := by
  let V := fun t => deriv c (f t)
  let A := fun t : ℝ => aM2 (Q (t : ℂ))
  have hV : ContinuousAt V 0 := by
    have hd : ContinuousAt (deriv c) (f 0) :=
      ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    exact hd.comp hf.continuous.continuousAt
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < r :=
    (continuous_ofReal.norm.continuousAt).eventually (gt_mem_nhds (by simpa using hr))
  have hA : ContinuousAt A 0 := by
    have hQr : ContinuousOn (fun t : ℝ => Q (t : ℂ)) (Ioo (-r) r) :=
      hQ.comp continuous_ofReal.continuousOn (fun t ht => by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, by simp⟩
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lt.mpr ⟨ht.1, ht.2⟩).le)
    exact aM2.continuous.continuousAt.comp
      (hQr.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩))
  have hA0 : A 0 ≠ 0 := by
    simpa only [A, ofReal_zero] using tTn g hr m hH hQ hQ0 xg abP
  apply tTl hmono hV hA hc0 hA0
  have hcd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c (f t) :=
    hf.continuous.continuousAt.eventually ((hc.eventually (by norm_num)).mono
      (fun _ ht => ht.differentiableAt (by norm_num)))
  filter_upwards [iJ, hcd, aak.eventually_nhds] with t ht hct hXh
  have hK : (t : ℂ) ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im} :=
    ⟨mem_closedBall_zero_iff.mpr ht.le, by simp⟩
  have hD := (hct.hasDerivAt.scomp t (hf.differentiable one_ne_zero t).hasDerivAt)
  have hce : (fun s : ℝ => H (s : ℂ)) =ᶠ[𝓝 t] c ∘ f := hXh
  have hdiam := (h4p hH ht).congr_of_eventuallyEq hce.symm
  have adD := hD.unique hdiam
  change deriv f t • V t = _ at adD
  obtain ⟨hreal, _himag⟩ := omo H r (t : ℂ)
  rw [xg (t : ℂ) hK, (fdH _ _).1] at hreal
  simp only [← Complex.ofReal_pow, ofReal_re, ofReal_im, zero_smul, add_zero] at hreal
  exact adD.trans hreal.symm
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tTq (S : aAy g connection gamma)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    {x : aW} (hx : ‖x‖ = 1)
    (gE : RiemannianMetric 3 lQ) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (Q : ℂ → Fin 3 → ℂ) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ e ∘ awh (e.symm x)
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    ContDiffOn ℝ 1 H K → ContinuousOn Q K → Q 0 ≠ 0 →
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) →
      (∀ z ∈ K,
        let T := fderivWithin ℝ H K z
        gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
          gE.inner (H z) (T 1) (T I) = 0) → Even m := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let q := chartAt lQ (S.disk.map x)
  let P := e ∘ awh p
  let H := q ∘ S.disk.map ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  change ContDiffOn ℝ 1 H K → ContinuousOn Q K → Q 0 ≠ 0 →
    (∀ z ∈ K, aEQ H r z = z ^ m • Q z) →
    (∀ z ∈ K,
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
        gE.inner (H z) (T 1) (T I) = 0) → Even m
  intro hH hQ hQ0 xg abP
  have hp : ‖p‖ = 1 := by
    change ‖orthonormalBasisOneI.repr.symm x‖ = 1
    rw [orthonormalBasisOneI.repr.symm.norm_map, hx]
  let a := Complex.arg p
  have he : Complex.exp ((a : ℂ) * I) = p := by
    simpa only [hp, ofReal_one, one_mul, a] using Complex.norm_mul_exp_arg_mul_I p
  have aTm (t : ℝ) : e.symm (Proofs.lT.lO t) =
      Complex.exp ((t : ℂ) * I) := by
    rw [Complex.exp_ofReal_mul_I]
    rfl
  have hP (t : ℝ) : P (t : ℂ) = Proofs.lT.lO (t + a) := by
    apply e.symm.injective
    change e.symm (e (awh p (t : ℂ))) = _
    rw [e.symm_apply_apply, aTm, ofReal_add, add_mul, Complex.exp_add, he]
    simp only [awh, mul_comm I (t : ℂ), mul_comm p]
  have hP0 : P (0 : ℂ) = x := by
    simp only [P, Function.comp_apply, awh, mul_zero, Complex.exp_zero,
      mul_one, p, e.apply_symm_apply]
  have hax : Proofs.lT.lO a = x := by
    simpa only [zero_add, ofReal_zero, hP0] using (hP 0).symm
  obtain ⟨h, hh, hlift, aAg⟩ := bSv.jsh S hsmooth l7
  let f := fun t : ℝ => h (t + a)
  let c := q ∘ qo gamma
  let J := qo gamma ⁻¹' q.source
  have hf : ContDiff ℝ 1 f := hh.comp (contDiff_id.add contDiff_const)
  have hmono : Monotone f ∨ Antitone f := by
    rcases aAg with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl (fun s t hst => hm.monotone (show s + a ≤ t + a by linarith))
    · exact Or.inr (fun s t hst => hm.antitone (show s + a ≤ t + a by linarith))
  have hcenter : qo gamma (f 0) = S.disk.map x := by
    simpa only [f, zero_add, hax] using (hlift a).symm
  have hsource : qo gamma (f 0) ∈ q.source := by
    rw [hcenter]
    exact mem_chart_source lQ _
  have hJ : IsOpen J := q.open_source.preimage hsmooth.continuous
  have hc : ContDiffOn ℝ ∞ c J :=
    (contMDiffOn_chart.comp hsmooth.contMDiffOn (fun _ ht => ht)).contDiffOn
  have bsL : ContDiffAt ℝ 2 c (f 0) :=
    (hc.contDiffAt (hJ.mem_nhds hsource)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hqd := (mdifferentiable_chart (I := 𝓡 3) (S.disk.map x)).mdifferentiableAt hsource
  have hcd := (hsmooth (f 0)).mdifferentiableAt (by simp)
  have hchain := congrArg (fun L : ℝ →L[ℝ] lQ => L 1)
    (mfderiv_comp (f 0) hqd hcd)
  have aev : deriv c (f 0) = mfderiv (𝓡 3) (𝓡 3) q
      (qo gamma (f 0)) (jV (qo gamma) (f 0)) := by
    simpa +instances only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, jV, c] using! hchain
  have hc0 : deriv c (f 0) ≠ 0 := by
    intro hz
    apply l7 (f 0)
    apply ((mdifferentiable_chart (I := 𝓡 3) (S.disk.map x)).mfderiv hsource).injective
    change mfderiv (𝓡 3) (𝓡 3) q (qo gamma (f 0))
      (jV (qo gamma) (f 0)) =
        mfderiv (𝓡 3) (𝓡 3) q (qo gamma (f 0)) 0
    rw [← aev, hz, map_zero]
  apply tTp gE hr m hH hQ hQ0 xg abP
    bsL hc0 hf hmono
  filter_upwards with t
  change q (S.disk.map (P (t : ℂ))) = q (qo gamma (h (t + a)))
  rw [hP t, hlift]
theorem tTr (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r : ℝ) (m : ℕ) (Q : ℂ → Fin 3 → ℂ), 0 < r ∧ Even m ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ W, ahO (amD H) z =
        bfp DE H z (amD H z)) ∧
      ContinuousOn Q K ∧ ContDiffOn ℝ 1 Q W ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) ∧
      MemLp (fun z => fderiv ℝ Q z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ Q z Complex.I) 2 (volume.restrict W) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖Q z - Q w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  obtain ⟨gE, DE, r, m, Q, hr, hmap, hsource, hH, hHi, d7, hnorm,
      heq, hQ, hQ1, bb6, xg, dPj, dPk, aru⟩ :=
    S.ol7 hinj hsmooth l7 hx
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ e ∘ awh p
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have abP (z : ℂ) (hz : z ∈ K) :
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
        gE.inner (H z) (T 1) (T I) = 0 := by
    let T := fderivWithin ℝ H K z
    have h1 := hnorm z hz 1
    have hI := hnorm z hz I
    have hsum := hnorm z hz (1 + I)
    have hs : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at h1 hI
    rw [hs, map_add] at hsum
    change gE.inner (H z) (T 1 + T I) (T 1 + T I) = _ at hsum
    simp only [map_add, add_apply] at hsum
    rw [gE.symm (H z) (T I) (T 1)] at hsum
    exact ⟨h1.trans hI.symm, by linarith⟩
  have aDY : qo gamma = gamma ∘ al7 := by
    funext t
    exact gamma.boundary (al7 t)
  have h0 : (0 : ℂ) ∈ K := ⟨mem_closedBall_self hr.le, by simp⟩
  have heven := S.tTq (aDY ▸ hsmooth)
    (aDY ▸ l7) hx gE hr m Q hH hQ (bb6 0 h0) xg abP
  exact ⟨gE, DE, r, m, Q, hr, heven, hmap, hsource, hH, hHi, d7,
    hnorm, heq, hQ, hQ1, bb6, xg, dPj, dPk, aru⟩
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem fI0 (S : aAy g connection gamma) :
    Qe ℝ ∞ (S.aAf ∘ orthonormalBasisOneI.repr)
      (ball (0 : ℂ) 1) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let K := ball (0 : ℂ) 1
  have hmap : MapsTo (orthonormalBasisOneI.repr ∘ (fun z : ℂ => z)) K n7 := by
    intro z hz
    rw [n7, mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr z‖ ≤ 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (mem_ball_zero_iff.mp hz).le
  intro z0 hz0
  have hx : e z0 ∈ ball (0 : aW) 1 := by
    rw [mem_ball_zero_iff]
    change ‖orthonormalBasisOneI.repr z0‖ < 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact mem_ball_zero_iff.mp hz0
  let x := e z0
  let chart := chartAt lQ (S.disk.map x)
  let G := chart ∘ S.disk.map
  let H := G ∘ e
  obtain ⟨gE, DE, V, hV, hxV, gsL, hsource, hG, d7, _heq⟩ :=
    S.jrP hx
  have hH : Qo ℝ ∞ H z0 :=
    (hG.contDiffAt (hV.mem_nhds hxV)).comp z0 e.contDiff.contDiffAt
  have hGc : Qo ℝ ∞ (fun z => gE.jd (H z)) z0 :=
    (gE.afL (H z0)).comp z0 hH
  have hDc : Qo ℝ ∞ (fun z => fderiv ℝ H z 1) z0 :=
    (hH.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hp : Qo ℝ ∞ (fun z => gE.jd (H z)
      (fderiv ℝ H z 1) (fderiv ℝ H z 1)) z0 := (hGc.clm_apply hDc).clm_apply hDc
  apply (hp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hpre : ∀ᶠ z in 𝓝 z0, e z ∈ V :=
    e.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)
  filter_upwards [hpre] with z hzV
  have hzK : z ∈ K := by
    have hz := gsL hzV
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖orthonormalBasisOneI.repr z‖ < 1 at hz
    rwa [orthonormalBasisOneI.repr.norm_map] at hz
  have hh := h4j g gE (S.disk.map x)
    S.cQf S.dmb (isOpen_ball.uniqueDiffOn z hzK) hzK
    (hasDerivAt_id z) hmap (hsource hzV) (d7 (e z) hzV) (1 : ℂ)
  dsimp only at hh
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hzK)] at hh
  symm
  simpa +instances only [Function.comp_id, Function.comp_apply, id_eq, norm_one,
    one_pow, mul_one, H, G, chart, e, aAf, bLv,
    bLu, bow] using! hh
theorem tRq (S : aAy g connection gamma) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let U := ball (0 : ℂ) 1
    let lambda := S.aAf ∘ e
    ∃ (B : Finset ℂ) (m : ℂ → ℕ) (u : ℂ → ℝ),
      (∀ z, z ∈ B ↔ z ∈ U ∧ lambda z = 0) ∧
      ContDiffOn ℝ 1 u U ∧ ContDiffOn ℝ ∞ u (U \ (B : Set ℂ)) ∧
      (∀ z ∈ U, z ∉ B →
        u z = Real.log (lambda z) / 2 - ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - a‖) ∧
      ∀ a ∈ B, ∃ rho : ℂ → ℝ, ContDiffAt ℝ 1 rho a ∧ 0 < rho a ∧
        ∀ᶠ z in 𝓝 a, lambda z = ‖z - a‖ ^ (2 * m a) * rho z := by
  classical
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let U := ball (0 : ℂ) 1
  let lambda := S.aAf ∘ e
  have hmap (z : ℂ) (hz : z ∈ U) : e z ∈ ball (0 : aW) 1 := by
    rw [mem_ball_zero_iff]
    change ‖orthonormalBasisOneI.repr z‖ < 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact mem_ball_zero_iff.mp hz
  let T := {z : ℂ | z ∈ U ∧ lambda z = 0}
  have hT : T.Finite :=
    (S.jr3.preimage e.injective.injOn).subset
      (fun z hz => ⟨ball_subset_closedBall (hmap z hz.1), hz.2⟩)
  let B := hT.toFinset
  have hB (z : ℂ) : z ∈ B ↔ z ∈ U ∧ lambda z = 0 := hT.mem_toFinset
  have hlocal (a : U) : ∃ (k : ℕ) (rho : ℂ → ℝ),
      ContDiffAt ℝ 1 rho a ∧ 0 < rho a ∧
        ∀ᶠ z in 𝓝 (a : ℂ), lambda z = ‖z - a‖ ^ (2 * k) * rho z := by
    have hh := S.tRr (hmap a a.property)
    change ∃ (k : ℕ) (rho : ℂ → ℝ),
      ContDiffAt ℝ 1 rho (e.symm (e a)) ∧ 0 < rho (e.symm (e a)) ∧
        ∀ᶠ z in 𝓝 (e.symm (e a)), lambda z = ‖z - e.symm (e a)‖ ^ (2 * k) * rho z at hh
    simpa only [e.symm_apply_apply] using hh
  choose k r hrc hrp hrf using hlocal
  let m : ℂ → ℕ := fun a => if ha : a ∈ U then k ⟨a, ha⟩ else 0
  let rho : ℂ → ℂ → ℝ := fun a => if ha : a ∈ U then r ⟨a, ha⟩ else fun _ => 1
  have ajQ (a : ℂ) (_haB : a ∈ B) (ha : a ∈ U) :
      ContDiffAt ℝ 1 (rho a) a ∧ 0 < rho a a ∧
        ∀ᶠ z in 𝓝 a, lambda z = ‖z - a‖ ^ (2 * m a) * rho a z := by
    simpa only [m, rho, dif_pos ha] using
      And.intro (hrc ⟨a, ha⟩) (And.intro (hrp ⟨a, ha⟩) (hrf ⟨a, ha⟩))
  have aaY : ContDiffOn ℝ ∞ lambda U := S.fI0
  have hpos (z : ℂ) (hz : z ∈ U) (hne : z ∉ B) : 0 < lambda z := by
    apply lt_of_le_of_ne (S.fIZ (e z))
    intro heq
    exact hne ((hB z).mpr ⟨hz, heq.symm⟩)
  obtain ⟨u, hu, heq, _hvalues⟩ := tRs B m lambda rho
    isOpen_ball (aaY.of_le (by simp)) hpos ajQ
  refine ⟨B, m, u, hB, hu, ?_, heq, ?_⟩
  · intro z hz
    have hn (a : ℂ) (ha : a ∈ B) : z - a ≠ 0 :=
      sub_ne_zero.mpr (fun h => hz.2 (h.symm ▸ ha))
    have hsum : ContDiffAt ℝ ∞
        (fun w : ℂ => ∑ a ∈ B, (m a : ℝ) * Real.log ‖w - a‖) z := by
      apply ContDiffAt.sum
      intro a ha
      have hs : ContDiffAt ℝ ∞ (fun w : ℂ => w - a) z :=
        contDiffAt_id.sub contDiffAt_const
      exact contDiffAt_const.mul ((hs.norm ℝ (hn a ha)).log (norm_ne_zero_iff.mpr (hn a ha)))
    have hc := (((aaY.contDiffAt (isOpen_ball.mem_nhds hz.1)).log
      (hpos z hz.1 hz.2).ne').div_const 2).sub hsum
    apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz.1,
      B.finite_toSet.isClosed.compl_mem_nhds hz.2] with w hw hnB
    exact heq w hw hnB
  · intro a ha
    exact ⟨rho a, ajQ a ha ((hB a).mp ha).1⟩
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.atB
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem tRa (D : aO g)
    {N : ℕ} {e : M → Qa ℝ (Fin N)}
    (he : Qn (𝓡 3) (𝓡 N) ∞ e) (hei : Function.Injective e)
    {f : aW → M}
    (hf : Qg (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (hb : Qg (𝓡 2) (𝓡 3) 1 f n7)
    (ai3 : ∀ z ∈ ball (0 : aW) 1, b91 D f z = 0)
    {gamma : q9 → M} (kN : Function.Injective gamma)
    {beta : q9 → q9} (aam : Function.Surjective beta)
    (htrace : ∀ z : q9, f z = gamma (beta z))
    {x : aW} (hx : x ∈ n7) :
    ¬∀ᶠ y in 𝓝[n7] x,
      mfderivWithin (𝓡 2) (𝓡 3) f n7 y = 0 := by
  intro hzero
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hzero
  obtain ⟨O, hOW, hO, xQ⟩ := _root_.mem_nhds_iff.mp hW
  have an3 : x ∈ closure (ball (0 : aW) 1) := by
    rw [closure_ball (0 : aW) one_ne_zero]
    exact hx
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff_nhds.mp an3 O (hO.mem_nhds xQ)
  apply olC D he hei hf hb ai3 kN aam htrace hy
  filter_upwards [hO.mem_nhds hyO, isOpen_ball.mem_nhds hy] with z hzO hz
  have hzK : n7 ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hd := hsub ⟨hOW hzO, ball_subset_closedBall hz⟩
  change mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0 at hd
  rwa [mfderivWithin_of_mem_nhds hzK] at hd
omit [T2Space M] in
theorem tRb (f : aW → M)
    (hb : Qg (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    Qp {z : aW | z ∈ n7 ∧
      mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0} := by
  let : CompactSpace c7y :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : aW) 1)
  have hc : Qf (fun z : c7y => bLu g f z) :=
    (oli g f hb).domRestrict
  have hclosed : IsClosed {z : c7y | bLu g f z = 0} :=
    isClosed_eq hc continuous_const
  have hcompact := hclosed.isCompact.image continuous_subtype_val
  convert hcompact using 1
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨⟨z, hz⟩, (k2g g f hb abP hz).mpr hd, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.property, (k2g g f hb abP w.property).mp hw⟩
theorem tQ2 (D : aO g)
    {N : ℕ} {e : M → Qa ℝ (Fin N)}
    (he : Qn (𝓡 3) (𝓡 N) ∞ e) (hei : Function.Injective e)
    {f : aW → M}
    (hf : Qg (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (hb : Qg (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (ai3 : ∀ z ∈ ball (0 : aW) 1, b91 D f z = 0)
    {gamma : q9 → M} (kN : Qf gamma)
    (hinj : Function.Injective gamma)
    (hsmooth : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {beta : q9 → q9} (aam : Function.Surjective beta)
    (htrace : ∀ z : q9, f z = gamma (beta z)) :
    {z : aW | z ∈ n7 ∧
      mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0}.Finite := by
  have c9w (x : aW) (hx : x ∈ n7) :
      ∀ᶠ y in 𝓝[n7] x,
        mfderivWithin (𝓡 2) (𝓡 3) f n7 y = 0 → y = x := by
    by_cases hi : x ∈ ball (0 : aW) 1
    · have h := (olj D hf hb ai3 hi).resolve_left
        (olC D he hei hf hb ai3 hinj aam htrace hi)
      have hball : ∀ᶠ y : aW in 𝓝 x, y ∈ ball (0 : aW) 1 :=
        isOpen_ball.mem_nhds hi
      filter_upwards [h.filter_mono nhdsWithin_le_nhds,
        hball.filter_mono nhdsWithin_le_nhds] with y hy hyi hdy
      apply hy
      have hyK : n7 ∈ 𝓝 y :=
        mem_of_superset (isOpen_ball.mem_nhds hyi) ball_subset_closedBall
      rwa [mfderivWithin_of_mem_nhds hyK] at hdy
    · have hnorm : ‖x‖ = 1 := by
        have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
        have hge : ¬‖x‖ < 1 := by simpa only [mem_ball_zero_iff] using hi
        exact le_antisymm hle (le_of_not_gt hge)
      exact (tQZ D hf hb abP ai3 kN hinj
        hsmooth l7 beta htrace hnorm).resolve_left
        (tRa D he hei hf hb ai3 hinj aam htrace hx)
  apply (tRb f hb abP).finite
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  apply Filter.le_pure_iff.mpr
  filter_upwards [(c9w x hx.1).filter_mono
    (nhdsWithin_mono x (fun _ hy => hy.1)), self_mem_nhdsWithin] with y hy hyB
  exact hy hyB.2
end PoincareMT.atB
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
noncomputable def cad (g : Qa ℝ (Fin 3) → ℝ)
    (r : ℝ) (v0 : Qa ℝ (Fin 3)) (v : ℝ → Qa ℝ (Fin 3))
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ) : ℝ :=
  s * Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
    test (ad2 x (s, θ))
noncomputable def bg3 (g : Qa ℝ (Fin 3) → ℝ)
    (r : ℝ) (v0 : Qa ℝ (Fin 3)) (v : ℝ → Qa ℝ (Fin 3))
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ) : ℝ :=
  Proofs.lT.aoc θ i * g (asZ r v0 v s θ) *
    test (ad2 x (s, θ))
private theorem k3R (A : aW →L[ℝ] ℝ) (θ : ℝ) (i : Fin 2) :
    Proofs.lT.lO θ i * A (Proofs.lT.lO θ) +
      Proofs.lT.aoc θ i * A (Proofs.lT.aoc θ) =
        A (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have hframe : Proofs.lT.lO θ i • Proofs.lT.lO θ +
      Proofs.lT.aoc θ i • Proofs.lT.aoc θ =
        EuclideanSpace.basisFun (Fin 2) ℝ i := by
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Proofs.lT.lO, Proofs.lT.aoc, EuclideanSpace.single] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  calc
    _ = A (Proofs.lT.lO θ i • Proofs.lT.lO θ +
        Proofs.lT.aoc θ i • Proofs.lT.aoc θ) := by
      simp only [map_add, map_smul, smul_eq_mul]
    _ = _ := congrArg A hframe
theorem h5z {g : Qa ℝ (Fin 3) → ℝ}
    (r : ℝ) (v0 : Qa ℝ (Fin 3)) (v : ℝ → Qa ℝ (Fin 3))
    (x : aW) (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hg : Qu ℝ g (asZ r v0 v s θ))
    (ht : Qu ℝ test (ad2 x (s, θ))) :
    Qs (fun q => cad g r v0 v x test i q θ)
      (Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
          test (ad2 x (s, θ)) +
        s * Proofs.lT.lO θ i *
          (r⁻¹ * fderiv ℝ g (asZ r v0 v s θ) (v θ - v0) *
              test (ad2 x (s, θ)) +
            g (asZ r v0 v s θ) *
              fderiv ℝ test (ad2 x (s, θ)) (Proofs.lT.lO θ))) s := by
  have hp : Qs (fun q => ad2 x (q, θ)) (Proofs.lT.lO θ) s := by
    simpa only [ad2, one_smul, id_eq] using
      ((hasDerivAt_id s).smul_const (Proofs.lT.lO θ)).const_add x
  have af3 := ht.hasFDerivAt.comp_hasDerivAt s hp
  have hcone := k3q r v0 v s θ hg
  have hprod := (((hasDerivAt_id s).mul_const (Proofs.lT.lO θ i)).mul
    hcone).mul af3
  change HasDerivAt (fun q => cad g r v0 v x test i q θ) _ s at hprod
  convert! hprod using 1
  simp only [Function.comp_def, Pi.mul_apply, smul_eq_mul, one_mul, id_eq]
  ring
theorem k3S {g : Qa ℝ (Fin 3) → ℝ}
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (x : aW)
    (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hv : Qs v (d θ) θ)
    (hg : Qu ℝ g (asZ r v0 v s θ))
    (ht : Qu ℝ test (ad2 x (s, θ))) :
    Qs (fun q => bg3 g r v0 v x test i s q)
      (-Proofs.lT.lO θ i * g (asZ r v0 v s θ) *
          test (ad2 x (s, θ)) +
        Proofs.lT.aoc θ i *
          ((s / r) * fderiv ℝ g (asZ r v0 v s θ) (d θ) *
              test (ad2 x (s, θ)) +
            g (asZ r v0 v s θ) * s *
              fderiv ℝ test (ad2 x (s, θ)) (Proofs.lT.aoc θ))) θ := by
  have hc : Qs (fun q => asZ r v0 v s q) ((s / r) • d θ) θ := by
    simpa +instances only [asZ, Pi.smul_apply] using!
      ((hv.sub_const v0).const_smul (s / r)).const_add v0
  have hcone := hg.hasFDerivAt.comp_hasDerivAt θ hc
  have hp : Qs (fun q => ad2 x (s, q)) (s • Proofs.lT.aoc θ) θ :=
    ((Proofs.lT.b4w θ).const_smul s).const_add x
  have af3 := ht.hasFDerivAt.comp_hasDerivAt θ hp
  have hτ := (EuclideanSpace.proj i : aW →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt θ
    (k2j θ)
  change HasDerivAt (fun q => Proofs.lT.aoc q i) (-Proofs.lT.lO θ i) θ at hτ
  have hprod := (hτ.mul hcone).mul af3
  change HasDerivAt (fun q => bg3 g r v0 v x test i s q) _ θ at hprod
  convert! hprod using 1
  simp only [Function.comp_def, Pi.mul_apply, map_smul, smul_eq_mul]
  ring
theorem gs9 {g : Qa ℝ (Fin 3) → ℝ}
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (x : aW)
    (test : aW → ℝ) (i : Fin 2) (s θ : ℝ)
    (hv : Qs v (d θ) θ)
    (hg : Qu ℝ g (asZ r v0 v s θ))
    (ht : Qu ℝ test (ad2 x (s, θ))) :
    deriv (fun q => cad g r v0 v x test i q θ) s +
        deriv (fun q => bg3 g r v0 v x test i s q) θ =
      s * (aW4 g r v0 v d s θ i * test (ad2 x (s, θ)) +
        g (asZ r v0 v s θ) *
          fderiv ℝ test (ad2 x (s, θ)) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rw [(h5z r v0 v x test i s θ hg ht).deriv,
    (k3S r v0 v d x test i s θ hv hg ht).deriv]
  simp only [aW4, smul_eq_mul, div_eq_mul_inv]
  have hframe := k3R (fderiv ℝ test (ad2 x (s, θ))) θ i
  linear_combination s * g (asZ r v0 v s θ) * hframe
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.aqW
variable {E : Type*} [Qr E] [NormedSpace ℝ E]
private theorem k3O
    (g : Qa ℝ (Fin 3) → E)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (s θ : ℝ) (i : Fin 2) {K ρ : ℝ}
    (hK : 0 ≤ K) (hg : ‖fderiv ℝ g (asZ r v0 v s θ)‖ ≤ K)
    (h0 : ‖v0‖ ≤ ρ) (hv : ‖v θ‖ ≤ ρ) :
    ‖aW4 g r v0 v d s θ i‖ ≤ |r⁻¹| * K * (2 * ρ + ‖d θ‖) := by
  let A := fderiv ℝ g (asZ r v0 v s θ)
  have he : |Proofs.lT.lO θ i| ≤ 1 := by
    fin_cases i
    · exact Real.abs_cos_le_one θ
    · exact Real.abs_sin_le_one θ
  have hτ : |Proofs.lT.aoc θ i| ≤ 1 := by
    fin_cases i
    · change |-Real.sin θ| ≤ 1
      simpa only [abs_neg] using Real.abs_sin_le_one θ
    · exact Real.abs_cos_le_one θ
  have hA (z : Qa ℝ (Fin 3)) : ‖A z‖ ≤ K * ‖z‖ :=
    (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg z))
  have hsub : ‖v θ - v0‖ ≤ 2 * ρ := by
    exact (norm_sub_le _ _).trans (by linarith)
  change ‖r⁻¹ • (Proofs.lT.lO θ i • A (v θ - v0) +
    Proofs.lT.aoc θ i • A (d θ))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |r⁻¹| * (‖Proofs.lT.lO θ i • A (v θ - v0)‖ +
        ‖Proofs.lT.aoc θ i • A (d θ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |r⁻¹| * (‖A (v θ - v0)‖ + ‖A (d θ)‖) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_left (norm_nonneg _) he)
          (mul_le_of_le_one_left (norm_nonneg _) hτ)) (abs_nonneg _)
    _ ≤ |r⁻¹| * (K * (2 * ρ) + K * ‖d θ‖) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact add_le_add ((hA _).trans (mul_le_mul_of_nonneg_left hsub hK)) (hA _)
    _ = _ := by ring
theorem dPr
    {g : Qa ℝ (Fin 3) → E}
    {v : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hv : Qj v (Icc a b))
    (hg : Qe ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ)) :
    Qj (fun p : ℝ × ℝ => g (asZ r v0 v p.1 p.2))
        (Icc 0 r ×ˢ Icc a b) ∧
      Qj (fun p : ℝ × ℝ => fderiv ℝ g (asZ r v0 v p.1 p.2))
        (Icc 0 r ×ˢ Icc a b) := by
  have hvp : Qj (fun p : ℝ × ℝ => v p.2) (Icc 0 r ×ˢ Icc a b) :=
    hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hc : Qj (fun p : ℝ × ℝ => asZ r v0 v p.1 p.2)
      (Icc 0 r ×ˢ Icc a b) :=
    continuousOn_const.add ((continuous_fst.continuousOn.div_const r).smul
      (hvp.sub continuousOn_const))
  have hmaps : MapsTo (fun p : ℝ × ℝ => asZ r v0 v p.1 p.2)
      (Icc 0 r ×ˢ Icc a b) (ball 0 (2 * ρ)) := by
    intro p hp
    exact (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hp.2) hp.1)
  exact ⟨hg.continuousOn.comp hc hmaps,
    (hg.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hc hmaps⟩
theorem eL7
    {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qj v (Icc a b))
    (hg : Qe ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (i : Fin 2) :
    MemLp (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) 2
      (volume.restrict (Icc 0 r ×ˢ Icc a b)) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hvp : Qj (fun p : ℝ × ℝ => v p.2 - v0) S :=
    (hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)).sub continuousOn_const
  have hA : AEStronglyMeasurable
      (fun p : ℝ × ℝ => fderiv ℝ g (asZ r v0 v p.1 p.2))
      (volume.restrict S) :=
    (dPr hr hρ hv hg h0 hvb).2.aestronglyMeasurable hS
  have hdp : MemLp (fun p : ℝ × ℝ => d p.2) 2 (volume.restrict S) := by
    have h := hd.comp_snd (volume.restrict (Icc (0 : ℝ) r))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have bdo : Qf (fun q :
      (Qa ℝ (Fin 3) →L[ℝ] E) ×
        Qa ℝ (Fin 3) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hrad := bdo.comp_aestronglyMeasurable (hA.prodMk (hvp.aestronglyMeasurable hS))
  have hang := bdo.comp_aestronglyMeasurable (hA.prodMk hdp.1)
  have he : Qf (fun p : ℝ × ℝ => Proofs.lT.lO p.2 i) := by
    fin_cases i
    · exact Real.continuous_cos.comp continuous_snd
    · exact Real.continuous_sin.comp continuous_snd
  have hτ : Qf (fun p : ℝ × ℝ => Proofs.lT.aoc p.2 i) := by
    fin_cases i
    · exact (Real.continuous_sin.comp continuous_snd).neg
    · exact Real.continuous_cos.comp continuous_snd
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) (volume.restrict S) :=
    ((he.aestronglyMeasurable.smul hrad).add
      (hτ.aestronglyMeasurable.smul hang)).const_smul r⁻¹
  have arJ : MemLp (fun p : ℝ × ℝ => |r⁻¹| * K * (2 * ρ + ‖d p.2‖)) 2
      (volume.restrict S) :=
    ((memLp_const (2 * ρ)).add hdp.norm).const_mul (|r⁻¹| * K)
  apply arJ.mono' hm
  filter_upwards [ae_restrict_mem hS] with p hp
  exact k3O g r v0 v d p.1 p.2 i hK
    (hD _ (cfI hr h0 (hvb hp.2) hp.1))
    (mem_closedBall_zero_iff.mp h0) (mem_closedBall_zero_iff.mp (hvb hp.2))
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology
universe u
namespace PoincareMT
private theorem t04 (f : ℕ → C(q9, q9))
    (hf : Equicontinuous (fun n z => f n z)) : Qp (closure (range f)) := by
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun v : C(q9, q9) => (v : q9 → q9))
    (𝔖 := {K | Qp K}) (fun _ h => h)
    (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(q9, q9) →
        UniformOnFun q9 q9 {K | Qp K}) from
      ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
        rw [ContinuousMap.range_toUniformOnFunIsCompact]
        exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩)
  · intro K _hK
    have heq : Equicontinuous (fun v : range f => (v.val : q9 → q9)) := by
      intro x V hV
      filter_upwards [hf x V hV] with y hy v
      obtain ⟨n, hn⟩ := v.property
      simpa only [← hn] using hy n
    exact heq.equicontinuousOn K
  · intro K _hK x _hx
    exact ⟨univ, isCompact_univ, fun _ _ => mem_univ _⟩
theorem t05
    {M : Type u} [Qb M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : ℕ → awE e γ) (he : Qf e) (hγ : Qf γ)
    (fJs : Function.Injective (e ∘ γ))
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b0E : ∀ n, (F n).Normalized a b c) (B : ℝ)
    (hB : ∀ n, ‖(F n).derivative 0‖ ^ 2 + ‖(F n).derivative 1‖ ^ 2 ≤ B) :
    ∃ (σ : ℕ → ℕ) (β : C(q9, q9)), StrictMono σ ∧
      Tendsto (fun n => (F (σ n)).parameter) atTop (𝓝 β) ∧
      czF β ∧
      β ⟨orthonormalBasisOneI.repr 1, by simp⟩ = a ∧
      β ⟨orthonormalBasisOneI.repr (-1), by simp⟩ = b ∧
      (β ⟨orthonormalBasisOneI.repr I, by simp⟩ = c ∨
        β ⟨orthonormalBasisOneI.repr (-I), by simp⟩ = c) := by
  let f := fun n => (F n).parameter
  have hc := t04 f
    (t0l F he hγ fJs hab hac hbc b0E B hB)
  have : Filter.IsCountablyGenerated (uniformity C(q9, q9)) := inferInstance
  have : FirstCountableTopology C(q9, q9) :=
    UniformSpace.firstCountableTopology _
  obtain ⟨β, _hβ, σ, hσ, hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨σ, β, hσ, hlim, ?_, ?_⟩
  · exact isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun n => (F (σ n)).cZG)
  · let p : q9 := ⟨orthonormalBasisOneI.repr 1, by simp⟩
    let n : q9 := ⟨orthonormalBasisOneI.repr (-1), by simp⟩
    let ip : q9 := ⟨orthonormalBasisOneI.repr I, by simp⟩
    let im : q9 := ⟨orthonormalBasisOneI.repr (-I), by simp⟩
    have hclosed : IsClosed {v : C(q9, q9) |
        v p = a ∧ v n = b ∧ (v ip = c ∨ v im = c)} :=
      (isClosed_eq (continuous_eval_const p) continuous_const).inter
        ((isClosed_eq (continuous_eval_const n) continuous_const).inter
          ((isClosed_eq (continuous_eval_const ip) continuous_const).union
            (isClosed_eq (continuous_eval_const im) continuous_const)))
    exact hclosed.mem_of_tendsto hlim (Eventually.of_forall fun k => b0E (σ k))
theorem t06
    (f : ℕ → C(q9, ℝ)) (f0 : C(q9, ℝ))
    (b : ℕ → Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (b0 : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hb : ∀ n, b n =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => f n (al7 t))
    (hb0 : b0 =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => f0 (al7 t))
    (hf : Tendsto f atTop (𝓝 f0)) : Tendsto b atTop (𝓝 b0) := by
  let mu : Measure ℝ := volume.restrict (Icc (-Real.pi) Real.pi)
  have hbounded : Bornology.IsBounded (range f) := Metric.isBounded_range_of_tendsto f hf
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  let D := max C ‖f0‖
  have hD : 0 ≤ D := (norm_nonneg f0).trans (le_max_right _ _)
  have hfn (n : ℕ) (z : q9) : ‖f n z‖ ≤ D :=
    ((f n).norm_coe_le_norm z).trans ((hC _ (mem_range_self n)).trans (le_max_left _ _))
  have hf0 (z : q9) : ‖f0 z‖ ≤ D :=
    (f0.norm_coe_le_norm z).trans (le_max_right _ _)
  let err (n : ℕ) (t : ℝ) := ‖f n (al7 t) - f0 (al7 t)‖ ^ 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (err n) mu :=
    (((f n).continuous.comp dzI.1).sub
      (f0.continuous.comp dzI.1)).norm.pow 2
      |>.aestronglyMeasurable
  have arJ : Integrable (fun _ : ℝ => (2 * D) ^ 2) mu := integrable_const _
  have hbound (n : ℕ) : ∀ᵐ t ∂mu, ‖err n t‖ ≤ (2 * D) ^ 2 := by
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    exact (norm_sub_le _ _).trans (by
      linarith [hfn n (al7 t), hf0 (al7 t)])
  have hlim : ∀ᵐ t ∂mu, Tendsto (fun n => err n t) atTop (𝓝 0) := by
    apply ae_of_all
    intro t
    have hpoint := ((continuous_eval_const (al7 t)).tendsto f0).comp hf
    simpa only [err, Function.comp_apply, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using
      (hpoint.sub   (tendsto_const_nhds (x := f0 (al7 t)))).norm.pow 2
  have hint := tendsto_integral_of_dominated_convergence _ hmeas arJ hbound hlim
  simp only [integral_zero] at hint
  have heq (n : ℕ) : ‖b n - b0‖ ^ 2 = ∫ t, err n t ∂mu := by
    rw [Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (b n) b0, hb n, hb0] with t ht hn h0
    rw [ht, Pi.sub_apply, hn, h0]
  have hsq : Tendsto (fun n => ‖b n - b0‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hint
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
theorem t9e (x y : q9) (hxy : x ≠ y) (z : M) :
    ∃ (d : ℝ) (beta : aW → ℝ) (dQ : Fin 3 → M × ℝ → M),
      0 < d ∧ Ql ℝ ∞ beta ∧ (∀ w, beta w ∈ Icc (0 : ℝ) 1) ∧
      beta x = 1 ∧ beta y = 0 ∧
      (∀ i, Qg ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
        (univ ×ˢ Ioo (-d) d)) ∧
      (∀ i w, dQ i (w, 0) = w) ∧
      ∀ i, mfderiv (𝓡 3) (𝓡 3) (chartAt lQ z) z
        (jV (n := 3) (fun r => dQ i (z, r)) 0) = EuclideanSpace.single i 1 := by
  have hs := (mdifferentiable_chart (I := 𝓡 3) z).mfderiv_surjective (mem_chart_source _ z)
  have aR1 (i : Fin 3) :
      ∃ (d : ℝ) (dQ : M × ℝ → M), 0 < d ∧
        Qg ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ dQ (univ ×ˢ Ioo (-d) d) ∧
        (∀ w, dQ (w, 0) = w) ∧
        mfderiv (𝓡 3) (𝓡 3) (chartAt lQ z) z
          (jV (n := 3) (fun r => dQ (z, r)) 0) = EuclideanSpace.single i 1 := by
    obtain ⟨v, hv⟩ := hs (EuclideanSpace.single i 1)
    obtain ⟨d, dQ, hd, aaV, hzero, abx⟩ := t9f z v
    exact ⟨d, dQ, hd, aaV, hzero, by rw [abx]; exact hv⟩
  choose d dQ hd aaV hzero abx using aR1
  obtain ⟨beta, aam, hbound, hx, hy⟩ := t9g x y hxy
  let delta := min (d 0) (min (d 1) (d 2))
  have hdelta : 0 < delta := lt_min (hd 0) (lt_min (hd 1) (hd 2))
  have hle (i : Fin 3) : delta ≤ d i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨delta, beta, dQ, hdelta, aam, hbound, hx, hy, ?_, hzero, abx⟩
  intro i
  exact (aaV i).mono (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg (hle i)) (hle i)))
omit [Qb M] [Qc lQ M] [Qd (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] in
theorem jt4 (beta : aW → ℝ) (aam : Ql ℝ ∞ beta)
    (hbound : ∀ w, beta w ∈ Icc (0 : ℝ) 1) :
    Ql ℝ ∞ (fun x => beta (Proofs.lT.lO x)) ∧
      Function.Periodic (fun x => beta (Proofs.lT.lO x)) c9 ∧
      ∀ x, |beta (Proofs.lT.lO x)| ≤ 1 := by
  refine ⟨aam.comp Proofs.lT.aDi, ?_, ?_⟩
  · intro x
    apply congrArg beta
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, c9, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · intro x
    rw [abs_of_nonneg (hbound _).1]
    exact (hbound _).2
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {P : Type*} [Qr P] [NormedSpace ℝ P] [CompleteSpace P]
private theorem t9v
    (h : ((ℝ × P) × ℝ) → ℝ) (w : (ℝ × P) × ℝ)
    (hh : Qo ℝ 1 h w) (hne : fderiv ℝ h w ((1, 0), 0) ≠ 0) :
    ∃ W : Set ((ℝ × P) × ℝ), IsOpen W ∧ w ∈ W ∧
      (∀ z ∈ W, fderiv ℝ h z ((1, 0), 0) ≠ 0) ∧
      ∀ p t, InjOn (fun x => h ((x, p), t)) {x | ((x, p), t) ∈ W} := by
  have aj7 (x : ℝ) : fderiv ℝ h w ((x, 0), 0) =
      x * fderiv ℝ h w ((1, 0), 0) := by
    simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, smul_zero] using
      (fderiv ℝ h w).map_smul x ((1, 0), 0)
  have aPN : Function.Bijective (fun x : ℝ => fderiv ℝ h w ((x, 0), 0)) := by
    constructor
    · intro x y hxy
      change fderiv ℝ h w ((x, 0), 0) = fderiv ℝ h w ((y, 0), 0) at hxy
      rw [aj7 x, aj7 y] at hxy
      exact mul_right_cancel₀ hne hxy
    · intro y
      refine ⟨y / fderiv ℝ h w ((1, 0), 0), ?_⟩
      change fderiv ℝ h w ((y / fderiv ℝ h w ((1, 0), 0), 0), 0) = y
      rw [aj7, div_mul_cancel₀ _ hne]
  obtain ⟨e, hwe, he, _⟩ := ost h w hh aPN
  have hc : ContinuousAt (fun z => fderiv ℝ h z ((1, 0), 0)) w :=
    (hh.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  obtain ⟨V, hV, hVo, hwV⟩ := _root_.mem_nhds_iff.mp (hc.eventually_ne hne)
  refine ⟨e.source ∩ V, e.open_source.inter hVo, ⟨hwe, hwV⟩,
    fun z hz => hV hz.2, ?_⟩
  intro p t x hx y hy hxy
  change h ((x, p), t) = h ((y, p), t) at hxy
  have heq : e ((x, p), t) = e ((y, p), t) := by rw [he, he, hxy]
  exact congrArg (fun z : (ℝ × P) × ℝ => z.1.1) (e.injOn hx.1 hy.1 heq)
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M]
omit [CompleteSpace P] in
private theorem osw
    (c : ((ℝ × P) × ℝ) → M) (w : (ℝ × P) × ℝ) (q : M)
    (hc : Qy 𝓘(ℝ, (ℝ × P) × ℝ) (𝓡 3) 1 c w)
    (hq : c w ∈ (chartAt lQ q).source) :
    fderiv ℝ (fun z => (chartAt lQ q) (c z)) w ((1, 0), 0) =
      mfderiv (𝓡 3) (𝓡 3) (chartAt lQ q) (c w)
        (jV (n := 3) (fun x => c ((x, w.1.2), w.2)) w.1.1) := by
  have he : Qy (𝓡 3) (𝓡 3) 1 (chartAt lQ q) (c w) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hq
  have jU : Qo ℝ 1 (fun z => (chartAt lQ q) (c z)) w :=
    (he.comp w hc).contDiffAt
  have w8 : Qs (fun x : ℝ => ((x, w.1.2), w.2)) ((1, 0), 0) w.1.1 :=
    ((hasDerivAt_id w.1.1).prodMk (hasDerivAt_const w.1.1 w.1.2)).prodMk
      (hasDerivAt_const w.1.1 w.2)
  have aak : Qq 𝓘(ℝ, ℝ) (𝓡 3)
      (fun x => c ((x, w.1.2), w.2)) w.1.1 :=
    (hc.comp w.1.1 ((contDiff_id.prodMk contDiff_const).prodMk
      contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
  have fO : Qs (fun x => (chartAt lQ q) (c ((x, w.1.2), w.2)))
      (fderiv ℝ (fun z => (chartAt lQ q) (c z)) w ((1, 0), 0)) w.1.1 := by
    simpa +instances only [Function.comp_def, Prod.eta] using!
      jU.differentiableAt_one.hasFDerivAt.comp_hasDerivAt w.1.1 w8
  simpa +instances only [Prod.eta] using! fO.unique
    (Proofs.M09.bWa q (fun x => c ((x, w.1.2), w.2))
      w.1.1 hq aak)
set_option maxHeartbeats 600000 in
theorem t86
    (c : ((ℝ × P) × ℝ) → M) (U : Set ((ℝ × P) × ℝ)) (hU : IsOpen U)
    (hc : Qg 𝓘(ℝ, (ℝ × P) × ℝ) (𝓡 3) 1 c U)
    (w : (ℝ × P) × ℝ) (hw : w ∈ U)
    (hv : jV (n := 3) (fun x => c ((x, w.1.2), w.2)) w.1.1 ≠ 0) :
    ∃ W : Set ((ℝ × P) × ℝ), IsOpen W ∧ w ∈ W ∧ W ⊆ U ∧
      (∀ z ∈ W,
        jV (n := 3) (fun x => c ((x, z.1.2), z.2)) z.1.1 ≠ 0) ∧
      ∀ p t, InjOn (fun x => c ((x, p), t)) {x | ((x, p), t) ∈ W} := by
  let q := c w
  let e := chartAt lQ q
  let H : ((ℝ × P) × ℝ) → lQ := fun z => e (c z)
  have hwq : c w ∈ e.source := mem_chart_source _ _
  have hcw := hc.contMDiffAt (hU.mem_nhds hw)
  have lC : Qy (𝓡 3) (𝓡 3) 1 e (c w) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hwq
  have hH : Qo ℝ 1 H w := (lC.comp w hcw).contDiffAt
  have abx : fderiv ℝ H w ((1, 0), 0) ≠ 0 := by
    rw [osw c w q hcw hwq]
    exact fun hz => hv ((mdifferentiable_chart (I := 𝓡 3) q).mfderiv_injective hwq
      (hz.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (fderiv ℝ H w ((1, 0), 0)) i ≠ 0 := by
    by_contra h
    push Not at h
    exact abx (by ext i; exact h i)
  let h : ((ℝ × P) × ℝ) → ℝ := fun z => H z i
  have hh : Qo ℝ 1 h w :=
    (EuclideanSpace.proj i : lQ →L[ℝ] ℝ).contDiff.contDiffAt.comp w hH
  have hrow (z : (ℝ × P) × ℝ) (hz : Qo ℝ 1 H z) :
      fderiv ℝ h z ((1, 0), 0) = (fderiv ℝ H z ((1, 0), 0)) i := by
    exact congrArg (fun A : ((ℝ × P) × ℝ) →L[ℝ] ℝ => A ((1, 0), 0))
      (((EuclideanSpace.proj i).hasFDerivAt.comp z hz.differentiableAt_one.hasFDerivAt).fderiv)
  obtain ⟨V, hVo, hwV, t9w, h6w⟩ := t9v h w hh
    (by rw [hrow w hH]; exact hi)
  have hcap : U ∩ c ⁻¹' e.source ∈ 𝓝 w :=
    inter_mem (hU.mem_nhds hw) (hcw.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hwq))
  obtain ⟨O, hO, hOo, hwO⟩ := _root_.mem_nhds_iff.mp hcap
  refine ⟨V ∩ O, hVo.inter hOo, ⟨hwV, hwO⟩, fun z hz => (hO hz.2).1, ?_, ?_⟩
  · intro z hz hzero
    have hzc := hc.contMDiffAt (hU.mem_nhds (hO hz.2).1)
    have hze : Qy (𝓡 3) (𝓡 3) 1 e (c z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (hO hz.2).2
    have hHz : Qo ℝ 1 H z := (hze.comp z hzc).contDiffAt
    apply t9w z hz.1
    rw [hrow z hHz, osw c z q hzc (hO hz.2).2, hzero, map_zero]
    rfl
  · intro p t x hx y hy hxy
    apply h6w p t hx.1 hy.1
    exact congrArg (fun z : M => e z i) hxy
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tC1 [T2Space M]
    (F : bY n M (Icc a b))
    (hcompact : Qp (univ : Set M))
    {tau R nu0 V0 B0 : ℝ} (hat : a < tau) (htb : tau < b)
    (hR : 0 ≤ R) (cPO : 0 < nu0) (hV0 : 0 ≤ V0) (hB0 : 0 ≤ B0) :
    ∃ K J m V G J1 J2 : ℝ,
      0 ≤ K ∧ awg F K K K ∧
      0 ≤ J ∧ 0 < m ∧ 0 ≤ V ∧ 0 ≤ G ∧ 0 ≤ J1 ∧ 0 ≤ J2 ∧
      ∀ c : ℝ → ℝ → M, aeE F c →
        (∀ x, nu0 ≤ oc F c a x ∧ oc F c a x ≤ V0) →
        (∀ x, |deriv (oc F c a) x| ≤ B0) →
        (∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R) →
        (∀ t ∈ Ioo a b, ∀ x,
          (F.metric t).cV (c x t) (abb F c 1 t x) ≤
            J / Real.sqrt (t - a)) ∧
        (∀ t ∈ Icc a b, ∀ x,
          m ≤ oc F c t x ∧ oc F c t x ≤ V ∧
            |deriv (oc F c t) x| ≤ G) ∧
        (∀ t ∈ Ioo tau b, ∀ x,
          (F.metric t).cV (c x t) (abb F c 1 t x) ≤ J1 ∧
          (F.metric t).cV (c x t) (abb F c 2 t x) ≤ J2) := by
  have hab : a < b := hat.trans htb
  let H := b - a
  have hH : 0 ≤ H := (sub_pos.mpr hab).le
  obtain ⟨K, hK, af6, hRm, hRc⟩ := epA F hcompact
  let A := 14 * R + 10 * K + 1
  let G0 := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
  let lam := 1 + A * H
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  let D := H * G0 + lam * D0
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG0 : 0 ≤ G0 := by dsimp only [G0]; positivity
  have aq3 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let J := Real.sqrt (lam * R + D * H)
  let m := nu0 * Real.exp (-(K + R) * H)
  let V := V0 * Real.exp ((K + R) * H)
  let L := (K + 2 * K * Real.sqrt R) * H + 4 * Real.sqrt R * J * Real.sqrt H
  let G := V * (B0 / nu0 + V * L)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hm : 0 < m := mul_pos cPO (Real.exp_pos _)
  have hV : 0 ≤ V := mul_nonneg hV0 (Real.exp_pos _).le
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  obtain ⟨C1, _hC1, cj8⟩ := gq6 F hcompact 1
    (le_refl a) hab (le_refl b) hR (sub_pos.mpr hat)
  obtain ⟨C2, _hC2, jeK⟩ := gq6 F hcompact 2
    (le_refl a) hab (le_refl b) hR (sub_pos.mpr hat)
  refine ⟨K, J, m, V, G, Real.sqrt C1, Real.sqrt C2, hK, af6, hJ, hm,
    hV, hG, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro c hc z5 d3G kq
  have tO (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      (F.metric t).cV (c x t) (abb F c 1 t x) ≤
        J / Real.sqrt (t - a) := by
    have aoM : 0 < t - a := sub_pos.mpr ht.1
    have d5c : t - a ≤ H := sub_le_sub_right ht.2.le a
    have hb := gq7 F c hc hK hR af6
      hRm hRc kq hH x t ht d5c
    change aiN F c 1 t x ≤ lam * R / (t - a) + D at hb
    have hf : lam * R / (t - a) + D ≤ (lam * R + D * H) / (t - a) := by
      apply (le_div_iff₀ aoM).mpr
      rw [add_mul, div_mul_cancel₀ _ aoM.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left d5c hD)
    change Real.sqrt (aiN F c 1 t x) ≤
      Real.sqrt (lam * R + D * H) / Real.sqrt (t - a)
    exact (Real.sqrt_le_sqrt (hb.trans hf)).trans_eq
      (Real.sqrt_div (add_nonneg (mul_nonneg aq3 hR) (mul_nonneg hD hH)) _)
  have oM (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      m ≤ oc F c t x ∧ oc F c t x ≤ V := by
    have hb := dy5 F c hc af6 x (fun r hr => kq r hr x)
      (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) ht ht.1
    have aoM : t - a ≤ H := sub_le_sub_right ht.2 a
    have hexp := mul_le_mul_of_nonneg_left aoM (add_nonneg hK hR)
    constructor
    · calc
        m ≤ nu0 * Real.exp (-(K + R) * (t - a)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) cPO.le
        _ ≤ oc F c a x * Real.exp (-(K + R) * (t - a)) :=
          mul_le_mul_of_nonneg_right (z5 x).1 (Real.exp_pos _).le
        _ ≤ oc F c t x := hb.1
    · calc
        oc F c t x ≤ oc F c a x * Real.exp ((K + R) * (t - a)) := hb.2
        _ ≤ V0 * Real.exp ((K + R) * (t - a)) :=
          mul_le_mul_of_nonneg_right (z5 x).2 (Real.exp_pos _).le
        _ ≤ V := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hV0
  have oR (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      |deriv (oc F c t) x| ≤ G := by
    have hb := (oef F c hc hK hR hJ hV
      af6 (fun r hr y => (oM r (Ioo_subset_Icc_self hr) y).2)
      kq tO ht x).2.2
    have hv : 0 < oc F c t x := aDl F c hc ht x
    have hv0 : 0 < oc F c a x := cPO.trans_le (z5 x).1
    have oeu : |deriv (oc F c a) x / oc F c a x| ≤ B0 / nu0 := by
      rw [abs_div, abs_of_pos hv0]
      exact (div_le_div_of_nonneg_right (d3G x) hv0.le).trans
        (div_le_div_of_nonneg_left hB0 cPO (z5 x).1)
    have aoM : t - a ≤ H := sub_le_sub_right ht.2 a
    have hlin : 0 ≤ K + 2 * K * Real.sqrt R := by positivity
    have hroot : 0 ≤ 4 * Real.sqrt R * J := by positivity
    have dMo : |deriv (oc F c t) x / oc F c t x -
        deriv (oc F c a) x / oc F c a x| ≤ V * L :=
      hb.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left aoM hlin)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt aoM) hroot)) hV)
    have hratio : |deriv (oc F c t) x / oc F c t x| ≤
        B0 / nu0 + V * L := by
      calc
        _ = |(deriv (oc F c t) x / oc F c t x -
            deriv (oc F c a) x / oc F c a x) +
              deriv (oc F c a) x / oc F c a x| := by rw [sub_add_cancel]
        _ ≤ |deriv (oc F c t) x / oc F c t x -
            deriv (oc F c a) x / oc F c a x| +
              |deriv (oc F c a) x / oc F c a x| := abs_add_le _ _
        _ ≤ V * L + B0 / nu0 := add_le_add dMo oeu
        _ = B0 / nu0 + V * L := add_comm _ _
    calc
      |deriv (oc F c t) x| =
          |deriv (oc F c t) x / oc F c t x| * oc F c t x := by
        rw [abs_div, abs_of_pos hv, div_mul_cancel₀ _ hv.ne']
      _ ≤ (B0 / nu0 + V * L) * V :=
        mul_le_mul hratio (oM t ht x).2 hv.le
          (add_nonneg (div_nonneg hB0 cPO.le) (mul_nonneg hV hL))
      _ = G := by dsimp only [G]; ring
  refine ⟨tO, fun t ht x => ⟨(oM t ht x).1, (oM t ht x).2, oR t ht x⟩, ?_⟩
  intro t ht x
  have hct : t ∈ Ioo a b := ⟨hat.trans ht.1, ht.2⟩
  have aoM : tau - a ≤ t - a := sub_le_sub_right ht.1.le a
  have hz : ∀ r ∈ Ioo a b, ∀ y, aiN F c 0 r y ≤ R := kq
  have hcs : bxP F c (Icc a b) := gqP.mpr hc
  exact ⟨Real.sqrt_le_sqrt (cj8 b hab le_rfl c hcs hz t hct aoM x),
    Real.sqrt_le_sqrt (jeK b hab le_rfl c hcs hz t hct aoM x)⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : Nat} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa Real (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : Real}
theorem tO3
    (F : bY n M (Icc a b)) (c : Real → Real → M)
    (hc : aeE F c) {K E : Real}
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (af6 : awg F K K K)
    (bFf : ∀ t ∈ Icc a b, ∀ p : M,
      ∀ v : Fin 5 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX p v| ≤ K)
    (aZC : ∀ t ∈ Icc a b, ∀ p : M,
      ∀ v : Fin 4 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) p v| ≤ K)
    {P1 P2 : Real} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (psi : Real → Real) (aad : ContDiff Real 2 psi)
    (dl6 : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
    (h3S : ∀ z, |z| ≤ 3 / 8 → psi z = 1)
    (b9W : tsupport psi ⊆ Ioo (-(9 / 20 : Real)) (9 / 20 : Real))
    (cZj : ∀ z, |deriv psi z| ≤ P1)
    (k1E : ∀ z, |deriv (deriv psi) z| ≤ P2)
    {s T r delta : Real} (hs : a ≤ s) (hsT : s < T) (hT : T ≤ b)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (aLS : T - s ≤ delta * r ^ 2)
    (fdu : r ≤ aik F c s)
    (h3X : ∀ t ∈ Icc s T,
      aik F c t ≤ E ∧ aDk F c t ≤ E)
    (biS : d43 F c s r delta)
    (gsA : K * Real.exp K * delta +
      2 * Real.sqrt 2 * E * Real.sqrt delta ≤ 1 / 20)
    (dOH : Real.exp (K * delta) ≤ 3 / 2) :
    let C1 := aAS K K K
    let D := (P2 + P1 * K * E + (C1 + K)) * E + C1 * E +
      2 * P1 * Real.sqrt 2 * E ^ 2
    let B := (272 + 17 * aPK K K K) * (114 + 10 * K) +
      2048 + 992 * K + 160000 * K ^ 2
    let h := min (1 / 4 : Real) (1 / (8 * Real.sqrt B + 1))
    2 * (delta + D * Real.sqrt delta) < h →
      ∀ t ∈ Ioc s T, ∀ x, abB F c t x ≤ 2 / (t - s) := by
  classical
  let C1 := aAS K K K
  let D := (P2 + P1 * K * E + (C1 + K)) * E + C1 * E +
    2 * P1 * Real.sqrt 2 * E ^ 2
  let B := (272 + 17 * aPK K K K) * (114 + 10 * K) +
    2048 + 992 * K + 160000 * K ^ 2
  let h := min (1 / 4 : Real) (1 / (8 * Real.sqrt B + 1))
  change 2 * (delta + D * Real.sqrt delta) < h →
    ∀ t ∈ Ioc s T, ∀ x, abB F c t x ≤ 2 / (t - s)
  intro cQ k1O dPe jru
  by_contra! hbad
  have p8 : 0 < c9 := Real.two_pi_pos
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have tPj : h ≤ 1 / 4 := min_le_left _ _
  have k1P : h ≤ 1 / (8 * Real.sqrt B + 1) := min_le_right _ _
  have aCV : 4 * Real.sqrt B * h ≤ 1 := by
    have hp := (le_div_iff₀ (show 0 < 8 * Real.sqrt B + 1 by positivity)).mp k1P
    nlinarith only [hp, hh.le, mul_nonneg (Real.sqrt_nonneg B) hh.le]
  let Q : Set (Real × Real) := Icc s T ×ˢ Icc jru (jru + c9)
  let w : Real × Real → Real := fun z => (z.1 - s) * abB F c z.1 z.2
  let Z : Set (Real × Real) := {z ∈ Q | 2 ≤ w z}
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hw : ContinuousOn w Q := by
    have hq := (c8X F c hc).comp continuous_swap.continuousOn
      (show MapsTo Prod.swap Q (univ ×ˢ Icc a b) from
        fun z hz => ⟨mem_univ _, hs.trans hz.1.1, hz.1.2.trans hT⟩)
    exact (continuousOn_fst.sub continuousOn_const).mul hq
  have b4N : IsClosed Z := hQ.isClosed.isClosed_le continuousOn_const hw
  have hZ : IsCompact Z := hQ.of_isClosed_subset b4N (fun _ hz => hz.1)
  have hZne : Z.Nonempty := by
    refine ⟨(k1O, jru), ⟨⟨⟨dPe.1.le, dPe.2⟩,
      ⟨le_rfl, le_add_of_nonneg_right p8.le⟩⟩, ?_⟩⟩
    have hm := (div_lt_iff₀ (sub_pos.mpr dPe.1)).mp hbad
    dsimp only [w]
    nlinarith only [hm]
  obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn hZne continuousOn_fst
  let aJH := z.1
  let bWi := z.2
  have ab8 : aJH ∈ Icc s T := hz.1.1
  have ap3 : 2 ≤ (aJH - s) * abB F c aJH bWi := hz.2
  have bb5 : s < aJH := by
    by_contra! h
    have heq : aJH = s := le_antisymm h ab8.1
    rw [heq, sub_self, zero_mul] at ap3
    norm_num at ap3
  have hcap (t : Real) (ht : t ∈ Ioo s aJH) (x : Real) :
      abB F c t x ≤ 2 / (t - s) := by
    by_contra! abo
    have ht' : t ∈ Ioo a b := ⟨hs.trans_lt ht.1, ht.2.trans_le (ab8.2.trans hT)⟩
    obtain ⟨y, hy, heq⟩ := (fcY F c hc ht').exists_mem_Ico p8 x jru
    have hyZ : (t, y) ∈ Z := by
      refine ⟨⟨⟨ht.1.le, ht.2.le.trans ab8.2⟩, ⟨hy.1, hy.2.le⟩⟩, ?_⟩
      rw [heq] at abo
      have hm := (div_lt_iff₀ (sub_pos.mpr ht.1)).mp abo
      dsimp only [w]
      nlinarith only [hm]
    have aFM : aJH ≤ t := hmin hyZ
    exact (not_le.mpr ht.2) aFM
  let u := aJH - s
  have hu : 0 < u := sub_pos.mpr bb5
  have k1Q : u ≤ delta * r ^ 2 := (sub_le_sub_right ab8.2 s).trans aLS
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr.le, hr1]
  have okG : u ≤ delta := k1Q.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 hd.le)
  have hu1 : u ≤ 1 := okG.trans hd1
  have yT : Real.sqrt u ≤ Real.sqrt delta * r := by
    simpa only [Real.sqrt_mul hd.le, Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt k1Q
  have tPk : Real.sqrt u ≤ r := by
    have h3Y : Real.sqrt delta ≤ 1 := by
      nlinarith only [Real.sq_sqrt hd.le, Real.sqrt_nonneg delta, hd1]
    exact yT.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h3Y hr.le)
  have ahv (t : Real) (ht : t ∈ Icc s aJH) :
      aik F c t ≤ E ∧ aDk F c t ≤ E :=
    h3X t ⟨ht.1, ht.2.trans ab8.2⟩
  have hsclosed : s ∈ Icc a b := ⟨hs, hsT.le.trans hT⟩
  have bdF : aJH ∈ Icc a b := ⟨hs.trans bb5.le, ab8.2.trans hT⟩
  have hzero : akH F c s bWi bWi ≤ r / 2 := by
    simp only [akH, intervalIntegral.integral_same]
    positivity
  obtain ⟨lo, mid, hi, hlo, _hxm, _hmx, hhi, hper, _hleft, _hright,
    oL, _hinnerLeft, _hinnerRight⟩ :=
    okp F c hc hsclosed hr fdu le_rfl
      (le_add_of_nonneg_right p8.le) hzero
  have horder : lo ≤ hi := hlo.trans hhi
  have hL (t : Real) (ht : t ∈ Ioo s aJH) :
      akH F c t lo hi ≤ Real.exp K * r := by
    have ht' : t ∈ Icc a b := ⟨hs.trans ht.1.le, ht.2.le.trans bdF.2⟩
    have aoM : t - s ≤ 1 := (sub_le_sub_right ht.2.le s).trans hu1
    have he : Real.exp (K * (t - s)) ≤ Real.exp K := Real.exp_le_exp.mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left aoM hK)
    calc
      _ ≤ akH F c s lo hi * Real.exp (K * (t - s)) :=
        jro F c hc af6 horder hsclosed ht' ht.1.le
      _ = r * Real.exp (K * (t - s)) := by rw [oL]
      _ ≤ r * Real.exp K := mul_le_mul_of_nonneg_left he hr.le
      _ = Real.exp K * r := mul_comm _ _
  have aqn (t : Real) (ht : t ∈ Ioo s aJH) :
      aNF F c t lo hi ≤ E :=
    (k1L F c hc horder hper
      ⟨hs.trans ht.1.le, ht.2.le.trans bdF.2⟩).trans
      (ahv t (Ioo_subset_Icc_self ht)).2
  have bdl := okD F c hc af6 hK horder hs bdF.2 bb5
    hE hL aqn (fun t ht x _ => hcap t ht x)
    (show aJH ∈ Icc s aJH from ⟨bb5.le, le_rfl⟩)
  rw [oL] at bdl
  have tPl : K * (Real.exp K * r) * u + 2 * Real.sqrt 2 * E * Real.sqrt u ≤ r / 20 := by
    calc
      _ ≤ K * (Real.exp K * r) * delta + 2 * Real.sqrt 2 * E * (Real.sqrt delta * r) :=
        add_le_add (mul_le_mul_of_nonneg_left okG (by positivity))
          (mul_le_mul_of_nonneg_left yT (by positivity))
      _ = (K * Real.exp K * delta + 2 * Real.sqrt 2 * E * Real.sqrt delta) * r := by ring
      _ ≤ (1 / 20 : Real) * r := mul_le_mul_of_nonneg_right gsA hr.le
      _ = r / 20 := by ring
  have ajC : 19 * r / 20 ≤ aik F c aJH := by
    have hle := okE F c hc horder hper bdF
    change r ≤ akH F c aJH lo hi + K * (Real.exp K * r) * u +
      2 * Real.sqrt 2 * E * Real.sqrt u at bdl
    linarith only [bdl, tPl, hle]
  have okH : h * Real.sqrt u ≤ r / 4 := by
    have hm := mul_le_mul tPj tPk (Real.sqrt_nonneg u) (by norm_num : (0 : Real) ≤ 1 / 4)
    linarith only [hm]
  obtain ⟨_, sigma, oA, _, _, _, hpos, _, hshift, _⟩ :=
    u9.hT6 F (fun x => c x aJH) aJH
      (hc.periodic aJH bdF) (hc.wA_regular aJH bdF) (hc.immersed aJH bdF)
  have hmono : StrictMono (sigma : Real → Real) := strictMono_of_deriv_pos hpos
  have hv : Continuous (oc F c aJH) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, bdF⟩)
  have hk : Continuous (ah2 F c aJH) :=
    (dl5 F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, bdF⟩)
  have anz (x y : Real) : akH F c aJH x y = sigma y - sigma x := by
    rw [oA y, oA x]
    exact (intervalIntegral.integral_interval_sub_left
      (hv.intervalIntegrable 0 y) (hv.intervalIntegrable 0 x)).symm
  let endpoint := sigma.symm (sigma bWi + h * Real.sqrt u)
  have j6 : sigma endpoint = sigma bWi + h * Real.sqrt u := sigma.apply_symm_apply _
  have hxe : bWi ≤ endpoint := hmono.le_iff_le.mp (by
    rw [j6]
    exact le_add_of_nonneg_right (mul_nonneg hh.le (Real.sqrt_nonneg u)))
  have tPm : endpoint ≤ bWi + c9 := hmono.le_iff_le.mp (by
    have cZy : sigma (bWi + c9) = sigma bWi + aik F c aJH := hshift bWi
    rw [j6, cZy]
    linarith only [okH, ajC, hr])
  have hlen : akH F c aJH bWi endpoint = h * Real.sqrt u := by
    rw [anz, j6]
    ring
  have aE5 := tNz F c hc hK af6
    bFf aZC hs bb5 bdF.2 hu1 hcap
  have dl8 : 2 / u ≤ abB F c aJH bWi :=
    (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using ap3)
  have hpoint (y : Real) (hy : y ∈ Icc bWi endpoint) :
      1 / Real.sqrt u ≤ ah2 F c aJH y := by
    have hprefix : akH F c aJH bWi y ≤ h * Real.sqrt u := by
      rw [← hlen]
      exact intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Eventually.of_forall (aPJ F c aJH)) (hv.intervalIntegrable _ _)
    have ho : |abB F c aJH y - abB F c aJH bWi| ≤
        (4 * Real.sqrt B / (u * Real.sqrt u)) * akH F c aJH bWi y :=
      aE5 bWi y hy.1
    have tPn :
        |abB F c aJH y - abB F c aJH bWi| ≤ 1 / u := by
      calc
        _ ≤ (4 * Real.sqrt B / (u * Real.sqrt u)) * akH F c aJH bWi y := ho
        _ ≤ (4 * Real.sqrt B / (u * Real.sqrt u)) * (h * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hprefix (by positivity)
        _ = 4 * Real.sqrt B * h / u := by
          field_simp [(Real.sqrt_pos.mpr hu).ne']
        _ ≤ 1 / u := div_le_div_of_nonneg_right aCV hu.le
    have hq : 1 / u ≤ abB F c aJH y := by
      have hl := (abs_le.mp tPn).1
      have htwo : 2 / u = 1 / u + 1 / u := by ring
      linarith only [hl, dl8, htwo]
    have hroot := Real.sqrt_le_sqrt hq
    change 1 / Real.sqrt u ≤ Real.sqrt (abB F c aJH y)
    simpa only [Real.sqrt_div (by norm_num : (0 : Real) ≤ 1), Real.sqrt_one] using hroot
  have tPo : h ≤ aNF F c aJH bWi endpoint := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) hxe
      ((hv.intervalIntegrable bWi endpoint).const_mul (1 / Real.sqrt u))
      ((hk.mul hv).intervalIntegrable bWi endpoint)
      (fun y hy => mul_le_mul_of_nonneg_right (hpoint y hy) (aPJ F c aJH y))
    rw [intervalIntegral.integral_const_mul] at hb
    change (1 / Real.sqrt u) * akH F c aJH bWi endpoint ≤
      aNF F c aJH bWi endpoint at hb
    rw [hlen] at hb
    have heq : (1 / Real.sqrt u) * (h * Real.sqrt u) = h := by
      field_simp [(Real.sqrt_pos.mpr hu).ne']
    rwa [heq] at hb
  have aeF := tPc F c hc hK hE af6
    hP1 hP2 psi aad dl6 h3S b9W cZj k1E hs bb5 bdF.2
    hr hr1 hd hd1 k1Q fdu ahv biS hcap gsA dOH
  have tPp : aNF F c aJH bWi endpoint ≤
      2 * (delta + D * Real.sqrt delta) :=
    aeF aJH ⟨bb5.le, le_rfl⟩ bWi endpoint hxe tPm
      (by rw [hlen]; linarith only [okH, hr])
  linarith only [tPo, tPp, cQ]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tGc
    (F : bY n M (Icc a b))
    {e : M → W} (he : Qn (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qg 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {L : ℝ} (hL : 0 < L) (f : C(Qi L, W))
    (hf : Ql ℝ ∞ (fun x : ℝ => f (x : Qi L)))
    (anG : ∀ x : ℝ, f (x : Qi L) ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f (x : Qi L))
        (deriv (fun y : ℝ => f (y : Qi L)) x) ≠ 0)
    (hunit : ∀ x : ℝ, awC F ρ a (f (x : Qi L))
      (deriv (fun y : ℝ => f (y : Qi L)) x) = 1)
    (nT : ∀ x : ℝ, f (x : Qi L) = e (ρ (f (x : Qi L))))
    {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a) :
    ∃ T : ℝ, 0 < T ∧ T ≤ a5n ∧ T ≤ 1 ∧ ∃ q : ℝ → ℝ → W,
      Qf (Function.uncurry q) ∧
      (∀ t, Function.Periodic (q t) L) ∧
      (∀ x : ℝ, q 0 x = f (x : Qi L)) ∧
      (∀ t, Ql ℝ ∞ (q t)) ∧
      (∀ k : ℕ, ∃ J : C(Icc (0 : ℝ) T, C(Qi L, W)),
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          iteratedDeriv k (q (t : ℝ)) x = J t (x : Qi L)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x,
        q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x, Qs (fun s => q s x)
        (awC F ρ (a + t) (q t x) (deriv (q t) x) •
            iteratedDeriv 2 (q t) x +
          aHn F e ρ (a + t) (q t x) (deriv (q t) x)) t) ∧
      Qe ℝ 1 (Function.uncurry q) (Ioo (0 : ℝ) T ×ˢ univ) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x, q t x = e (ρ (q t x)) := by
  let : Fact (0 < L) := ⟨hL⟩
  let E : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let f' : C(Qi L, ι → ℝ) :=
    E.symm.toContinuousLinearMap.compLeftContinuous ℝ (Qi L) f
  have hf' : Ql ℝ ∞ (fun x : ℝ => f' (x : Qi L)) :=
    E.symm.contDiff.comp hf
  obtain ⟨w, _hcoeff, hrec, _hbase, hw⟩ :=
    kYo f' hf'
  let jet : S → Qi L → W × W := fun v x =>
    (E (akB (L := L) 1 0 (by omega) v x),
      E (akB (L := L) 1 1 (by omega) v x))
  have hzero (x : Qi L) : (jet w x).1 = f x := by
    change E (akB (L := L) 1 0 (by omega) w x) = f x
    rw [hrec]
    exact E.apply_symm_apply (f x)
  have fO (x : ℝ) : (jet w (x : Qi L)).2 =
      deriv (fun y : ℝ => f (y : Qi L)) x := by
    have heq : (fun y : ℝ => E
        (akB (L := L) 1 0 (by omega) w (y : AddCircle L))) =
        (fun y : ℝ => f (y : Qi L)) := funext fun y => hzero (y : Qi L)
    have hd := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (k := 1) (j := 0) (by omega) w x)
    change HasDerivAt (fun y : ℝ => E
      (akB (L := L) 1 0 (by omega) w (y : AddCircle L)))
      ((jet w (x : Qi L)).2) x at hd
    rw [heq] at hd
    exact hd.deriv.symm
  let K := range (jet w)
  have epQ : Qf (jet w) :=
    (E.continuous.comp (akB (L := L) 1 0 (by omega) w).continuous).prodMk
      (E.continuous.comp (akB (L := L) 1 1 (by omega) w).continuous)
  have hK : Qp K := isCompact_range epQ
  have hKsub : K ⊆ {z : W × W |
      z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} := by
    rintro z ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (jet w (y : AddCircle L)).1 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet w (y : Qi L)).1
        (jet w (y : Qi L)).2 ≠ 0
    rw [hzero, fO]
    exact anG y
  have kZH (x : Qi L) :
      awC F ρ a (jet w x).1 (jet w x).2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hzero, fO]
    exact hunit y
  obtain ⟨T, hT, dOM, hT1, F0, u, _huw, _hu, htrace, ajQ, lU, hsource⟩ :=
    tI4 (L := L) F he hU hρ hK hKsub w bLs dlT
      (fun x => mem_range_self x) kZH
  have hTb : a + T ≤ b := by linarith
  have amZ := ogo (L := L)
    hT.le w F0 u htrace hw.contDiffAt ajQ
  let q := bOL (L := L) hT.le w F0
  obtain ⟨hqc, hper, ajO, hqd⟩ := grf (L := L) hT.le w F0
  obtain ⟨oD, qO⟩ :=
    kXJ (L := L) hT.le w F0 amZ
  obtain ⟨htime, hC1⟩ :=
    ofe F he hU hρ hT.le hTb w F0 amZ lU hsource
  have grt (x : ℝ) : q 0 x = f (x : Qi L) :=
    (ajO x).trans (hzero (x : Qi L))
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := avR lambda w hT.le F0
  have cG6 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
      q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0 := by
    have bIj : q t x = (jet (V ⟨t, ht⟩) (x : Qi L)).1 := by
      dsimp only [q, bOL]
      rw [projIcc_of_mem hT.le ht]
      rfl
    have cyx : deriv (q t) x = (jet (V ⟨t, ht⟩) (x : Qi L)).2 := by
      have hd := (hqd t x).deriv
      rw [projIcc_of_mem hT.le ht] at hd
      exact hd
    rw [bIj, cyx]
    exact lU ⟨t, ht⟩ (x : Qi L)
  have c81 : Qj (fun z : ℝ × ℝ => deriv (q z.1) z.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
    have heq : (fun z : ℝ × ℝ => deriv (q z.1) z.2) =
        (fun z : ℝ × ℝ => E (akB (L := L) 1 1 (by omega)
          (V (projIcc 0 T hT.le z.1)) (z.2 : Qi L))) :=
      funext fun z => (hqd z.1 z.2).deriv
    rw [heq]
    exact (E.continuous.comp (continuous_eval.comp
      (((akB (L := L) (ι := ι) 1 1 (by omega)).continuous.comp
        (V.continuous.comp (continuous_projIcc.comp continuous_fst))).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd)))).continuousOn
  have hpres := ohZ F he hU heU hρ hρe hL hT hTb q
    hqc.continuousOn c81 (fun t _ => hper t)
    (fun t _ => (oD t).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    cG6 htime (fun x => by rw [grt]; exact nT x)
  exact ⟨T, hT, dOM, hT1, q, hqc, hper, grt, oD, qO,
    cG6, htime, hC1, hpres⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
set_option maxHeartbeats 800000 in
theorem tFm [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    {aI8 m0 V0 : ℝ} (b0t : 0 ≤ aI8) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (a8S : ℕ → ℝ) (bE7 : ∀ j, a8S j ∈ Icc m0 V0)
    (z5 : ∀ j x, oc F (c j) a x = a8S j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ aI8)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (Rn Sn Hn : ℕ → X) (Vn : ℕ → XR) (r s h : X) (v : XR)
    (hR : Tendsto Rn atTop (𝓝 r)) (hS : Tendsto Sn atTop (𝓝 s))
    (hH : Tendsto Hn atTop (𝓝 h)) (hV : Tendsto Vn atTop (𝓝 v))
    (a2L : ∀ j (x : ℝ), Rn j (x : AddCircle c9) = e (c j x t))
    (bz5 : ∀ j (x : ℝ), Sn j (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x))
    (biO : ∀ j (x : ℝ), Hn j (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (bmp : ∀ j (x : ℝ), Vn j (x : AddCircle c9) = oc F (c j) t x)
    (hrU : ∀ z, r z ∈ U) :
    let B := fun z p q => auE (F.connection t) e (ρ z)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z q)
    let A := fun z : W × (W × W) =>
      (F.connection t).e4 (ρ z.1)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.1) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.1) +
      (F.metric t).inner (ρ z.1)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.2)
    ∃ (Dn J1n : ℕ → X) (Bn : ℕ → XR) (dh j1 : X) (b0 : XR),
      (∀ j (x : ℝ), HasDerivAt (fun y : ℝ => Hn j (y : AddCircle c9))
        (Dn j (x : AddCircle c9)) x) ∧
      (∀ j (x : ℝ), J1n j (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (abb F (c j) 1 t x)) ∧
      (∀ j (x : ℝ), Bn j (x : AddCircle c9) = deriv (fun y =>
        ajm F (c j) t y + abB F (c j) t y) x) ∧
      Tendsto Dn atTop (𝓝 dh) ∧ Tendsto J1n atTop (𝓝 j1) ∧ Tendsto Bn atTop (𝓝 b0) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => h (y : AddCircle c9))
        (dh (x : AddCircle c9)) x) ∧
      ∀ z, 0 < v z ∧ j1 z = (v z)⁻¹ • dh z - B (r z) (s z) (h z) ∧
        b0 z = fderiv ℝ A (r z, s z, h z)
          (v z • s z, v z • (B (r z) (s z) (s z) + h z), dh z) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  let B : W → W → W → W := fun z p q => auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z q)
  let A := fun z : W × (W × W) =>
    (F.connection t).e4 (ρ z.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.1) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.1) +
    (F.metric t).inner (ρ z.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2.2)
  have hab : a < b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  let c86 := b - a
  have tFo : 0 < c86 := sub_pos.mpr hab
  obtain ⟨K, hK, af6, hRm, tFp⟩ := epA F hcompact
  let A1 := 14 * aI8 + 10 * K + 1
  let G1 := 4 * aI8 ^ 3 + 2 * aI8 * K * (7 * aI8 + 6) + (K * (46 * aI8 + 32)) ^ 2
  let lam := 1 + A1 * c86
  let D0 := 4 * aI8 ^ 2 + aPK K K K * (2 * aI8 + 1)
  let D := c86 * G1 + lam * D0
  let C1 := lam * aI8 + D * c86
  have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
  have hG1 : 0 ≤ G1 := by dsimp only [G1]; positivity
  have aq3 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0, aPK]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  let J := Real.sqrt C1
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have nQ (j : ℕ) (u : ℝ) (hu : u ∈ Ioo a b) (x : ℝ) :
      (F.metric u).cV (c j x u) (abb F (c j) 1 u x) ≤
        J / Real.sqrt (u - a) := by
    have aoM : 0 < u - a := sub_pos.mpr hu.1
    have d5c : u - a ≤ c86 := sub_le_sub_right hu.2.le a
    have hb := gq7 F (c j) (hc j) hK b0t
      af6 hRm tFp (kq j) tFo.le x u hu d5c
    change aiN F (c j) 1 u x ≤ lam * aI8 / (u - a) + D at hb
    have hco : lam * aI8 / (u - a) + D ≤ C1 / (u - a) := by
      rw [div_add' _ _ _ aoM.ne']
      apply div_le_div_of_nonneg_right _ aoM.le
      dsimp only [C1]
      nlinarith [mul_le_mul_of_nonneg_left d5c hD]
    have hs := Real.sqrt_le_sqrt (hb.trans hco)
    rw [Real.sqrt_div hC1] at hs
    exact hs
  let cfm := V0 * Real.exp ((K + aI8) * c86)
  let kX8 := m0 * Real.exp (-(K + aI8) * c86)
  have dlP : 0 ≤ cfm := mul_nonneg (hm0.le.trans hmV) (Real.exp_pos _).le
  have tFq : 0 < kX8 := mul_pos hm0 (Real.exp_pos _)
  have oM (j : ℕ) (u : ℝ) (hu : u ∈ Icc a b) (x : ℝ) :
      kX8 ≤ oc F (c j) u x ∧ oc F (c j) u x ≤ cfm := by
    have hv := dy5 F (c j) (hc j) af6 x
      (fun w hw => kq j w hw x) ha hu hu.1
    rw [z5] at hv
    constructor
    · apply le_trans _ hv.1
      apply mul_le_mul (bE7 j).1 _ (Real.exp_pos _).le (hm0.le.trans (bE7 j).1)
      apply Real.exp_le_exp.mpr
      dsimp only [c86]
      nlinarith [mul_le_mul_of_nonneg_left hu.2 (add_nonneg hK b0t)]
    · apply hv.2.trans
      exact mul_le_mul (bE7 j).2
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hu.2 a) (add_nonneg hK b0t)))
        (Real.exp_pos _).le (hm0.le.trans hmV)
  have alA (z : AddCircle c9) : 0 < v z := by
    have hvz := (continuous_eval_const z).tendsto v |>.comp hV
    have nW : ∀ j, kX8 ≤ Vn j z := by
      intro j
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [bmp]
      exact (oM j t ht' x).1
    exact tFq.trans_le (ge_of_tendsto hvz (Eventually.of_forall nW))
  have tFr (j : ℕ) (z : AddCircle c9) : 0 < Vn j z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [bmp]
    exact aDl F (c j) (hc j) ht' x
  let fcT := cfm ^ 2 * ((K + 2 * K * Real.sqrt aI8) * c86 +
    4 * Real.sqrt aI8 * J * Real.sqrt c86)
  have b0u : 0 ≤ fcT := by dsimp only [fcT]; positivity
  have oR (j : ℕ) (x : ℝ) : |deriv (oc F (c j) t) x| ≤ fcT := by
    have hb := gq9 F (c j) (hc j) hK b0t hJ
      (hm0.trans_le (bE7 j).1) af6 (z5 j) (kq j) (nQ j) ht' x
    apply hb.trans
    have hvj : 0 ≤ a8S j := hm0.le.trans (bE7 j).1
    have aoM : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
    have d5c : t - a ≤ c86 := sub_le_sub_right ht.2.le a
    have tFs : 0 ≤ a8S j * Real.exp ((K + aI8) * c86) :=
      mul_nonneg hvj (Real.exp_pos _).le
    have tFt : a8S j * Real.exp ((K + aI8) * c86) ≤ cfm :=
      mul_le_mul_of_nonneg_right (bE7 j).2 (Real.exp_pos _).le
    change _ ≤ cfm ^ 2 * ((K + 2 * K * Real.sqrt aI8) * c86 +
      4 * Real.sqrt aI8 * J * Real.sqrt c86)
    exact mul_le_mul (pow_le_pow_left₀ tFs tFt 2)
      (add_le_add (mul_le_mul_of_nonneg_left d5c (by positivity))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt d5c) (by positivity)))
      (by positivity) (sq_nonneg _)
  obtain ⟨C2, hC2, kJ⟩ := of7 F
    hcompact b0t (sub_pos.mpr ht.1)
  have tFu (j : ℕ) (x : ℝ) :
      (F.metric t).cV (c j x t) (abb F (c j) 2 t x) ≤ Real.sqrt C2 :=
    Real.sqrt_le_sqrt (kJ (c j) (hc j) (kq j) x t ht le_rfl)
  have hk (j : ℕ) (x : ℝ) : ah2 F (c j) t x ≤ Real.sqrt aI8 :=
    Real.sqrt_le_sqrt (kq j t ht x)
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  let u1 := J / Real.sqrt (t - a)
  let L0 := fcT * (E2 * Real.sqrt aI8 + E1 * u1) + cfm ^ 2 *
    (E3 * Real.sqrt aI8 + E2 * (Real.sqrt aI8) ^ 2 + 2 * E2 * u1 + E1 * Real.sqrt C2)
  have hu1 : 0 ≤ u1 := div_nonneg hJ (Real.sqrt_nonneg _)
  have hL0 : 0 ≤ L0 :=
    add_nonneg
      (mul_nonneg b0u (add_nonneg (mul_nonneg hE2 (Real.sqrt_nonneg _))
        (mul_nonneg hE1 hu1)))
      (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg
        (add_nonneg (mul_nonneg hE3 (Real.sqrt_nonneg _))
          (mul_nonneg hE2 (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by norm_num) hE2) hu1))
        (mul_nonneg hE1 (Real.sqrt_nonneg _))))
  have tFv (j : ℕ) (x : ℝ) :
      ‖deriv (deriv (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j y t)
        (adK F (c j) t y) : W))) x‖ ≤ L0 := by
    have hb := tFj F (c j) (hc j) he ht x
      hE1 hE2 hE3 (fun Y => (hE t ht' (c j x t) Y 0 0).1)
      (fun Y Z => (hE t ht' (c j x t) Y Z 0).2.1)
      (fun Y Z Q => (hE t ht' (c j x t) Y Z Q).2.2)
    apply hb.trans
    have hk0 : 0 ≤ ah2 F (c j) t x := Real.sqrt_nonneg _
    have of8 : 0 ≤ (F.metric t).cV (c j x t)
        (abb F (c j) 1 t x) := Real.sqrt_nonneg _
    have tFw : 0 ≤ (F.metric t).cV (c j x t)
        (abb F (c j) 2 t x) := Real.sqrt_nonneg _
    have hv0 := (aDl F (c j) (hc j) ht' x).le
    have ceI := add_nonneg (mul_nonneg hE2 hk0) (mul_nonneg hE1 of8)
    have cQ := add_le_add
      (mul_le_mul_of_nonneg_left (hk j x) hE2)
      (mul_le_mul_of_nonneg_left (nQ j t ht x) hE1)
    have tFx := add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg hE3 hk0)
        (mul_nonneg hE2 (sq_nonneg (ah2 F (c j) t x))))
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE2) of8))
      (mul_nonneg hE1 tFw)
    have abo := add_le_add
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hk j x) hE3)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 (hk j x) 2) hE2))
        (mul_le_mul_of_nonneg_left (nQ j t ht x)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE2)))
      (mul_le_mul_of_nonneg_left (tFu j x) hE1)
    exact add_le_add (mul_le_mul (oR j x) cQ ceI b0u)
      (mul_le_mul (pow_le_pow_left₀ hv0 (oM j t ht' x).2 2)
        abo tFx (sq_nonneg _))
  have z4 (j : ℕ) : ∃ Dn DDn : X,
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => Hn j (y : AddCircle c9))
        (Dn (x : AddCircle c9)) x) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => Dn (y : AddCircle c9))
        (DDn (x : AddCircle c9)) x) ∧
      ∀ x : ℝ, ‖DDn (x : AddCircle c9)‖ ≤ L0 := by
    obtain ⟨Hj, Dj, DDj, _Tj, _hHj, _hDj, _hDDj, _hTj, tFz, _hDjrep,
      tFA, _hTjrep, hd, hdd, _hdtime⟩ :=
      jpx F (c j) hab (hc j) he
    have heq : Hn j = Hj t := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [biO, tFz t ht']
    refine ⟨Dj t, DDj t, ?_, hdd t ht, ?_⟩
    · rw [heq]
      exact hd t ht
    · intro x
      rw [tFA t ht]
      simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one, iteratedDeriv_zero] using tFv j x
  choose Dn DDn hDn of9 tFB using z4
  have zO (j : ℕ) : LipschitzWith (⟨L0, hL0⟩ : ℝ≥0)
      (fun x : ℝ => Dn j (x : AddCircle c9)) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (of9 j x).differentiableAt)
    intro x
    change ‖deriv (fun y : ℝ => Dn j (y : AddCircle c9)) x‖ ≤ L0
    rw [(of9 j x).deriv]
    exact tFB j x
  obtain ⟨dh, ck4, hdh⟩ := jpl Hn Dn h hDn zO hH
  have hleft := (boq he hU heU hρ hρe).2.2
  have a2K (p : M) (Y Z : TangentSpace (𝓡 n) p) :
      B (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p Y) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p Z) =
        auE (F.connection t) e p Y Z := by
    dsimp only [B]
    rw [hleft, hleft, hρe]
  have fH1 (j : ℕ) (x : ℝ) :
      HasDerivAt (fun y : ℝ => Rn j (y : AddCircle c9))
        (Vn j (x : AddCircle c9) • Sn j (x : AddCircle c9)) x := by
    have hd := (b9I (b0q (hc j)) he).2.1 t ht' x
    have hv := (aDl F (c j) (hc j) ht' x).ne'
    have abx : jV (fun y => c j y t) x =
        oc F (c j) t x • afv F (c j) t x := by
      simp only [afv, smul_smul, mul_inv_cancel₀ hv, one_smul]
    rw [abx, map_smul] at hd
    rw [bmp, bz5]
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (a2L j))
  have kYa (j : ℕ) (x : ℝ) :
      HasDerivAt (fun y : ℝ => Sn j (y : AddCircle c9))
        (Vn j (x : AddCircle c9) •
          (B (Rn j (x : AddCircle c9)) (Sn j (x : AddCircle c9))
            (Sn j (x : AddCircle c9)) + Hn j (x : AddCircle c9))) x := by
    let vj := oc F (c j) t x
    let Sj := afv F (c j) t x
    have hv : vj ≠ 0 := (aDl F (c j) (hc j) ht' x).ne'
    have oD := (b0q (hc j)).wA_regular t ht'
    have ajq := (hc j).immersed t ht'
    have hd := hS8 (F.connection t) he
      ((oD.of_le (by norm_num)) x) (afv F (c j) t)
      ((b9M F (c j) oD ajq) x)
    have abx : jV (fun y => c j y t) x = vj • Sj := by
      dsimp only [Sj, afv]
      rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
    have hcov : adf (F.connection t) (fun y => c j y t)
        (afv F (c j) t) x = vj • adK F (c j) t x := by
      change _ = vj • (vj⁻¹ • _)
      rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
    have jg : auE (F.connection t) e (c j x t) (vj • Sj) Sj =
        vj • auE (F.connection t) e (c j x t) Sj Sj := by
      ext k
      have hek : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => e p k) :=
        (EuclideanSpace.proj k).contDiff.contMDiff.comp he
      obtain ⟨Q, hQ⟩ := (M04.cG3 (F.connection t) hek).1 (c j x t)
      have hu (Y : TangentSpace (𝓡 n) (c j x t)) :
          Function.update ![Sj, Sj] 0 Y = ![Y, Sj] := by
        ext k
        fin_cases k <;> simp [Function.update]
      change (F.connection t).k8 (fun p => e p k) (c j x t) (vj • Sj) Sj =
        vj * (F.connection t).k8 (fun p => e p k) (c j x t) Sj Sj
      simpa only [hu, ← hQ, smul_eq_mul] using! Q.map_update_smul ![Sj, Sj] 0 vj Sj
    change HasDerivAt _ (HAdd.hAdd (α := W) (β := W) (γ := W)
      (auE (F.connection t) e (c j x t)
        (jV (fun y => c j y t) x) Sj)
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t)
        (adf (F.connection t) (fun y => c j y t)
          (afv F (c j) t) x))) x at hd
    rw [abx, hcov, jg, map_smul, ← smul_add] at hd
    rw [bmp, a2L, bz5, biO, a2K]
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (bz5 j))
  have tFC (j : ℕ) (x : ℝ) :
      (Vn j (x : AddCircle c9))⁻¹ • Dn j (x : AddCircle c9) -
        B (Rn j (x : AddCircle c9)) (Sn j (x : AddCircle c9))
          (Hn j (x : AddCircle c9)) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (abb F (c j) 1 t x) := by
    have hd := gqX F (c j) (hc j) he ht x
    have heq := (hDn j x).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall (biO j)))
    rw [heq, bmp, a2L, bz5, biO, a2K, smul_smul,
      inv_mul_cancel₀ (aDl F (c j) (hc j) ht' x).ne', one_smul, add_sub_cancel_right]
    rfl
  let Ω : Set (W × (W × W)) := U ×ˢ univ
  have hΩ : IsOpen Ω := hU.prod isOpen_univ
  have hAc : ContDiffOn ℝ ∞ A Ω := by
    have m5 : ContDiffOn ℝ ∞ (fun z : (ℝ × W) × W =>
        (F.connection z.1.1).e4 (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) :=
      jpD F hU hρ
    have cr9 : ContDiffOn ℝ ∞ (fun z : (ℝ × W) × W =>
        (F.metric z.1.1).inner (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) :=
      (cG1 F hU hρ
        (f := fun _ => 0) contMDiff_const).1
    let kYb : W × (W × W) → (ℝ × W) × W := fun z => ((t, z.1), z.2.1)
    let kYc : W × (W × W) → (ℝ × W) × W := fun z => ((t, z.1), z.2.2)
    have hRI : ContDiff ℝ ∞ kYb :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd.fst
    have hMI : ContDiff ℝ ∞ kYc :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd.snd
    have tFD : MapsTo kYb Ω ((Icc a b ×ˢ U) ×ˢ univ) :=
      fun z hz => ⟨⟨ht', hz.1⟩, mem_univ _⟩
    have tFE : MapsTo kYc Ω ((Icc a b ×ˢ U) ×ˢ univ) :=
      fun z hz => ⟨⟨ht', hz.1⟩, mem_univ _⟩
    exact (m5.comp (f := kYb) hRI.contDiffOn tFD).add
      (cr9.comp (f := kYc) hMI.contDiffOn tFE)
  have hDA : ContinuousOn (fderiv ℝ A) Ω :=
    hAc.continuousOn_fderiv_of_isOpen hΩ (by simp)
  let Z := (U × (W × W)) × (Ioi (0 : ℝ) × W)
  let state : Z → W × (W × W) := fun z => (z.1.1, z.1.2)
  have bB3 : Continuous state :=
    (continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_fst.snd
  have hBC : ContinuousOn (fun z : (ℝ × W) × (W × W) =>
      auE (F.connection z.1.1) e (ρ z.1.2)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)) ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  let bIc : U × (W × W) → (ℝ × W) × (W × W) :=
    fun z => ((t, z.1.1), z.2)
  have fHN : Continuous bIc :=
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd
  have hT4 (z : U × (W × W)) :
      bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨ht', z.1.2⟩, mem_univ _⟩
  have bka : Continuous (fun z : U × (W × W) => B z.1 z.2.1 z.2.2) :=
    hBC.comp_continuous (f := bIc) fHN hT4
  let tFF : U × (W × W) → U × (W × W) := fun z => (z.1, z.2.1, z.2.1)
  have hDI : Continuous tFF :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.fst)
  have fH2 := bka.comp hDI
  let oga : Z → W := fun z => ((z.2.1 : ℝ))⁻¹ • z.2.2 - B z.1.1 z.1.2.1 z.1.2.2
  have kYd : Continuous oga := by
    have hscalar : Continuous (fun z : Z => (z.2.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd.fst
    have bvj : Continuous (fun z : Z => z.2.2) := continuous_snd.snd
    have hvalue : Continuous (fun z : Z => B z.1.1 z.1.2.1 z.1.2.2) :=
      bka.comp (continuous_fst : Continuous (fun z : Z => z.1))
    exact ((hscalar.inv₀ (fun z => z.2.1.2.ne')).smul bvj).sub hvalue
  let kYe : C(Z, W) := ⟨oga, kYd⟩
  let d3E : C(Z, ℝ) := ⟨fun z => fderiv ℝ A (state z)
      ((z.2.1 : ℝ) • z.1.2.1, (z.2.1 : ℝ) •
        (B z.1.1 z.1.2.1 z.1.2.1 + z.1.2.2), z.2.2),
    (hDA.comp_continuous bB3 (fun z => ⟨z.1.1.2, mem_univ _⟩)).clm_apply
      (((continuous_subtype_val.comp continuous_snd.fst).smul continuous_fst.snd.fst).prodMk
        (((continuous_subtype_val.comp continuous_snd.fst).smul
          ((fH2.comp continuous_fst).add continuous_fst.snd.snd)).prodMk
          continuous_snd.snd))⟩
  have ogb (j : ℕ) (z : AddCircle c9) : Rn j z ∈ U := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [a2L]
    exact heU (mem_range_self _)
  let R0 (j : ℕ) : C(AddCircle c9, U) :=
    ⟨fun z => ⟨Rn j z, ogb j z⟩, (Rn j).continuous.subtype_mk _⟩
  let r0 : C(AddCircle c9, U) :=
    ⟨fun z => ⟨r z, hrU z⟩, r.continuous.subtype_mk _⟩
  let Vp (j : ℕ) : C(AddCircle c9, Ioi (0 : ℝ)) :=
    ⟨fun z => ⟨Vn j z, tFr j z⟩, (Vn j).continuous.subtype_mk _⟩
  let vp : C(AddCircle c9, Ioi (0 : ℝ)) :=
    ⟨fun z => ⟨v z, alA z⟩, v.continuous.subtype_mk _⟩
  let epI : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let tFG : C(Ioi (0 : ℝ), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hR0 : Tendsto R0 atTop (𝓝 r0) :=
    (epI.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr hR
  have hVp : Tendsto Vp atTop (𝓝 vp) :=
    (tFG.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr hV
  let bundle (q : (C(AddCircle c9, U) × (X × X)) ×
      (C(AddCircle c9, Ioi (0 : ℝ)) × X)) : C(AddCircle c9, Z) :=
    (q.1.1.prodMk (q.1.2.1.prodMk q.1.2.2)).prodMk (q.2.1.prodMk q.2.2)
  have d5h : Continuous bundle := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_fst.fst.fst.eval continuous_snd).prodMk
      ((continuous_fst.fst.snd.fst.eval continuous_snd).prodMk
        (continuous_fst.fst.snd.snd.eval continuous_snd))).prodMk
      ((continuous_fst.snd.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.snd.eval continuous_snd))
  let zn (j : ℕ) := bundle ((R0 j, Sn j, Hn j), Vp j, Dn j)
  let z0 := bundle ((r0, s, h), vp, dh)
  have hzn : Tendsto zn atTop (𝓝 z0) := (d5h.tendsto _).comp
    ((hR0.prodMk_nhds (hS.prodMk_nhds hH)).prodMk_nhds (hVp.prodMk_nhds ck4))
  refine ⟨Dn, fun j => kYe.comp (zn j), fun j => d3E.comp (zn j), dh,
    kYe.comp z0, d3E.comp z0, hDn, tFC, ?_, ck4,
    (kYe.continuous_postcomp.tendsto _).comp hzn,
    (d3E.continuous_postcomp.tendsto _).comp hzn, hdh,
    fun z => ⟨alA z, rfl, rfl⟩⟩
  intro j x
  have adD : (fun y : ℝ => A (Rn j (y : AddCircle c9),
      Sn j (y : AddCircle c9), Hn j (y : AddCircle c9))) =
      fun y => ajm F (c j) t y + abB F (c j) t y := by
    funext y
    dsimp only [A]
    rw [a2L, bz5, biO, hleft, hleft, hρe]
    rfl
  have hdiff := (hAc.contDiffAt (hΩ.mem_nhds
    (show (Rn j (x : AddCircle c9), Sn j (x : AddCircle c9),
      Hn j (x : AddCircle c9)) ∈ Ω from ⟨ogb j _, mem_univ _⟩))).differentiableAt
        (by simp)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt x
    ((fH1 j x).prodMk ((kYa j x).prodMk (hDn j x)))
  simp only [Function.comp_def] at hd
  rw [adD] at hd
  exact hd.deriv.symm
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory AddCircle
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.u9
open oY amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L S R m0 V0 : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "StateV" => State ((ℤ × Fin 2) × ι)
local notation "Y" => C(AddCircle c9, W)
theorem tDU
    [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    (hS : 0 < S) (kXI : S ≤ 1) (hSb : a + S < b)
    (hR : 0 ≤ R) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (Vn : ℕ → C(Icc (0 : ℝ) S, StateV)) (V : C(Icc (0 : ℝ) S, StateV))
    (D : ℕ → C(Icc (0 : ℝ) S, C(AddCircle L, ℝ)))
    (d : C(Icc (0 : ℝ) S, C(AddCircle L, ℝ)))
    (psi : ℕ → ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ → M) (v0 : ℕ → ℝ)
    (hV : Tendsto Vn atTop (𝓝 V)) (hD : Tendsto D atTop (𝓝 d))
    (zW : ∀ j (t : Icc (0 : ℝ) S), DifferentiableAt ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    let D0 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
    let D1 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
    let qn := fun j (t : Icc (0 : ℝ) S) (x : ℝ) => D0 (Vn j t) (x : AddCircle L)
    let pn := fun j (t : Icc (0 : ℝ) S) (x : ℝ) => D1 (Vn j t) (x : AddCircle L)
    let q := fun (t : Icc (0 : ℝ) S) (x : ℝ) => D0 (V t) (x : AddCircle L)
    let p := fun (t : Icc (0 : ℝ) S) (x : ℝ) => D1 (V t) (x : AddCircle L)
    let t0 : Icc (0 : ℝ) S := ⟨0, le_rfl, hS.le⟩
    let f := q t0
    (∀ j t x, qn j t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (pn j t x) ≠ 0) →
    (∀ j t x, qn j t x = e (ρ (qn j t x))) →
    (∀ t x, q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (p t x) ≠ 0) →
    ContDiff ℝ 2 f →
    (∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      ‖deriv (deriv (qn j t0)) x - deriv (deriv f) x‖ < eps) →
    ∀ ell : ℝ, 0 < ell →
    (∀ j (t : Icc (0 : ℝ) S), ContDiff ℝ 1 (psi j t)) →
    (∀ j (t : Icc (0 : ℝ) S) x, ell ≤ deriv (psi j t) x) →
    (∀ j (t : Icc (0 : ℝ) S) (x : ℝ), D j t (x : AddCircle L) = psi j t x - x) →
    (∀ j x, psi j 0 x = x) →
    (∀ j, aeE F (c j)) →
    (∀ j, v0 j ∈ Icc m0 V0) →
    (∀ j x, oc F (c j) a x = v0 j) →
    (∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R) →
    (∀ j (t : Icc (0 : ℝ) S) x,
      c j x (a + t) = ρ (qn j t (psi j t ((L / c9) * x)))) →
    ∃ (Hn : ℕ → ℝ → Y) (h : ℝ → Y) (h0 : Y),
      (∀ j, ContinuousOn (Hn j) (Icc a (a + S))) ∧
      (∀ j t, t ∈ Icc a (a + S) → ∀ x : ℝ, Hn j t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x)) ∧
      (∀ x : ℝ, h0 (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f ((L / c9) * x)))
          (adK F (fun y (_ : ℝ) => ρ (f ((L / c9) * y))) a x)) ∧
      Tendsto (fun j => Hn j a) atTop (𝓝 h0) ∧
      ContinuousOn h (Icc a (a + S)) ∧ h a = h0 ∧
      TendstoUniformlyOn Hn h atTop (Icc a (a + S)) ∧
      ∀ eps > 0, ∃ r > 0, ∀ t ∈ Icc a (a + S), t - a < r → ‖h t - h0‖ < eps := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  intro anG nT c8Z hf kJ ell hell aad hderiv ck3 cG5 hc hv0
    z5 kq sO
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let D0 : StateV →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
  let D1 : StateV →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
  let D2 := grl (L := L) (ι := ι)
  let Q := fun j t => D0 (Vn j t)
  let P := fun j t => D1 (Vn j t)
  let q := fun t => D0 (V t)
  let p := fun t => D1 (V t)
  let qn := fun j t (x : ℝ) => Q j t (x : AddCircle L)
  let t0 : Icc (0 : ℝ) S := ⟨0, le_rfl, hS.le⟩
  let f : ℝ → W := fun x => q t0 (x : AddCircle L)
  let κ := L / c9
  have hκ : 0 < κ := div_pos (Fact.out : 0 < L) (Fact.out : 0 < c9)
  have haS : a < a + S := lt_add_of_pos_right a hS
  have hab : a < b := haS.trans hSb
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hsub : Icc a (a + S) ⊆ Icc a b := Icc_subset_Icc le_rfl hSb.le
  have lU {t : ℝ} (ht : t ∈ Ioc a (a + S)) : t ∈ Ioo a b :=
    ⟨ht.1, ht.2.trans_lt hSb⟩
  obtain ⟨b5c, rr, hrr, qO⟩ := oe6 Vn V hV zW
  change ∀ t (x : ℝ), HasDerivAt (fun y : ℝ => q t (y : AddCircle L))
    (p t (x : AddCircle L)) x at b5c
  have fO (j : ℕ) (t : Icc (0 : ℝ) S) :
      deriv (qn j t) = fun x : ℝ => P j t (x : AddCircle L) :=
    funext fun x => (hrr j t).2.1 x |>.deriv
  have oge : deriv f = fun x : ℝ => p t0 (x : AddCircle L) :=
    funext fun x => (b5c t0 x).deriv
  have p8 (g : C(AddCircle L, W)) : Function.Periodic
      (fun x : ℝ => g (x : AddCircle L)) L := by
    intro x
    change g ((x + L : ℝ) : AddCircle L) = g (x : AddCircle L)
    rw [AddCircle.coe_add_period]
  have z4 (j : ℕ) : ∃ H : ℝ → Y, ContinuousOn H (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ x : ℝ, H t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x) := by
    obtain ⟨H, _H1, _H2, _Hd, hH, _, _, _, hrep, _⟩ :=
      jpx F (c j) hab (hc j) he
    exact ⟨H, hH, hrep⟩
  choose H hcont hrep using z4
  have ogf (j : ℕ) (t : ℝ) (g : ℝ → M)
      (hg : (fun y => c j y t) = g) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (g x)
          (adK F (fun y (_ : ℝ) => g y) t x) :=
    congrArg (fun k : ℝ → M => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (k x)
      (adK F (fun y (_ : ℝ) => k y) t x) : W)) hg
  have tFK : ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      ‖qn j t0 x - f x‖ < eps ∧ ‖deriv (qn j t0) x - deriv f x‖ < eps ∧
        ‖deriv (deriv (qn j t0)) x - deriv (deriv f) x‖ < eps := by
    intro eps oQ
    obtain ⟨N1, hN1⟩ := qO eps oQ
    obtain ⟨N2, hN2⟩ := kJ eps oQ
    refine ⟨max N1 N2, ?_⟩
    intro j hj x
    have nW := hN1 j ((le_max_left _ _).trans hj) t0
    refine ⟨?_, ?_, hN2 j ((le_max_right _ _).trans hj) x⟩
    · exact ((Q j t0 - q t0).norm_coe_le_norm (x : AddCircle L)).trans_lt nW.1
    · rw [fO, oge]
      exact ((P j t0 - p t0).norm_coe_le_norm (x : AddCircle L)).trans_lt nW.2.1
  obtain ⟨ogg, h0, kYi, tFL, hh0⟩ :=
    tEI F ha he hU heU hρ hρe hf
      (p8 (q t0)) (fun j => qn j t0) (fun j => (hrr j t0).1)
      (fun j => p8 (Q j t0))
      (by intro x; rw [oge]; exact c8Z t0 x)
      (by intro j x; rw [fO]; exact anG j t0 x)
      (fun j x => nT j t0 x) tFK
  have hstart : Tendsto (fun j => H j a) atTop (𝓝 h0) := by
    have heq (j : ℕ) : H j a = ogg j := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [hrep j a ha, tFL]
      apply ogf
      funext y
      have hs := sO j t0 y
      simpa only [t0, add_zero, cG5] using hs
    rw [show (fun j => H j a) = ogg from funext heq]
    exact kYi
  obtain ⟨K, hK, af6, _hRm, _hRic⟩ := epA F hcompact
  obtain ⟨C1, hC1, kYj⟩ := kYk F hcompact hR
  let J := Real.sqrt C1
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have nQ (j : ℕ) (t : ℝ) (ht : t ∈ Ioc a (a + S)) (x : ℝ) :
      (F.metric t).cV (c j x t) (abb F (c j) 1 t x) ≤
        J / Real.sqrt (t - a) := by
    have hb := kYj (c j) (hc j) (kq j) x t (lU ht)
      (by linarith only [ht.2, kXI])
    have hs := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_div hC1] at hs
    exact hs
  have ogh (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      ah2 F (c j) t x ≤ Real.sqrt R := Real.sqrt_le_sqrt (kq j t ht x)
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  let cfm := V0 * Real.exp ((K + R) * S)
  have dlP : 0 ≤ cfm := mul_nonneg (hm0.le.trans hmV) (Real.exp_pos _).le
  have oM (j : ℕ) (t : ℝ) (ht : t ∈ Ioc a (a + S)) (x : ℝ) :
      oc F (c j) t x ≤ cfm := by
    have hv := (dy5 F (c j) (hc j) af6 x
      (fun r hr => kq j r hr x) ha (hsub ⟨ht.1.le, ht.2⟩) ht.1.le).2
    rw [z5 j x] at hv
    apply hv.trans
    exact mul_le_mul (hv0 j).2
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith only [ht.2]) (add_nonneg hK hR)))
      (Real.exp_pos _).le (hm0.le.trans hmV)
  have zO (t : ℝ) (ht : t ∈ Ioc a (a + S)) :
      ∃ C : ℝ≥0, ∀ j, LipschitzWith C (fun x : ℝ => H j t (x : AddCircle c9)) := by
    let C := cfm * (E1 * (J / Real.sqrt (t - a)) + E2 * Real.sqrt R)
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨⟨C, hC⟩, ?_⟩
    intro j
    have heq : (fun x : ℝ => H j t (x : AddCircle c9)) =
        fun x => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t)
          (adK F (c j) t x) : W) :=
      funext (hrep j t (hsub ⟨ht.1.le, ht.2⟩))
    rw [heq]
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro x
      exact (gqX F (c j) (hc j) he (lU ht) x).differentiableAt
    · intro x
      have hd := (kXV F (c j) (hc j) he
        hK hK hK af6 (lU ht) x hE1 hE2 hE3
        (fun A => (hE t (hsub ⟨ht.1.le, ht.2⟩) (c j x t) A 0 0).1)
        (fun A B => (hE t (hsub ⟨ht.1.le, ht.2⟩) (c j x t) A B 0).2.1)
        (fun A B C => (hE t (hsub ⟨ht.1.le, ht.2⟩) (c j x t) A B C).2.2)).1
      change ‖deriv (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j y t)
        (adK F (c j) t y) : W)) x‖ ≤ C
      apply hd.trans
      exact mul_le_mul (oM j t ht x)
        (add_le_add (mul_le_mul_of_nonneg_left (nQ j t ht x) hE1)
          (mul_le_mul_of_nonneg_left (ogh j t (lU ht) x) hE2))
        (add_nonneg (mul_nonneg hE1 (Real.sqrt_nonneg _))
          (mul_nonneg hE2 (bIe F (c j) t x))) dlP
  let d5p := AddCircle.homeomorphAddCircle c9 L
    (Fact.out : 0 < c9).ne' (Fact.out : 0 < L).ne'
  let scale : C(AddCircle c9, AddCircle L) := ⟨d5p, d5p.continuous⟩
  let cZs : C(AddCircle L, AddCircle c9) := ⟨d5p.symm, d5p.symm.continuous⟩
  have hXk (x : ℝ) : cZs (x : AddCircle L) = ((x / κ : ℝ) : AddCircle c9) := by
    change ((x * (L⁻¹ * c9) : ℝ) : AddCircle c9) = _
    congr 1
    dsimp only [κ]
    field_simp
  have hL2 (t : ℝ) (ht : t ∈ Ioc a (a + S)) :
      CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (H j t)) := by
    let u : Icc (0 : ℝ) S := ⟨t - a, by constructor <;> linarith only [ht.1, ht.2]⟩
    have htime : a + (u : ℝ) = t := by dsimp only [u]; ring
    have hQ := (D0.continuous.tendsto (V u)).comp
      (((continuous_eval_const u).tendsto V).comp hV)
    have hP := (D1.continuous.tendsto (V u)).comp
      (((continuous_eval_const u).tendsto V).comp hV)
    have hr : CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (rr j u)) := by
      have hd2 := (D2.continuous.tendsto (V u)).comp
        (((continuous_eval_const u).tendsto V).comp hV)
      have heq (j : ℕ) : D2 (Vn j u) = ContinuousMap.toLp 2 haarAddCircle ℝ (rr j u) :=
        (hrr j u).2.2.2.2
      simpa only [Function.comp_def, heq] using hd2.cauchySeq
    obtain ⟨G, _w, cfa, _hwrep, tFM, _hwL2⟩ :=
      tEM F he hU heU hρ hρe
        (hsub ⟨ht.1.le, ht.2⟩) (fun j => Q j u) (fun j => P j u) (fun j => rr j u)
        (q u) (p u) (fun j => (hrr j u).2.1) (fun j => (hrr j u).2.2.1)
        (by intro j z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact anG j u x)
        (by intro j z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact nT j u x)
        (by intro z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact c8Z u x)
        hQ hP hr
    have hnormal (j : ℕ) (x : ℝ) :
        H j t (x : AddCircle c9) = G j ((psi j u (κ * x) : ℝ) : AddCircle L) := by
      let gamma := fun y (_ : ℝ) => ρ (qn j u y)
      let phi := fun y => psi j u (κ * y)
      have kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => gamma y t) :=
        (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
          (hrr j u).1.contMDiff (fun y => (anG j u y).1)
      have abx (y : ℝ) : jV (n := n) (fun z => gamma z t) y =
          mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j u y) (P j u (y : AddCircle L)) := by
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ qn j u) y 1 = _
        erw [mfderiv_comp y
          ((hρ.contMDiffAt (hU.mem_nhds (anG j u y).1)).mdifferentiableAt (by simp))
          ((hrr j u).2.1 y).differentiableAt.mdifferentiableAt,
          ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
          ((hrr j u).2.1 y).hasFDerivAt.fderiv]
        exact congrArg (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j u y))
          (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (P j u (y : AddCircle L)))
      have ajq (y : ℝ) : jV (n := n) (fun z => gamma z t) y ≠ 0 := by
        rw [abx]
        exact (anG j u y).2
      have hunit := b9M F gamma (t := t) kN ajq
      have jw (y : ℝ) : HasDerivAt phi (deriv (psi j u) (κ * y) * κ) y := by
        have hlin : HasDerivAt (fun z : ℝ => κ * z) κ y := by
          simpa +instances only [id_eq, mul_one] using! (hasDerivAt_id y).const_mul κ
        simpa only [phi, Function.comp_def, smul_eq_mul, mul_comm] using
          ((aad j u).differentiable (by norm_num) (κ * y)).hasDerivAt.scomp y hlin
      have tFN (y : ℝ) : 0 < deriv phi y := by
        rw [(jw y).deriv]
        exact mul_pos (hell.trans_le (hderiv j u _)) hκ
      have aak : (fun y => c j y t) = fun y => gamma (phi y) t := by
        funext y
        have hs := sO j u y
        rwa [htime] at hs
      rw [hrep j t (hsub ⟨ht.1.le, ht.2⟩), ogf j t _ aak]
      change mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma (phi x) t)
        (adK F (fun y s => gamma (phi y) s) t x) = _
      rw [dOy F gamma (kN.mdifferentiable (by norm_num))
        (fun y => (jw y).differentiableAt) tFN
        ((hunit (phi x)).mdifferentiableAt (by norm_num))]
      exact (cfa j (phi x)).symm
    let jpL (j : ℕ) : C(AddCircle L, W) := (H j t).comp cZs
    have hcomp (j : ℕ) (x : ℝ) : jpL j (x : AddCircle L) = G j (psi j u x : AddCircle L) := by
      change H j t (cZs (x : AddCircle L)) = _
      rw [hXk, hnormal]
      congr 2
      field_simp
    have hshift (j : ℕ) (x : ℝ) : psi j u (x + L) = psi j u x + L := by
      have heq : D j u ((x + L : ℝ) : AddCircle L) = D j u (x : AddCircle L) := by
        rw [AddCircle.coe_add_period]
      rw [ck3, ck3] at heq
      linarith
    have ae0 : ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ m ≥ N,
        ∀ x ∈ Icc 0 L, |psi j u x - psi m u x| < eps := by
      intro eps oQ
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hD.cauchySeq eps oQ
      refine ⟨N, ?_⟩
      intro j hj m hm x _hx
      have tFO := (D j - D m).norm_coe_le_norm u
      have kYl := (D j u - D m u).norm_coe_le_norm (x : AddCircle L)
      have hnorm : ‖D j - D m‖ < eps :=
        (_root_.dist_eq_norm (D j) (D m)).symm.trans_lt (hN j hj m hm)
      have fEc := kYl.trans_lt (tFO.trans_lt hnorm)
      change ‖D j u (x : AddCircle L) - D m u (x : AddCircle L)‖ < eps at fEc
      rw [ck3, ck3, sub_sub_sub_cancel_right, Real.norm_eq_abs] at fEc
      exact fEc
    obtain ⟨C, hC⟩ := zO t ht
    have tFP (j : ℕ) : LipschitzWith ⟨(C : ℝ) / κ, div_nonneg C.coe_nonneg hκ.le⟩
        (fun x : ℝ => jpL j (x : AddCircle L)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (H j t (cZs (x : AddCircle L)))
        (H j t (cZs (y : AddCircle L))) ≤ ((C : ℝ) / κ) * dist x y
      rw [hXk, hXk]
      have hb := (hC j).dist_le_mul (x / κ) (y / κ)
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hκ] at hb
      exact hb.trans_eq (by rw [Real.dist_eq]; ring)
    have hXl := tFQ G jpL
      (fun j => psi j u) hell (fun j => aad j u) hshift
      (fun j => hderiv j u) ae0 tFM hcomp tFP
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hXl
    have wL := (scale.continuous_precomp.tendsto g).comp hg
    have tFR (j : ℕ) : (jpL j).comp scale = H j t := by
      apply ContinuousMap.ext
      intro z
      exact congrArg (H j t) (d5p.symm_apply_apply z)
    simp only [Function.comp_def, tFR] at wL
    exact (((ContinuousMap.toLp 2 haarAddCircle ℝ).continuous.tendsto _).comp wL).cauchySeq
  have bVS : ∀ d0 ∈ Ioc a (a + S), ∀ eps > 0, ∃ eta > 0, ∀ j s,
      s ∈ Icc d0 (a + S) → ∀ t ∈ Icc d0 (a + S),
        |t - s| < eta → ‖H j t - H j s‖ < eps := by
    intro d0 hd0 eps oQ
    have hdelta : 0 < d0 - a := sub_pos.mpr hd0.1
    obtain ⟨C2, hC2, kYm⟩ :=
      of7 F hcompact hR hdelta
    let J1 := J / Real.sqrt (d0 - a)
    let J2 := Real.sqrt C2
    have hJ1 : 0 ≤ J1 := div_nonneg hJ (Real.sqrt_nonneg _)
    have hJ2 : 0 ≤ J2 := Real.sqrt_nonneg _
    obtain ⟨Ct, hCt, htime⟩ := oeK
      F hcompact hab he hK hK hK af6 (Real.sqrt_nonneg R) hJ1 hJ2
    have eIc (j : ℕ) (s : ℝ) (hs : s ∈ Icc d0 (a + S))
        (t : ℝ) (ht : t ∈ Icc d0 (a + S)) : ‖H j t - H j s‖ ≤ Ct * |t - s| := by
      apply (ContinuousMap.norm_le _ (mul_nonneg hCt (abs_nonneg _))).mpr
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      change ‖H j t (x : AddCircle c9) - H j s (x : AddCircle c9)‖ ≤ _
      rw [hrep j t (hsub ⟨hd0.1.le.trans ht.1, ht.2⟩),
        hrep j s (hsub ⟨hd0.1.le.trans hs.1, hs.2⟩)]
      apply htime (c j) (hc j) d0 (a + S) hd0.1.le hd0.2 hSb.le
        (fun r hr y => ogh j r ⟨hd0.1.trans hr.1, hr.2.trans hSb⟩ y)
        (fun r hr y => (nQ j r ⟨hd0.1.trans hr.1, hr.2.le⟩ y).trans
          (div_le_div_of_nonneg_left hJ (Real.sqrt_pos.mpr hdelta)
            (Real.sqrt_le_sqrt (sub_le_sub_right hr.1.le a))))
        (fun r hr y => ?_) t ht s hs x
      exact Real.sqrt_le_sqrt (kYm (c j) (hc j) (kq j) y r
        ⟨hd0.1.trans hr.1, hr.2.trans hSb⟩ (sub_le_sub_right hr.1.le a))
    refine ⟨eps / (Ct + 1), by positivity, ?_⟩
    intro j s hs t ht hdist
    apply (eIc j s hs t ht).trans_lt
    calc
      Ct * |t - s| ≤ (Ct + 1) * |t - s| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Ct + 1) * (eps / (Ct + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
      _ = eps := by field_simp
  let F' := bkh F a (a + S) hsub haS
  have hc' (j : ℕ) : aeE F' (c j) :=
    bLl (gqP.mpr (hc j)) a (a + S) hsub haS
  have cZt (j i : ℕ) (t x : ℝ) : abb F' (c j) i t x =
      abb F (c j) i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F (c j) t (fun y => abb F' (c j) i t y) x =
        arh F (c j) t (fun y => abb F (c j) i t y) x
      rw [show (fun y => abb F' (c j) i t y) =
        (fun y => abb F (c j) i t y) from funext ih]
  obtain ⟨h, hh, hha, hlim, htrace⟩ := tEG
    F' haS hcompact he hK hR hJ (dlF af6 a (a + S) hsub haS)
    hm0 hmV c hc' v0 hv0 z5
    (fun j t ht x => kq j t (lU ⟨ht.1, ht.2.le⟩) x)
    (by
      intro j t ht x
      change (F.metric t).cV (c j x t) (abb F' (c j) 1 t x) ≤ _
      rw [cZt]
      exact nQ j t ⟨ht.1, ht.2.le⟩ x)
    H h0 (fun j t ht => hrep j t (hsub ht)) hstart hL2 bVS
  exact ⟨H, h, h0, fun j => (hcont j).mono hsub,
    fun j t ht => hrep j t (hsub ht), hh0, hstart, hh, hha, hlim, htrace⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} {Z : Type w} [Qb Z] [CompactSpace Z]
  {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tHv
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : Qp (univ : Set M))
    (gamma : Z → ℝ → M) (e : M → W)
    (hlocal : ∀ z0 : Z, ∃ N : Set Z, IsClosed N ∧ z0 ∈ interior N ∧
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : N → ℝ → ℝ → M,
        (∀ z, akG F (c z) (Icc a T)) ∧
        (∀ z x, c z x a = gamma z x) ∧
        Qf (fun z : (N × ℝ) × Icc a T => e (c z.1.1 z.1.2 z.2)) ∧
        Qf (fun z : (N × ℝ) × Icc a T =>
          deriv (fun x => e (c z.1.1 x z.2)) z.1.2) ∧
        Qf (fun z : (N × ℝ) × Icc a T =>
          deriv (deriv (fun x => e (c z.1.1 x z.2))) z.1.2)) :
    ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : Z → ℝ → ℝ → M,
      (∀ z, akG F (c z) (Icc a T)) ∧
      (∀ z x, c z x a = gamma z x) ∧
      Qf (fun z : (Z × ℝ) × Icc a T => e (c z.1.1 z.1.2 z.2)) ∧
      Qf (fun z : (Z × ℝ) × Icc a T =>
        deriv (fun x => e (c z.1.1 x z.2)) z.1.2) ∧
      Qf (fun z : (Z × ℝ) × Icc a T =>
        deriv (deriv (fun x => e (c z.1.1 x z.2))) z.1.2) := by
  classical
  choose N _hNclosed hN tau kB _htaub d hd hd0 hzero fO kJ using hlocal
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun i : Z => interior (N i)) (fun _ => isOpen_interior)
    (fun z _ => mem_iUnion.mpr ⟨z, hN z⟩)
  have hcover (z : Z) : ∃ i, i ∈ I ∧ z ∈ interior (N i) := by
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (hI (mem_univ z))
    exact ⟨i, hi, hz⟩
  have htime : ∀ s : Finset Z, ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∀ i ∈ s, T ≤ tau i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, hab, le_rfl, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨T, haT, hTb, hTi⟩ := ih
      refine ⟨min T (tau i), lt_min haT (kB i), (min_le_left _ _).trans hTb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hTi j hj)
  obtain ⟨T, haT, hTb, hTi⟩ := htime I
  choose select ao3 bb2 using hcover
  let c : Z → ℝ → ℝ → M := fun z => d (select z) ⟨z, interior_subset (bb2 z)⟩
  have arT (i : Z) (hi : i ∈ I) (z : N i) :
      akG F (d i z) (Icc a T) :=
    bsM (hd i z) (Icc_subset_Icc_right (hTi i hi))
  have hc (z : Z) : akG F (c z) (Icc a T) :=
    arT (select z) (ao3 z) ⟨z, interior_subset (bb2 z)⟩
  have hc0 (z : Z) (x : ℝ) : c z x a = gamma z x :=
    hd0 (select z) ⟨z, interior_subset (bb2 z)⟩ x
  have hmatch (i : Z) (hi : i ∈ I) (z : N i) :
      ∀ t ∈ Icc a T, ∀ x, c z x t = d i z x t :=
    fH5 F hcompact (hc z) (arT i hi z)
      (fun x => (hc0 z x).trans (hd0 i z x).symm)
  let D : I → Set ((Z × ℝ) × Icc a T) := fun i => {p | p.1.1 ∈ N i.1}
  have cft (p : (Z × ℝ) × Icc a T) : ∃ i : I, D i ∈ 𝓝 p := by
    let i := select p.1.1
    have hi : i ∈ I := ao3 p.1.1
    have hz : p.1.1 ∈ interior (N i) := bb2 p.1.1
    have hopen : IsOpen {q : (Z × ℝ) × Icc a T | q.1.1 ∈ interior (N i)} :=
      isOpen_interior.preimage (continuous_fst.fst)
    refine ⟨⟨i, hi⟩, mem_of_superset (hopen.mem_nhds hz) ?_⟩
    intro q hq
    change q.1.1 ∈ N i
    exact interior_subset hq
  have afe (A : (ℝ → M) → ℝ → W)
      (hA : ∀ i, Qf (fun p : (N i × ℝ) × Icc a (tau i) =>
        A (fun x => d i p.1.1 x p.2) p.1.2)) :
      Qf (fun p : (Z × ℝ) × Icc a T => A (fun x => c p.1.1 x p.2) p.1.2) := by
    apply continuous_of_cover_nhds cft
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let inclusion : D i → (N i.1 × ℝ) × Icc a (tau i.1) := fun p =>
      ((⟨p.1.1.1, p.2⟩, p.1.1.2),
        ⟨p.1.2, p.1.2.2.1, p.1.2.2.2.trans (hTi i.1 i.2)⟩)
    have cZi : Qf inclusion := by
      fun_prop
    apply ((hA i.1).comp cZi).congr
    intro p
    change A (fun x => d i.1 ⟨p.1.1.1, p.2⟩ x p.1.2) p.1.1.2 =
      A (fun x => c p.1.1.1 x p.1.2) p.1.1.2
    exact congrArg (fun f : ℝ → M => A f p.1.1.2)
      (funext (fun x => (hmatch i.1 i.2 ⟨p.1.1.1, p.2⟩ p.1.2 p.1.2.2 x).symm))
  exact ⟨T, haT, hTb, c, hc, hc0,
    afe (fun f x => e (f x)) hzero,
    afe (fun f x => deriv (fun y => e (f y)) x) fO,
    afe (fun f x => deriv (deriv (fun y => e (f y))) x) kJ⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tIJ (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (w : S) {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let jet := fun (z : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
    (∀ x, jet w x ∈ K) →
    (∀ x, awC F ρ a (jet w x).1 (jet w x).2 = 1) →
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (F0 : aiB ((ℤ × Fin 2) × ι) T)
        (u : S → aiB ((ℤ × Fin 2) × ι) T) (B : Set S),
        IsOpen B ∧ w ∈ B ∧ u w = F0 ∧ ContDiffOn ℝ ∞ u B ∧
        ContDiffOn ℝ ∞ (fun z => avR lambda z hT.le (u z)) B ∧
        (∀ z ∈ B, ∀ᶠ s : ℝ in 𝓝 0,
          u (arK (L := L) s z) =
            (arK (L := L) s).compLpL 2 (aeL T) (u z)) ∧
        (∀ z ∈ B, ∀ t : Icc (0 : ℝ) T, ∀ x,
          let j := jet (avR lambda z hT.le (u z) t) x
          j.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ j.1 j.2 ≠ 0) ∧
        ∀ z ∈ B, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ x i,
          let j := jet (avR lambda z hT.le (u z) ⟨t, ht⟩) x
          akB (L := L) 0 0 (by omega) (u z t) x i =
            (awC F ρ (a + t) j.1 j.2 - 1) *
              akB (L := L) 2 2 (by omega)
                (aII lambda z t + awD hT.le lambda (u z) t) x i +
              aHn F e ρ (a + t) j.1 j.2 i := by
  classical
  dsimp only
  intro nQ hunit
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let jet := fun (z : S) (x : AddCircle L) =>
    (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
  obtain ⟨O, hO, hw, hOU, G, Q, hG, hQ, hzero, zO, aWj, hext⟩ :=
    ohH (L := L) F he hU hρ hK hsub w bLs dlT
      nQ hunit
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : SecondCountableTopology (lp (fun _ : ℤ => ℂ) 2) :=
    ohI
      (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℤ => ℂ) 2)))
  obtain ⟨eLC, bKX, _hBnorm, hreal⟩ := ohw (L := L) (ι := ι)
  obtain ⟨T, hT, dOM, hT1, F0, u, U0, V, _hFcap, hU0, tIK, hV, hwV,
      huw, hu, abf, lU, heq, hunique, _htraceBound⟩ :=
    tIH lambda w bLs (c9a := 1) zero_lt_one
      eLC G Q hG hQ hzero zO hO hw hext
  let B : Set S := U0 ∩ (fun z : S => (z, u z)) ⁻¹' V
  have hB : IsOpen B :=
    (continuousOn_id.prodMk hu.continuousOn).isOpen_inter_preimage hU0 hV
  have hwB : w ∈ B := ⟨tIK, by simpa only [mem_preimage, huw] using hwV⟩
  have hM := ohJ eLC bKX
  let coord : ((Fin 2 × ι) → ℝ) → W × W := fun j =>
    (WithLp.toLp 2 (fun i => j (0, i)), WithLp.toLp 2 (fun i => j (1, i)))
  let g := fun t j => 1 - awC F ρ (a + t) (coord j).1 (coord j).2
  let q := fun t j i => aHn F e ρ (a + t) (coord j).1 (coord j).2 i
  have kZx (t : ℝ) (z : S) (ht : 0 ≤ t) (hz : (t, z) ∈ O) (x : AddCircle L) :
      aAw (L := L) 0 0 (by omega) (G (t, z)) x =
        (g t (fun j => akB (L := L) 1 j.1 (by omega) z x j.2) : ℂ) ∧
      ∀ i, aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ (Q (t, z)) i)) x =
        (q t (fun j => akB (L := L) 1 j.1 (by omega) z x j.2) i : ℂ) :=
    aWj                                        t z ht hz x
  have hcoeff := fun s t z ht hz hsz =>
    ohK G Q g q kZx s
      (t := t) (u := z) ht hz hsz
  refine ⟨T, hT, dOM, hT1, F0, u, B, hB, hwB, huw,
    hu.mono inter_subset_left, abf.mono inter_subset_left, ?_, ?_, ?_⟩
  · intro z hz
    apply ohq eLC G Q hM hO hcoeff
      hT.le z (u z) u (heq z hz.1) _ (lU z hz.1)
    filter_upwards [hV.mem_nhds hz.2] with y hy
    exact hunique y hy
  · intro z hz t x
    exact (hOU _ (lU z hz.1 t)).2 x
  · intro z hz
    filter_upwards [heq z hz.1, (dOA lambda z hT.le (u z)).2.2.2]
      with t hsource tW
    intro ht x i
    let Z := avR lambda z hT.le (u z) ⟨t, ht⟩
    let H := aII lambda z t + awD hT.le lambda (u z) t
    have hlocal := ogG (L := L)
      H Z (Q (t, Z)) (G (t, Z))
      (fun x => awC F ρ (a + t) (jet Z x).1 (jet Z x).2)
      (fun x => aHn F e ρ (a + t) (jet Z x).1 (jet Z x).2)
      eLC (tW ht)
      (fun x => (aWj t Z ht.1 (lU z hz.1 ⟨t, ht⟩) x).1)
      (fun x i => (aWj t Z ht.1 (lU z hz.1 ⟨t, ht⟩) x).2 i) hreal x i
    rw [hsource ht]
    exact hlocal
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem og3
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qp (univ : Set M))
    {alpha tau T : ℝ} (haa : a ≤ alpha) (hat : alpha < tau)
    (htT : tau < T) (hTb : T ≤ b)
    {c : ℝ → ℝ → M}
    (hsmooth : ∀ s, s ∈ Ioo alpha T → bxP F c (Icc alpha s))
    {R v0 : ℝ} (hR : 0 ≤ R) (hv0 : 0 < v0)
    (z5 : ∀ x, oc F c alpha x = v0)
    (kq : ∀ t, t ∈ Ioo alpha T → ∀ x, abB F c t x ≤ R) :
    ∃ K J m V G J1 J2 : ℝ,
      0 ≤ K ∧ awg F K K K ∧
      0 ≤ J ∧ 0 < m ∧ 0 ≤ V ∧ 0 ≤ G ∧ 0 ≤ J1 ∧ 0 ≤ J2 ∧
      (∀ t, t ∈ Ioo alpha T → ∀ x,
        (F.metric t).cV (c x t) (abb F c 1 t x) ≤
          J / Real.sqrt (t - alpha)) ∧
      (∀ t, t ∈ Ico alpha T → ∀ x,
        m ≤ oc F c t x ∧ oc F c t x ≤ V) ∧
      (∀ t, t ∈ Ico alpha T → ∀ x, |deriv (oc F c t) x| ≤ G) ∧
      (∀ t, t ∈ Ico tau T → ∀ x,
        (F.metric t).cV (c x t) (abb F c 1 t x) ≤ J1 ∧
        (F.metric t).cV (c x t) (abb F c 2 t x) ≤ J2) ∧
      ∀ t, t ∈ Ico alpha T → ∀ x,
        Qw
          (fun r => deriv (fun y =>
            ajm F c r y + abB F c r y) x) volume alpha t ∧
        deriv (oc F c t) x = -oc F c t x *
          ∫ r in alpha..t, deriv (fun y =>
            ajm F c r y + abB F c r y) x := by
  have haT : alpha < T := hat.trans htT
  let H := T - alpha
  have hH : 0 ≤ H := (sub_pos.mpr haT).le
  obtain ⟨K, hK, af6, hRm, hRc⟩ := epA F hcompact
  let A := 14 * R + 10 * K + 1
  let G0 := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
  let lam := 1 + A * H
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  let D := H * G0 + lam * D0
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG0 : 0 ≤ G0 := by dsimp only [G0]; positivity
  have aq3 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let J := Real.sqrt (lam * R + D * H)
  let m := v0 * Real.exp (-(K + R) * H)
  let V := v0 * Real.exp ((K + R) * H)
  let G := V ^ 2 * ((K + 2 * K * Real.sqrt R) * H +
    4 * Real.sqrt R * J * Real.sqrt H)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hm : 0 < m := mul_pos hv0 (Real.exp_pos _)
  have hV : 0 ≤ V := (mul_pos hv0 (Real.exp_pos _)).le
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hsub (s : ℝ) (hs : s ∈ Ioo alpha T) : Icc alpha s ⊆ Icc a b :=
    fun t ht => ⟨haa.trans ht.1, ht.2.trans (hs.2.le.trans hTb)⟩
  let Fs (s : ℝ) (hs : s ∈ Ioo alpha T) :=
    bkh F alpha s (hsub s hs) hs.1
  have hcs (s : ℝ) (hs : s ∈ Ioo alpha T) : aeE (Fs s hs) c :=
    bLl (hsmooth s hs) alpha s Subset.rfl hs.1
  have hBs (s : ℝ) (hs : s ∈ Ioo alpha T) :
      awg (Fs s hs) K K K :=
    dlF af6 alpha s (hsub s hs) hs.1
  have cZt (s : ℝ) (hs : s ∈ Ioo alpha T) (i : ℕ) (t x : ℝ) :
      abb (Fs s hs) c i t x = abb F c i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F c t (fun y => abb (Fs s hs) c i t y) x =
        arh F c t (fun y => abb F c i t y) x
      rw [show (fun y => abb (Fs s hs) c i t y) =
        (fun y => abb F c i t y) from funext ih]
  have tG2 (s : ℝ) (hs : s ∈ Ioo alpha T) (i : ℕ) (t x : ℝ) :
      aiN (Fs s hs) c i t x = aiN F c i t x := by
    simp only [aiN, cZt s hs]
    rfl
  have j8 (t : ℝ) (ht : t ∈ Ico alpha T) : ∃ s, s ∈ Ioo alpha T ∧ t < s := by
    refine ⟨(t + T) / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith [ht.1, ht.2]
  have tO (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) :
      (F.metric t).cV (c x t) (abb F c 1 t x) ≤
        J / Real.sqrt (t - alpha) := by
    obtain ⟨s, hs, hts⟩ := j8 t (Ioo_subset_Ico_self ht)
    have aoM : 0 < t - alpha := sub_pos.mpr ht.1
    have d5c : t - alpha ≤ H := sub_le_sub_right ht.2.le alpha
    have hb := gq7 (Fs s hs) c (hcs s hs) hK hR
      (hBs s hs) (fun r hr p w hw => hRm r (hsub s hs hr) p w hw)
      (fun r hr p w hw => hRc r (hsub s hs hr) p w hw)
      (fun r hr y => kq r ⟨hr.1, hr.2.trans hs.2⟩ y) hH x t ⟨ht.1, hts⟩ d5c
    change aiN (Fs s hs) c 1 t x ≤ lam * R / (t - alpha) + D at hb
    rw [tG2 s hs] at hb
    have hf : lam * R / (t - alpha) + D ≤ (lam * R + D * H) / (t - alpha) := by
      apply (le_div_iff₀ aoM).mpr
      rw [add_mul, div_mul_cancel₀ _ aoM.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left d5c hD)
    change Real.sqrt (aiN F c 1 t x) ≤
      Real.sqrt (lam * R + D * H) / Real.sqrt (t - alpha)
    exact (Real.sqrt_le_sqrt (hb.trans hf)).trans_eq
      (Real.sqrt_div (add_nonneg (mul_nonneg aq3 hR) (mul_nonneg hD hH)) _)
  have oM (t : ℝ) (ht : t ∈ Ico alpha T) (x : ℝ) :
      m ≤ oc F c t x ∧ oc F c t x ≤ V := by
    obtain ⟨s, hs, hts⟩ := j8 t ht
    have hb := dy5 (Fs s hs) c (hcs s hs) (hBs s hs) x
      (fun r hr => kq r ⟨hr.1, hr.2.trans hs.2⟩ x)
      (show alpha ∈ Icc alpha s from ⟨le_rfl, hs.1.le⟩)
      (show t ∈ Icc alpha s from ⟨ht.1, hts.le⟩) ht.1
    change oc F c alpha x * Real.exp (-(K + R) * (t - alpha)) ≤
        oc F c t x ∧ oc F c t x ≤
        oc F c alpha x * Real.exp ((K + R) * (t - alpha)) at hb
    rw [z5] at hb
    have aoM : t - alpha ≤ H := sub_le_sub_right ht.2.le alpha
    have hexp := mul_le_mul_of_nonneg_left aoM (add_nonneg hK hR)
    exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv0.le).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hv0.le)⟩
  have oR (t : ℝ) (ht : t ∈ Ico alpha T) (x : ℝ) :
      |deriv (oc F c t) x| ≤ G := by
    obtain ⟨s, hs, hts⟩ := j8 t ht
    have hb := gq9 (Fs s hs) c (hcs s hs) hK hR hJ hv0
      (hBs s hs) z5 (fun r hr y => kq r ⟨hr.1, hr.2.trans hs.2⟩ y)
      (fun r hr y => by rw [cZt s hs]; exact tO r ⟨hr.1, hr.2.trans hs.2⟩ y)
      (show t ∈ Icc alpha s from ⟨ht.1, hts.le⟩) x
    have tG3 : v0 * Real.exp ((K + R) * (s - alpha)) ≤ V :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le alpha) (add_nonneg hK hR))) hv0.le
    have aoM : t - alpha ≤ H := sub_le_sub_right ht.2.le alpha
    have hlin : 0 ≤ K + 2 * K * Real.sqrt R := by positivity
    have hroot : 0 ≤ 4 * Real.sqrt R * J := by positivity
    apply hb.trans
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) tG3 2)
      (add_le_add (mul_le_mul_of_nonneg_left aoM hlin)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt aoM) hroot))
      (add_nonneg (mul_nonneg hlin (sub_nonneg.mpr ht.1))
        (mul_nonneg hroot (Real.sqrt_nonneg _))) (sq_nonneg V)
  obtain ⟨C1, _hC1, cj8⟩ := gq6 F hcompact 1
    haa haT hTb hR (sub_pos.mpr hat)
  obtain ⟨C2, _hC2, jeK⟩ := gq6 F hcompact 2
    haa haT hTb hR (sub_pos.mpr hat)
  refine ⟨K, J, m, V, G, Real.sqrt C1, Real.sqrt C2, hK, af6, hJ, hm,
    hV, hG, Real.sqrt_nonneg _, Real.sqrt_nonneg _, tO, oM, oR, ?_, ?_⟩
  · intro t ht x
    obtain ⟨s, hs, hts⟩ := j8 t ⟨hat.le.trans ht.1, ht.2⟩
    have hts' : t ∈ Ioo alpha s := ⟨hat.trans_le ht.1, hts⟩
    have aoM : tau - alpha ≤ t - alpha := sub_le_sub_right ht.1 alpha
    have hc : ∀ r ∈ Ioo alpha s, ∀ y, aiN F c 0 r y ≤ R :=
      fun r hr y => kq r ⟨hr.1, hr.2.trans hs.2⟩ y
    exact ⟨Real.sqrt_le_sqrt (cj8 s hs.1 hs.2.le c (hsmooth s hs) hc t hts' aoM x),
      Real.sqrt_le_sqrt (jeK s hs.1 hs.2.le c (hsmooth s hs) hc t hts' aoM x)⟩
  · intro t ht x
    obtain ⟨s, hs, hts⟩ := j8 t ht
    have ht' : t ∈ Icc alpha s := ⟨ht.1, hts.le⟩
    have oA := kXQ (Fs s hs) c (hcs s hs)
      hK hR hJ hv0 (hBs s hs) z5
      (fun r hr y => kq r ⟨hr.1, hr.2.trans hs.2⟩ y)
      (fun r hr y => by rw [cZt s hs]; exact tO r ⟨hr.1, hr.2.trans hs.2⟩ y) ht' x
    refine ⟨?_, oA⟩
    let Q : ℝ × ℝ → ℝ := fun z =>
      ajm F c z.2 z.1 + abB F c z.2 z.1
    let Qx := M08.aue Q
    let B : ℝ → ℝ := fun r => V * (K + 2 * K * Real.sqrt R) +
      (2 * V * Real.sqrt R * J) * (r - alpha) ^ (-(1 / 2 : ℝ))
    have hopen : IsOpen (univ ×ˢ Ioo alpha s : Set (ℝ × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    have hQ : Qe ℝ ∞ Q (univ ×ˢ Ioo alpha s) :=
      czi (Fs s hs) c (hcs s hs)
    have hQx : Qe ℝ ∞ Qx (univ ×ˢ Ioo alpha s) :=
      M08.b48 hopen Q hQ
    have hdiff (r : ℝ) (hr : r ∈ Ioo alpha s) (y : ℝ) :
        Qs (fun y => Q (y, r)) (Qx (y, r)) y :=
      M08.bkj Q (p := (y, r))
        ((hQ.contDiffAt (hopen.mem_nhds ⟨mem_univ _, hr⟩)).differentiableAt (by simp))
    have hcont : Qj (fun r => deriv (fun y => Q (y, r)) x) (Ioo alpha t) := by
      have hmap : MapsTo (fun r : ℝ => (x, r)) (Ioo alpha t) (univ ×ˢ Ioo alpha s) :=
        fun r hr => ⟨mem_univ _, hr.1, hr.2.trans hts⟩
      apply (hQx.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        hmap).congr
      intro r hr
      exact (hdiff r ⟨hr.1, hr.2.trans hts⟩ x).deriv
    have hpow : Qw (fun r : ℝ =>
        (r - alpha) ^ (-(1 / 2 : ℝ))) volume alpha t := by
      simpa only [zero_add, sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - alpha)
          (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right alpha
    have hB : Qw B volume alpha t :=
      intervalIntegrable_const.add (hpow.const_mul _)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hB).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    have hrT : r ∈ Ioo alpha T := ⟨hr.1, hr.2.trans ht.2⟩
    have hrs : r ∈ Ioo alpha s := ⟨hr.1, hr.2.trans hts⟩
    have hk : ah2 F c r x ≤ Real.sqrt R := by
      nlinarith only [bLo F c r x, kq r hrT x,
        Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hu : 0 ≤ J / Real.sqrt (r - alpha) := div_nonneg hJ (Real.sqrt_nonneg _)
    have hco : K + 2 * K * ah2 F c r x +
        2 * ah2 F c r x *
          (F.metric r).cV (c x r) (abb F c 1 r x) ≤
        K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - alpha)) := by
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hk (by positivity)))
        ((mul_le_mul_of_nonneg_left (tO r hrT x)
          (mul_nonneg (by norm_num) (bIe F c r x))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hu))
    have eLa : 0 ≤ K + 2 * K * Real.sqrt R +
        2 * Real.sqrt R * (J / Real.sqrt (r - alpha)) := by positivity
    have hp : (r - alpha) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (r - alpha))⁻¹ := by
      rw [Real.rpow_neg (sub_nonneg.mpr hr.1.le), ← Real.sqrt_eq_rpow]
    have hb := fcx (Fs s hs) c (hcs s hs)
      (hBs s hs) hrs x
    rw [cZt s hs] at hb
    rw [Real.norm_eq_abs]
    calc
      _ ≤ oc F c r x * (K + 2 * K * ah2 F c r x +
          2 * ah2 F c r x *
            (F.metric r).cV (c x r) (abb F c 1 r x)) := hb
      _ ≤ oc F c r x *
          (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - alpha))) :=
        mul_le_mul_of_nonneg_left hco (aPJ F c r x)
      _ ≤ V * (K + 2 * K * Real.sqrt R +
          2 * Real.sqrt R * (J / Real.sqrt (r - alpha))) :=
        mul_le_mul_of_nonneg_right (oM r (Ioo_subset_Ico_self hrT) x).2 eLa
      _ = B r := by dsimp only [B]; rw [hp]; ring
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
theorem tM6
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (hlocal : b46 P.flow)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    (hT : a < T) {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg P.flow K0 K1 K2)
    (hE : dlE P.flow c T K0 K1 K2)
    (a0y : aKM P (fun x => c x a) a) :
    odG P c T K0 K1 K2 := by
  have mo := ojv P hlocal c hc hT af6 a0y
  have hu : ∀ t ∈ Icc a T, ∀ x, 0 < aoD P c t x :=
    fun t ht => (jq6 P c t).mp (mo t ht)
  have hS := h1X P hlocal af6 c hc hT
  exact {
    positive := mo
    tA5 := fun _ hm oC => jq4 P hlocal c hc hT af6 hm.le oC
    tA6 := fun L _ ht => oeG P c hc.continuous
      hc.periodic hc.wA_regular mo L ht
    tA7 := fun _ hepsilon _ ht x => ojA P c hE hS
      hepsilon ht x (hu _ (Ioo_subset_Icc_self ht) x).ne'
    tA8 := fun _ hepsilon _ ht x =>
      oju P hlocal c hc hT af6 hE hu hepsilon ht x
    tA9 := fun _ _ hm _ oC hR =>
      ojy P hlocal c hc hT h0 h1 h2 af6 hE hm oC hR
    apC := fun _ _ hm _ oC hR =>
      kXo P hlocal c hc hT h0 h1 h2 af6 hE hm oC hR }
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ojE (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg P.flow K0 K1 K2)
    (hest : ∀ T, a < T → T ≤ b → ∀ c : ℝ → ℝ → P.charts.Point,
      akG P.flow c (Icc a T) →
        dlE P.flow c T K0 K1 K2) : odH P := by
  intro gamma hper hreg a0y
  obtain ⟨T0, hT0, dy1, c0, hc0, fcG, _⟩ :=
    hlocal.kWd gamma hper hreg (c8W P a0y)
  have a5p : aKM P (fun x => c0 x a) a := by
    rw [show (fun x => c0 x a) = gamma from funext fcG]
    exact a0y
  obtain ⟨m, R0, hm, hR0, hmin, hmax⟩ :=
    tM9 P hlocal c0 hc0 hT0 a5p
  let C := aAS K0 K1 K2
  have hC : 0 ≤ C := by dsimp only [C, aAS, aPK]; positivity
  have hD : 0 ≤ b - a := sub_nonneg.mpr (hT0.le.trans dy1)
  let K := (R0 + C * Real.exp (K2 * (b - a)) / m * (b - a)) *
    Real.exp ((C + K2) * (b - a))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hbound (T : ℝ) (hT : a < T) (hTb : T ≤ b) (c : ℝ → ℝ → P.charts.Point)
      (hc : akG P.flow c (Icc a T)) (oC : ∀ x, c x a = gamma x) :
      ∀ t ∈ Icc a T, ∀ x, ah2 P.flow c t x ≤ K := by
    have sO : ∀ x, c x a = c0 x a := fun x => (oC x).trans (fcG x).symm
    have hmin' (x : ℝ) : m ≤ aoD P c a x := by
      rw [kXn P sO]
      exact hmin x
    have cq8 (x : ℝ) : bml P c 1 a x ≤ R0 := by
      rw [oeE P sO]
      exact hmax x
    have kq := kXo P hlocal c hc hT h0 h1 h2 af6
      (hest T hT hTb c hc) hm hmin' cq8
    intro t ht x
    apply (kq t ht x).trans
    have htime : t - a ≤ b - a := sub_le_sub_right (ht.2.trans hTb) a
    have bvo : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hcoeff : C * Real.exp (K2 * (T - a)) / m ≤
        C * Real.exp (K2 * (b - a)) / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hTb a) h2)
    have hsum : R0 + C * Real.exp (K2 * (T - a)) / m * (t - a) ≤
        R0 + C * Real.exp (K2 * (b - a)) / m * (b - a) :=
      add_le_add le_rfl (mul_le_mul hcoeff htime bvo (by positivity))
    have hexp : Real.exp ((C + K2) * (t - a)) ≤ Real.exp ((C + K2) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (add_nonneg hC h2))
    exact mul_le_mul hsum hexp (Real.exp_pos _).le (by positivity)
  obtain ⟨c, hc, oC, cHh⟩ :=
    tDt hlocal gamma hper hreg
      (c8W P a0y) K hK hbound
  refine ⟨c, hc, oC, cHh, ?_⟩
  apply ojv P hlocal c hc (hT0.trans_le dy1) af6
  rw [show (fun x => c x a) = gamma from funext oC]
  exact a0y
theorem oeD (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg P.flow K0 K1 K2)
    (hest : ∀ T, a < T → T ≤ b → ∀ c : ℝ → ℝ → P.charts.Point,
      akG P.flow c (Icc a T) →
        dlE P.flow c T K0 K1 K2) : odI P := by
  intro gamma hper hreg a0y
  obtain ⟨c, hc, oC, cHh, kXm⟩ :=
    ojE P hlocal h0 h1 h2 af6 hest gamma hper
      (hreg.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) a0y
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  have z5 : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ (fun x => c x a) := by
    rw [show (fun x => c x a) = gamma from funext oC]
    exact hreg
  have hsmooth := hlocal.odC b hab le_rfl (Icc a b)
    (Or.inl rfl) c hc z5
  exact ⟨c, gqP.mp hsmooth, oC, cHh, kXm⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
variable {M : Type} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {b : ℝ} (F : bY 3 M (Iic b))
private theorem p6a
    (P : auG) :
    Qf (F.connection b).aF := by
  apply continuousOn_univ.mp
  exact (P.azp M (Iic b) F).continuousOn.comp
    (f := fun x : M => (b, x))
    (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨by simp only [mem_Iic, le_refl], mem_univ x⟩)
theorem yHe
    (P : auG)
    (hc : mC (F.metric b))
    (hop : ∀ s ≤ b, ∀ y, (F.connection s).aaO y)
    (hmono : ∀ s ≤ b, ∀ y,
      (F.connection s).aF y ≤ (F.connection b).aF y)
    (p x : M) (hd : 0 < ((F.metric b).edist p x).toReal)
    (hx : 0 < (F.connection b).aF x) :
    let g := F.metric b
    let R := (F.connection b).aF
    ∃ q : M, ∃ r : ℝ, q ∈ g.ball x ((g.edist p x).toReal / 2) ∧
      0 < r ∧ R x ≤ R q ∧ (g.edist p x).toReal / 2 ≤ (g.edist p q).toReal ∧
      r * Real.sqrt (R q) = (g.edist p x).toReal * Real.sqrt (R x) / 4 ∧
      g.ball q r ⊆ g.ball x ((g.edist p x).toReal / 2) ∧
      (∀ y ∈ g.ball q r, R y ≤ 4 * R q) ∧
      ∀ s ≤ b, ∀ y ∈ g.ball q r,
        |(F.connection s).iQ y| ≤ 4 * R q := by
  let g := F.metric b
  let R := (F.connection b).aF
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  have hdist (u v : M) : dist u v = (g.edist u v).toReal := rfl
  have hnorm (s : ℝ) (hs : s ≤ b) (y : M) :
      (F.connection s).iQ y ≤ (F.connection s).aF y :=
    (F.connection s).cq0
      (P.acO 3 M (F.metric s) (F.connection s)) y (hop s hs y)
  have hR (y : M) : 0 ≤ R y := (Real.sqrt_nonneg _).trans (hnorm b le_rfl y)
  obtain ⟨q, r, hq, hr, hRq, dz3, jg, hsubset, adh⟩ :=
    Poincare.air.p6b R hR
      (F.p6a P) p x hd hx
  simp only [hdist, g.toMetricSpace_ball] at hq dz3 jg hsubset adh
  refine ⟨q, r, hq, hr, hRq, dz3, jg, hsubset, adh, ?_⟩
  intro s hs y hy
  rw [abs_of_nonneg (show 0 ≤ (F.connection s).iQ y from
    Real.sqrt_nonneg _)]
  exact (hnorm s hs y).trans ((hmono s hs y).trans (adh y hy))
theorem yG3
    (P : auG)
    (hc : mC (F.metric b))
    (hop : ∀ s ≤ b, ∀ y, (F.connection s).aaO y)
    (hmono : ∀ s ≤ b, ∀ y,
      (F.connection s).aF y ≤ (F.connection b).aF y)
    (p : M) (aFo : ¬ BddAbove (range (F.connection b).aF)) :
    let g := F.metric b
    let R := (F.connection b).aF
    ∃ (q : ℕ → M) (r : ℕ → ℝ),
      (∀ i, 0 < R (q i) ∧ 0 < r i ∧
        (∀ y ∈ g.ball (q i) (r i), R y ≤ 4 * R (q i)) ∧
        ∀ s ≤ b, ∀ y ∈ g.ball (q i) (r i),
          |(F.connection s).iQ y| ≤ 4 * R (q i)) ∧
      Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop ∧
      Tendsto (fun i => R (q i)) atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => r i / (g.edist p (q i)).toReal) atTop (𝓝 0) := by
  classical
  let g := F.metric b
  let R := (F.connection b).aF
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  have hchoose (i : ℕ) : ∃ q : M, ∃ r : ℝ,
      0 < R q ∧ 0 < r ∧
      (∀ y ∈ g.ball q r, R y ≤ 4 * R q) ∧
      (∀ s ≤ b, ∀ y ∈ g.ball q r,
        |(F.connection s).iQ y| ≤ 4 * R q) ∧
      (i : ℝ) ≤ (g.edist p q).toReal ∧ (i : ℝ) ≤ R q ∧
      (i : ℝ) ≤ r * Real.sqrt (R q) ∧
      (i : ℝ) ≤ (g.edist p q).toReal * Real.sqrt (R q) ∧
      r / (g.edist p q).toReal ≤ 1 / ((i : ℝ) + 1) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall p (2 * ((i : ℝ) + 1) ^ 2)).bddAbove_image
      (F.p6a P).continuousOn
    obtain ⟨v, ⟨x, rfl⟩, hx⟩ := not_bddAbove_iff.mp aFo (max B (max (i : ℝ) 16))
    have hxB : B < R x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxi : (i : ℝ) < R x :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
    have yHf : 16 < R x :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    have iCM : x ∉ Metric.closedBall p (2 * ((i : ℝ) + 1) ^ 2) := by
      intro hxmem
      exact (not_le_of_gt hxB) (hB (mem_image_of_mem _ hxmem))
    have piG : 2 * ((i : ℝ) + 1) ^ 2 < (g.edist p x).toReal := by
      simpa only [Metric.mem_closedBall, dist_comm x p, hdist, not_le] using iCM
    have hd : 0 < (g.edist p x).toReal := by
      nlinarith [sq_nonneg ((i : ℝ) + 1)]
    have hxpos : 0 < (F.connection b).aF x := by
      change 0 < R x
      linarith
    obtain ⟨q, r, _, hr, eWP, dz3, jg, _, adh, aya⟩ :=
      F.yHe P hc hop hmono p x hd hxpos
    have hqx : 0 < R q := hxpos.trans_le eWP
    have md5 : 4 < Real.sqrt (R x) := by
      have hs := Real.sq_sqrt (show 0 ≤ R x by linarith)
      nlinarith [Real.sqrt_nonneg (R x)]
    have md6 : 1 ≤ Real.sqrt (R q) := by
      have hs := Real.sqrt_le_sqrt eWP
      linarith
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hi1 : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have b8Q : (i : ℝ) ≤ (g.edist p q).toReal := by nlinarith
    have ioS : 0 < (g.edist p q).toReal := by linarith
    have dBQ : r ≤ (g.edist p q).toReal := by
      have ioR := Real.sqrt_le_sqrt eWP
      have hmul := mul_le_mul_of_nonneg_left ioR hd.le
      have evz : 0 < Real.sqrt (R q) := Real.sqrt_pos.mpr hqx
      nlinarith [jg]
    let a := r / ((i : ℝ) + 1)
    have ha : 0 < a := div_pos hr hi
    have har : a ≤ r := div_le_self hr.le hi1
    refine ⟨q, a, hqx, ha, ?_, ?_, b8Q, hxi.le.trans eWP, ?_, ?_, ?_⟩
    · intro y hy
      exact adh y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal har))
    · intro s hs y hy
      exact aya s hs y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal har))
    · have hmul := mul_le_mul_of_nonneg_left md5.le hd.le
      have ioQ : ((i : ℝ) + 1) ^ 2 ≤ r * Real.sqrt (R q) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right ioQ hi.le
      have hcancel : ((i : ℝ) + 1) ^ 2 / ((i : ℝ) + 1) = (i : ℝ) + 1 := by
        field_simp
      rw [hcancel] at hdiv
      calc
        (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
        _ ≤ r * Real.sqrt (R q) / ((i : ℝ) + 1) := hdiv
        _ = a * Real.sqrt (R q) := by dsimp [a]; ring
    · exact b8Q.trans (le_mul_of_one_le_right ENNReal.toReal_nonneg md6)
    · apply (div_le_iff₀ ioS).mpr
      calc
        a ≤ (g.edist p q).toReal / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right dBQ hi.le
        _ = (1 / ((i : ℝ) + 1)) * (g.edist p q).toReal := by ring
  choose q r hpos hr adh aya dz3 hscalar jg ioT hratio using hchoose
  refine ⟨q, r, fun i => ⟨hpos i, hr i, adh i, aya i⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono dz3 tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono hscalar tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono jg tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono ioT tendsto_natCast_atTop_atTop
  · apply squeeze_zero (fun i => div_nonneg (hr i).le ENNReal.toReal_nonneg) hratio
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => show (i : ℝ) ≤ (i : ℝ) + 1 by linarith) tendsto_natCast_atTop_atTop)
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
private theorem oR5
    {Y : Type*} [MetricSpace Y] {eta : ℝ → Y} {L : ℝ}
    (d7 : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      dist (eta s) (eta t) = |s - t|) :
    Qj eta (Icc (0 : ℝ) L) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Isometry (fun t : Icc (0 : ℝ) L => eta t.1) := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (eta s.1) (eta t.1) = dist s.1 t.1
    simpa only [Real.dist_eq] using d7 s.1 s.2 t.1 t.2
  exact h.continuous
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vev
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) [PreconnectedSpace U]
    (hU : (U : Set M) = C.tail true (1 / 2)) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (D : aO (ag0 g U))
    (hsec : D.ahW) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (C.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta) →
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (C.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∀ {a b : ℝ} {gamma mu : ℝ → U},
        (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
          dist (gamma s) (gamma t) = |s - t|) →
        (∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
          dist (mu s) (mu t) = |s - t|) →
        (∀ s ∈ Ico (0 : ℝ) a,
          dist (gamma s : UniformSpace.Completion U) E = a - s) →
        (∀ s ∈ Ico (0 : ℝ) b,
          dist (mu s : UniformSpace.Completion U) E = b - s) →
      ∀ {A B : ℝ}, 0 < A → A < a → A < alpha / 4 →
        0 < B → B < b → B < alpha / 4 →
      ∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) B,
        dist (gamma (a - s)) (mu (b - t)) ^ 2 ≥ s ^ 2 + t ^ 2 -
          2 * s * t * ((A ^ 2 + B ^ 2 -
            dist (gamma (a - A)) (mu (b - B)) ^ 2) / (2 * A * B)) := by
  classical
  let := aD6 g U hfinite
  let : RegularSpace U := @UniformSpace.to_regularSpace U
    (aD6 g U hfinite).toUniformSpace
  let : T0Space U := @MetricSpace.instT0Space U (aD6 g U hfinite)
  let : T3Space U := ⟨⟩
  intro E alpha aal htail avZ aDQ
    a b gamma mu kN hmu da9 ePB A B hA hAa ae2y hB hBb ae2z
  let gU := ag0 g U
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  have a49 (x y : U) : gU.edist x y = ENNReal.ofReal (dist x y) := by
    rw [a2Z, ← fg9 g U hfinite,
      edist_dist]
  have oR6 (x y : U) : (gU.edist x y).toReal = dist x y := by
    rw [a49, ENNReal.toReal_ofReal dist_nonneg]
  have adp (x y : U) :
      |r x - r y| ≤ dist x y ∧ dist x y ≤ r x + r y := by
    constructor
    · simpa only [UniformSpace.Completion.dist_eq] using
        abs_dist_sub_le (x : UniformSpace.Completion U) (y : UniformSpace.Completion U) E
    · simpa only [UniformSpace.Completion.dist_eq] using
        dist_triangle_right (x : UniformSpace.Completion U) (y : UniformSpace.Completion U) E
  let h : ℕ → ℝ := fun n => min A B / ((n : ℝ) + 2)
  have hmin : 0 < min A B := lt_min hA hB
  have bxO (n : ℕ) : 0 < h n := by
    dsimp [h]
    exact div_pos hmin (by positivity)
  have jCu (n : ℕ) : h n < min A B := by
    dsimp [h]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simpa only [mul_one] using mul_lt_mul_of_pos_left hden hmin
  have hhA (n : ℕ) : h n < A := (jCu n).trans_le (min_le_left _ _)
  have hhB (n : ℕ) : h n < B := (jCu n).trans_le (min_le_right _ _)
  have czH : Tendsto h atTop (𝓝 (0 : ℝ)) := by
    simpa only [h, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (min A B)).comp (tendsto_add_atTop_nat 2)
  let q : ℕ → U := fun n => gamma (a - h n)
  let p : U := mu (b - B)
  have bZu (n : ℕ) : a - h n ∈ Ico (0 : ℝ) a := by
    constructor <;> linarith [hhA n, bxO n]
  have jCv (n : ℕ) : r (q n) = h n := by
    dsimp [q, r]
    rw [da9 _ (bZu n)]
    ring
  have lnX : r p = B := by
    dsimp [p, r]
    rw [ePB _ ⟨by linarith, by linarith⟩]
    ring
  have gyg : r p < alpha := by rw [lnX]; linarith
  have lnY (n : ℕ) : r (q n) < alpha := by
    rw [jCv]
    linarith [hhA n]
  let length : ℕ → ℝ := fun n => dist p (q n)
  have lnZ (n : ℕ) : B - h n ≤ length n ∧ length n ≤ B + h n := by
    have hlo := (le_abs_self (r p - r (q n))).trans (adp p (q n)).1
    have hup := (adp p (q n)).2
    rw [lnX, jCv] at hlo hup
    exact ⟨hlo, hup⟩
  have cgo (n : ℕ) : 0 < length n :=
    (sub_pos.mpr (hhB n)).trans_le (lnZ n).1
  have uj : Tendsto length atTop (𝓝 B) := by
    have hlo : Tendsto (fun n => B - h n) atTop (𝓝 B) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := B)).sub czH
    have hup : Tendsto (fun n => B + h n) atTop (𝓝 B) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := B)).add czH
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
      (fun n => (lnZ n).1) (fun n => (lnZ n).2)
  choose segment vew vex _hsegmentContinuous vey
    vez veA using fun n =>
      oR7 T C U f hfinite
        E alpha avZ aDQ p (q n) gyg (lnY n)
  let arc : ℕ → ℝ → U := fun n t => segment n (t / length n)
  have eNY (n : ℕ) : arc n 0 = p := by
    simpa only [arc, zero_div] using vew n
  have jxA (n : ℕ) : arc n (length n) = q n := by
    simpa only [arc, div_self (cgo n).ne'] using vex n
  have apA (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      t / length n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (cgo n).le, (div_le_one (cgo n)).mpr ht.2⟩
  have etf (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (length n))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      dist (arc n s) (arc n t) = |s - t| := by
    change dist (segment n (s / length n)) (segment n (t / length n)) = _
    rw [vez n _ (apA n s hs) _ (apA n t ht)]
    change |s / length n - t / length n| * length n = |s - t|
    rw [← sub_div, abs_div, abs_of_pos (cgo n),
      div_mul_cancel₀ _ (cgo n).ne']
  have gyh (n : ℕ) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) (length n)) :
      (3 / 4 : ℝ) ≤ (C.inverse (arc n t)).2 :=
    vey n (t / length n)
  have veB (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      r (arc n t) ≤ B + h n := by
    have hh := veA n (t / length n) (apA n t ht)
    change r (arc n t) ≤ r p + r (q n) at hh
    simpa only [lnX, jCv] using hh
  have aDz : Tendsto (fun n => dist (q n : UniformSpace.Completion U) E)
      atTop (𝓝 0) := by
    change Tendsto (fun n => r (q n)) atTop (𝓝 0)
    simpa only [jCv] using czH
  have veC := veD T C U hU hfinite
    E htail hB hBb hmu ePB cgo uj aDz eNY jxA
    etf gyh
  have veE (n : ℕ) :
      ∀ u ∈ Icc (0 : ℝ) (A - h n), ∀ v ∈ Icc (0 : ℝ) (length n),
        dist (gamma (a - (h n + u))) (arc n (length n - v)) ^ 2 ≥
          u ^ 2 + v ^ 2 - 2 * u * v *
            (((A - h n) ^ 2 + length n ^ 2 - dist (gamma (a - A)) p ^ 2) /
              (2 * (A - h n) * length n)) := by
    let left : ℝ → U := fun u => gamma (a - (h n + u))
    let right : ℝ → U := fun v => arc n (length n - v)
    have jCw : 0 < A - h n := sub_pos.mpr (hhA n)
    have ln0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (A - h n)) :
        a - (h n + u) ∈ Ico (0 : ℝ) a := by
      constructor <;> linarith [hu.1, hu.2, bxO n]
    have ln1 (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (length n)) :
        length n - v ∈ Icc (0 : ℝ) (length n) := by
      constructor <;> linarith [hv.1, hv.2]
    have ln2 : ∀ u ∈ Icc (0 : ℝ) (A - h n),
        ∀ v ∈ Icc (0 : ℝ) (A - h n), dist (left u) (left v) = |u - v| := by
      intro u hu v hv
      change dist (gamma (a - (h n + u))) (gamma (a - (h n + v))) = _
      rw [kN _ (ln0 u hu) _ (ln0 v hv),
        show a - (h n + u) - (a - (h n + v)) = -(u - v) by ring, abs_neg]
    have ln3 : ∀ u ∈ Icc (0 : ℝ) (length n),
        ∀ v ∈ Icc (0 : ℝ) (length n), dist (right u) (right v) = |u - v| := by
      intro u hu v hv
      change dist (arc n (length n - u)) (arc n (length n - v)) = _
      rw [etf n _ (ln1 u hu) _ (ln1 v hv),
        show length n - u - (length n - v) = -(u - v) by ring, abs_neg]
    have veF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (A - h n)) :
        r (left u) < alpha := by
      dsimp [left, r]
      rw [da9 _ (ln0 u hu)]
      linarith [hu.2]
    have veG (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (length n)) :
        r (right v) < alpha := by
      have aq1 := veB n _ (ln1 v hv)
      change r (right v) ≤ B + h n at aq1
      linarith [hhB n]
    obtain ⟨zeta, axi, gyi, _hzetaSmooth, veH⟩ :=
      ln4 g U hfinite jCw
        (oR5 ln2) ln2
    obtain ⟨eta, jh, gyj, _hetaSmooth, veI⟩ :=
      ln4 g U hfinite (cgo n)
        (oR5 ln3) ln3
    have ln5 : (0 : ℝ) ∈ Icc (0 : ℝ) (A - h n) := ⟨le_rfl, jCw.le⟩
    have ln6 : (0 : ℝ) ∈ Icc (0 : ℝ) (length n) :=
      ⟨le_rfl, (cgo n).le⟩
    have veJ : A - h n ∈ Icc (0 : ℝ) (A - h n) := ⟨jCw.le, le_rfl⟩
    have veK : length n ∈ Icc (0 : ℝ) (length n) :=
      ⟨(cgo n).le, le_rfl⟩
    have dm5 : left 0 = q n := by simp only [left, q, add_zero]
    have c9P : right 0 = q n := by
      simpa only [right, sub_zero] using jxA n
    have hbase : zeta 0 = eta 0 :=
      (gyi ln5).trans (dm5.trans (c9P.symm.trans (gyj ln6).symm))
    have veL : ∀ u ∈ Icc (0 : ℝ) (A - h n),
        gU.edist (zeta 0) (zeta u) = ENNReal.ofReal u := by
      intro u hu
      rw [a49, gyi ln5, gyi hu, ln2 0 ln5 u hu,
        zero_sub, abs_neg, abs_of_nonneg hu.1]
    have veM : ∀ v ∈ Icc (0 : ℝ) (length n),
        gU.edist (eta 0) (eta v) = ENNReal.ofReal v := by
      intro v hv
      rw [a49, gyj ln6, gyj hv, ln3 0 ln6 v hv,
        zero_sub, abs_neg, abs_of_nonneg hv.1]
    have hjoin : ∀ u ∈ Icc (0 : ℝ) (A - h n),
        ∀ v ∈ Icc (0 : ℝ) (length n), ∃ nu : ℝ → U,
          gU.og nu (Icc 0 1) ∧ nu 0 = zeta u ∧ nu 1 = eta v ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            gU.edist (nu s) (nu t) =
              ENNReal.ofReal (|s - t| * (gU.edist (zeta u) (eta v)).toReal) := by
      intro u hu v hv
      have hzu : r (zeta u) < alpha := by rw [gyi hu]; exact veF u hu
      have hev : r (eta v) < alpha := by rw [gyj hv]; exact veG v hv
      obtain ⟨nu, cPO, oR8, hnu, _hsmooth, _hlower, d7, _hradius⟩ :=
        veN
          T C U f hfinite E alpha avZ aDQ (zeta u) (eta v) hzu hev
      exact ⟨nu, hnu, cPO, oR8, d7⟩
    intro u hu v hv
    have hc := Comparison.vej gU D hsec
      jCw (cgo n) axi jh veH veI hbase
      veL veM hjoin u hu v hv
    rw [oR6, oR6, gyi hu, gyj hv,
      gyi veJ, gyj veK] at hc
    simpa only [left, right, show h n + (A - h n) = A by ring,
      sub_self, eNY n] using hc
  intro s hs t ht
  have veO : Tendsto (fun n => arc n (B - t))
      (hyperfilter ℕ : Filter ℕ) (𝓝 (mu (b - t))) := by
    have hh := veC (B - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [show b - B + (B - t) = b - t by ring] using hh
  have veP : Tendsto (fun n => dist (gamma (a - s)) (arc n (B - t)) ^ 2)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (dist (gamma (a - s)) (mu (b - t)) ^ 2)) :=
    ((tendsto_const_nhds (x := gamma (a - s))).dist veO).pow 2
  have jyu : Tendsto (fun n => A - h n) atTop (𝓝 A) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := A)).sub czH
  have oR9 : Tendsto (fun n => s - h n) atTop (𝓝 s) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub czH
  have jCx : Tendsto (fun n => length n - (B - t)) atTop (𝓝 t) := by
    have hh := uj.sub (tendsto_const_nhds (x := B - t))
    simpa only [show B - (B - t) = t by ring] using hh
  have aB6 :
      Tendsto (fun n => ((A - h n) ^ 2 + length n ^ 2 -
        dist (gamma (a - A)) p ^ 2) / (2 * (A - h n) * length n))
        atTop (𝓝 ((A ^ 2 + B ^ 2 - dist (gamma (a - A)) p ^ 2) / (2 * A * B))) := by
    exact (((jyu.pow 2).add (uj.pow 2)).sub tendsto_const_nhds).div
      ((tendsto_const_nhds.mul jyu).mul uj) (by positivity)
  have veQ :
      Tendsto (fun n => (s - h n) ^ 2 + (length n - (B - t)) ^ 2 -
        2 * (s - h n) * (length n - (B - t)) *
          (((A - h n) ^ 2 + length n ^ 2 - dist (gamma (a - A)) p ^ 2) /
            (2 * (A - h n) * length n)))
        (hyperfilter ℕ : Filter ℕ)
        (𝓝 (s ^ 2 + t ^ 2 - 2 * s * t *
          ((A ^ 2 + B ^ 2 - dist (gamma (a - A)) p ^ 2) / (2 * A * B)))) :=
    (((oR9.pow 2).add (jCx.pow 2)).sub
      (((tendsto_const_nhds.mul oR9).mul jCx).mul aB6)).mono_left
        Nat.hyperfilter_le_atTop
  have avE : ∀ᶠ n in atTop,
      s - h n ∈ Icc (0 : ℝ) (A - h n) ∧
        length n - (B - t) ∈ Icc (0 : ℝ) (length n) := by
    filter_upwards [czH.eventually (gt_mem_nhds hs.1),
      uj.eventually (lt_mem_nhds (by linarith [ht.1] : B - t < B))] with n hn hnL
    constructor <;> constructor <;> linarith [hs.2, ht.2]
  have cQc : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (s - h n) ^ 2 + (length n - (B - t)) ^ 2 -
        2 * (s - h n) * (length n - (B - t)) *
          (((A - h n) ^ 2 + length n ^ 2 - dist (gamma (a - A)) p ^ 2) /
            (2 * (A - h n) * length n)) ≤
        dist (gamma (a - s)) (arc n (B - t)) ^ 2 := by
    apply (avE.mono ?_).filter_mono Nat.hyperfilter_le_atTop
    intro n hn
    have hc := veE n (s - h n) hn.1 (length n - (B - t)) hn.2
    simpa only [show h n + (s - h n) = s by ring,
      show length n - (length n - (B - t)) = B - t by ring] using hc
  exact le_of_tendsto_of_tendsto veQ veP cQc
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vqx (P : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qm M] [Qv M] [SecondCountableTopology M]
        (g : RiemannianMetric 3 M) (D : aO g) (H : avV g),
        H.epsilon ≤ l8 →
        ∀ (Q A : ℝ) (η : ℝ → M) (a b : ℝ), 0 < Q → a ≤ b →
          Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) → MapsTo η (Icc a b) H.X →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max H.aan 2) ^ 4 * Q < D.aF (η b) →
          ∃ U : Set M, IsOpen U ∧ H.X ⊆ U ∧ U ⊆ H.fPi ∧
            ∃ γ : ℝ → M,
              D.aF (γ 0) ≤ 8 * max H.aan 2 * Q ∧
              32 * (max H.aan 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max H.aan 2 * D.aF (γ 1) ∧
              Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) U ∧
              g.pathELength γ 0 1 = adk g U (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq H.epsilon H.aan) *
                  Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨aLY, aja, ePM, wD⟩ := vqy.{u}
  refine ⟨min aLY P.l8, lt_min aja P.dn2,
    (min_le_left _ _).trans ePM, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D H cQ Q A η a b hQ hab hη hηX hηL hz hy
  have cz0 : H.epsilon ≤ aLY := cQ.trans (min_le_left _ _)
  have etS : H.epsilon ≤ P.l8 := cQ.trans (min_le_right _ _)
  let V := H.dRP
  let DV := H.lrB
  let HV := H.gzb DV
  have hcap : HV.aan = H.aan :=
    H.vqz DV
  let RV := H.vqA P etS
  obtain ⟨ηV, hηV, heq, lln⟩ := gxJ g V hab hη
    (fun t ht => H.lru (hηX ht))
  have vqB : MapsTo ηV (Icc a b) HV.X := by
    intro t ht
    change (ηV t : M) ∈ H.X
    change (Subtype.val ∘ ηV) t ∈ H.X
    rw [heq ht]
    exact hηX ht
  have hsource (t : ℝ) (ht : t ∈ Icc a b) :
      DV.aF (ηV t) = D.aF (η t) := by
    rw [c1a g V DV D]
    exact congrArg D.aF (heq ht)
  have hzV : DV.aF (ηV a) = 8 * Q :=
    (hsource a (left_mem_Icc.mpr hab)).trans hz
  have hyV : 32 * (max HV.aan 2) ^ 4 * Q < DV.aF (ηV b) := by
    rw [hsource b (right_mem_Icc.mpr hab)]
    exact hy
  obtain ⟨S, hSopen, hXS, γ, hlo, hhi, acM, hγ, hγS, hmin, hfinite, hbound⟩ :=
    wD V (ag0 g V) DV HV RV cz0 Q A ηV a b hQ hab hηV vqB
      (lln ▸ hηL) hzV hyV
  let U : Set M := (Subtype.val : V → M) '' S
  have hUopen : IsOpen U := V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hSopen
  have hUV : U ⊆ (V : Set M) := by
    rintro x ⟨v, _, rfl⟩
    exact v.property
  have hXU : H.X ⊆ U := by
    intro x hx
    let v : V := ⟨x, H.lru hx⟩
    exact ⟨v, hXS hx, rfl⟩
  have hpre : (Subtype.val : V → M) ⁻¹' U = S := preimage_image_eq S Subtype.val_injective
  have uj := jDW g V zero_le_one hγ
  have hscalar (t : ℝ) : DV.aF (γ t) = D.aF (γ t : M) :=
    c1a g V DV D (γ t)
  refine ⟨U, hUopen, hXU, hUV, Subtype.val ∘ γ, ?_, ?_, ?_,
    (contMDiff_subtype_val (I := 𝓡 3) (U := V)).comp_contMDiffOn hγ,
    fun t ht => ⟨γ t, hγS ht, rfl⟩, ?_, ?_, ?_⟩
  · simpa only [hscalar 0, hcap, Function.comp_apply] using hlo
  · simpa only [hscalar 1, hcap, Function.comp_apply] using hhi
  · simpa only [hsource b (right_mem_Icc.mpr hab), hscalar 1, hcap,
      Function.comp_apply] using acM
  · calc
      g.pathELength (Subtype.val ∘ γ) 0 1 =
          (ag0 g V).pathELength γ 0 1 := uj.symm
      _ = adk (ag0 g V) S (γ 0) (γ 1) := hmin
      _ = adk g U (γ 0 : M) (γ 1 : M) := by
        rw [← hpre]
        exact lrC g V hUV (γ 0) (γ 1)
  · rw [← uj]
    exact hfinite
  · rw [← uj]
    exact hbound
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vaJ
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) →
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      (∀ p : U, r p < alpha → 0 < f p) →
      (∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
        gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
        (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
          dist (gamma s) (gamma t) = |s - t|) ∧
        (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
        ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (C.inverse (gamma t)).2) →
      ∀ p : U, r p < alpha / 4 → ∃ P : au1 E alpha,
        P.length = r p ∧ P.point P.length = p ∧
        ∀ s ∈ Ioc (0 : ℝ) P.length, (3 / 4 : ℝ) ≤ (C.inverse (P.point s)).2 := by
  let := aD6 g U hfinite
  intro E alpha aal abY
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  dsimp only
  intro avZ dAv p hp
  have hpos : 0 < r p := dist_pos.mpr fun h => abY ⟨p, h⟩
  have gyg : r p < alpha := by linarith only [hp, aal]
  obtain ⟨gamma, axj, _hgammaIsometry, eQg, da9, fNZ⟩ :=
    dAv p (avZ p gyg)
  let P : au1 E alpha :=
    au1.lnO hpos hp gamma eQg da9
  refine ⟨P, rfl, ?_, ?_⟩
  · change gamma (r p - r p) = p
    simpa only [sub_self] using axj
  · intro s hs
    change s ∈ Ioc (0 : ℝ) (r p) at hs
    exact fNZ (r p - s)
      ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
theorem oO0
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) →
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      (∀ p : U, r p < alpha → 0 < f p) →
      (∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
        gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
        (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
          dist (gamma s) (gamma t) = |s - t|) ∧
        (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
        ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (C.inverse (gamma t)).2) →
      ∃ P Q : au1 E alpha,
        ¬au1.idY P Q ∧
        (∀ s ∈ Ioc (0 : ℝ) P.length, (3 / 4 : ℝ) ≤ (C.inverse (P.point s)).2) ∧
        ∀ s ∈ Ioc (0 : ℝ) Q.length, (3 / 4 : ℝ) ≤ (C.inverse (Q.point s)).2 := by
  let := aD6 g U hfinite
  intro E alpha aal abY
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  dsimp only
  intro avZ dAv
  obtain ⟨p, q, gamma, mu, fPs, igC, jD7, jD8,
      kN, hmu, _hoff, iJ⟩ :=
    vrA T C U f hfinite
      E alpha aal abY avZ dAv
  obtain ⟨_hgamma0, _hgammaIsometry, eQg, da9, fNZ⟩ := kN
  obtain ⟨_hmu0, _hmuIsometry, gzi, ePB, igD⟩ := hmu
  have lrZ : 0 < r q := by linarith only [fPs, jD7]
  have vs3 : r q < alpha / 4 := by linarith only [fPs, igC, jD8]
  let P : au1 E alpha :=
    au1.lnO fPs igC gamma eQg da9
  let Q : au1 E alpha :=
    au1.lnO lrZ vs3 mu gzi ePB
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, _hcP, _hcQ, hagree⟩
    obtain ⟨s, hs, ig6⟩ := iJ c hc
    have heq := hagree ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩
    change gamma (r p - s) = mu (r q - s) at heq
    exact ig6 heq
  · intro s hs
    change s ∈ Ioc (0 : ℝ) (r p) at hs
    exact fNZ (r p - s)
      ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  · intro s hs
    change s ∈ Ioc (0 : ℝ) (r q) at hs
    exact igD (r q - s)
      ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vGO
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T l r d : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hrd : r < d)
    {x y : G.Point} {Z : G.Horizontal x}
    (P : aIj G T (r ^ 2) x y Z)
    (β₀ : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (hβ₀ : Qg (𝓘(ℝ, ℝ)) (gI n) ∞ β₀ (Icc l r))
    (ijs : ∀ s ∈ Icc l r, (G.jN.cylinder b).tol9 (β₀ s) = P.adZ.curve s)
    (htime : ∀ s ∈ Icc l d, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (ψ : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hψ : Qe ℝ ∞ ψ (Icc l d))
    (hmap : ∀ s ∈ Icc l d, (ψ s).1 ∈ (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ Icc l d, Qz ψ
      (M08.aSd W.flow T x₀ (Icc l d) s (ψ s)) (Icc l d) s)
    (hi : ψ r = ((β₀ r).2.val,
      M08.aPc (M08.ac9 W.flow T x₀ (r, (β₀ r).2.val))
        (derivWithin (fun s => (β₀ s).2.val) (Icc l r) r)))
    (β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (cbh : ∀ s ∈ Icc l d, (β s).1.val = T - s ^ 2)
    (c1r : ∀ s ∈ Icc l d, (β s).2.val = (ψ s).1) :
    ∃ z : G.Point, ∃ Q : aIj G T (d ^ 2) x z Z,
      EqOn Q.adZ.curve (fun s => (G.jN.cylinder b).tol9 (β s))
        (Icc l d) := by
  have hr : 0 < r := hl.trans_lt hlr
  have hd : 0 < d := hr.trans hrd
  have hC : nU (l ^ 2) (d ^ 2) = Icc l d := by
    rw [nU, Real.sqrt_sq hl, Real.sqrt_sq hd.le]
  have hsub : Icc l r ⊆ Icc l d := Icc_subset_Icc le_rfl hrd.le
  have bPB : Icc l r ⊆ nU 0 (r ^ 2) := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hr.le]
    exact Icc_subset_Icc hl le_rfl
  have o0Q (s : ℝ) (hs : s ∈ Icc l r) : (β₀ s).1.val = T - s ^ 2 :=
    ((G.jN.cylinder b).asE (β₀ s)).symm.trans
      ((congrArg G.e9.rW (ijs s hs)).trans
        (P.adZ.ay6 s (bPB hs)))
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  have ijt := jFm P.adZ b v8 hscalar W jo x₀
    hlr bPB hβ₀ ijs o0Q P.extension (fun s hs => P.euler s (bPB hs))
  have hsrc (s : ℝ) (_hs : s ∈ Icc l r) : (β₀ s).2.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ (β₀ s).2 = (β₀ s).2.val := by
      rw [extChartAt_coe]
      rfl
    rw [← hval]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have cQ (s : ℝ) (hs : s ∈ Icc l r) : Qz ψ
      (M08.aSd W.flow T x₀ (Icc l r) s (ψ s)) (Icc l r) s := by
    rw [gAl W.flow jo T x₀ htime hsub hs (hmap s (hsub hs))]
    exact (zW s (hsub hs)).mono hsub
  have aap := oY0 W.flow jo T x₀ hlr
    (fun s hs => htime s (hsub hs)) hsrc ijt cQ ⟨hlr.le, le_rfl⟩ hi.symm
  obtain ⟨θ, _, o0R, o0S, p, R, E, _, hR, aCz, _⟩ :=
    iiD jo j5 b W t₀ x₀ (sq_nonneg l)
      ((sq_lt_sq₀ hl hd.le).mpr (hlr.trans hrd))
      (by simpa only [hC] using htime) (q := fun s => (ψ s).1) (P := fun s => (ψ s).2)
      (by simpa only [hC] using hψ.fst) (by rw [hC]; exact hmap)
      (by simpa only [hC, Prod.eta] using zW)
  have adq : EqOn P.adZ.curve R.curve (nU (l ^ 2) (r ^ 2)) := by
    intro s hs₀
    have hs : s ∈ Icc l r := by
      simpa only [nU, Real.sqrt_sq hl, Real.sqrt_sq hr.le] using hs₀
    have hsC : s ∈ nU (l ^ 2) (d ^ 2) := hC ▸ hsub hs
    have hθ : β₀ s = θ s := Prod.ext
      (Subtype.ext ((o0Q s hs).trans (o0R s hsC).symm))
      (Subtype.ext ((congrArg Prod.fst (aap hs)).trans (o0S s hsC).symm))
    exact (ijs s hs).symm.trans
      ((congrArg (G.jN.cylinder b).tol9 hθ).trans (hR s hsC).symm)
  obtain ⟨z, Q, _, htail⟩ := lwG j5 P R E aCz
    ((sq_lt_sq₀ hl hr.le).mpr hlr) ((sq_lt_sq₀ hr.le hd.le).mpr hrd) adq
  refine ⟨z, Q, ?_⟩
  intro s hs
  have hsC : s ∈ nU (l ^ 2) (d ^ 2) := hC ▸ hs
  have hθ : θ s = β s := Prod.ext
    (Subtype.ext ((o0R s hsC).trans (cbh s hs).symm))
    (Subtype.ext ((o0S s hsC).trans (c1r s hs).symm))
  exact (htail hsC).trans
    ((hR s hsC).trans (congrArg (G.jN.cylinder b).tol9 hθ))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
private theorem dox {z z' : G.Point} (h : z = z')
    {v : G.Horizontal z} {w : G.Horizontal z'} (hv : v.val = w.val) : HEq v w := by
  cases h
  exact heq_of_eq (Subtype.ext hv)
private theorem gAa {z z' : G.Point} (h : z = z')
    (v : G.Horizontal z) : HEq v (h ▸ v : G.Horizontal z') := by
  cases h
  rfl
private theorem gAb {z z' : G.Point} (h : z = z')
    {v w : G.Horizontal z} {v' w' : G.Horizontal z'} (hv : HEq v v') (hw : HEq w w') :
    G.e9.q8.inner z v w = G.e9.q8.inner z' v' w' := by
  cases h
  cases hv
  cases hw
  rfl
theorem vFE
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (q : zH G T a b x y) (hmin : ajV q)
    (p : zH G T a c x (q.curve c)) (hc : c < b)
    (afT : ag5 G p =
      ag5 G (cmv q c p.ad4 hc.le))
    (Rp : agU G p) (Rq : agU G q)
    (Ep : ahK G Rp.curve (nU a c)
      Rp.zP)
    (Eq : ahK G Rq.curve (nU a b)
      Rq.zP)
    (hEp : ∀ s ∈ nU a c, ∀ W,
      aCy G Rp Ep s W = 0)
    (hEq : ∀ s ∈ nU a b, ∀ W,
      aCy G Rq Eq s W = 0) :
    HEq (Rp.zP (Real.sqrt c)) (Rq.zP (Real.sqrt c)) := by
  have hc0 : 0 ≤ c := p.akW.trans p.ad4.le
  have hsp : Real.sqrt c ∈ nU a c :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hsq : Real.sqrt c ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, Real.sqrt_le_sqrt hc.le⟩
  have hpoint : Rp.curve (Real.sqrt c) = Rq.curve (Real.sqrt c) := by
    rw [Rp.agrees _ hsp, Rq.agrees _ hsq, Real.sq_sqrt hc0, p.aQy]
  let A : G.Horizontal (Rq.curve (Real.sqrt c)) := hpoint ▸ Rp.zP (Real.sqrt c)
  let B := Rq.zP (Real.sqrt c)
  let D := A - B
  have hA : HEq (Rp.zP (Real.sqrt c)) A :=
    gAa hpoint _
  obtain ⟨j, U, lift, hU, hqU, hlift, hright, _⟩ :=
    cbj G (Rq.curve (Real.sqrt c))
  obtain ⟨V, hV⟩ : ∃ V : G.Horizontal
      ((G.jN.cylinder j).tol9 (lift (Rq.curve (Real.sqrt c)))), V.val = D.val := by
    rw [hright _ hqU]
    exact ⟨D, rfl⟩
  obtain ⟨w, hw⟩ := ((G.jN.metric j).abS
    (lift (Rq.curve (Real.sqrt c))).1 (lift (Rq.curve (Real.sqrt c))).2).surjective V
  obtain ⟨Vp, Vq, hleft, hfix, hjoin, lwr, lws⟩ :=
    vFF j5 q p hc Rp Rq j lift hU hlift hright hqU w
  have hval := (congrArg Subtype.val hw).trans hV
  have hVp : HEq (axO Vp (Real.sqrt c)) D :=
    dox hpoint (lwr.trans hval)
  have hVq : axO Vq (Real.sqrt c) = D := Subtype.ext (lws.trans hval)
  have hpair := vFB v8 j5 q hmin p hc afT
    Rp Rq Ep Eq hEp hEq Vp Vq hleft hfix hjoin
  rw [gAb hpoint hA hVp, hVq] at hpair
  have hzero : G.e9.q8.inner (Rq.curve (Real.sqrt c)) D D = 0 := by
    calc
      _ = G.e9.q8.inner (Rq.curve (Real.sqrt c)) A D -
          G.e9.q8.inner (Rq.curve (Real.sqrt c)) B D :=
        congrArg (fun L : G.Horizontal (Rq.curve (Real.sqrt c)) →L[ℝ] ℝ => L D)
          ((G.e9.q8.inner (Rq.curve (Real.sqrt c))).map_sub A B)
      _ = 0 := sub_eq_zero.mpr hpair
  have hAB : A = B := by
    by_contra hne
    exact (ne_of_gt (G.e9.q8.pos (Rq.curve (Real.sqrt c)) D
      (sub_ne_zero.mpr hne))) hzero
  exact hA.trans (heq_of_eq hAB)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type} [Qr P] [NormedSpace ℝ P]
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vFR (j5 : aaM.{u} n)
    (V : aoo G p R) (γ : ℝ × P → G.Point) {C : Set ℝ} {U : Set P}
    (hγ : Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ γ (C ×ˢ U))
    (hsub : nU a b ⊆ C)
    (lB : ∀ s ∈ C, ∀ z ∈ U, G.e9.rW (γ (s, z)) = T - s ^ 2)
    {u : ℝ} (hu : u ∈ V.afZ) {z : P} (hz : z ∈ U)
    (hV : ∀ s ∈ nU a b, V.wJ s u = γ (s, z)) :
    a5G V u = doC G γ C (Real.sqrt a) (Real.sqrt b) z := by
  let α := fun s => γ (s, z)
  have hα : Qg (𝓘(ℝ, ℝ)) (gI n) ∞ α C :=
    hγ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs => ⟨hs, hz⟩)
  have htime (s : ℝ) (hs : s ∈ nU a b) :
      G.e9.rW (α s) = T - s ^ 2 := lB s (hsub hs) z hz
  let S := jFn j5 p.akW p.ad4 α (hα.mono hsub) htime
  have afT := oZL V S hu (fun s hs =>
    (hV s hs).trans (lu1 j5 p.akW p.ad4
      α (hα.mono hsub) htime hs).symm)
  exact afT.trans
    (lwD j5 p.akW p.ad4 α hα hsub htime).symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
noncomputable def eQG
    (j5 : aaM.{u} n) {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (α : ℝ → G.Point)
    (hα : Qg (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (lB : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2)
    {x y : G.Point} (hx : α (Real.sqrt a) = x) (hy : α (Real.sqrt b) = y) :
    zH G T a b x y :=
  { fQe j5 ha hab α hα lB with
    a0H := hx ▸ (fQe j5 ha hab α hα lB).a0H
    bhl := hy ▸ (fQe j5 ha hab α hα lB).bhl
    aTy := hx
    aQy := hy }
theorem fP7
    (j5 : aaM.{u} n) {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (α : ℝ → G.Point) {C : Set ℝ}
    (hα : Qg (𝓘(ℝ, ℝ)) (gI n) ∞ α C)
    (hsub : nU a b ⊆ C)
    (lB : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2)
    {x y : G.Point} (hx : α (Real.sqrt a) = x) (hy : α (Real.sqrt b) = y) :
    (∫ s in Real.sqrt a..Real.sqrt b, a4q G α C s) =
      ag5 G
        (eQG j5 ha hab α (hα.mono hsub) lB hx hy) :=
  lwD j5 ha hab α hα hsub lB
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
include hQ in
theorem lxm (τ₁ τ₂ : ℝ) :
    MapsTo (fun s : ℝ => Real.sqrt Q * s)
      (nU τ₁ τ₂) (nU (Q * τ₁) (Q * τ₂)) := by
  intro s hs
  rw [nU, Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le]
  exact ⟨mul_le_mul_of_nonneg_left hs.1 (Real.sqrt_nonneg Q),
    mul_le_mul_of_nonneg_left hs.2 (Real.sqrt_nonneg Q)⟩
theorem o1o
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y}
    (R : agU (atR j5 acC G Q hQ a) p) :
    EqOn (fun s => (doG j5 acC G Q hQ a p).curve (s ^ 2))
      (fun s => R.curve (Real.sqrt Q * s)) (nU τ₁ τ₂) := by
  intro s hs
  change (doG j5 acC G Q hQ a p).curve (s ^ 2) =
    R.curve (Real.sqrt Q * s)
  erw [R.agrees _ (lxm Q hQ τ₁ τ₂ hs)]
  change p.curve (Q * s ^ 2) = p.curve ((Real.sqrt Q * s) ^ 2)
  rw [mul_pow, Real.sq_sqrt hQ.le]
noncomputable def vHp
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y}
    (R : agU (atR j5 acC G Q hQ a) p) :
    agU G (doG j5 acC G Q hQ a p) := by
  apply lxn
  have h := (R.smooth.mono R.adn).comp
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
    (lxm Q hQ τ₁ τ₂)
  exact h.congr (fun _ hs => o1o j5 acC G Q hQ a R hs)
theorem vHu
    {T τ : ℝ} {x y : G.Point}
    {p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * 0) (Q * τ) x y}
    (R : agU (atR j5 acC G Q hQ a) p)
    (R' : agU G (doG j5 acC G Q hQ a p)) :
    (show ahC n from (R'.zP 0).val) =
      Real.sqrt Q • (R.zP 0).val := by
  let J := nU (Q * 0) (Q * τ)
  let K := nU 0 τ
  have h0 : 0 ∈ J := by simp [J, nU, Real.sqrt_nonneg]
  have h0' : 0 ∈ K := by simp [K, nU, Real.sqrt_nonneg]
  have hm : MapsTo (fun s => Real.sqrt Q * s) K J :=
    lxm Q hQ 0 τ
  have heq : EqOn R'.curve (fun r => R.curve (Real.sqrt Q * r)) K := by
    intro r hr
    exact (R'.agrees r hr).trans (o1o j5 acC G Q hQ a R hr)
  have hτ : 0 < τ := by
    have h := p.ad4
    rw [mul_zero] at h
    exact (mul_pos_iff_of_pos_left hQ).mp h
  have hK : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K 0 :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (by norm_num) hτ) 0 h0').uniqueMDiffWithinAt
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => Real.sqrt Q * r) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt Q)) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt Q)).hasFDerivAt.hasMFDerivAt
  have hchain := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (I'' := gI n) (f := fun r => Real.sqrt Q * r) (g := R.curve) 0
    (((R.smooth.mono R.adn) _ (hm h0')).mdifferentiableWithinAt (by simp))
    hd.mdifferentiableAt.mdifferentiableWithinAt hm hK
  rw [mfderivWithin_eq_mfderiv hK hd.mdifferentiableAt, hd.mfderiv] at hchain
  have hcongr := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n)
    (fun r hr => heq hr) h0'
  have hv := congrArg (fun L => L (1 : ℝ)) (hcongr.trans hchain)
  erw [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, mul_zero] at hv
  have hR := R.a5B 0 h0
  have hR' := R'.a5B 0 h0'
  simp only [mul_zero, neg_zero, zero_smul, zero_add] at hR hR'
  dsimp only [J, K] at hv
  simp only [mul_zero] at hv
  erw [hR'] at hv
  have hlin := (mfderivWithin 𝓘(ℝ, ℝ) (gI n) R.curve J 0).map_smul
    (Real.sqrt Q) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at hlin
  dsimp only [J] at hlin
  simp only [mul_zero] at hlin
  erw [hlin, hR] at hv
  exact hv
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vAR
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (V : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {T a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (s₀ : Icc a c)
    (lB : T - s₀.val ^ 2 = t₀.val)
    (htime : ∀ s ∈ Icc a c, T - s ^ 2 ∈ (G.jN.interval b).domain) :
    ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ c ∧ s₀.val ∈ Icc l r ∧
      Icc l r ∈ 𝓝[Icc a c] s₀.val ∧
      ∃ x y : G.Point, ∃ p : zH G T (l ^ 2) (r ^ 2) x y,
        ∃ R : agU G p,
        ∃ E : ahK G R.curve (nU (l ^ 2) (r ^ 2))
            R.zP,
          (∀ s ∈ nU (l ^ 2) (r ^ 2), ∀ Z,
            aCy G R E s Z = 0) ∧
          R.curve s₀.val = (G.jN.cylinder b).tol9 (t₀, x₀) ∧
          HEq (R.zP s₀.val) V := by
  let j := (G.jN.metric b).abS t₀ x₀
  let z₀ := (x₀.val, M08.aGl W.flow T x₀ (s₀.val, x₀.val) (j.symm V))
  have hx₀ : x₀.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ x₀ = x₀.val := by rw [extChartAt_coe]; rfl
    rw [← hval]
    exact mem_extChartAt_target x₀
  obtain ⟨l, r, s₁, hlr, hal, hrc, hi, iJ, ρ, hρ, α, hα, z4⟩ :=
    oYW W.flow jo T x₀ hac htime s₀
      (z₀ := z₀) hx₀
  have hl : 0 ≤ l := ha.trans hal
  have hr : 0 ≤ r := hl.trans hlr.le
  have hs₀ : s₀.val ∈ Icc l r := hi ▸ s₁.property
  have hC : nU (l ^ 2) (r ^ 2) = Icc l r := by
    rw [nU, Real.sqrt_sq hl, Real.sqrt_sq hr]
  have hz : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  have hsm : Qe ℝ ∞ (fun s => α (z₀, s)) (Icc l r) :=
    hα.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs => ⟨hz, hs⟩)
  have aI4 : ∀ s ∈ nU (l ^ 2) (r ^ 2),
      T - s ^ 2 ∈ (G.jN.interval b).domain := by
    rw [hC]
    exact fun s hs => htime s ((Icc_subset_Icc hal hrc) hs)
  have zW := fun s hs => ((z4 z₀ hz).2 s hs).2
  obtain ⟨β, _, cbh, c1r, p, R, E, _, hrec, aCz, abx⟩ :=
    iiD jo j5 b W t₀ x₀ (sq_nonneg l)
      ((sq_lt_sq₀ hl hr).mpr hlr) aI4
      (q := fun s => (α (z₀, s)).1) (P := fun s => (α (z₀, s)).2)
      (by simpa only [hC] using hsm.fst)
      (by rw [hC]; exact fun s hs => ((z4 z₀ hz).2 s hs).1)
      (by simpa only [hC, Prod.eta] using zW)
  have hsC : s₀.val ∈ nU (l ^ 2) (r ^ 2) := hC ▸ hs₀
  have oC : α (z₀, s₀.val) = z₀ := hi ▸ (z4 z₀ hz).1
  have hβ₀ : β s₀.val = (t₀, x₀) := by
    apply Prod.ext
    · exact Subtype.ext ((cbh s₀.val hsC).trans lB)
    · exact Subtype.ext ((c1r s₀.val hsC).trans (congrArg Prod.fst oC))
  have hvd : derivWithin (fun s => (α (z₀, s)).1) (Icc l r) s₀.val = j.symm V := by
    have hd₀ : Qz (fun s => (α (z₀, s)).1)
        (Ring.inverse (M08.aGl W.flow T x₀ (s₀.val, (α (z₀, s₀.val)).1))
          (α (z₀, s₀.val)).2) (Icc l r) s₀.val := (zW s₀.val hs₀).fst
    have hd := hd₀.derivWithin (uniqueDiffOn_Icc hlr s₀.val hs₀)
    rw [oC] at hd
    exact hd.trans (M08.cyC _
      (M08.dbL W.flow T x₀ hx₀) _)
  have hV := abx s₀.val hsC
  rw [hC, hβ₀, hvd, ContinuousLinearEquiv.apply_symm_apply] at hV
  exact ⟨l, r, hal, hlr, hrc, hs₀, iJ, _, _, p, R, E, aCz,
    (hrec s₀.val hsC).trans (congrArg (G.jN.cylinder b).tol9 hβ₀), hV⟩
theorem vAS
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T s : ℝ} (hT : T ∈ I.domain) (hs : 0 < s) (q : G.Point)
    (lB : G.e9.rW q = T - s ^ 2) (V : G.Horizontal q) :
    ∃ l r : ℝ, 0 < l ∧ l < s ∧ s ≤ r ∧
      Icc l r ∈ 𝓝[{t | 0 ≤ t ∧ T - t ^ 2 ∈ I.domain}] s ∧
      ∃ x y : G.Point, ∃ p : zH G T (l ^ 2) (r ^ 2) x y,
        ∃ R : agU G p,
        ∃ E : ahK G R.curve (nU (l ^ 2) (r ^ 2))
            R.zP,
          (∀ t ∈ nU (l ^ 2) (r ^ 2), ∀ Z,
            aCy G R E t Z = 0) ∧
          R.curve s = q ∧ HEq (R.zP s) V := by
  obtain ⟨b, ⟨t₀, x₀⟩, rfl⟩ := G.jN.covers q
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨W⟩ := cmy b v8
  have htime : T - s ^ 2 = t₀.val :=
    lB.symm.trans ((G.jN.cylinder b).asE (t₀, x₀))
  obtain ⟨a, c, ha, has, hsc, ko, iJ⟩ :=
    oYX b t₀ x₀ hT hs htime
  obtain ⟨l, r, hal, _, _, lu4, hlocal, x, y, p, R, E, aCz, hpoint, hV⟩ :=
    vAR jo j5 b W t₀ x₀ V ha.le
      (has.trans_le hsc) ⟨s, has.le, hsc⟩ htime ko
  have hls : l < s := lu5 has hsc hlocal
  exact ⟨l, r, ha.trans_le hal, hls, lu4.2, nhdsWithin_le_of_mem iJ hlocal,
    x, y, p, R, E, aCz, hpoint, hV⟩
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
theorem vA2
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {τ : ℝ} (hτ : 0 < τ)
    (htime : ∀ s ∈ nU 0 τ,
      t₀.val - s ^ 2 ∈ (G.jN.interval b).domain)
    {q P : ℝ → Qa ℝ (Fin n)}
    (hq : Qe ℝ ∞ q (nU 0 τ))
    (hmap : MapsTo q (nU 0 τ) (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ nU 0 τ,
      Qz (fun r => (q r, P r))
        (M08.aSd W.flow t₀.val x₀ (nU 0 τ)
          s (q s, P s)) (nU 0 τ) s)
    (hq₀ : q 0 = x₀.val)
    (hv₀ : derivWithin q (nU 0 τ) 0 =
      (2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z) :
    ∃ y : G.Point, Nonempty (aIj G t₀.val τ
      ((G.jN.cylinder b).tol9 (t₀, x₀)) y Z) := by
  obtain ⟨β, _, lB, jU, p, R, E, _, hR, hE, hv⟩ :=
    iiD jo j5 b W t₀ x₀ le_rfl hτ htime hq hmap zW
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by simp only [Real.sqrt_zero, le_refl], Real.sqrt_nonneg τ⟩
  have hβ₀ : β 0 = (t₀, x₀) := by
    apply Prod.ext
    · apply Subtype.ext
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using lB 0 hzero
    · exact Subtype.ext ((jU 0 hzero).trans hq₀)
  have hstart : (G.jN.cylinder b).tol9 (β (Real.sqrt 0)) =
      (G.jN.cylinder b).tol9 (t₀, x₀) := by
    rw [Real.sqrt_zero, hβ₀]
  let p' : zH G t₀.val 0 τ
      ((G.jN.cylinder b).tol9 (t₀, x₀))
      ((G.jN.cylinder b).tol9 (β (Real.sqrt τ))) :=
    { p with
      a0H := by simpa only [sub_zero] using (G.jN.cylinder b).asE (t₀, x₀)
      aTy := p.aTy.trans hstart }
  let R' : agU G p' := { R with curve := R.curve }
  refine ⟨_, ⟨{
    path := p'
    adZ := R'
    extension := E
    euler := hE
    bSZ := ?_ }⟩⟩
  have hR₀ : R.curve 0 = (G.jN.cylinder b).tol9 (t₀, x₀) :=
    (hR 0 hzero).trans (congrArg (G.jN.cylinder b).tol9 hβ₀)
  refine ⟨hR₀, ?_⟩
  have aom := hv 0 hzero
  rw [hβ₀, hv₀, map_smul, ContinuousLinearEquiv.apply_symm_apply] at aom
  have ht : HEq (hR₀ ▸ R.zP 0) (R.zP 0) := eqRec_heq _ _
  exact eq_of_heq (ht.trans aom)
theorem vA3
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {τ : ℝ} (hτ : 0 < τ)
    (htime : ∀ s ∈ nU 0 τ,
      t₀.val - s ^ 2 ∈ (G.jN.interval b).domain)
    {q P : ℝ → Qa ℝ (Fin n)}
    (hq : Qe ℝ ∞ q (nU 0 τ))
    (hmap : MapsTo q (nU 0 τ) (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ nU 0 τ,
      Qz (fun r => (q r, P r))
        (M08.aSd W.flow t₀.val x₀ (nU 0 τ)
          s (q s, P s)) (nU 0 τ) s)
    (hi : (q 0, P 0) = (x₀.val, M08.aGl W.flow t₀.val x₀ (0, x₀.val)
      ((2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z))) :
    ∃ y : G.Point, Nonempty (aIj G t₀.val τ
      ((G.jN.cylinder b).tol9 (t₀, x₀)) y Z) := by
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by simp only [Real.sqrt_zero, le_refl], Real.sqrt_nonneg τ⟩
  have hv : Qz q
      (Ring.inverse (M08.aGl W.flow t₀.val x₀ (0, q 0)) (P 0))
      (nU 0 τ) 0 := (zW 0 hzero).fst
  have hv₀ := hv.derivWithin
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl (0 : ℝ)) hτ) 0 hzero)
  have hq₀ := congrArg Prod.fst hi
  have hP₀ := congrArg Prod.snd hi
  dsimp only [Prod.fst, Prod.snd] at hq₀ hP₀
  have hx₀ : x₀.val ∈ (extChartAt (𝓡 n) x₀).target := hq₀ ▸ hmap hzero
  rw [hq₀, hP₀] at hv₀
  exact vA2 jo j5 b W t₀ x₀ Z hτ
    htime hq hmap zW hq₀ (hv₀.trans (M08.cyC _
      (M08.dbL W.flow t₀.val x₀ hx₀) _))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem lvn
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V W : aoo G p R)
    (DV : a0L V) (DW : a0L W)
    (Z : ∀ s, G.Horizontal (R.curve s))
    (EZ : ahK G R.curve (nU τ₁ τ₂) Z) (c : ℝ)
    (aaL : ∀ s ∈ nU τ₁ τ₂,
      axO W s = axO V s + c • Z s)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    dR2 W DW s = dR2 V DV s +
      2 * c * aIn R DV.aD9 EZ s +
      c ^ 2 * aIn R EZ EZ s := by
  have hderiv := oZd DV.aD9 EZ
    DW.aD9 c aaL hs
      (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs)
      ((R.smooth.mono R.adn s hs).mdifferentiableWithinAt (by simp))
  rw [euh R W DW s, euh R V DV s]
  simp only [aIn]
  rw [aaL s hs, hderiv]
  exact oXM R jo j5 hs (axO V s) (Z s) _ _ c
theorem lvo
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V W : aoo G p R)
    (DV : a0L V) (DW : a0L W)
    (Z : ∀ s, G.Horizontal (R.curve s))
    (EZ : ahK G R.curve (nU τ₁ τ₂) Z) (c : ℝ)
    (aaL : ∀ s ∈ nU τ₁ τ₂,
      axO W s = axO V s + c • Z s) :
    ct7 W DW = ct7 V DV +
      2 * c * (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aIn R DV.aD9 EZ s) +
      c ^ 2 * (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aIn R EZ EZ s) := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hI {A B : ∀ s, G.Horizontal (R.curve s)}
      (EA : ahK G R.curve (nU τ₁ τ₂) A)
      (EB : ahK G R.curve (nU τ₁ τ₂) B) :
      Qw (aIn R EA EB) volume
        (Real.sqrt τ₁) (Real.sqrt τ₂) :=
    (fPQ R (dbH v8 EA)
      EB jo j5).continuousOn.intervalIntegrable_of_Icc hab.le
  have hVV := hI DV.aD9 DV.aD9
  have hVZ := hI DV.aD9 EZ
  have hZZ := hI EZ EZ
  have hidx : Qw (dR2 V DV) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply hVV.congr_uIoo
    intro s hs
    exact (euh R V DV s).symm
  unfold ct7
  calc
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, dR2 W DW s) =
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
          dR2 V DV s +
            2 * c * aIn R DV.aD9 EZ s +
            c ^ 2 * aIn R EZ EZ s :=
      intervalIntegral.integral_congr_Ioo_of_le hab.le (fun s hs =>
        lvn jo j5 V W DV DW Z EZ c aaL (Ioo_subset_Icc_self hs))
    _ = _ := by
      rw [intervalIntegral.integral_add (hidx.add (hVZ.const_mul _)) (hZZ.const_mul _),
        intervalIntegral.integral_add hidx (hVZ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
theorem vBu
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hzero : ct7 V D = 0)
    (Z : ∀ s, G.Horizontal (R.curve s))
    (EZ : ahK G R.curve (nU τ₁ τ₂) Z)
    (d64 : ∀ c : ℝ, ∃ W : aoo G p R, b1C W ∧
      ∀ s ∈ nU τ₁ τ₂,
        axO W s = axO V s + c • Z s) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      aIn R D.aD9 EZ s) = 0 := by
  apply M08.jEO
    (C := ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aIn R EZ EZ s)
  intro c
  obtain ⟨W, hfix, aaL⟩ := d64 c
  obtain ⟨DW⟩ := cgG W
  have hnonneg := lvh v8 jo j5 W DW hmin hfix
  rw [lvo jo j5 V W D DW Z EZ c aaL, hzero, zero_add] at hnonneg
  exact hnonneg
end PoincareMT.k6
end
section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem jL7
    (F : bY n M (Iic 0)) (x : M) (v : Qh (𝓡 n) x)
    (m5 : ∀ t ≤ 0, 0 ≤ (F.connection t).e4 x v v) :
    AntitoneOn (fun t => (F.metric t).inner x v v) (Iic 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
    (fun t ht => (F.equation t ht x v v).continuousWithinAt)
    (f' := fun t => -2 * (F.connection t).e4 x v v)
  · intro t ht
    exact (F.equation t (interior_subset ht) x v v).mono interior_subset
  · intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (m5 t (show t ∈ Iic (0 : ℝ) from interior_subset ht))
theorem ioW
    (F : bY n M (Iic 0)) (p : M) (r : ℝ) {s : ℝ} (hs : s ≤ 0)
    (m5 : ∀ t ≤ 0, ∀ x ∈ (F.metric s).ball p r,
      ∀ v : Qh (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v) :
    (F.metric s).ball p r ⊆ (F.metric 0).ball p r := by
  simpa only [one_mul] using
    RiemannianMetric.dxi (F.metric s) (F.metric 0) p r
      1 zero_lt_one (by
        intro x hx v
        simpa only [one_mul, RiemannianMetric.cV] using Real.sqrt_le_sqrt
          (F.jL7 x v
            (fun t ht => m5 t ht x hx v) hs (by simp) hs))
theorem piP
    (hC : ai0.{u}) (n k : ℕ) {K R : ℝ}
    (hK : 0 < K) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [SecondCountableTopology M] [Qk M]
        [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
        (F : bY n M (Iic 0)),
        (∀ t ≤ 0, mC (F.metric t)) →
        (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
        ∀ p : M,
        (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p R,
          (F.connection t).iQ x ≤ K) →
        ∀ x ∈ (F.metric 0).ball p (R / 4),
          (F.connection 0).aah k x ≤ D := by
  let L : ℝ := (n : ℝ) ^ 3 * K
  let δ : ℝ := min (1 / K) (Real.log 2 / (L + 1))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : δ ≤ 1 / K := min_le_left _ _
  have hδL : L * δ ≤ Real.log 2 := by
    have cQ : δ ≤ Real.log 2 / (L + 1) := min_le_right _ _
    have hm := (le_div_iff₀ (by linarith : 0 < L + 1)).mp cQ
    nlinarith
  obtain ⟨C, hCpos, axL⟩ := hC.bfE n k K 1 R hK (by norm_num) hR
  refine ⟨C / δ ^ ((k : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq
  have m5 (t : ℝ) (ht : t ≤ 0) (x : M) (v : Qh (𝓡 n) x) :
      0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hC.acO n M (F.metric t) (F.connection t)) x (yZ t ht x) v).1
  have hshift : (fun t : ℝ => t + (-δ)) '' Icc 0 δ ⊆ Iic 0 := by
    rintro _ ⟨t, ht, rfl⟩
    change t + -δ ≤ 0
    linarith [ht.2]
  have hne : (Icc (0 : ℝ) δ).Nontrivial :=
    ⟨0, ⟨le_rfl, hδ.le⟩, δ, ⟨hδ.le, le_rfl⟩, hδ.ne'.symm⟩
  let Ft := F.translate (-δ) hshift ordConnected_Icc hne
  have hball : (F.metric (-δ)).ball p R ⊆ (F.metric 0).ball p R :=
    F.ioW p R (by linarith)
      (fun t ht x _ v => m5 t ht x v)
  have hcompact : Qp (closure ((Ft.metric 0).ball p R)) := by
    change IsCompact (closure ((F.metric (0 + -δ)).ball p R))
    rw [zero_add]
    let := (F.metric (-δ)).toMetricSpace
    let : ProperSpace M := (F.metric (-δ)).a0j (hcomplete _ (by linarith))
    rw [← (F.metric (-δ)).toMetricSpace_ball]
    exact (isCompact_closedBall p R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have bl8 : ∀ t ∈ Icc 0 δ, ∀ x ∈ (Ft.metric 0).ball p R,
      (Ft.connection t).iQ x ≤ K := by
    intro t ht x hx
    have hx' : x ∈ (F.metric (-δ)).ball p R := by
      simpa only [Ft, translate, zero_add] using hx
    exact kq (t + -δ) (by linarith [ht.2]) x (hball hx')
  have hderiv := axL M δ hδ hδK Ft p hcompact bl8 δ ⟨hδ, le_rfl⟩
  intro x hx
  have wqm : ∀ t ∈ Icc (-δ) 0, ∀ y ∈ (F.metric 0).ball p (R / 4),
      ∀ v : Qh (𝓡 n) y,
        |(F.connection t).e4 y v v| ≤ L * (F.metric t).inner y v v := by
    intro t ht y hy v
    have hnorm := (F.connection t).bxt y v
    have hdim : Module.finrank ℝ (Qh (𝓡 n) y) = n := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    have hQ : 0 ≤ (F.metric t).inner y v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos y v hv).le
    apply hnorm.trans
    apply mul_le_mul_of_nonneg_right _ hQ
    exact mul_le_mul_of_nonneg_left
      (kq t ht.2 y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))) (by positivity)
  have aor := F.d7o (convex_Icc (-δ) 0)
    (fun _ ht => ht.2) p (R / 4) L
    (s := 0) (t := -δ) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ wqm
  have hexp : Real.exp (L * δ) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hδL
  have lHk : x ∈ (Ft.metric 0).ball p (R / 2) := by
    change x ∈ (F.metric (0 + -δ)).ball p (R / 2)
    rw [zero_add]
    have h := aor hx
    rw [sub_zero, abs_neg, abs_of_pos hδ] at h
    exact h.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
  have h := hderiv x lHk
  change (F.connection (δ + -δ)).aah k x ≤ _ at h
  rwa [add_neg_cancel] at h
theorem ioV
    (hC : ai0.{u}) (n m : ℕ) {K S ρ : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) (hρS : ρ < S / 2) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [SecondCountableTopology M] [Qk M]
        [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
        (F : bY n M (Iic 0)),
        (∀ t ≤ 0, mC (F.metric t)) →
        (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
        ∀ p : M,
        (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p (2 * S),
          (F.connection t).iQ x ≤ K) →
        ∀ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        ∀ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
          Φ.source = Metric.ball 0 S → Φ 0 = p →
          (∀ v w, (F.metric 0).c7 (extChartAt (𝓡 n) p).symm
            (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) →
          HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w)) L.toContinuousLinearMap 0 →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 S}) →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).edist p (Φ w) = ENNReal.ofReal ‖w‖) →
          ∀ x ∈ Metric.closedBall 0 ρ,
            ‖iteratedFDeriv ℝ m ((F.metric 0).c7 Φ) x‖ ≤ B := by
  choose D hD hbound using fun k =>
    piP hC n k hK (by positivity : 0 < 2 * S)
  obtain ⟨B, hB, nQ⟩ := abq.fFi
    n m hρ hρS D (fun k => (hD k).le)
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
  let g := F.metric 0
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) (S / 2) ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by linarith)
  have heS : Qg (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 S) := by
    simpa only [hsource] using Φ.contMDiffOn
  have he := heS.mono hsub
  have hnorm := g.bZM p
    (heS.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS))) hzero hderiv hL
  have cqJ : ∀ w ∈ Metric.ball 0 (S / 2),
      g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 (S / 2)} := by
    intro w hw t ht
    exact ow w (hsub hw) t (hsub ht)
  apply nQ g (F.connection 0) Φ he
  · intro x hx
    exact ⟨(Φ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (hsource.symm ▸ hsub hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  · exact hnorm
  · exact abq.eon g he cqJ
      (fun v hv t ht =>
        g.esR p L hzero hL hderiv cqJ hv ht)
  · intro k _ x hx
    apply hbound k M F hcomplete yZ p kq (Φ x)
    change g.edist p (Φ x) < ENNReal.ofReal (2 * S / 4)
    rw [hdist x (hsub hx), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)]
    have hxnorm : ‖x‖ < S / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    linarith
theorem piS
    [T3Space M] [SecondCountableTopology M] [Qk M]
    (hC : ai0.{u}) {K S ρ : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) (hρS : ρ < S / 2)
    (F : ℕ → bY n M (Iic 0))
    (hcomplete : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (yZ : ∀ k t, t ≤ 0 → ∀ x,
      ((F k).connection t).aaO x)
    (p : ℕ → M)
    (kq : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
      ((F k).connection t).iQ x ≤ K)
    (L : ℕ → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (hderiv : ∀ k, HasFDerivAt (fun w => extChartAt (𝓡 n) (p k) (Φ k w))
      (L k).toContinuousLinearMap 0)
    (ow : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).og (fun t => Φ k (t • w))
        {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).edist (p k) (Φ k w) = ENNReal.ofReal ‖w‖) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ B : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ,
        Qe ℝ ∞ B (Metric.ball 0 ρ) ∧
        (∀ m C, Qp C → C ⊆ Metric.ball 0 ρ → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m
            (((F (σ k)).metric 0).c7 (Φ (σ k))))
          (iteratedFDeriv ℝ m B) atTop C) ∧
        (∀ v w, B 0 v w = inner ℝ v w) := by
  let f (k : ℕ) := ((F k).metric 0).c7 (Φ k)
  have he (k : ℕ) : Qg (𝓡 n) (𝓡 n) ∞ (Φ k) (Metric.ball 0 S) := by
    simpa only [hsource k] using (Φ k).contMDiffOn
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) ρ ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by linarith)
  have hf (k : ℕ) : Qe ℝ ∞ (f k) (Metric.ball 0 ρ) := by
    intro x hx
    exact (((F k).metric 0).aii
      ((he k).contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx)))).contDiffWithinAt
  have hbound : ∀ C : Set (Qa ℝ (Fin n)), Qp C →
      C ⊆ Metric.ball 0 ρ → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ C, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B := by
    intro C _ hCρ m
    obtain ⟨B, _, hB⟩ := ioV hC n m hK hS hρ hρS
    refine ⟨B, Filter.Eventually.of_forall ?_⟩
    intro k x hx
    exact hB M (F k) (hcomplete k) (yZ k) (p k) (kq k) (L k) (Φ k)
      (hsource k) (hzero k) (hL k) (hderiv k) (ow k) (hdist k) x
      (Metric.ball_subset_closedBall (hCρ hx))
  obtain ⟨σ, hσ, B, hB, qO⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ : ℕ => Qa ℝ (Fin n))
      (F := fun _ : ℕ =>
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (Ω := fun _ => Metric.ball 0 ρ) (fun _ => Metric.isOpen_ball)
      (fun _ k => f k) (fun _ => hf) (fun _ => hbound)
  refine ⟨σ, hσ, B 0, hB 0, qO 0, ?_⟩
  have lHF : (0 : Qa ℝ (Fin n)) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hconv : Tendsto (fun k => f (σ k) 0) atTop (𝓝 (B 0 0)) := by
    have nQ := qO 0 0 {0} isCompact_singleton (singleton_subset_iff.mpr lHF)
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      hvalue.tendsto_at (mem_singleton 0)
  intro v w
  have hnorm (k : ℕ) : f k 0 v w = inner ℝ v w :=
    ((F k).metric 0).bZM (p k)
      ((he k).contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)))
      (hzero k) (hderiv k) (hL k) v w
  have hvalue := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B 0 0 v)).comp
    (((ContinuousLinearMap.apply ℝ
      (Qa ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto (B 0 0)).comp hconv)
  exact tendsto_nhds_unique hvalue
    (tendsto_const_nhds.congr (fun k => (hnorm (σ k)).symm))
end PoincareMT.bY
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace Poincare.air
private theorem wqu (n : ℕ) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ b + 2 * r < Real.sqrt A ∧
      (n : ℝ) ^ 2 * (C / b ^ 2) ≤ r⁻¹ ^ 2 := by
  let b := Real.sqrt A / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let K := (n : ℝ) ^ 2 * (C / b ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨r, hr, cQ⟩ := exists_between (show (0 : ℝ) <
    min (Real.sqrt A / 4) (1 / (Real.sqrt K + 1)) by positivity)
  have hprod : r * (Real.sqrt K + 1) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < Real.sqrt K + 1)).mp (lt_min_iff.mp cQ).2
  have hroot : Real.sqrt K ≤ r⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith
  refine ⟨b, r, hb, hr, ?_, ?_⟩
  · dsimp [b]
    linarith [(lt_min_iff.mp cQ).1]
  · have aek := pow_le_pow_left₀ (Real.sqrt_nonneg K) hroot 2
    simpa only [Real.sq_sqrt hK] using aek
end Poincare.air
namespace PoincareMT.bY
theorem wqv
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L : ℝ} (hA : 0 < A) (bdI : 0 ≤ C)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∃ B S : ℝ, 0 < B ∧ 0 < S ∧ ∀ᶠ i in atTop,
      let G := F.aCg ((F.connection t₀).aF (q i)) (hQ i) t₀ ht₀
      (∀ s ≤ 0, ∀ x ∈ (G.metric 0).ball (q i) (2 * S),
        (G.connection s).iQ x ≤ B) ∧
      ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 S ∧ Φ.target = (G.metric 0).ball (q i) S ∧ Φ 0 = q i ∧
        (∀ a b, (G.metric 0).c7 (extChartAt (𝓡 n) (q i)).symm
          (extChartAt (𝓡 n) (q i) (q i)) (L₀ a) (L₀ b) = inner ℝ a b) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q i) (Φ w)) L₀.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S,
          (G.metric 0).og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S, (G.metric 0).edist (q i) (Φ w) = ENNReal.ofReal ‖w‖ := by
  obtain ⟨b, r, hb, hr, aby, dDL⟩ :=
    Poincare.air.wqu n hA bdI
  let B := (n : ℝ) ^ 2 * (C / b ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hS, hSr, abp⟩ := F.wp6
    hC hcomplete yZ hK hbound hκ ark hn t₀ ht₀ p q hQ hd
    bdI hb hr hratio avF aby dDL
  let S := RiemannianMetric.bz2 n B r (κ * r ^ n)
  refine ⟨B + 1, S, by positivity, hS, ?_⟩
  have akf := (F.lHC
    t₀ ht₀ p q hQ hratio).eventually_const_lt aby
  have acn := F.wp4 hC hcomplete
    yZ hK hbound t₀ ht₀ p q hQ hd hb hratio avF
  filter_upwards [abp, akf, acn] with i hi hcenter kq
  dsimp only at hi ⊢
  let G := F.aCg ((F.connection t₀).aF (q i)) (hQ i) t₀ ht₀
  constructor
  · intro s hs x hx
    have fTE : b + 2 * S ≤ ((G.metric 0).edist p (q i)).toReal := by
      change b + 2 * r < ((G.metric 0).edist p (q i)).toReal at hcenter
      change S < r at hSr
      linarith
    exact (kq s hs x
      ((G.metric 0).fkD p (q i) fTE x hx).le).trans
        (by change B ≤ B + 1; linarith)
  · obtain ⟨L₀, Φ, hsource, htarget, hzero, horth, hderiv, ow, hdist⟩ := hi
    refine ⟨L₀, Φ, hsource, htarget, hzero, horth, hderiv, ?_, hdist⟩
    intro w hw t ht
    exact ow w ((Metric.ball_subset_ball hSr.le) hw) t
      ((Metric.ball_subset_ball hSr.le) ht)
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY
private theorem lIL
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g h : RiemannianMetric n M)
    (heq : ∀ x (v w : Qh (𝓡 n) x), g.inner x v w = h.inner x v w) :
    g = h := by
  have hi : g.inner = h.inner := by
    funext x
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => heq x v w
  cases g
  cases h
  cases hi
  rfl
theorem wvj
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (F : bY n M (Iic 0)) (c : ℝ) (hc : 0 < c) (Q : ℝ) (hQ : 0 < Q)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (wvk : t₀ - 1 / Q ≤ 0) :
    (F.aCg (c * Q) (mul_pos hc hQ) (t₀ - 1 / Q) wvk).metric 0 =
      ac3 ((F.aCg Q hQ t₀ ht₀).metric (-1)) c hc := by
  apply lIL
  intro x v w
  simp only [cm0, zero_div, add_zero, a0l]
  have ht : t₀ - 1 / Q = t₀ + (-1) / Q := by ring
  rw [ht]
  ring
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
theorem wvO
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qk M] [NoncompactSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    [Qm M] [Qv M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ}
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0)
    (a : ℝ) (ha : a ≤ 0) (q : M) {r A : ℝ} (hr : 0 < r)
    (hscalar : ∀ x ∈ ((F.aCg Q hQ t₀ ht₀).metric a).ball q r,
      ((F.aCg Q hQ t₀ ht₀).connection a).aF x ≤ A)
    (jg : (n : ℝ) ^ 2 * A ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ n) ≤
      ((F.aCg Q hQ t₀ ht₀).metric a).e6
        (((F.aCg Q hQ t₀ ht₀).metric a).ball q r) := by
  let G := F.aCg Q hQ t₀ ht₀
  have htime : t₀ + a / Q ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ha hQ.le)).trans ht₀
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hball : (G.metric a).ball q r =
      (F.metric (t₀ + a / Q)).ball q (r / Real.sqrt Q) := by
    rw [cm0, cJj]
  have bFM : ∀ x ∈ (F.metric (t₀ + a / Q)).ball q (r / Real.sqrt Q),
      (F.connection (t₀ + a / Q)).aF x ≤ Q * A := by
    intro x hx
    have hh := hscalar x (hball.symm ▸ hx)
    rw [dTw] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hQ.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul] using hmul
  have bvy : (n : ℝ) ^ 2 * (Q * A) ≤ (r / Real.sqrt Q)⁻¹ ^ 2 := by
    calc
      _ = Q * ((n : ℝ) ^ 2 * A) := by ring
      _ ≤ Q * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left jg hQ.le
      _ = _ := by rw [inv_div, div_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv, inv_pow]
  have z9 := F.piJ
    hC hcomplete yZ hK hbound ark htime q (div_pos hr hsq) bFM bvy
  rw [cm0, djz, cJj]
  simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have hh := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt Q) ^ n)) z9
  have hid : ENNReal.ofReal (Real.sqrt Q) ^ n *
      ENNReal.ofReal (κ * (r / Real.sqrt Q) ^ n) = ENNReal.ofReal (κ * r ^ n) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) n)]
    congr 1
    calc
      Real.sqrt Q ^ n * (κ * (r / Real.sqrt Q) ^ n) =
          κ * (Real.sqrt Q * (r / Real.sqrt Q)) ^ n := by rw [mul_pow]; ring
      _ = κ * r ^ n := by rw [mul_div_cancel₀ _ hsq.ne']
  rwa [hid] at hh
end PoincareMT.bY
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace Poincare.air
theorem wpJ
    {X : Type*} [MetricSpace X] [ProperSpace X] [NoncompactSpace X]
    (p : X) (R : X → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hfinite : ¬ ∀ L A : ℝ, ∃ x : X, L < dist p x ∧ A < R x * dist p x ^ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ q : ℕ → X,
      Tendsto (fun i => dist p (q i)) atTop atTop ∧
      Tendsto (fun i => R (q i) * dist p (q i) ^ 2) atTop (𝓝 A) ∧
      ∀ C : ℝ, A < C → ∃ L : ℝ, 0 < L ∧
        ∀ x : X, L ≤ dist p x → R x * dist p x ^ 2 ≤ C := by
  classical
  let f := fun x => R x * dist p x ^ 2
  have hnonneg : ∀ᶠ x in cocompact X, 0 ≤ f x :=
    Eventually.of_forall (fun x => mul_nonneg (hR x) (sq_nonneg _))
  have jG := isBoundedUnder_of_eventually_ge hnonneg
  have j4 : (cocompact X).IsBoundedUnder (· ≤ ·) f := by
    push Not at hfinite
    obtain ⟨L, C, hC⟩ := hfinite
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [(tendsto_dist_left_cocompact_atTop p).eventually_gt_atTop L] with x hx
    exact hC x hx
  let : IsCountablyGenerated (cocompact X) := by
    rw [← comap_dist_left_atTop_eq_cocompact p]
    infer_instance
  obtain ⟨q, wpK, wpL⟩ := exists_seq_tendsto_limsup
    (f := cocompact X) (u := f) jG.isCobounded_le j4
  refine ⟨limsup f (cocompact X),
    le_limsup_of_frequently_le hnonneg.frequently j4, q,
    (tendsto_dist_left_cocompact_atTop p).comp wpL, wpK, ?_⟩
  intro C hC
  have ae3 := eventually_lt_of_limsup_lt hC j4
  rw [← comap_dist_left_atTop_eq_cocompact p, eventually_comap] at ae3
  obtain ⟨L, hL⟩ := eventually_atTop.mp ae3
  refine ⟨max L 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hL (dist p x) (by linarith [le_max_left L 0]) x rfl).le
end Poincare.air
namespace PoincareMT.bY
universe u
theorem wpM
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qk M] [NoncompactSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p)
    (t : ℝ) (ht : t ≤ 0) (p : M)
    (hfinite : ¬ ∀ L A : ℝ, ∃ x : M,
      L < ((F.metric t).edist p x).toReal ∧
      A < (F.connection t).aF x * ((F.metric t).edist p x).toReal ^ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ q : ℕ → M,
      (∀ i, 0 < (F.connection t).aF (q i)) ∧
      Tendsto (fun i => ((F.metric t).edist p (q i)).toReal) atTop atTop ∧
      Tendsto (fun i => (F.connection t).aF (q i) *
        ((F.metric t).edist p (q i)).toReal ^ 2) atTop (𝓝 A) ∧
      ∀ C : ℝ, A < C → ∃ L : ℝ, 0 < L ∧ ∀ x : M,
        L ≤ ((F.metric t).edist p x).toReal →
        (F.connection t).aF x * ((F.metric t).edist p x).toReal ^ 2 ≤ C := by
  let := (F.metric t).toMetricSpace
  let : ProperSpace M := (F.metric t).a0j (hcomplete t ht)
  have hpos := F.jL2 hC hcomplete yZ hK hbound aBm
  obtain ⟨A, hA, q, hd, hratio, htail⟩ :=
    Poincare.air.wpJ p
      (F.connection t).aF (fun x => (hpos t ht x).le) hfinite
  exact ⟨A, hA, q, fun i => hpos t ht (q i), hd, hratio, htail⟩
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem lHy
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qk M] [NoncompactSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ≤ 0, ∀ x : M,
      b ≤ (((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).edist p x).toReal →
      ((F.aCg (Q i) (hQ i) t₀ ht₀).connection s).iQ x < ε := by
  let C : ℝ := ε * b ^ 2 / ((n : ℝ) ^ 2 + 1)
  have hCpos : 0 < C := by dsimp [C]; positivity
  obtain ⟨L, avF⟩ := hzero C hCpos
  have cQ : Tendsto (fun i => Real.sqrt (Q i) * L) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hQzero).mul_const L
  have hconstant : (n : ℝ) ^ 2 * (C / b ^ 2) < ε := by
    have hdenom : 0 < (n : ℝ) ^ 2 + 1 := by positivity
    have hid : (n : ℝ) ^ 2 * (C / b ^ 2) =
        (n : ℝ) ^ 2 * ε / ((n : ℝ) ^ 2 + 1) := by
      dsimp [C]
      field_simp
    rw [hid]
    apply (div_lt_iff₀ hdenom).mpr
    nlinarith
  filter_upwards [cQ.eventually_lt_const hb] with i hi
  intro s hs x hx
  exact (F.ioU hC hcomplete
    yZ hK hbound (Q i) (hQ i) t₀ ht₀ p hb avF hi.le s hs x hx).trans_lt hconstant
end PoincareMT.bY
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY
theorem wx4
    {M : Type} [Qb M] [T3Space M] [Qk M]
    [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
    {J : Set ℝ} (hC : ai0.{u}) (F : bY 2 M J)
    (t : ℝ) (hcomplete : mC (F.metric t))
    (yZ : ∀ x, (F.connection t).aaO x)
    (γ : ℝ → M)
    (hγ : ∀ s r : ℝ, (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r|) :
    (∀ x, (F.connection t).aF x = 0) ∧
      ∀ x, (F.connection t).iQ x = 0 := by
  let : Qc (Qa ℝ (Fin 2)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qd (𝓡 2) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 2) M
  let : Qk (ULift.{u} M) :=
    (Homeomorph.ulift.connectedSpace_iff).mpr inferInstance
  let H : bY 2 (ULift.{u} M) J := F.ulift
  have hD := hC.acO 2 (ULift.{u} M) (H.metric t) (H.connection t)
  have m5 : (H.connection t).bKS := by
    intro x v
    exact ((H.connection t).aH9 hD x
      ((F.cAl t x).mpr (yZ x.down)) v).1
  have hflat := (H.metric t).wxI
    (H.connection t) hD ((F.daL t).mpr hcomplete) m5
    (fun s => ULift.up.{u} (γ s)) (fun s r => by
      simpa only [H, F.cHT] using hγ s r)
  constructor
  · intro x
    simpa only [H, F.bWR] using hflat.1 (ULift.up.{u} x)
  · intro x
    simpa only [H, F.b0V] using hflat.2.2 (ULift.up.{u} x)
theorem wxf
    {M : Type} [Qb M] [T3Space M] [Qk M]
    [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
    {J : Set ℝ} (hC : ai0.{u}) (F : bY 2 M J)
    (t : ℝ) (hcomplete : mC (F.metric t))
    (yZ : ∀ x, (F.connection t).aaO x)
    (aBm : ∃ p, 0 < (F.connection t).aF p) (γ : ℝ → M) :
    ¬ ∀ s r : ℝ, (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r| := by
  intro hγ
  obtain ⟨p, hp⟩ := aBm
  have hz := (F.wx4
    hC t hcomplete yZ γ hγ).1 p
  exact (ne_of_gt hp) hz
end PoincareMT.bY
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
noncomputable def jLT
    {n : ℕ} (C : ℕ → d5.{0} n) (J : ℕ → Set ℝ)
    (F : ∀ k, bY n (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (a δ : ℝ) (ha : a < 0)
    (hJ : ∀ k, Icc a 0 ⊆ interior (J k)) : auw n (a + δ) δ where
  carrier := C
  flow k :=
    { base := p k
      flow := (F k).translate (-δ)
        (by
          rintro _ ⟨t, ht, rfl⟩
          exact interior_subset (hJ k ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        ordConnected_Ioo (by
          refine ⟨a / 2 + δ, ⟨by linarith, by linarith⟩,
            a / 4 + δ, ⟨by linarith, by linarith⟩, ?_⟩
          linarith)
      e6 := (C k).cg9 ((F k).metric (-δ))
      dDG := fun _ _ => (1, 0)
      eSJ := fun _ _ => rfl
      dpn := fun _ _ => rfl }
@[simp] theorem ae6W
    {n : ℕ} (C : ℕ → d5.{0} n) (J : ℕ → Set ℝ)
    (F : ∀ k, bY n (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (a δ : ℝ) (ha : a < 0)
    (hJ : ∀ k, Icc a 0 ⊆ interior (J k)) (k : ℕ) (t : ℝ) :
    ((jLT C J F p a δ ha hJ).flow k).flow.metric t =
      (F k).metric (t - δ) := rfl
@[simp] theorem ae6X
    {n : ℕ} (C : ℕ → d5.{0} n) (J : ℕ → Set ℝ)
    (F : ∀ k, bY n (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (a δ : ℝ) (ha : a < 0)
    (hJ : ∀ k, Icc a 0 ⊆ interior (J k)) (k : ℕ) (t : ℝ) :
    ((jLT C J F p a δ ha hJ).flow k).flow.connection t =
      (F k).connection (t - δ) := rfl
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
private theorem zgF
    {n : ℕ} {M : Type u} {N : Type v}
    [Qb M] [Qb N]
    [Qc (Qa ℝ (Fin n)) M]
    [Qc (Qa ℝ (Fin n)) N]
    [Qd (𝓡 n) ∞ M] [Qd (𝓡 n) ∞ N]
    {J : Set ℝ} (F : bY n N J) (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (t : ℝ)
    (aeV : aC7
      ((F.a5z e).metric t) ((F.a5z e).connection t)) :
    aC7 (F.metric t) (F.connection t) := by
  obtain ⟨k, hk, hr⟩ := aeV
  refine ⟨k, hk, fun x u v hu hv huv => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  let T := e.mfderivToContinuousLinearEquiv (by simp) y
  have hT (a : Qh (𝓡 n) (e y)) :
      mfderiv (𝓡 n) (𝓡 n) e y (T.symm a) = a := T.apply_symm_apply a
  have hnorm (a b : Qh (𝓡 n) (e y)) :
      ((F.a5z e).metric t).inner y (T.symm a) (T.symm b) =
        (F.metric t).inner (e y) a b := by
    rw [F.eOe, hT, hT]
  have kq := ((F.a5z e).connection t).bdj
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun z _ a b => F.eOe e t z a b) (mem_univ y)
    (T.symm u) (T.symm v) (T.symm u) (T.symm v)
  simp only [hT] at kq
  have hr' := hr y (T.symm u) (T.symm v)
    ((hnorm u u).trans hu) ((hnorm v v).trans hv) ((hnorm u v).trans huv)
  change (F.connection t).oH (e y) u v = k
  simpa only [aO.oH, hnorm, kq] using hr'
namespace awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  cbE ezf
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qm M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {S : afq K}
theorem jK2
    (hC : kD.{u}) (L : awI S)
    [CompactSpace L.convergence.limit.carrier.carrier] (t : ℝ) (ht : t < 0) :
    aC7 (L.convergence.limit.flow.metric t)
      (L.convergence.limit.flow.connection t) := by
  let : Qk L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let : CompactSpace (ULift.{u} L.convergence.limit.carrier.carrier) :=
    Homeomorph.ulift.symm.compactSpace
  let F := L.convergence.limit.flow
  let H : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  let A := L.mmU hC t ht
    (L.convergence.limit.qiV hC t ht)
  have aeV := A.jK2 hC
  let E : bDC A.metric (H.metric t) |t| :=
    { map := Diffeomorph.refl (𝓡 3) _ ∞
      inner_eq := by
        intro x a b
        simp only [Diffeomorph.coe_refl, mfderiv_id]
        change (H.metric t).inner x a b =
          |t| * (ac3 (H.metric t) |t|⁻¹ (inv_pos.mpr (abs_pos.mpr ht.ne))).inner x a b
        rw [a0l, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr ht.ne).ne', one_mul] }
  have hH := E.qiX (abs_pos.mpr ht.ne)
    A.connection (H.connection t) aeV
  exact zgF F
    (Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier) t hH
theorem zgG
    (hC : kD.{u}) (L : awI S)
    [CompactSpace L.convergence.limit.carrier.carrier] :
    fSi S L :=
  L.zgB hC
    (L.jK2 hC)
end awI
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qm M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {S : afq K}
theorem zhi
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) (s : ℝ) (hs : s ∈ Icc a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc a b,
      ∀ x : L.convergence.limit.carrier.carrier,
        (L.convergence.limit.flow.metric s).cV x
          ((L.convergence.limit.flow.connection t).gradient
            (fun y => L.potential (y, t)) x) ≤
          A * (1 + ((L.convergence.limit.flow.metric s).edist
            L.convergence.limit.base x).toReal) := by
  let : Qk L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let F := L.convergence.limit.flow
  let p := L.convergence.limit.base
  obtain ⟨C, hC0, agQ⟩ := L.zhe hC hbound a b hb
  obtain ⟨G, hG, hbase⟩ := L.zhg p a b hb
  obtain ⟨B, hB, acM⟩ := L.zhh hC hbound a b hb
  let A₀ := B * (G + 1)
  let A₁ := B * (4 * C * B)
  have hA₀ : 0 ≤ A₀ := mul_nonneg hB.le (by linarith)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  refine ⟨A₀ + A₁ + 1, by positivity, ?_⟩
  intro t ht x
  have ht0 : t < 0 := ht.2.trans_lt hb
  have hgrowth := (F.connection t).sHR
    (L.convergence.limit.complete t ht0) (L.f2j t ht0)
    hC0 (agQ t ht) p x
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] at hgrowth
  have hdist : (F.metric t).edist p x ≤ ENNReal.ofReal B * (F.metric s).edist p x := by
    simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using
      (F.metric s).d36 (F.metric t)
        (F := id) contMDiff_id hB (fun y v => by
          simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using
            acM t ht s hs y v) p x
  have hG7 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((F.metric s).edist_ne_top p x)) hdist
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB.le] at hG7
  have b9Z : (F.metric t).cV x
      ((F.connection t).gradient (fun y => L.potential (y, t)) x) ≤
      G + 1 + 4 * C * (B * ((F.metric s).edist p x).toReal) := by
    apply hgrowth.trans
    exact add_le_add (add_le_add (hbase t ht) le_rfl)
      (mul_le_mul_of_nonneg_left hG7 (by positivity))
  have href := (acM s hs t ht x _).trans
    (mul_le_mul_of_nonneg_left b9Z hB.le)
  change (F.metric s).cV x
    ((F.connection t).gradient (fun y => L.potential (y, t)) x) ≤
      (A₀ + A₁ + 1) * (1 + ((F.metric s).edist p x).toReal)
  calc
    _ ≤ A₀ + A₁ * ((F.metric s).edist p x).toReal := by
      exact href.trans_eq (by dsimp [A₀, A₁]; ring)
    _ ≤ _ := by
      nlinarith [ENNReal.toReal_nonneg (a := (F.metric s).edist p x),
        mul_nonneg hA₀ (ENNReal.toReal_nonneg (a := (F.metric s).edist p x))]
theorem zhc
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) (s : ℝ) (hs : s ∈ Icc a b) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc a b,
      ∀ x : L.convergence.limit.carrier.carrier,
        (L.convergence.limit.flow.metric s).cV x
          (-((L.convergence.limit.flow.connection t).gradient
            (fun y => L.potential (y, t)) x)) ≤
          A * (1 + ((L.convergence.limit.flow.metric s).edist
            L.convergence.limit.base x).toReal) := by
  obtain ⟨A, hA, mgp⟩ := L.zhi
    hC hbound a b hb s hs
  refine ⟨A, hA, fun t ht x => ?_⟩
  simpa only [RiemannianMetric.cV, map_neg, neg_apply, neg_neg] using mgp t ht x
end PoincareMT.awI
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
open Splitting RiemannianMetric
theorem zgN
    {M : Type u} [Qb M] [T3Space M] [Qk M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (aBm : ∃ p, (F.connection 0).iQ p ≠ 0)
    (hcomplete : mC (F.metric 0))
    (f : M → ℝ) (hf : Qn (𝓡 3) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ y, ∀ v w, (F.connection 0).e4 y v w +
      (F.connection 0).k8 f y v w = (1 / 2 : ℝ) * (F.metric 0).inner y v w)
    (x : M) (v w : Qh (𝓡 3) x)
    (hv : (F.metric 0).inner x v v = 1)
    (hw : (F.metric 0).inner x w w = 1)
    (hvw : (F.metric 0).inner x v w = 0)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    ∀ y, (F.connection 0).aF y = 1 := by
  obtain ⟨hc, hcard, ad5⟩ := gM3 hC F
    yZ aBm hcomplete f hf adR x v w hv hw hvw hzero
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  let := cuA (F.connection 0) hc
  let L := bDb F hc
  let r := bYc (F.connection 0) f
  obtain ⟨hc0, hr, hu, hz, _⟩ := ad5
  intro y
  have hne : (am7 (F.connection 0) ⁻¹' {y}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by
      change Nat.card (am7 (F.connection 0) ⁻¹' {y}) ≠ 0
      rw [hcard y]
      norm_num)
  obtain ⟨p, hp⟩ := hne
  change am7 (F.connection 0) p = y at hp
  let C := Poincare.atD (Qa ℝ (Fin 3)) p
  let H := L.baq p
  let projection : C → M := fun q => am7 (F.connection 0) q.1
  obtain ⟨hconn, hcC, hrC, huC, hzC⟩ :=
    j35 (L.connection 0) hr hu hz hc0 p
  let : Qk C := hconn
  have hsurj := ivd
    (F.connection 0) hc hcard p
  have hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ projection :=
    fj5 (F.connection 0) hc p
  have d7 (q : C) (a b : Qh (𝓡 3) q) :
      (H.metric 0).inner q a b = (F.metric 0).inner (projection q)
        (mfderiv (𝓡 3) (𝓡 3) projection q a)
        (mfderiv (𝓡 3) (𝓡 3) projection q b) := by
    change _ = (F.metric 0).inner (projection q)
      (mfderiv (𝓡 3) (𝓡 3)
        (am7 (F.connection 0) ∘ Subtype.val) q a)
      (mfderiv (𝓡 3) (𝓡 3)
        (am7 (F.connection 0) ∘ Subtype.val) q b)
    rw [mfderiv_comp q
      ((bAQ
        (F.connection 0) hc).mdifferentiable (by simp) q.1)
      ((Poincare.auM (𝓡 3) C).mdifferentiable (by simp) q)]
    rfl
  have hφ : Qn (𝓡 3) 𝓘(ℝ, ℝ) 2 (f ∘ projection) :=
    hf.comp (hπ.contMDiff.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
  have zh4 (q : C) (a b : Qh (𝓡 3) q) :
      (H.connection 0).e4 q a b +
        (H.connection 0).k8 (f ∘ projection) q a b =
          (1 / 2 : ℝ) * (H.metric 0).inner q a b := by
    rw [(H.connection 0).bgB (F.connection 0)
      isOpen_univ hπ.contMDiff.contMDiffOn (fun q _ => d7 q) (mem_univ q),
      (H.connection 0).gMU (F.connection 0)
        (hπ.contMDiff q)
        (Eventually.of_forall fun z => ⟨hπ.mfderivToContinuousLinearEquiv (by simp) z, rfl⟩)
        (Eventually.of_forall d7) (hf (projection q)), d7]
    exact adR (projection q) _ _
  have zh5 (q : C) : (H.connection 0).aaO q :=
    (L.er4 p 0 q).mpr
      ((lDO F hc 0 q.1).mpr
        (yZ 0 le_rfl _))
  have hnC : ∃ q : C, (H.connection 0).iQ q ≠ 0 := by
    obtain ⟨z, hz⟩ := aBm
    obtain ⟨q, hq⟩ := hsurj z
    change am7 (F.connection 0) q.1 = z at hq
    refine ⟨q, ?_⟩
    rw [L.ffA p 0 q,
      qi9, hq]
    exact hz
  let q : C := ⟨p, mem_connectedComponent⟩
  have hs := zh6
    (H.connection 0) hcC hrC huC hzC hφ (by norm_num : (0 : ℝ) < 1 / 2)
    zh4 zh5 hnC q
  rw [L.c0u p 0 q,
    mm0] at hs
  change (F.connection 0).aF
    (am7 (F.connection 0) p) = 2 * (1 / 2) at hs
  simpa only [hp, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0)] using hs
end PoincareMT.bY
end
end
