/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Logic.Relation
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Clopen
import Mathlib.Topology.Perfect
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Data.Finset.Max
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import PoincareCore.Part087
import PoincareCore.Part086
import PoincareCore.Part088
import PoincareCore.Part085
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => ContDiff
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => AffineIndependent
local notation:max "Qj" => Diffeomorph
local notation:max "Qk" => IsCompact
local notation:max "Ql" => Continuous
local notation:max "Qm" => PreAbstractSimplicialComplex
local notation:max "Qn" => InnerProductSpace
local notation:max "Qo" => AddCircle
local notation:max "Qp" => ChartedSpace
local notation:max "Qq" => LinearIndependent
local notation:max "Qr" => AbstractSimplicialComplex
local notation:max "Qs" => ContinuousOn
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
private theorem adm0 {n : ℕ} (i : Fin (n + 1)) :
    i.castSucc.succ ≠ (0 : Fin (n + 3)) ∧
      i.castSucc.succ ≠ Fin.last (n + 2) ∧
      i.castSucc.succ.succAbove i.castSucc = (finRotate (n + 3)).symm i.castSucc.succ ∧
      i.castSucc.succ.succAbove i.succ = finRotate (n + 3) i.castSucc.succ := by
  have hleft : i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_pos (by omega)]
    rfl
  have hright : i.castSucc.succ.succAbove i.succ = i.succ.succ := by
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_neg (by omega)]
    rfl
  refine ⟨Fin.succ_ne_zero _, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
    omega
  · rw [hleft]
    apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact finRotate_of_lt i.castSucc.isLt
  · have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [hright, hmid]
    exact (finRotate_of_lt i.succ.isLt).symm
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem kx0 {n : ℕ}
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (i : Fin (n + 1)) (H : ℝ → Polygon E (n + 3))
    (Q : ℝ × ℝ → Polygon E (n + 2)) (w : ℝ → ℝ)
    {K U : Set ℝ} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (cFw : ∀ j, Qf ℝ ∞ (fun t => H t j))
    (cNi : ∀ t, aq8 (H t) ∧ H t 0 = A ∧
      H t (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (H t j) ∧ X (H t j) < X B)
    (adm1 : ∀ j, Qf ℝ ∞ (fun z : ℝ × ℝ => Q z j))
    (adm2 : ∀ s t, aq8 (Q (s, t)) ∧ Q (s, t) 0 = A ∧
      Q (s, t) (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (Q (s, t) j) ∧ X (Q (s, t) j) < X B)
    (nsf : Qf ℝ ∞ w) (hw : ∀ t, w t ∈ Ioo (0 : ℝ) 1)
    (adm3 : ∀ s t, s ≤ 0 → Q (s, t) = Q (0, t))
    (adm4 : ∀ s t, 1 ≤ s → Q (s, t) = Q (1, t))
    (adm5 : ∀ s t, t ∉ K → Q (s, t) = Q (0, t))
    (adm6 : ∀ t ∈ U, Q (0, t) = bKw (H t) i.castSucc.succ)
    (adm7 : ∀ t ∈ U, H t i.castSucc.succ =
      AffineMap.lineMap (H t (i.castSucc.succ.succAbove i.castSucc))
        (H t (i.castSucc.succ.succAbove i.succ)) (w t)) :
    ∃ R : ℝ × ℝ → Polygon E (n + 3),
      (∀ s t, t ∈ U → R (s, t) = bZh (Q (s, t)) i (w t)) ∧
      (∀ s t, t ∉ U → R (s, t) = H t) ∧
      (∀ j, Qf ℝ ∞ (fun z : ℝ × ℝ => R z j)) ∧
      (∀ s t, aq8 (R (s, t)) ∧ R (s, t) 0 = A ∧
        R (s, t) (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
          X A < X (R (s, t) j) ∧ X (R (s, t) j) < X B) ∧
      (∀ s t, s ≤ 0 → R (s, t) = H t) ∧
      (∀ s t, 1 ≤ s → R (s, t) = R (1, t)) ∧
      (∀ s t, t ∉ K → R (s, t) = H t) ∧
      (∀ t, t ∉ K → ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∀ s u, u ∈ V → R (s, u) = H u) ∧
      ∀ s t, t ∈ U →
        let k := i.castSucc.succ
        bKw (R (s, t)) k = Q (s, t) ∧
          aul (R (s, t)) = aul (Q (s, t)) ∧
          (∀ j : Fin (n + 2), R (s, t) (k.succAbove j) = Q (s, t) j) ∧
          R (s, t) k ∈ segment ℝ (R (s, t) ((finRotate (n + 3)).symm k))
            (R (s, t) (finRotate (n + 3) k)) ∧ bde (R (s, t)) k := by
  classical
  let R : ℝ × ℝ → Polygon E (n + 3) := fun z =>
    if z.2 ∈ U then bZh (Q z) i (w z.2) else H z.2
  have hin (s t : ℝ) (ht : t ∈ U) :
      R (s, t) = bZh (Q (s, t)) i (w t) := if_pos ht
  have hout (s t : ℝ) (ht : t ∉ U) : R (s, t) = H t := if_neg ht
  have hbase (t : ℝ) (ht : t ∈ U) :
      bZh (Q (0, t)) i (w t) = H t := by
    rw [adm6 t ht]
    exact rUR (H t) i (w t) (adm7 t ht)
  have hfix (s t : ℝ) (ht : t ∉ K) : R (s, t) = H t := by
    by_cases hu : t ∈ U
    · rw [hin s t hu, adm5 s t ht, hbase t hu]
    · exact hout s t hu
  have hsmooth (j : Fin (n + 3)) : Qf ℝ ∞ (fun z : ℝ × ℝ => R z j) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases ht : z.2 ∈ U
    · apply (adm8 i j adm1
        (nsf.comp contDiff_snd)).contDiffAt.congr_of_eventuallyEq
      have hn : (Prod.snd ⁻¹' U : Set (ℝ × ℝ)) ∈ 𝓝 z :=
        (hU.preimage continuous_snd).mem_nhds ht
      filter_upwards [hn] with y hy
      exact congrArg (fun p : Polygon E (n + 3) => p j) (hin y.1 y.2 hy)
    · apply ((cFw j).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq
      have htn : z.2 ∉ K := fun h => ht (hKU h)
      have hn : (Prod.snd ⁻¹' Kᶜ : Set (ℝ × ℝ)) ∈ 𝓝 z :=
        (hK.isOpen_compl.preimage continuous_snd).mem_nhds htn
      filter_upwards [hn] with y hy
      exact congrArg (fun p : Polygon E (n + 3) => p j) (hfix y.1 y.2 hy)
  have adX (s t : ℝ) : aq8 (R (s, t)) ∧ R (s, t) 0 = A ∧
      R (s, t) (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (R (s, t) j) ∧ X (R (s, t) j) < X B := by
    by_cases ht : t ∈ U
    · rw [hin s t ht]
      obtain ⟨hq, hq0, hql, hqX⟩ := adm2 s t
      obtain ⟨_, _, h0, hl, _⟩ := d1a (Q (s, t)) i (w t)
      refine ⟨hq.adm9 i (w t) (hw t),
        h0.trans hq0, hl.trans hql, ?_⟩
      intro j hj0 hjl
      have hab : X (Q (s, t) 0) < X (Q (s, t) (Fin.last (n + 1))) := by
        rwa [hq0, hql]
      have hbounds : ∀ l, l ≠ 0 → l ≠ Fin.last (n + 1) →
          X (Q (s, t) 0) < X (Q (s, t) l) ∧
            X (Q (s, t) l) < X (Q (s, t) (Fin.last (n + 1))) := by
        simpa only [hq0, hql] using hqX
      have hx := adna (Q (s, t)) i (w t) (hw t)
        X hab hbounds j hj0 hjl
      simpa only [h0, hl, hq0, hql] using hx
    · rw [hout s t ht]
      exact cNi t
  refine ⟨R, hin, hout, hsmooth, adX, ?_, ?_, hfix, ?_, ?_⟩
  · intro s t hs
    by_cases ht : t ∈ U
    · rw [hin s t ht, adm3 s t hs, hbase t ht]
    · exact hout s t ht
  · intro s t hs
    by_cases ht : t ∈ U
    · rw [hin s t ht, hin 1 t ht, adm4 s t hs]
    · rw [hout s t ht, hout 1 t ht]
  · intro t ht
    exact ⟨Kᶜ, hK.isOpen_compl, ht, fun s u hu => hfix s u hu⟩
  · intro s t ht
    dsimp only
    rw [hin s t ht]
    obtain ⟨hk0, hkl, hpred, hsucc⟩ := adm0 i
    obtain ⟨aap, hret, _, _, ftz⟩ := d1a (Q (s, t)) i (w t)
    have rUS : w t ∈ Icc (0 : ℝ) 1 := ⟨(hw t).1.le, (hw t).2.le⟩
    have aQu : bZh (Q (s, t)) i (w t) i.castSucc.succ ∈
        segment ℝ
          (bZh (Q (s, t)) i (w t)
            ((finRotate (n + 3)).symm i.castSucc.succ))
          (bZh (Q (s, t)) i (w t)
            (finRotate (n + 3) i.castSucc.succ)) := by
      rw [← hpred, ← hsucc, hret, hret, aap]
      exact lineMap_mem_segment ℝ _ _ rUS
    exact ⟨ftz, adnb (Q (s, t)) i (w t) rUS,
      hret, aQu, rUT _ _ hk0 hkl aQu⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
private theorem adnl {n : ℕ} (i : Fin (n + 1)) :
    i.castSucc.succ ≠ (0 : Fin (n + 3)) ∧
      i.castSucc.succ ≠ Fin.last (n + 2) ∧
      i.castSucc.succ.succAbove i.castSucc = i.castSucc.castSucc ∧
      i.castSucc.succ.succAbove i.succ = i.succ.succ ∧
      (finRotate (n + 3)).symm i.castSucc.succ = i.castSucc.castSucc ∧
      finRotate (n + 3) i.castSucc.succ = i.succ.succ := by
  have hk0 : i.castSucc.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero _
  have hkl : i.castSucc.succ ≠ Fin.last (n + 2) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
    omega
  refine ⟨hk0, hkl, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_pos (by omega)]
    rfl
  · apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    rw [if_neg (by omega)]
    rfl
  · apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact (show finRotate (n + 3) i.castSucc.castSucc = i.castSucc.succ from
      finRotate_of_lt i.castSucc.isLt).symm
  · have hmid : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [hmid]
    exact finRotate_of_lt i.succ.isLt
variable {E : Type*} [Qa E] [Qc ℝ E]
private theorem adnm {n : ℕ} {p : Polygon E (n + 2)}
    (hp : aq8 p) (k : Fin (n + 2))
    (had : bde p k) {t : ℝ} (ht : t ∈ Icc 0 1) :
    bde (bry p k t) k := by
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ :=
    b8o k had.1 had.2.1
  have hpk : (finRotate (n + 2)).symm k ≠ k := by
    rw [← hap, ← hak]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hsk : finRotate (n + 2) k ≠ k := by
    rw [← hbs, ← hbk]
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  let q := bry p k t
  have btg (j : Fin (n + 2)) (hj : j ≠ k) : q j = p j :=
    deU _ _ _ hj
  have hqp := btg _ hpk
  have hqs := btg _ hsk
  have hT : aBo q k ⊆ aBo p k := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x (hx | hx | hx)
    · rw [hx]
      change bry p k t k ∈ aBo p k
      rw [bry, eYJ]
      exact j6U (p k) (p ((finRotate (n + 2)).symm k))
        (p (finRotate (n + 2) k)) ht
    · rw [hx, hqp]
      exact subset_convexHull ℝ _ (by simp)
    · rw [hx, hqs]
      exact subset_convexHull ℝ _ (by simp)
  refine ⟨had.1, had.2.1, subset_antisymm ?_
    (e6A q k had.1 had.2.1)⟩
  change aBo q k ∩ aul q ⊆
    segment ℝ (q k) (q ((finRotate (n + 2)).symm k)) ∪
      segment ℝ (q k) (q (finRotate (n + 2) k))
  rintro x ⟨hxT, hxB⟩
  obtain ⟨e, he⟩ := mem_iUnion.mp hxB
  have alH : finRotate (n + 2) e.castSucc = e.succ := finRotate_of_lt e.isLt
  rw [aCK] at he
  by_cases he0 : e.castSucc = k
  · have he1 : e.succ = finRotate (n + 2) k := by
      rw [← he0, alH]
    rw [he0, he1] at he
    exact Or.inr he
  · by_cases he1 : e.succ = k
    · have adnn : e.castSucc = (finRotate (n + 2)).symm k := by
        apply (finRotate (n + 2)).injective
        rw [alH, Equiv.apply_symm_apply, he1]
      rw [adnn, he1, segment_symm] at he
      exact Or.inl he
    · have dnG : x ∈ p.edgeSet ℝ e.castSucc := by
        rw [aCK]
        rwa [btg _ he0, btg _ he1] at he
      have hx := (hp.ee0 k had e he0 he1
        ⟨hT hxT, dnG⟩).1
      rcases hx with hx | hx
      · exact Or.inl (by rw [hx, hqp]; exact right_mem_segment ℝ _ _)
      · exact Or.inr (by rw [hx, hqs]; exact right_mem_segment ℝ _ _)
theorem rUD {n : ℕ}
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (p : ℝ → Polygon E (n + 3)) (i : Fin (n + 1))
    (diN : ∀ j, Qf ℝ ∞ (fun t => p t j))
    (cXu : ∀ t, aq8 (p t) ∧ p t 0 = A ∧
      p t (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (p t j) ∧ X (p t j) < X B)
    {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (adno : ∀ t ∈ Ioo (a - 2 * d) (b + 2 * d),
      bde (p t) i.castSucc.succ) :
    ∃ χ θ : ℝ → ℝ,
      Qf ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t ∈ Icc (a - d) (b + d), χ t = 1) ∧
      (∀ t, t ≤ a - 2 * d ∨ b + 2 * d ≤ t → χ t = 0) ∧
      Qf ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc (a - d) (b + d)) ∧
      (∀ t ∈ Icc a b, θ t = t) ∧
      let k := i.castSucc.succ
      let P : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        bry (p z.2) k (Real.smoothTransition z.1 * χ z.2)
      let H := fun t => P (1, t)
      let q := fun t => bKw (H (θ t)) k
      (∀ j, Qf ℝ ∞ (fun z : ℝ × ℝ => P z j)) ∧
      (∀ s t, aq8 (P (s, t)) ∧ P (s, t) 0 = A ∧
        P (s, t) (Fin.last (n + 2)) = B ∧
        ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
          X A < X (P (s, t) j) ∧ X (P (s, t) j) < X B) ∧
      (∀ s t, s ≤ 0 ∨ t ≤ a - 2 * d ∨ b + 2 * d ≤ t → P (s, t) = p t) ∧
      (∀ s t, 1 ≤ s → P (s, t) = H t) ∧
      (∀ s t j, j ≠ k → P (s, t) j = p t j) ∧
      (∀ s t, bde (p t) k → bde (P (s, t)) k) ∧
      (∀ t ∈ Icc (a - d) (b + d),
        H t k = midpoint ℝ (H t ((finRotate (n + 3)).symm k))
          (H t (finRotate (n + 3) k))) ∧
      (∀ j, Qf ℝ ∞ (fun t => q t j)) ∧
      (∀ t, aq8 (q t) ∧ q t 0 = A ∧
        q t (Fin.last (n + 1)) = B ∧
        ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) → X A < X (q t j) ∧ X (q t j) < X B) ∧
      ∀ t, aul (q t) = aul (H (θ t)) ∧
        bZh (q t) i (1 / 2) = H (θ t) := by
  obtain ⟨χ, hχ, c7Y, awy, bsI⟩ :=
    fqN (a - d) (b + d) hd
  obtain ⟨θ, hθ, b7l, cDc⟩ := i66 hab hd
  have hzero (t : ℝ) (ht : t ≤ a - 2 * d ∨ b + 2 * d ≤ t) : χ t = 0 := by
    apply bsI t
    rcases ht with ht | ht
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨χ, θ, hχ, c7Y, awy, hzero, hθ, b7l, cDc, ?_⟩
  let k := i.castSucc.succ
  let P : ℝ × ℝ → Polygon E (n + 3) := fun z =>
    bry (p z.2) k (Real.smoothTransition z.1 * χ z.2)
  let H := fun t => P (1, t)
  let q := fun t => bKw (H (θ t)) k
  change (∀ j, Qf ℝ ∞ (fun z : ℝ × ℝ => P z j)) ∧ _
  obtain ⟨hk0, hkl, hleft, hright, hpred, hsucc⟩ := adnl i
  have hpk : (finRotate (n + 3)).symm k ≠ k := by
    rw [hpred]
    intro h
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  have hsk : finRotate (n + 3) k ≠ k := by
    rw [hsucc]
    intro h
    have hv := congrArg Fin.val h
    change i.val + 1 + 1 = i.val + 1 at hv
    omega
  have hcoef (s t : ℝ) : Real.smoothTransition s * χ t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (Real.smoothTransition.nonneg s) (c7Y t).1, ?_⟩
    nlinarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s,
      (c7Y t).1, (c7Y t).2]
  have hsmooth (j : Fin (n + 3)) : Qf ℝ ∞ (fun z : ℝ × ℝ => P z j) :=
    qn1 k j (fun l => (diN l).comp contDiff_snd)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hχ.comp contDiff_snd))
  have abZ (s t : ℝ) (j : Fin (n + 3)) (hj : j ≠ k) : P (s, t) j = p t j :=
    deU _ _ _ hj
  have adX (s t : ℝ) : aq8 (P (s, t)) ∧ P (s, t) 0 = A ∧
      P (s, t) (Fin.last (n + 2)) = B ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (P (s, t) j) ∧ X (P (s, t) j) < X B := by
    obtain ⟨hp, hp0, dQp, hpX⟩ := cXu t
    refine ⟨?_, (abZ s t 0 hk0.symm).trans hp0,
      (abZ s t _ hkl.symm).trans dQp, ?_⟩
    · by_cases ht : χ t = 0
      · simpa only [P, ht, mul_zero, j5l] using hp
      · have hmem : t ∈ Ioo (a - 2 * d) (b + 2 * d) := by
          constructor
          · exact lt_of_not_ge (fun h => ht (hzero t (Or.inl h)))
          · exact lt_of_not_ge (fun h => ht (hzero t (Or.inr h)))
        exact hp.iGQ k (adno t hmem) (hcoef s t)
    · intro j hj0 hjl
      by_cases hjk : j = k
      · subst j
        have ha : X A ≤ X (p t ((finRotate (n + 3)).symm k)) ∧
            X (p t ((finRotate (n + 3)).symm k)) < X B := by
          have hl : (finRotate (n + 3)).symm k ≠ Fin.last (n + 2) := by
            rw [hpred]
            exact Fin.castSucc_ne_last _
          by_cases hz : (finRotate (n + 3)).symm k = 0
          · rw [hz, hp0]
            exact ⟨le_rfl, hAB⟩
          · exact ⟨(hpX _ hz hl).1.le, (hpX _ hz hl).2⟩
        have hb : X A < X (p t (finRotate (n + 3) k)) ∧
            X (p t (finRotate (n + 3) k)) ≤ X B := by
          have hz : finRotate (n + 3) k ≠ 0 := by rw [hsucc]; exact Fin.succ_ne_zero _
          by_cases hl : finRotate (n + 3) k = Fin.last (n + 2)
          · rw [hl, dQp]
            exact ⟨hAB, le_rfl⟩
          · exact ⟨(hpX _ hz hl).1, (hpX _ hz hl).2.le⟩
        have hm : X (midpoint ℝ (p t ((finRotate (n + 3)).symm k))
            (p t (finRotate (n + 3) k))) ∈ Ioo (X A) (X B) := by
          simp only [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have hx := (convex_Ioo (X A) (X B)).lineMap_mem (hpX k hk0 hkl) hm (hcoef s t)
        change X (bry (p t) k (Real.smoothTransition s * χ t) k) ∈
          Ioo (X A) (X B)
        rw [bry, eYJ]
        change X.toAffineMap (AffineMap.lineMap (p t k)
          (midpoint ℝ (p t ((finRotate (n + 3)).symm k))
            (p t (finRotate (n + 3) k))) (Real.smoothTransition s * χ t)) ∈
          Ioo (X A) (X B)
        rw [X.toAffineMap.apply_lineMap]
        exact hx
      · rw [abZ s t j hjk]
        exact hpX j hj0 hjl
  have hmid (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) :
      H t k = midpoint ℝ (H t ((finRotate (n + 3)).symm k))
        (H t (finRotate (n + 3) k)) := by
    rw [show H t ((finRotate (n + 3)).symm k) = p t ((finRotate (n + 3)).symm k)
        from abZ 1 t _ hpk,
      show H t (finRotate (n + 3) k) = p t (finRotate (n + 3) k) from abZ 1 t _ hsk]
    simp only [H, P, Real.smoothTransition.one, awy t ht, mul_one,
      qn0]
  have aQu (t : ℝ) : H (θ t) k ∈
      segment ℝ (H (θ t) ((finRotate (n + 3)).symm k))
        (H (θ t) (finRotate (n + 3) k)) := by
    rw [hmid _ (b7l t)]
    exact midpoint_mem_segment _ _
  have c8b (j : Fin (n + 2)) : Qf ℝ ∞ (fun t => q t j) :=
    ((hsmooth (k.succAbove j)).comp (contDiff_const.prodMk contDiff_id)).comp hθ
  have adnp (t : ℝ) : aq8 (q t) ∧ q t 0 = A ∧
      q t (Fin.last (n + 1)) = B ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) → X A < X (q t j) ∧ X (q t j) < X B := by
    obtain ⟨hp, hp0, dQp, hpX⟩ := adX 1 (θ t)
    have rP := kx6 (H (θ t)) k hk0 hkl
    exact ⟨hp.kx7 k hk0 hkl (aQu t),
      rP.1.trans hp0, rP.2.trans dQp, fun j hj0 hjl =>
        hpX _ (Fin.succAbove_ne_zero hk0 hj0) (Fin.succAbove_ne_last hkl hjl)⟩
  refine ⟨hsmooth, adX, ?_, ?_, abZ, ?_, hmid, c8b, adnp, ?_⟩
  · intro s t ht
    rcases ht with hs | ht
    · simp only [Real.smoothTransition.zero_of_nonpos hs, zero_mul, j5l]
    · simp only [hzero t ht, mul_zero, j5l]
  · intro s t hs
    simp only [Real.smoothTransition.one_of_one_le hs, Real.smoothTransition.one]
  · intro s t had
    exact adnm (cXu t).1 k had (hcoef s t)
  · intro t
    refine ⟨rUW (H (θ t)) k hk0 hkl (aQu t), ?_⟩
    apply rUR
    rw [hleft, hright, ← hpred, ← hsucc]
    simpa only [midpoint, invOf_eq_inv, one_div] using hmid (θ t) (b7l t)
end PoincareMT.M25.abJ
end
section
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem nsb {n : ℕ}
    (H : ℝ → Polygon E (n + 3)) (i : Fin (n + 1))
    (hH : ∀ j, Qf ℝ ∞ (fun t => H t j))
    {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (adX : ∀ t ∈ Icc (a - d) (b + d), aq8 (H t))
    (aQu : ∀ t ∈ Icc (a - d) (b + d),
      H t i.castSucc.succ ∈
        segment ℝ (H t (i.castSucc.succ.succAbove i.castSucc))
          (H t (i.castSucc.succ.succAbove i.succ))) :
    ∃ w : ℝ → ℝ, Qf ℝ ∞ w ∧ (∀ t, w t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc a b,
        H t i.castSucc.succ =
          AffineMap.lineMap (H t (i.castSucc.succ.succAbove i.castSucc))
            (H t (i.castSucc.succ.succAbove i.succ)) (w t) := by
  classical
  let k : Fin (n + 3) := i.castSucc.succ
  let l : Fin (n + 3) := k.succAbove i.castSucc
  let r : Fin (n + 3) := k.succAbove i.succ
  let B := Module.finBasis ℝ E
  let y : ℝ → E := fun t => H t r - H t l
  let x : ℝ → E := fun t => H t k - H t l
  let D : ℝ → ℝ := fun t => ∑ j : Fin (Module.finrank ℝ E), (B.coord j (y t)) ^ 2
  let N : ℝ → ℝ := fun t => ∑ j : Fin (Module.finrank ℝ E),
    B.coord j (x t) * B.coord j (y t)
  have hil : l ≠ r := by
    intro h
    change k.succAbove i.castSucc = k.succAbove i.succ at h
    have hh : i.castSucc = i.succ :=
      (Fin.succAbove_right_injective (p := k)).eq_iff.mp h
    have hv := congrArg Fin.val hh
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hyl (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) : y t ≠ 0 := by
    intro hy
    have hvl : H t r = H t l := sub_eq_zero.mp hy
    exact hil ((adX t ht).aTP hvl.symm)
  have aNG (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) : 0 < D t := by
    have hc : ∃ j : Fin (Module.finrank ℝ E), B.coord j (y t) ≠ 0 := by
      by_contra hn
      apply hyl t ht
      apply B.forall_coord_eq_zero_iff.mp
      intro j
      by_contra hj
      exact hn ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hc
    apply Finset.sum_pos' (fun j _ => sq_nonneg (B.coord j (y t)))
    exact ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have admk : Qf ℝ ∞ y := by
    exact (hH r).sub (hH l)
  have adml : Qf ℝ ∞ x := by
    exact (hH k).sub (hH l)
  have rUG (j : Fin (Module.finrank ℝ E)) :
      Qf ℝ ∞ (fun t => B.coord j (y t)) := by
    exact B.coord j |>.toContinuousLinearMap.contDiff.comp admk
  have admm (j : Fin (Module.finrank ℝ E)) :
      Qf ℝ ∞ (fun t => B.coord j (x t)) := by
    exact B.coord j |>.toContinuousLinearMap.contDiff.comp adml
  have admn : Qf ℝ ∞ D := by
    exact ContDiff.sum (fun j _ => (rUG j).pow 2)
  have admo : Qf ℝ ∞ N := by
    exact ContDiff.sum (fun j _ => (admm j).mul (rUG j))
  obtain ⟨θ, hθ, b7l, cDc⟩ := i66 hab hd
  have rUH (z : ℝ) : 0 < D (θ z) := aNG _ (b7l z)
  have hcoeff (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) :
      ∃ c : ℝ, c ∈ Ioo (0 : ℝ) 1 ∧
        H t k = AffineMap.lineMap (H t l) (H t r) c := by
    have acW := aQu t ht
    rw [segment_eq_image_lineMap] at acW
    obtain ⟨c, hc, bK1⟩ := acW
    have hkl : k ≠ l := (Fin.succAbove_ne k i.castSucc).symm
    have hkr : k ≠ r := (Fin.succAbove_ne k i.succ).symm
    have hklv : H t k ≠ H t l := fun hh => hkl ((adX t ht).aTP hh)
    have hkrv : H t k ≠ H t r := fun hh => hkr ((adX t ht).aTP hh)
    have hc0 : c ≠ 0 := by
      intro hz
      apply hklv
      calc
        H t k = AffineMap.lineMap (H t l) (H t r) c := bK1.symm
        _ = H t l := by rw [hz, AffineMap.lineMap_apply_zero]
    have hc1 : c ≠ 1 := by
      intro hz
      apply hkrv
      calc
        H t k = AffineMap.lineMap (H t l) (H t r) c := bK1.symm
        _ = H t r := by rw [hz, AffineMap.lineMap_apply_one]
    have admr : c ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0), lt_of_le_of_ne hc.2 hc1⟩
    refine ⟨c, admr, bK1.symm⟩
  have hxy (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) :
      x t = (Classical.choose (hcoeff t ht)) • y t := by
    have heq := (Classical.choose_spec (hcoeff t ht)).2
    dsimp [x, y]
    calc
      H t k - H t l = AffineMap.lineMap (H t l) (H t r)
          (Classical.choose (hcoeff t ht)) - H t l := congrArg (fun v => v - H t l) heq
      _ = (Classical.choose (hcoeff t ht)) • (H t r - H t l) := by
        rw [AffineMap.lineMap_apply_module]
        module
  have hND (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) :
      N t = Classical.choose (hcoeff t ht) * D t := by
    have hxy' := hxy t ht
    have jU (j : Fin (Module.finrank ℝ E)) :
        B.coord j (x t) = Classical.choose (hcoeff t ht) * B.coord j (y t) := by
      rw [hxy']
      simp only [map_smul]
      ring
    dsimp [N, D]
    simp_rw [jU]
    calc
      (∑ j : Fin (Module.finrank ℝ E),
          Classical.choose (hcoeff t ht) * B.coord j (y t) * B.coord j (y t)) =
          ∑ j : Fin (Module.finrank ℝ E),
            Classical.choose (hcoeff t ht) * (B.coord j (y t)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
      _ = Classical.choose (hcoeff t ht) *
          ∑ j : Fin (Module.finrank ℝ E), (B.coord j (y t)) ^ 2 := by
            rw [Finset.mul_sum]
  let w : ℝ → ℝ := fun z => N (θ z) / D (θ z)
  have hw : Qf ℝ ∞ w := by
    apply admo.comp hθ |>.div (admn.comp hθ)
    exact fun z => ne_of_gt (rUH z)
  have a94 (z : ℝ) : w z ∈ Ioo (0 : ℝ) 1 := by
    have hc := (Classical.choose_spec (hcoeff (θ z) (b7l z))).1
    have nsc := hND (θ z) (b7l z)
    dsimp [w]
    rw [nsc]
    have hquot : Classical.choose (hcoeff (θ z) (b7l z)) * D (θ z) /
        D (θ z) = Classical.choose (hcoeff (θ z) (b7l z)) := by
      exact (div_eq_iff (ne_of_gt (rUH z))).2 (by ring)
    rw [hquot]
    exact hc
  refine ⟨w, hw, a94, ?_⟩
  intro t ht
  have hvalid : t ∈ Icc (a - d) (b + d) :=
    ⟨by linarith [ht.1, hd], by linarith [ht.2, hd]⟩
  have bK1 := (Classical.choose_spec (hcoeff t hvalid)).2
  have g1a := cDc t ht
  have nsc := hND t hvalid
  dsimp [w]
  rw [g1a, nsc]
  have hquot : Classical.choose (hcoeff t hvalid) * D t / D t =
      Classical.choose (hcoeff t hvalid) := by
    exact (div_eq_iff (ne_of_gt (aNG t hvalid))).2 (by ring)
  rw [hquot]
  simpa only [k, l, r] using bK1
end PoincareMT.M25.abJ
end
section
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adlh {n : ℕ} (a h : ℝ) (hh : 0 < h)
    (Φ : ℝ × ℝ → Polygon (ℝ × ℝ) (n + 2))
    (hΦ : ∀ k, Qf ℝ ∞ (fun z => Φ z k))
    (adX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      aq8 (Φ (s, t)) ∧ Φ (s, t) 0 = (a, 0) ∧
      Φ (s, t) (Fin.last (n + 1)) = (a + h * (n + 1 : ℕ), 0) ∧
      ∀ k, k ≠ 0 → k ≠ Fin.last (n + 1) →
        a < (Φ (s, t) k).1 ∧ (Φ (s, t) k).1 < a + h * (n + 1 : ℕ))
    (aIG : ∀ s t, t ≤ 0 ∨ 1 ≤ t → ∀ k,
      Φ (s, t) k = (a + h * (k.val : ℝ), 0))
    (mJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, (Φ (1, t) k).2 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ ρ : ℝ → ℝ,
      Qf ℝ ∞ ρ ∧ (∀ u, δ ≤ |u| → ρ u = |u|) ∧
      (∀ u, |u| ≤ ρ u ∧ ρ u ≤ |u| + δ) ∧ (∀ u, |deriv ρ u| ≤ 1) ∧
      ∃ G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
        Qf ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
        Qf ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (G p.1).symm p.2) ∧
        (∃ Q : Set (ℝ × ℝ), Qk Q ∧
          ∀ t x, x ∉ Q → G t x = x ∧ (G t).symm x = x) ∧
        (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, G t x = x ∧ (G t).symm x = x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
          (G t (nrT ρ a h (Φ (0, t)) u)).2 = 0 := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let p : (ℝ × ℝ) → Polygon (ℝ × ℝ) (n + 2) :=
    fun z => d1b a h (Φ (z.2, z.1))
  have hp (k : Fin (n + 2)) : Qf ℝ ∞ (fun z => p z k) :=
    (((hΦ k).comp (contDiff_snd.prodMk contDiff_fst)).sub contDiff_const).const_smul _
  have admT (z : ℝ × ℝ) (hz : z ∈ K) :
      aq8 (p z) ∧ p z 0 = (0, 0) ∧
      p z (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0) ∧
      ∀ k, k ≠ 0 → k ≠ Fin.last (n + 1) →
        0 < (p z k).1 ∧ (p z k).1 < (n + 1 : ℕ) := by
    obtain ⟨bFs, h0, hN, aa9⟩ := adX z.2 hz.2 z.1 hz.1
    exact admz hh (Φ (z.2, z.1)) bFs h0 hN aa9
  obtain ⟨δ, hδ, bOb, ρ, hρ, nrR, hF9, nrS, hE,
      admU, m6o, admV, _, rUQ, admW⟩ :=
    adlX (isCompact_Icc.prod isCompact_Icc)
      p hp admT (ε := 1) (by norm_num)
  let E : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun x => cdO ρ (p x.1) x.2
  let D : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
    fun x => (a, 0) + h • E (x.1, (x.2 - a) / h)
  change Qf ℝ ∞ E at hE
  have hD : Qf ℝ ∞ D :=
    contDiff_const.add ((hE.comp
      (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const h))).const_smul h)
  have eLD (z : ℝ × ℝ) (hz : z ∈ K) : Injective (fun u : ℝ => D (z, u)) := by
    intro u v huv
    have heq : E (z, (u - a) / h) = E (z, (v - a) / h) :=
      smul_right_injective (ℝ × ℝ) hh.ne' (add_left_cancel huv)
    have u7 := admU z hz heq
    exact sub_left_injective ((div_left_inj' hh.ne').mp u7)
  have mXw (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) :
      fderiv ℝ (fun v : ℝ => D (z, v)) u 1 ≠ 0 := by
    have admX : Qf ℝ ∞ (fun v : ℝ => E (z, v)) :=
      hE.comp (contDiff_const.prodMk contDiff_id)
    have hdE := (admX.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := (u - a) / h)
    have admY : HasDerivAt (fun v : ℝ => (v - a) / h) (1 / h) u :=
      ((hasDerivAt_id u).sub_const a).div_const h
    have hdD := ((hdE.scomp u admY).const_smul h).const_add ((a, 0) : ℝ × ℝ)
    have adD : deriv (fun v : ℝ => D (z, v)) u =
        deriv (fun v : ℝ => E (z, v)) ((u - a) / h) := by
      simpa only [Function.comp_apply, Pi.smul_apply, one_div, smul_smul,
        mul_inv_cancel₀ hh.ne', one_smul] using hdD.deriv
    rw [fderiv_apply_one_eq_deriv, adD]
    exact m6o z hz ((u - a) / h)
  let B : ℝ := |a| + h * (n + 6 : ℕ)
  have hB : 0 < B := by dsimp only [B]; positivity
  have bMb (z : ℝ × ℝ) (u : ℝ) (hu : B ≤ |u|) : D (z, u) = (u, 0) := by
    have u7 : (n + 6 : ℕ) ≤ |(u - a) / h| := by
      rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]
      have adp : |u| ≤ |u - a| + |a| := by
        simpa only [sub_add_cancel] using abs_add_le (u - a) a
      dsimp only [B] at hu
      nlinarith
    change (a, 0) + h • cdO ρ (p z) ((u - a) / h) = _
    rw [admV z _ u7]
    ext <;> dsimp <;> field_simp <;> ring
  have aPF (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) (s : ℝ) (k : Fin (n + 2)) :
      p (t, s) k = ((k.val : ℝ), 0) := by
    change h⁻¹ • (Φ (s, t) k - (a, 0)) = _
    rw [aIG s t ht k]
    ext <;> dsimp <;> field_simp <;> ring
  have admZ (t s u : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) :
      D ((t, s), u) = D ((t, 0), u) := by
    change (a, 0) + h • cdO ρ (p (t, s)) ((u - a) / h) =
      (a, 0) + h • cdO ρ (p (t, 0)) ((u - a) / h)
    rw [rUQ (t, s) (aPF t ht s), rUQ (t, 0) (aPF t ht 0)]
  have bJ2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) :
      (D ((t, 1), u)).2 = 0 := by
    have hflat (k : Fin (n + 2)) : (p (t, 1) k).2 = 0 := by
      change h⁻¹ * ((Φ (1, t) k).2 - 0) = 0
      rw [mJ t ht k]
      ring
    change ((a, 0) + h • cdO ρ (p (t, 1)) ((u - a) / h)).2 = 0
    simp only [Prod.snd_add, Prod.smul_snd,
      admW (t, 1) hflat, smul_zero, add_zero]
  obtain ⟨G, hG, hGi, hQ, htime, gUo⟩ :=
    adj0 D hB hD eLD mXw bMb admZ bJ2
  exact ⟨δ, hδ, bOb, ρ, hρ, nrR, hF9, nrS,
    G, hG, hGi, hQ, htime, gUo⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
  {p : Polygon E (n + 2)}
private theorem adn1 (k : Fin (n + 2))
    (f : E ≃ᴬ[ℝ] (ℝ × ℝ)) (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1)) :
    f '' aBo p k = aFX := by
  have him := f.toAffineEquiv.toAffineMap.image_convexHull
    {p k, p ((finRotate (n + 2)).symm k), p (finRotate (n + 2) k)}
  change f '' aBo p k =
    convexHull ℝ (f '' {p k, p ((finRotate (n + 2)).symm k),
      p (finRotate (n + 2) k)}) at him
  rw [him, image_insert_eq, image_insert_eq, image_singleton, hfk, hfp, hfs,
    ← f3y]
private theorem rU2 (k j : Fin (n + 2))
    (f : E ≃ᴬ[ℝ] (ℝ × ℝ)) (hfk : f (p k) = (0, 0))
    (hpos : 0 < (f (p j)).1 ∧ 0 < (f (p j)).2) {x : E}
    (hx : x ∈ openSegment ℝ (p k) (p j)) :
    0 < (f x).1 ∧ 0 < (f x).2 ∧
      (f x).1 + (f x).2 < (f (p j)).1 + (f (p j)).2 := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hfz : f (AffineMap.lineMap (p k) (p j) t) =
      (t * (f (p j)).1, t * (f (p j)).2) := by
    have h := f.toAffineEquiv.toAffineMap.apply_lineMap (p k) (p j) t
    change f (AffineMap.lineMap (p k) (p j) t) =
      AffineMap.lineMap (f (p k)) (f (p j)) t at h
    rw [h, hfk]
    ext <;> simp [AffineMap.lineMap_apply_module]
  rw [hfz]
  refine ⟨mul_pos ht.1 hpos.1, mul_pos ht.1 hpos.2, ?_⟩
  dsimp only
  nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos hpos.1 hpos.2)]
section adn2
variable (hp : aq8 p) (k j : Fin (n + 2))
  (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
  (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
  (hj0 : j ≠ 0) (hjl : j ≠ Fin.last (n + 1))
  (hfk : f (p k) = (0, 0))
  (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
  (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
  (hjk : j ≠ k) (hjp : j ≠ (finRotate (n + 2)).symm k)
  (hjs : j ≠ finRotate (n + 2) k) (hjT : f (p j) ∈ aFX)
  (hmin : ∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
    l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
      (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2)
include hp hk0 hkl hj0 hjl hfk hfp hfs hjk hjp hjs hjT hmin
theorem aq8.nsr :
    (f (p j)).1 + (f (p j)).2 ≤
        (f (p ((finRotate (n + 2)).symm j))).1 +
          (f (p ((finRotate (n + 2)).symm j))).2 ∧
      (f (p j)).1 + (f (p j)).2 ≤
        (f (p (finRotate (n + 2) j))).1 + (f (p (finRotate (n + 2) j))).2 := by
  have hpos := hp.eYN k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT
  let d := (f (p j)).1 + (f (p j)).2
  have hd : 0 < d := add_pos hpos.1 hpos.2
  have hdis := hp.nsu
    k hk0 hkl f hfk hfp hfs hd hjT.2.2 hmin
  have hbound (i : Fin (n + 2))
      (u6 : segment ℝ (p j) (p i) ⊆ aul p) :
      d ≤ (f (p i)).1 + (f (p i)).2 := by
    by_contra! nW
    let u : ℝ × ℝ := ((f (p j)).1 / d, (f (p j)).2 / d)
    let v : ℝ × ℝ := ((f (p i)).1 / d, (f (p i)).2 / d)
    have hu : 0 < u.1 ∧ 0 < u.2 := ⟨div_pos hpos.1 hd, div_pos hpos.2 hd⟩
    have huH : u.1 + u.2 ≤ 1 := by
      change (f (p j)).1 / d + (f (p j)).2 / d ≤ 1
      rw [← add_div, div_self hd.ne']
    have hvH : v.1 + v.2 < 1 := by
      change (f (p i)).1 / d + (f (p i)).2 / d < 1
      rw [← add_div, div_lt_one hd]
      exact nW
    obtain ⟨w, hw, hwT⟩ := qsF hu huH hvH
    rw [openSegment_eq_image_lineMap] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    let x := AffineMap.lineMap (p j) (p i) t
    have hxB : x ∈ aul p := u6 (lineMap_mem_segment ℝ _ _ ⟨ht.1.le, ht.2.le⟩)
    have hfx : f x = d • AffineMap.lineMap u v t := by
      have hh := f.toAffineEquiv.toAffineMap.apply_lineMap (p j) (p i) t
      change f x = AffineMap.lineMap (f (p j)) (f (p i)) t at hh
      rw [hh]
      ext <;> simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, u, v] <;> field_simp
    rw [coj] at hwT
    apply Set.disjoint_left.mp hdis _ (mem_image_of_mem f hxB)
    rw [hfx]
    change 0 < d * (AffineMap.lineMap u v t).1 ∧
      0 < d * (AffineMap.lineMap u v t).2 ∧
        d * (AffineMap.lineMap u v t).1 + d * (AffineMap.lineMap u v t).2 < d
    refine ⟨mul_pos hd hwT.1, mul_pos hd hwT.2.1, ?_⟩
    nlinarith [mul_pos hd (sub_pos.mpr hwT.2.2)]
  have amI := e6A p j hj0 hjl
  constructor
  · exact hbound _ (fun _ hx => (amI (Or.inl hx)).2)
  · exact hbound _ (fun _ hx => (amI (Or.inr hx)).2)
theorem aq8.rU3 :
    ∀ x ∈ aBo p j,
      (f (p j)).1 + (f (p j)).2 ≤ (f x).1 + (f x).2 := by
  have ccA := hp.nsr k j f
    hk0 hkl hj0 hjl hfk hfp hfs hjk hjp hjs hjT hmin
  let H : E →ᵃ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp f.toAffineEquiv.toAffineMap
  have hconv : Convex ℝ {x | (f (p j)).1 + (f (p j)).2 ≤ (f x).1 + (f x).2} :=
    (convex_Ici (𝕜 := ℝ) ((f (p j)).1 + (f (p j)).2)).affine_preimage H
  have hsub : aBo p j ⊆
      {x | (f (p j)).1 + (f (p j)).2 ≤ (f x).1 + (f x).2} := by
    apply convexHull_min
    · rintro x (rfl | rfl | rfl)
      · exact le_refl ((f (p j)).1 + (f (p j)).2)
      · exact ccA.1
      · exact ccA.2
    · exact hconv
  exact fun _ hx => hsub hx
theorem aq8.adn3 :
    p k ∉ aBo p j := by
  intro hkT
  have ju := hp.rU3 k j f
    hk0 hkl hj0 hjl hfk hfp hfs hjk hjp hjs hjT hmin (p k) hkT
  have hpos := hp.eYN k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT
  rw [hfk] at ju
  change (f (p j)).1 + (f (p j)).2 ≤ 0 + 0 at ju
  linarith [hpos.1, hpos.2]
omit hj0 hjl hjk hjp hjs in
theorem aq8.adn4
    (_hj0 : j ≠ 0) (_hjl : j ≠ Fin.last (n + 1)) (_hjk : j ≠ k)
    (_hjp : j ≠ (finRotate (n + 2)).symm k) (_hjs : j ≠ finRotate (n + 2) k)
    (r s : Fin (n + 2)) (hrk : r ≠ k) (hsk : s ≠ k)
    (cdN : Disjoint (openSegment ℝ (p r) (p s)) (aul p)) :
    Disjoint {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2 ∧
      w.1 + w.2 < (f (p j)).1 + (f (p j)).2} (f '' segment ℝ (p r) (p s)) := by
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have wL (x y z : E) (h : f z ∈ segment ℝ (f x) (f y)) :
      z ∈ segment ℝ x y := by
    have him := image_segment ℝ f.toAffineEquiv.toAffineMap x y
    change f '' segment ℝ x y = segment ℝ (f x) (f y) at him
    rw [← him] at h
    obtain ⟨w, hw, heq⟩ := h
    exact f.injective heq ▸ hw
  have rU4 (x : E) (hx : f x ∈ by5) :
      x ∈ segment ℝ (p k) (p ((finRotate (n + 2)).symm k)) ∪
        segment ℝ (p k) (p (finRotate (n + 2) k)) := by
    rcases hx with hx | hx
    · left
      rw [← hfk, ← hfp] at hx
      exact wL _ _ _ hx
    · right
      rw [← hfk, ← hfs] at hx
      exact wL _ _ _ hx
  have rU5 (i : Fin (n + 2)) (hik : i ≠ k) (hi : f (p i) ∈ by5) :
      f (p i) ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    rcases rU4 (p i) hi with hi | hi
    · have he : p i ∈ p.edgeSet ℝ a.castSucc := by
        rw [aCK, hap, hak, segment_symm]
        exact hi
      have hh := (hp.aVV i a).mp he
      rw [hap, hak] at hh
      left
      rw [hh.resolve_right hik, hfp]
    · have he : p i ∈ p.edgeSet ℝ b.castSucc := by
        rw [aCK, hbk, hbs]
        exact hi
      have hh := (hp.aVV i b).mp he
      rw [hbk, hbs] at hh
      right
      change f (p i) = (0, 1)
      rw [hh.resolve_left hik, hfs]
  have him : f '' segment ℝ (p r) (p s) = segment ℝ (f (p r)) (f (p s)) :=
    image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have kO : segment ℝ (f (p r)) (f (p s)) ∩ by5 ⊆ {(1, 0), (0, 1)} := by
    rintro w ⟨hwS, hwC⟩
    rw [← him] at hwS
    obtain ⟨x, hx, rfl⟩ := hwS
    have hxB : x ∈ aul p :=
      (e6A p k hk0 hkl
        (rU4 x hwC)).2
    have arW : x = p r ∨ x = p s := by
      by_contra! hne
      exact Set.disjoint_left.mp cdN
        (mem_openSegment_of_ne_left_right (Ne.symm hne.1) (Ne.symm hne.2) hx) hxB
    rcases arW with rfl | rfl
    · exact rU5 r hrk hwC
    · exact rU5 s hsk hwC
  apply Set.disjoint_left.mpr
  rintro w ⟨hwx, hwy, hwH⟩ hwS
  have hwT : w ∈ interior aFX := by
    rw [coj]
    exact ⟨hwx, hwy, hwH.trans_le hjT.2.2⟩
  obtain ⟨c, hc, hcT, hcH⟩ := iIk
    (him ▸ hwS) hwT kO
  obtain ⟨i, hci⟩ : ∃ i : Fin (n + 2), c = f (p i) := by
    rcases hc with hc | hc
    · exact ⟨r, hc⟩
    · exact ⟨s, hc⟩
  rw [hci] at hcT hcH
  have aae := hcT
  rw [coj] at aae
  have hik : i ≠ k := by
    intro heq
    rw [heq, hfk] at aae
    exact (lt_irrefl 0) aae.1
  have hip : i ≠ (finRotate (n + 2)).symm k := by
    intro heq
    rw [heq, hfp] at aae
    exact (lt_irrefl 0) aae.2.1
  have his : i ≠ finRotate (n + 2) k := by
    intro heq
    rw [heq, hfs] at aae
    exact (lt_irrefl 0) aae.1
  exact (not_lt_of_ge (hmin i hik hip his (interior_subset hcT))) (hcH.trans_lt hwH)
variable (l m : Fin (n + 2)) (g : E ≃ᴬ[ℝ] (ℝ × ℝ))
  (hl0 : l ≠ 0) (hll : l ≠ Fin.last (n + 1))
  (hm0 : m ≠ 0) (hml : m ≠ Fin.last (n + 1))
  (hgl : g (p l) = (0, 0))
  (hgp : g (p ((finRotate (n + 2)).symm l)) = (1, 0))
  (hgs : g (p (finRotate (n + 2) l)) = (0, 1))
  (hmln : m ≠ l) (hmp : m ≠ (finRotate (n + 2)).symm l)
  (hms : m ≠ finRotate (n + 2) l) (hmT : g (p m) ∈ aFX)
  (fzt : ∀ i, i ≠ l → i ≠ (finRotate (n + 2)).symm l →
    i ≠ finRotate (n + 2) l → g (p i) ∈ aFX →
      (g (p m)).1 + (g (p m)).2 ≤ (g (p i)).1 + (g (p i)).2)
  (i7j : k ≠ l)
include hl0 hll hm0 hml hgl hgp hgs hmln hmp hms hmT fzt i7j
theorem aq8.adn5 :
    Disjoint (openSegment ℝ (p k) (p j)) (openSegment ℝ (p l) (p m)) := by
  have hfpos := hp.eYN k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT
  have cRw := hp.eYN l hl0 hll g hgl hgp hgs m hmln hmp hms hmT
  apply Set.disjoint_left.mpr
  intro x hxF hxG
  by_cases hmk : m = k
  · have hnorm := adn1 k f hfk hfp hfs
    have nsv : p j ∈ aBo p k := by
      obtain ⟨y, hy, heq⟩ := hnorm.symm ▸ hjT
      exact f.injective heq ▸ hy
    have adn6 : p k ∈ aBo p k := subset_convexHull ℝ _ (by simp)
    have adn7 : x ∈ aBo p k :=
      (convex_convexHull ℝ _).openSegment_subset adn6 nsv hxF
    have ju := hp.rU3 l m g
      hl0 hll hm0 hml hgl hgp hgs hmln hmp hms hmT fzt x (hmk.symm ▸ adn7)
    exact (not_lt_of_ge ju)
      (rU2 l m g hgl cRw hxG).2.2
  · have nsw := hp.kyd
      l hl0 hll g hgl hgp hgs m hmln hmp hms hmT fzt
    have hdis := hp.adn4 k j f
      hk0 hkl hfk hfp hfs hjT hmin hj0 hjl hjk hjp hjs l m i7j.symm hmk nsw
    exact Set.disjoint_left.mp hdis
      (rU2 k j f hfk hfpos hxF)
      (mem_image_of_mem f (openSegment_subset_segment ℝ _ _ hxG))
theorem aq8.adn8 :
    segment ℝ (p k) (p j) ∩ segment ℝ (p l) (p m) =
      {p k, p j} ∩ {p l, p m} := by
  have hdis := hp.adn5 k j f
    hk0 hkl hj0 hjl hfk hfp hfs hjk hjp hjs hjT hmin l m g
      hl0 hll hm0 hml hgl hgp hgs hmln hmp hms hmT fzt i7j
  have adn9 := hp.kyd
    k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT hmin
  have nsw := hp.kyd
    l hl0 hll g hgl hgp hgs m hmln hmp hms hmT fzt
  apply subset_antisymm
  · rintro x ⟨hxF, hxG⟩
    have fO : x ∈ ({p k, p j} : Set E) := by
      by_contra hx
      have hxk : p k ≠ x := fun h => hx (Or.inl h.symm)
      have hxj : p j ≠ x := fun h => hx (Or.inr h.symm)
      have rU6 := mem_openSegment_of_ne_left_right hxk hxj hxF
      have hxB : x ∉ aul p := Set.disjoint_left.mp adn9 rU6
      have hxl : p l ≠ x := fun h => hxB (h ▸ e6B p l)
      have hxm : p m ≠ x := fun h => hxB (h ▸ e6B p m)
      exact Set.disjoint_left.mp hdis rU6 (mem_openSegment_of_ne_left_right hxl hxm hxG)
    have hxB : x ∈ aul p := by
      rcases fO with rfl | rfl <;> exact e6B p _
    refine ⟨fO, ?_⟩
    by_contra hx
    have hxl : p l ≠ x := fun h => hx (Or.inl h.symm)
    have hxm : p m ≠ x := fun h => hx (Or.inr h.symm)
    exact Set.disjoint_left.mp nsw (mem_openSegment_of_ne_left_right hxl hxm hxG) hxB
  · intro x hx
    constructor
    · rcases hx.1 with rfl | hx
      · exact left_mem_segment ℝ _ _
      · exact hx ▸ right_mem_segment ℝ _ _
    · rcases hx.2 with rfl | hx
      · exact left_mem_segment ℝ _ _
      · exact hx ▸ right_mem_segment ℝ _ _
end adn2
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qc ℝ E]
private theorem rVz {n : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (a b w : Fin (n + 2)) :
    p w ∈ anj p ''
      Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) ↔
      min a.val b.val ≤ w.val ∧ w.val ≤ max a.val b.val := by
  have hbound (j : Fin (n + 2)) : (j.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show j.val ≤ n + 1 by omega)⟩
  constructor
  · rintro ⟨t, ht, he⟩
    have ht' : t ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
      ⟨(le_min (hbound a).1 (hbound b).1).trans ht.1,
        ht.2.trans (max_le (hbound a).2 (hbound b).2)⟩
    have htw := hp.dGH ht' (hbound w)
      (he.trans (bsb p w).symm)
    rw [htw] at ht
    exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
  · intro hw
    refine ⟨w.val, ?_, bsb p w⟩
    exact ⟨by exact_mod_cast hw.1, by exact_mod_cast hw.2⟩
theorem aq8.ado9 [FiniteDimensional ℝ E]
    {n m : ℕ} {p : Polygon E (n + 2)} {r : Polygon E m}
    (hp : aq8 p) (hr : amq r)
    (hdim : Module.finrank ℝ E = 2) (c : Fin m ↪ Fin (n + 2))
    (hc : ∀ i, r i = p (c i))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (kS : r.boundary ℝ ∩ aul p = range r)
    (fO : p 0 ∈ aHy r)
    (hlast : p (Fin.last (n + 1)) ∈ aHy r)
    (u : Fin (n + 2)) (hu0 : u ≠ 0) (adpa : u ≠ Fin.last (n + 1))
    (kO : ∀ i, c i ≠ (finRotate (n + 2)).symm u ∧ c i ≠ finRotate (n + 2) u)
    (cdN : ∀ i, Disjoint (openSegment ℝ (p (c i)) (p (c (finRotate m i))))
      (aul p))
    (mD : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
      IsOpen W ∧ r i ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ∪ B = W \ r.boundary ℝ ∧
      (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p ((finRotate (n + 2)).symm (c i))) t ∈ A) ∧
      (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p (finRotate (n + 2) (c i))) t ∈ B)) :
    ∃ i : Fin m, ∃ k : ℕ, ∃ q : Polygon E (k + 2),
      let a := c i
      let b := c (finRotate m i)
      let T := anj p '' Icc
        (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ))
      let S := anj p '' Ioo
        (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ))
      a ≠ b ∧ k + 1 = Nat.dist a.val b.val ∧ aq8 q ∧
      q 0 = p a ∧ q (Fin.last (k + 1)) = p b ∧
      (∀ j : Fin (k + 2), q j = anj p
        (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val)) ∧
      aul q = T ∧ aul q \ {p a, p b} = S ∧
      S ⊆ awZ r ∧ T ∩ r.boundary ℝ = {p a, p b} ∧
      p u ∉ T ∧ p ((finRotate (n + 2)).symm u) ∉ T ∧
      p (finRotate (n + 2) u) ∉ T ∧
      Disjoint (openSegment ℝ (p a) (p b)) (aul p) := by
  classical
  obtain ⟨M, hM, _, aCV, wD, hq, hdisjoint, _, _⟩ :=
    hp.adpb hr hdim c hc hint kS fO hlast mD
  let T := fun i => anj p '' Icc
    (min ((c i).val : ℝ) ((c (M i)).val : ℝ))
    (max ((c i).val : ℝ) ((c (M i)).val : ℝ))
  obtain ⟨a, b, ha, hb, hab⟩ := hM.adoY aCV
  have hba : b ≠ a := fun h => Set.disjoint_left.mp hab (Or.inl h) (Or.inl rfl)
  have hbm : b ≠ M a := fun h =>
    Set.disjoint_left.mp hab (Or.inr (h.trans ha)) (Or.inl rfl)
  have htwo : Disjoint (T a) (T b) := hdisjoint a b hba hbm
  have hchoose : ∃ i, M i = finRotate m i ∧ p u ∉ T i := by
    by_cases hu : p u ∈ T a
    · exact ⟨b, hb, fun hv => Set.disjoint_left.mp htwo hu hv⟩
    · exact ⟨a, ha, hu⟩
  obtain ⟨i, hi, hu⟩ := hchoose
  obtain ⟨ip, is, hipu, hisu, hpred, hsucc, _⟩ :=
    b8o u hu0 adpa
  have anH : ((finRotate (n + 2)).symm u).val + 1 = u.val := by
    rw [← hpred, ← hipu]
    rfl
  have b56 : u.val + 1 = (finRotate (n + 2) u).val := by
    rw [← hsucc, ← hisu]
    rfl
  have bfI (w : Fin (n + 2))
      (hwa : c i ≠ w) (hwb : c (M i) ≠ w)
      (hw : w.val + 1 = u.val ∨ u.val + 1 = w.val) : p w ∉ T i := by
    intro hwT
    have hwi := (rVz hp (c i) (c (M i)) w).mp hwT
    have hwan : (c i).val ≠ w.val := fun h => hwa (Fin.ext h)
    have hwbn : (c (M i)).val ≠ w.val := fun h => hwb (Fin.ext h)
    apply hu
    apply (rVz hp (c i) (c (M i)) u).mpr
    omega
  have aSL := bfI _ (kO i).1 (kO (M i)).1 (Or.inl anH)
  have fyx := bfI _ (kO i).2 (kO (M i)).2 (Or.inr b56)
  have hne : c i ≠ c (M i) := fun h => hM.ne_self i (c.injective h).symm
  obtain ⟨k, q, hlen, bFs, hzero, rVA, aeu, fq, hopen, _⟩ := hq i
  have hreg := wD i
  dsimp only [T] at hu aSL fyx
  simp only [hi, hc] at hlen hzero rVA aeu fq hopen hreg hu aSL fyx hne
  exact ⟨i, k, q, hne, hlen, bFs, hzero, rVA, aeu, fq, hopen,
    hreg.1, hreg.2, hu, aSL, fyx, cdN i⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
private theorem adoH
    (S : Set (ℝ × ℝ))
    (aij : convexHull ℝ S ∩ by5 ⊆ {(1, 0), (0, 1)})
    (hgen : S ∩ aFX ⊆ {(1, 0), (0, 1)})
    (hboth : ¬ ((1, 0) ∈ convexHull ℝ S ∧ (0, 1) ∈ convexHull ℝ S)) :
    convexHull ℝ S ∩ aFX ⊆ {(1, 0), (0, 1)} := by
  let C := convexHull ℝ S
  have hC : Convex ℝ C := convex_convexHull ℝ S
  have hD : Convex ℝ (C \ interior aFX) := by
    apply convex_iff_segment_subset.mpr
    intro a ha b hb z hz
    refine ⟨hC.segment_subset ha.1 hb.1 hz, ?_⟩
    intro hzT
    obtain ⟨w, hw, hwT, _⟩ := iIk hz hzT
      (fun _ hx => aij ⟨hC.segment_subset ha.1 hb.1 hx.1, hx.2⟩)
    rcases hw with rfl | rfl
    · exact ha.2 hwT
    · exact hb.2 hwT
  have hSD : S ⊆ C \ interior aFX := by
    intro x hx
    refine ⟨subset_convexHull ℝ S hx, ?_⟩
    intro hxT
    have hxU := interior_subset hxT
    rw [coj] at hxT
    rcases hgen ⟨hx, hxU⟩ with rfl | rfl <;> norm_num at hxT
  have kO : Disjoint C (interior aFX) := by
    apply Set.disjoint_left.mpr
    intro x hx
    exact (convexHull_min hSD hD hx).2
  let D := {x ∈ C | x ∈ aFX → x ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ))}
  have dzV : Convex ℝ D := by
    apply convex_iff_segment_subset.mpr
    intro a ha b hb z hz
    have hzC : z ∈ C := hC.segment_subset ha.1 hb.1 hz
    refine ⟨hzC, ?_⟩
    intro hzT
    by_cases hx0 : z.1 = 0
    · exact aij ⟨hzC, (b7q z).mpr
        (Or.inr ⟨hx0, hzT.2.1, by have hh := hzT.2.2; linarith⟩)⟩
    by_cases hy0 : z.2 = 0
    · exact aij ⟨hzC, (b7q z).mpr
        (Or.inl ⟨hzT.1, by have hh := hzT.2.2; linarith, hy0⟩)⟩
    have hzpos : 0 < z.1 ∧ 0 < z.2 :=
      ⟨lt_of_le_of_ne hzT.1 (Ne.symm hx0), lt_of_le_of_ne hzT.2.1 (Ne.symm hy0)⟩
    have hzH : z.1 + z.2 = 1 := by
      apply le_antisymm hzT.2.2
      by_contra! h
      exact Set.disjoint_left.mp kO hzC
        (by rw [coj]; exact ⟨hzpos.1, hzpos.2, h⟩)
    have bi6 : z ∉ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
      rintro (rfl | rfl) <;> norm_num at hzpos
    have hza : a ≠ z := fun h => bi6 (h ▸ ha.2 (h.symm ▸ hzT))
    have hzb : b ≠ z := fun h => bi6 (h ▸ hb.2 (h.symm ▸ hzT))
    have acW : segment ℝ a b ⊆ C := hC.segment_subset ha.1 hb.1
    obtain ⟨haH, hbH⟩ := qsG
      (mem_openSegment_of_ne_left_right hza hzb hz) hzpos hzH (kO.mono_left acW)
    have msB (w : ℝ × ℝ) (hw : w ∈ segment ℝ a b) : w.1 + w.2 = 1 := by
      have hc : Convex ℝ {v : ℝ × ℝ | v.1 + v.2 = 1} :=
        (convex_singleton (𝕜 := ℝ) (1 : ℝ)).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
      exact hc.segment_subset haH hbH hw
    have eYO (c : ℝ × ℝ) (hc : c ∈ ({a, b} : Set (ℝ × ℝ))) :
        ¬ (0 < c.1 ∧ c.1 < 1) := by
      intro h
      have hcH : c.1 + c.2 = 1 := by
        rcases hc with rfl | rfl
        · exact haH
        · exact hbH
      have hcT : c ∈ aFX := ⟨h.1.le, by linarith, hcH.le⟩
      have hcV : c ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
        rcases hc with rfl | rfl
        · exact ha.2 hcT
        · exact hb.2 hcT
      rcases hcV with rfl | rfl <;> norm_num at h
    have r8 : Prod.fst '' segment ℝ a b = Icc (min a.1 b.1) (max a.1 b.1) := by
      calc
        _ = segment ℝ a.1 b.1 := image_segment ℝ (LinearMap.fst ℝ ℝ ℝ).toAffineMap a b
        _ = _ := segment_eq_Icc' _ _
    have bwr : z.1 ∈ Icc (min a.1 b.1) (max a.1 b.1) :=
      r8 ▸ mem_image_of_mem Prod.fst hz
    have hz1 : z.1 < 1 := by linarith [hzpos.2]
    have hmin : min a.1 b.1 ≤ 0 := by
      by_contra! h
      rcases le_total a.1 b.1 with hab | hba
      · rw [min_eq_left hab] at h bwr
        exact eYO a (Or.inl rfl) ⟨h, bwr.1.trans_lt hz1⟩
      · rw [min_eq_right hba] at h bwr
        exact eYO b (Or.inr rfl) ⟨h, bwr.1.trans_lt hz1⟩
    have hmax : 1 ≤ max a.1 b.1 := by
      by_contra! h
      rcases le_total a.1 b.1 with hab | hba
      · rw [max_eq_right hab] at h bwr
        exact eYO b (Or.inr rfl) ⟨hzpos.1.trans_le bwr.2, h⟩
      · rw [max_eq_left hba] at h bwr
        exact eYO a (Or.inl rfl) ⟨hzpos.1.trans_le bwr.2, h⟩
    have hbase (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (u, 1 - u) ∈ C := by
      have msC : u ∈ Prod.fst '' segment ℝ a b :=
        r8.symm ▸ ⟨hmin.trans hu.1, hu.2.trans hmax⟩
      obtain ⟨w, hw, hwu⟩ := msC
      have hwH := msB w hw
      have heq : w = (u, 1 - u) := Prod.ext hwu (by linarith)
      exact heq ▸ acW hw
    exact (hboth ⟨by simpa using hbase 1 ⟨zero_le_one, le_rfl⟩,
      by simpa using hbase 0 ⟨le_rfl, zero_le_one⟩⟩).elim
  have hSD' : S ⊆ D := fun _ hx =>
    ⟨subset_convexHull ℝ S hx, fun h => hgen ⟨hx, h⟩⟩
  exact fun _ hx => (convexHull_min hSD' dzV hx.1).2 hx.2
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {p : Polygon E (n + 2)}
theorem aq8.admi
    (hp : aq8 p) (hdim : Module.finrank ℝ E = 2)
    (k l : Fin (n + 2)) (hk : bde p k)
    (hl : bde p l) (hlk : l ≠ k)
    (hlp : l ≠ (finRotate (n + 2)).symm k) (hls : l ≠ finRotate (n + 2) k)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    bde (bry p k t) l := by
  let ρ := finRotate (n + 2)
  have hpl : ρ.symm l ≠ k := fun h => hls (by rw [← h, Equiv.apply_symm_apply])
  have hsl : ρ l ≠ k := fun h => hlp (by rw [← h, Equiv.symm_apply_apply])
  let q := bry p k t
  have hq (i : Fin (n + 2)) (hi : i ≠ k) : q i = p i :=
    deU p k _ hi
  have hqs := hp.iGQ k hk ht
  by_cases hli : Qq ℝ ![p (ρ.symm l) - p l, p (ρ l) - p l]
  swap
  · by_contra hn
    have hh := hqs.rVf l hl.1 hl.2.1 hn
    change Qq ℝ ![q (ρ.symm l) - q l, q (ρ l) - q l] at hh
    exact hli (by simpa only [hq l hlk, hq (ρ.symm l) hpl, hq (ρ l) hsl] using hh)
  obtain ⟨f, hfl, hfp, hfs⟩ := msH hdim hli
  let Tk := aBo p k
  let Tl := aBo p l
  let Cl := segment ℝ (p l) (p (ρ.symm l)) ∪ segment ℝ (p l) (p (ρ l))
  let S : Set (ℝ × ℝ) := {f (p k), f (p (ρ.symm k)), f (p (ρ k))}
  have hTk : f '' Tk = convexHull ℝ S := by
    change f.toAffineMap '' convexHull ℝ _ = convexHull ℝ S
    rw [f.toAffineMap.image_convexHull]
    simp only [image_insert_eq, image_singleton]
    rfl
  have hTl : f '' Tl = aFX := by
    change f.toAffineMap '' convexHull ℝ _ = aFX
    rw [f.toAffineMap.image_convexHull]
    simp only [image_insert_eq, image_singleton]
    change convexHull ℝ {f (p l), f (p (ρ.symm l)), f (p (ρ l))} = aFX
    rw [hfl, hfp, hfs]
    exact f3y.symm
  have hCl : f '' Cl = by5 := by
    change f.toAffineMap '' Cl = by5
    rw [image_union, image_segment, image_segment]
    change segment ℝ (f (p l)) (f (p (ρ.symm l))) ∪
      segment ℝ (f (p l)) (f (p (ρ l))) = by5
    rw [hfl, hfp, hfs]
    rfl
  have adoJ : p l ∉ Tk := by
    intro h
    rcases (hp.gOn k hk l).mp h with h | h | h
    · exact hlk h
    · exact hlp h
    · exact hls h
  have hinter : Tk ∩ Cl ⊆ {p (ρ.symm l), p (ρ l)} := by
    obtain ⟨i, j, hil, hjl, hip, hjs, _⟩ :=
      b8o l hl.1 hl.2.1
    rintro x ⟨hxT, hx⟩
    have hxl : x ≠ p l := fun h => adoJ (h ▸ hxT)
    rcases hx with hx | hx
    · have hxe : x ∈ p.edgeSet ℝ i.castSucc := by
        rw [aCK, hip, hil, segment_symm]
        exact hx
      have hh := (hp.ee0 k hk i
        (by simpa only [hip] using hpl) (by simpa only [hil] using hlk) ⟨hxT, hxe⟩).2
      rw [hip, hil] at hh
      exact Or.inl (hh.resolve_right hxl)
    · have hxe : x ∈ p.edgeSet ℝ j.castSucc := by
        rw [aCK, hjl, hjs]
        exact hx
      have hh := (hp.ee0 k hk j
        (by simpa only [hjl] using hlk) (by simpa only [hjs] using hsl) ⟨hxT, hxe⟩).2
      rw [hjl, hjs] at hh
      exact Or.inr (hh.resolve_left hxl)
  have aij : convexHull ℝ S ∩ by5 ⊆ {(1, 0), (0, 1)} := by
    rintro x ⟨hxT, hxC⟩
    obtain ⟨y, hy, rfl⟩ := hTk.symm ▸ hxT
    obtain ⟨z, hz, hzy⟩ := hCl.symm ▸ hxC
    have hyC : y ∈ Cl := f.injective hzy ▸ hz
    rcases hinter ⟨hy, hyC⟩ with hy | hy
    · exact Or.inl (by rw [hy, hfp])
    · exact Or.inr (show f y = (0, 1) by rw [hy, hfs])
  have agu (j : Fin (n + 2)) (hj : p j ∈ Tk) (hjU : f (p j) ∈ aFX) :
      f (p j) ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    obtain ⟨x, hx, hxj⟩ := hTl.symm ▸ hjU
    have hjT : p j ∈ Tl := f.injective hxj ▸ hx
    have hjC : p j ∈ Cl := by
      have hh : p j ∈ aBo p l ∩ aul p :=
        ⟨hjT, e6B p j⟩
      rw [hl.2.2] at hh
      exact hh
    exact aij ⟨hTk ▸ mem_image_of_mem f hj, hCl ▸ mem_image_of_mem f hjC⟩
  have hgen : S ∩ aFX ⊆ {(1, 0), (0, 1)} := by
    rintro x ⟨hx, hxU⟩
    rcases hx with rfl | rfl | rfl
    · exact agu k (subset_convexHull ℝ _ (by simp)) hxU
    · exact agu (ρ.symm k) (subset_convexHull ℝ _ (by simp [ρ])) hxU
    · exact agu (ρ k) (subset_convexHull ℝ _ (by simp [ρ])) hxU
  have e3G (i : Fin (n + 2)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last (n + 1)) :
      (ρ.symm i).val + 1 = i.val ∧ (ρ i).val = i.val + 1 := by
    obtain ⟨a, b, hai, hbi, hap, hbs, _⟩ := b8o i hi0 hil
    have h1 := congrArg Fin.val hai
    have h2 := congrArg Fin.val hbi
    have h3 := congrArg Fin.val hap
    have h4 := congrArg Fin.val hbs
    change a.val + 1 = i.val at h1
    change b.val = i.val at h2
    change a.val = (ρ.symm i).val at h3
    change b.val + 1 = (ρ i).val at h4
    omega
  obtain ⟨hkp, hks⟩ := e3G k hk.1 hk.2.1
  obtain ⟨hlpv, hlsv⟩ := e3G l hl.1 hl.2.1
  have hboth : ¬ ((1, 0) ∈ convexHull ℝ S ∧ (0, 1) ∈ convexHull ℝ S) := by
    rintro ⟨ha, hb⟩
    obtain ⟨a, haT, haf⟩ := hTk.symm ▸ ha
    obtain ⟨b, hbT, hbf⟩ := hTk.symm ▸ hb
    have bgS : a = p (ρ.symm l) := f.injective (haf.trans hfp.symm)
    have hbeq : b = p (ρ l) := f.injective (hbf.trans hfs.symm)
    have rVh := (hp.gOn k hk (ρ.symm l)).mp
      (bgS ▸ haT)
    have rVi := (hp.gOn k hk (ρ l)).mp (hbeq ▸ hbT)
    change ρ.symm l = k ∨ ρ.symm l = ρ.symm k ∨ ρ.symm l = ρ k at rVh
    change ρ l = k ∨ ρ l = ρ.symm k ∨ ρ l = ρ k at rVi
    have hne : l.val ≠ k.val := fun h => hlk (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases rVh with h | h | h <;> have hv := congrArg Fin.val h <;> omega
    · rcases rVi with h | h | h <;> have hv := congrArg Fin.val h <;> omega
  have htri : Tk ∩ Tl ⊆ Cl := by
    rintro x ⟨hxk, hxl⟩
    have hx := adoH S aij hgen hboth
      ⟨hTk ▸ mem_image_of_mem f hxk, hTl ▸ mem_image_of_mem f hxl⟩
    rcases hx with hx | hx
    · have heq := f.injective (hx.trans hfp.symm)
      exact Or.inl (heq ▸ right_mem_segment ℝ (p l) (p (ρ.symm l)))
    · have heq := f.injective (hx.trans hfs.symm)
      exact Or.inr (heq ▸ right_mem_segment ℝ (p l) (p (ρ l)))
  have hTlq : aBo q l = Tl := by
    change convexHull ℝ {q l, q (ρ.symm l), q (ρ l)} =
      convexHull ℝ {p l, p (ρ.symm l), p (ρ l)}
    rw [hq l hlk, hq (ρ.symm l) hpl, hq (ρ l) hsl]
  have hClq : segment ℝ (q l) (q (ρ.symm l)) ∪ segment ℝ (q l) (q (ρ l)) = Cl := by
    rw [hq l hlk, hq (ρ.symm l) hpl, hq (ρ l) hsl]
  refine ⟨hl.1, hl.2.1, ?_⟩
  change aBo q l ∩ aul q = _
  apply Subset.antisymm
  · rw [hTlq, hClq]
    rintro x ⟨hxl, hxG⟩
    by_cases hxk : x ∈ Tk
    · exact htri ⟨hxk, hxl⟩
    · have hold : x ∈ aul p :=
        by
          have hh : x ∈ aul q \ Tk := ⟨hxG, hxk⟩
          have hs : aul q \ Tk = aul p \ Tk :=
            adoM p k ht
          rw [hs] at hh
          exact hh.1
      have hh : x ∈ aBo p l ∩ aul p := ⟨hxl, hold⟩
      rw [hl.2.2] at hh
      exact hh
  · exact e6A q l hl.1 hl.2.1
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hr.crosscut_intersects_continuous_of_cyclic_order" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.crosscut_intersects_continuous_of_cyclic_order) $(Lean.mkIdent `hr))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
private theorem ggQ (b : Fin 2) : b = 0 ∨ b = 1 := by
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  exact hb.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
private theorem adpz {k : ℕ} (hk : 2 ≤ k)
    (U V : Prop) [Decidable U] [Decidable V] :
    let m := k - 1 + (if U then 1 else 0) + (if V then 1 else 0)
    let o := if U then 0 else 1
    ∃ e : Fin m ↪ Fin (k + 1), (∀ i, (e i).val = o + i.val) ∧
      (∀ i : Fin (k + 1), (∃ a, e a = i) ↔
        (i = 0 ∧ U) ∨ (i = Fin.last k ∧ V) ∨ (i ≠ 0 ∧ i ≠ Fin.last k)) ∧ 0 < m := by
  dsimp only
  let m := k - 1 + (if U then 1 else 0) + (if V then 1 else 0)
  let o := if U then 0 else 1
  have hbound : o + m ≤ k + 1 := by
    by_cases hU : U <;> by_cases hV : V <;> simp [m, o, hU, hV] <;> omega
  let e : Fin m ↪ Fin (k + 1) :=
    ⟨fun i => ⟨o + i.val, by have := i.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change o + i.val = o + j.val at hh
      omega⟩
  have hrange (i : Fin (k + 1)) :
      (∃ a, e a = i) ↔ o ≤ i.val ∧ i.val < o + m := by
    constructor
    · rintro ⟨a, rfl⟩
      change o ≤ o + a.val ∧ o + a.val < o + m
      have := a.isLt
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨i.val - o, by omega⟩, ?_⟩
      apply Fin.ext
      change o + (i.val - o) = i.val
      omega
  refine ⟨e, fun _ => rfl, ?_, ?_⟩
  · intro i
    rw [hrange]
    have hi := i.isLt
    by_cases hU : U <;> by_cases hV : V <;>
      simp only [m, o, hU, hV, if_true, if_false, ne_eq, Fin.ext_iff, Fin.val_zero,
        Fin.val_last, and_true, and_false, false_or] <;> omega
  · omega
private theorem adpA {k m : ℕ}
    (τ : Fin (k + 1) ≃ Fin (k + 1)) (B : Finset (Fin k))
    (e : Fin m ↪ Fin (k + 1))
    (hcover : ∀ i : Fin (k + 1), (∃ a, e a = i) ↔
      ∃ j : Fin k, j ∈ B ∧ (τ j.castSucc = i ∨ τ j.succ = i))
    (hunique : ∀ i : Fin (k + 1), ∀ a ∈ B, ∀ b ∈ B,
      (τ a.castSucc = i ∨ τ a.succ = i) →
      (τ b.castSucc = i ∨ τ b.succ = i) → a = b) :
    ∃ ι : {j : Fin k // j ∈ B} × Fin 2 ≃ Fin m,
      (∀ a, e (ι (a, 0)) = τ a.val.castSucc) ∧
      (∀ a, e (ι (a, 1)) = τ a.val.succ) ∧
      ∃ M : Fin m → Fin m, Function.Involutive M ∧ (∀ i, M i ≠ i) ∧
        (∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b)) ∧
        (∀ i j, j ≠ i → j ≠ M i → (ι.symm i).1 ≠ (ι.symm j).1) ∧ Even m := by
  classical
  let endpoint := fun x : {j : Fin k // j ∈ B} × Fin 2 =>
    if x.2 = 0 then τ x.1.val.castSucc else τ x.1.val.succ
  have hinc (x : {j : Fin k // j ∈ B} × Fin 2) :
      τ x.1.val.castSucc = endpoint x ∨ τ x.1.val.succ = endpoint x := by
    by_cases h : x.2 = 0
    · exact Or.inl (by simp only [endpoint, if_pos h])
    · exact Or.inr (by simp only [endpoint, if_neg h])
  have hexists (x : {j : Fin k // j ∈ B} × Fin 2) : ∃ i, e i = endpoint x :=
    (hcover _).mpr ⟨x.1.val, x.1.property, hinc x⟩
  let f := fun x : {j : Fin k // j ∈ B} × Fin 2 => Classical.choose (hexists x)
  have hf (x : {j : Fin k // j ∈ B} × Fin 2) : e (f x) = endpoint x :=
    Classical.choose_spec (hexists x)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ heq
      have hep : endpoint (a, b) = endpoint (a', b') :=
        (hf _).symm.trans ((congrArg e heq).trans (hf _))
      have ha : a = a' := Subtype.ext (hunique _ a.val a.property a'.val a'.property
        (hinc (a, b)) (hep.symm ▸ hinc (a', b')))
      subst a'
      congr 1
      rcases ggQ b with rfl | rfl <;>
        rcases ggQ b' with rfl | rfl
      · rfl
      · have hv := congrArg Fin.val (τ.injective (by
          simpa only [endpoint, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false]
            using hep))
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · have hv := congrArg Fin.val (τ.injective (by
          simpa only [endpoint, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false]
            using hep))
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · rfl
    · intro i
      obtain ⟨j, hj, he⟩ := (hcover (e i)).mp ⟨i, rfl⟩
      rcases he with he | he
      · refine ⟨(⟨j, hj⟩, 0), e.injective ((hf _).trans ?_)⟩
        simpa only [endpoint, if_pos rfl] using he
      · refine ⟨(⟨j, hj⟩, 1), e.injective ((hf _).trans ?_)⟩
        simpa only [endpoint, show (1 : Fin 2) ≠ 0 by decide, if_false] using he
  let ι := Equiv.ofBijective f hbij
  let S : {j : Fin k // j ∈ B} × Fin 2 ≃ {j : Fin k // j ∈ B} × Fin 2 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
  let M : Fin m → Fin m := fun i => ι (S (ι.symm i))
  have hS (x : {j : Fin k // j ∈ B} × Fin 2) : S (S x) = x := by
    obtain ⟨a, b⟩ := x
    change (a, Equiv.swap 0 1 (Equiv.swap 0 1 b)) = (a, b)
    rw [Equiv.swap_apply_self]
  have hM : Function.Involutive M := by
    intro i
    dsimp only [M]
    rw [ι.symm_apply_apply, hS, ι.apply_symm_apply]
  have avi (a : {j : Fin k // j ∈ B}) (b : Fin 2) :
      M (ι (a, b)) = ι (a, Equiv.swap 0 1 b) := by
    dsimp only [M]
    rw [ι.symm_apply_apply]
    rfl
  have hne (i : Fin m) : M i ≠ i := by
    intro heq
    have heq' : S (ι.symm i) = ι.symm i :=
      ι.injective (heq.trans (ι.apply_symm_apply i).symm)
    have hb := congrArg Prod.snd heq'
    change Equiv.swap 0 1 (ι.symm i).2 = (ι.symm i).2 at hb
    rcases ggQ (ι.symm i).2 with h0 | h1
    · rw [h0, Equiv.swap_apply_left] at hb
      have := congrArg Fin.val hb
      omega
    · rw [h1, Equiv.swap_apply_right] at hb
      have := congrArg Fin.val hb
      omega
  refine ⟨ι, ?_, ?_, M, hM, hne, avi, ?_, ?_⟩
  · intro a
    simpa only [ι, Equiv.ofBijective_apply, endpoint, if_pos rfl] using hf (a, 0)
  · intro a
    simpa only [ι, Equiv.ofBijective_apply, endpoint, show (1 : Fin 2) ≠ 0 by decide,
      if_false] using hf (a, 1)
  · intro i j hji hjM heq
    obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
    obtain ⟨⟨a', b'⟩, rfl⟩ := ι.surjective j
    simp only [ι.symm_apply_apply] at heq
    change a = a' at heq
    subst a'
    rcases ggQ b with rfl | rfl <;>
      rcases ggQ b' with rfl | rfl
    · exact hji rfl
    · exact hjM (by simpa only [Equiv.swap_apply_left] using (avi a 0).symm)
    · exact hjM (by simpa only [Equiv.swap_apply_right] using (avi a 1).symm)
    · exact hji rfl
  · have hc := Fintype.card_congr ι
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact ⟨Fintype.card {j : Fin k // j ∈ B}, by omega⟩
private theorem adpB {k m : ℕ} (B : Finset (Fin k))
    (ι : {j : Fin k // j ∈ B} × Fin 2 ≃ Fin m) (M : Fin m → Fin m)
    (avi : ∀ a b, M (ι (a, b)) = ι (a, Equiv.swap 0 1 b)) (i : Fin m) :
    (i = ι ((ι.symm i).1, 0) ∧ M i = ι ((ι.symm i).1, 1)) ∨
      (i = ι ((ι.symm i).1, 1) ∧ M i = ι ((ι.symm i).1, 0)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
  simp only [ι.symm_apply_apply]
  rcases ggQ b with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa only [Equiv.swap_apply_left] using avi a 0⟩
  · exact Or.inr ⟨rfl, by simpa only [Equiv.swap_apply_right] using avi a 1⟩
private theorem adpC {k : ℕ}
    (τ : Fin (k + 1) ≃ Fin (k + 1)) (B : Finset (Fin k))
    (hunique : ∀ i : Fin (k + 1), ∀ a ∈ B, ∀ b ∈ B,
      (τ a.castSucc = i ∨ τ a.succ = i) →
      (τ b.castSucc = i ∨ τ b.succ = i) → a = b)
    (a b : {j : Fin k // j ∈ B}) (hne : a ≠ b) :
    a.val.val + 1 < b.val.val ∨ b.val.val + 1 < a.val.val := by
  have ayF (x y : {j : Fin k // j ∈ B}) (hxy : x ≠ y)
      (h : x.val.val + 1 = y.val.val) : False := by
    apply hxy
    apply Subtype.ext
    exact hunique (τ x.val.succ) x.val x.property y.val y.property (Or.inr rfl)
      (Or.inl (congrArg τ (Fin.ext h.symm)))
  have hab : a.val.val ≠ b.val.val := fun h => hne (Subtype.ext (Fin.ext h))
  have hleft : a.val.val + 1 ≠ b.val.val := ayF a b hne
  have hright : b.val.val + 1 ≠ a.val.val := ayF b a hne.symm
  omega
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
open scoped Classical in
theorem aq8.adov {n k : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (hk : 2 ≤ k)
    (c : Fin (k + 1) ↪ Fin (n + 2))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (hadj : c (Fin.last k) = (finRotate (n + 2)).symm (c 0) ∨
      c (Fin.last k) = finRotate (n + 2) (c 0))
    (diy : (if c (Fin.last k) = (finRotate (n + 2)).symm (c 0)
      then finRotate (n + 2) (c 0) else (finRotate (n + 2)).symm (c 0)) ∉ range c) :
    let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
    let u := c 0
    let v := c (Fin.last k)
    let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
      else (finRotate (n + 2)).symm u
    let z := if v = (finRotate (n + 2)).symm u then (finRotate (n + 2)).symm v
      else finRotate (n + 2) v
    let I := awZ r
    let O := aHy r
    let U := AffineMap.lineMap (p u) (p w) (1 / 2 : ℝ) ∈ I
    let V := AffineMap.lineMap (p v) (p z) (1 / 2 : ℝ) ∈ I
    amq r →
    r.boundary ℝ ∩ aul p = range r ∪ segment ℝ (p v) (p u) →
    p 0 ∈ O → p (Fin.last (n + 1)) ∈ O →
    (∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k →
      ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
        IsOpen W ∧ r i ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
        A ∪ B = W \ r.boundary ℝ ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
          (p ((finRotate (n + 2)).symm (c i))) t ∈ A) ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (r i)
          (p (finRotate (n + 2) (c i))) t ∈ B)) →
    let m := k - 1 + (if U then 1 else 0) + (if V then 1 else 0)
    let o := if U then 0 else 1
    ∃ e : Fin m ↪ Fin (k + 1), (∀ i, (e i).val = o + i.val) ∧
      ∃ M : Fin m → Fin m,
        let T := fun i => anj p '' Icc
          (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
          (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
        let S := fun i => anj p '' Ioo
          (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
          (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
        let γ := fun i (t : ℝ) => anj p
          (AffineMap.lineMap ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) t)
        fzS M ∧ Even m ∧ 2 ≤ m ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          (AffineMap.lineMap (p u) (p w) t ∈ I ↔ U) ∧
          (AffineMap.lineMap (p u) (p w) t ∈ O ↔ ¬ U) ∧
          (AffineMap.lineMap (p v) (p z) t ∈ I ↔ V) ∧
          (AffineMap.lineMap (p v) (p z) t ∈ O ↔ ¬ V)) ∧
        (¬ U → p w ∈ O) ∧
        (∀ i, e i = 0 → p w ∈ S i) ∧ (∀ i, S i ⊆ I) ∧
        (∀ i, T i ∩ r.boundary ℝ = {r (e i), r (e (M i))}) ∧
        (∀ i, ∃ ell : ℕ, ∃ q : Polygon E (ell + 2),
          ell + 1 = Nat.dist (c (e i)).val (c (e (M i))).val ∧
          aq8 q ∧ q 0 = p (c (e i)) ∧
          q (Fin.last (ell + 1)) = p (c (e (M i))) ∧
          (∀ j : Fin (ell + 2), q j = anj p
            (if c (e i) < c (e (M i)) then ((c (e i)).val : ℝ) + j.val
              else ((c (e i)).val : ℝ) - j.val)) ∧
          (∀ t ∈ Icc (0 : ℝ) (ell + 1 : ℕ), anj q t =
            anj p (if c (e i) < c (e (M i))
              then ((c (e i)).val : ℝ) + t else ((c (e i)).val : ℝ) - t)) ∧
          aul q = T i ∧
          aul q \ {p (c (e i)), p (c (e (M i)))} = S i) ∧
        (∀ i j, j ≠ i → j ≠ M i → Disjoint (T i) (T j)) ∧
        (∀ i, T (M i) = T i) ∧ (∀ i, S (M i) = S i) ∧
        (∀ i t, γ (M i) t = γ i (1 - t)) := by
  classical
  dsimp only
  intro hr kS fO hlast mD
  let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
  let u := c 0
  let v := c (Fin.last k)
  let w := if v = (finRotate (n + 2)).symm u then finRotate (n + 2) u
    else (finRotate (n + 2)).symm u
  let z := if v = (finRotate (n + 2)).symm u then (finRotate (n + 2)).symm v
    else finRotate (n + 2) v
  let U := AffineMap.lineMap (p u) (p w) (1 / 2 : ℝ) ∈ awZ r
  let V := AffineMap.lineMap (p v) (p z) (1 / 2 : ℝ) ∈ awZ r
  let m := k - 1 + (if U then 1 else 0) + (if V then 1 else 0)
  let o := if U then 0 else 1
  obtain ⟨τ, B, hτ, hB, hcover, hunique, _, bAh, hwO, hwI⟩ :=
    hp.adom hdim hk c hint hadj diy
      hr kS fO hlast mD
  obtain ⟨e, he, eS0, a2D⟩ := adpz hk U V
  obtain ⟨ι, hι0, hι1, M, hM, hne, avi, nsN, heven⟩ :=
    adpA τ B e (fun i => (eS0 i).trans (hcover i)) hunique
  have htwo : 2 ≤ m := by obtain ⟨a, ha⟩ := heven; omega
  let key := fun i => (ι.symm i).1
  let T := fun i => anj p '' Icc
    (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
    (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
  let S := fun i => anj p '' Ioo
    (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
    (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
  let γ := fun i (t : ℝ) => anj p
    (AffineMap.lineMap ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) t)
  have hbounds (i : Fin m) :
      min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) =
        ((c (τ (key i).val.castSucc)).val : ℝ) ∧
      max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) =
        ((c (τ (key i).val.succ)).val : ℝ) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := ι.surjective i
    rw [avi]
    simp only [key, ι.symm_apply_apply]
    have hle : ((c (τ a.val.castSucc)).val : ℝ) ≤ ((c (τ a.val.succ)).val : ℝ) := by
      exact_mod_cast (hτ (show a.val.castSucc < a.val.succ from by
        change a.val.val < a.val.val + 1; omega)).le
    rcases ggQ b with rfl | rfl
    · simp only [Equiv.swap_apply_left, hι0, hι1, min_eq_left hle, max_eq_right hle,
        and_self]
    · simp only [Equiv.swap_apply_right, hι0, hι1, min_eq_right hle, max_eq_left hle,
        and_self]
  have aKF (i : Fin m) :
      T i = anj p '' Icc
        ((c (τ (key i).val.castSucc)).val : ℝ) ((c (τ (key i).val.succ)).val : ℝ) ∧
      S i = anj p '' Ioo
        ((c (τ (key i).val.castSucc)).val : ℝ) ((c (τ (key i).val.succ)).val : ℝ) := by
    simp only [T, S, (hbounds i).1, (hbounds i).2, and_self]
  have hopen (i : Fin m) : S i ⊆ awZ r := by
    rw [(aKF i).2]
    exact (hB (key i).val).mp (key i).property
  have hci (i : Fin m) : c (e i) ≠ c (e (M i)) := fun h =>
    hne i (e.injective (c.injective h)).symm
  have hq (i : Fin m) :
      ∃ ell : ℕ, ∃ q : Polygon E (ell + 2),
        ell + 1 = Nat.dist (c (e i)).val (c (e (M i))).val ∧
        aq8 q ∧ q 0 = p (c (e i)) ∧
        q (Fin.last (ell + 1)) = p (c (e (M i))) ∧
        (∀ j : Fin (ell + 2), q j = anj p
          (if c (e i) < c (e (M i)) then ((c (e i)).val : ℝ) + j.val
            else ((c (e i)).val : ℝ) - j.val)) ∧
        (∀ t ∈ Icc (0 : ℝ) (ell + 1 : ℕ), anj q t =
          anj p (if c (e i) < c (e (M i))
            then ((c (e i)).val : ℝ) + t else ((c (e i)).val : ℝ) - t)) ∧
        aul q = T i ∧
        aul q \ {p (c (e i)), p (c (e (M i)))} = S i :=
    hp.nso (c (e i)) (c (e (M i))) (hci i)
  have bcq (i : Fin m) : T i ∩ r.boundary ℝ = {r (e i), r (e (M i))} := by
    obtain ⟨ell, q, _, _, _, _, _, _, hT, hS⟩ := hq i
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      have hxS : x ∈ S i := hS ▸ ⟨hT.symm ▸ hx.1, hn⟩
      exact (hopen i hxS).1 hx.2
    · rintro x (rfl | rfl)
      · exact ⟨⟨(c (e i)).val, ⟨min_le_left _ _, le_max_left _ _⟩,
          bsb p _⟩, cDn r _⟩
      · exact ⟨⟨(c (e (M i))).val, ⟨min_le_right _ _, le_max_right _ _⟩,
          bsb p _⟩, cDn r _⟩
  have hindex (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n + 1 from by omega)⟩
  have hdom (i : Fin m) {t : ℝ}
      (ht : t ∈ Icc (min ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))
        (max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ))) :
      t ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨(le_min (hindex (c (e i))).1 (hindex (c (e (M i)))).1).trans ht.1,
      ht.2.trans (max_le (hindex (c (e i))).2 (hindex (c (e (M i)))).2)⟩
  have horder (i j : Fin m) (hs : (key i).val.val + 1 < (key j).val.val) :
      max ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) <
        min ((c (e j)).val : ℝ) ((c (e (M j))).val : ℝ) := by
    rw [(hbounds i).2, (hbounds j).1]
    exact_mod_cast hτ (show (key i).val.succ < (key j).val.castSucc from hs)
  have hdis (i j : Fin m) (hji : j ≠ i) (hjM : j ≠ M i) : Disjoint (T i) (T j) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hab := hp.dGH (hdom i ha) (hdom j hb) hba.symm
    subst b
    rcases adpC τ B hunique (key i) (key j)
      (nsN i j hji hjM) with hs | hs
    · exact (not_lt_of_ge (hb.1.trans ha.2)) (horder i j hs)
    · exact (not_lt_of_ge (ha.1.trans hb.2)) (horder j i hs)
  have aak (i : Fin m) : γ i '' Ioo (0 : ℝ) 1 ⊆ S i := by
    rintro x ⟨t, ht, rfl⟩
    refine ⟨AffineMap.lineMap ((c (e i)).val : ℝ) ((c (e (M i))).val : ℝ) t, ?_, rfl⟩
    have hv : (c (e i)).val ≠ (c (e (M i))).val := fun h => hci i (Fin.ext h)
    have hreal : ((c (e i)).val : ℝ) ≠ ((c (e (M i))).val : ℝ) := by exact_mod_cast hv
    rcases lt_or_gt_of_ne hreal with hab | hba
    · simp only [min_eq_left hab.le, max_eq_right hab.le, mem_Ioo,
        AffineMap.lineMap_apply_ring]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) ht.1,
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht.2)]
    · simp only [min_eq_right hba.le, max_eq_left hba.le, mem_Ioo,
        AffineMap.lineMap_apply_ring]
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hba) ht.1,
        mul_pos (sub_pos.mpr hba) (sub_pos.mpr ht.2)]
  have hΓ : Ql (anj p) :=
    (f2H (p := fun _ : Unit => p)
      (fun _ => continuous_const)).comp
      ((continuous_const : Ql (fun _ : ℝ => ())).prodMk continuous_id)
  have adpD : StrictMono (fun i : Fin m => (e i).val) := by
    intro i j hij
    change (e i).val < (e j).val
    rw [he, he]
    exact Nat.add_lt_add_left hij o
  have hnon : fzS M := by
    refine ⟨hM, hne, ?_⟩
    intro a b hab e6C nsO
    obtain ⟨ell, q, _, hs, hq0, hq1, _, _, hT, hS⟩ := hq a
    have hdist (x : Fin m) (hx : a ≤ x) :
        atr (e a) (e x) = (e x).val - (e a).val :=
      Fin.sub_val_of_le (adpD.monotone hx)
    have hf0 : γ b 0 = r (e b) := by
      simp only [γ, AffineMap.lineMap_apply_zero, bsb]; rfl
    have hf1 : γ b 1 = r (e (M b)) := by
      simp only [γ, AffineMap.lineMap_apply_one, bsb]; rfl
    obtain ⟨t, ht, hx⟩ := hr.crosscut_intersects_continuous_of_cyclic_order hs hdim
      (e a) (e (M a)) (e b) (e (M b)) hq0 hq1 (hS.symm ▸ hopen a) (γ b)
      (hΓ.comp AffineMap.lineMap_continuous).continuousOn hf0 hf1
      ((aak b).trans (hopen b))
      (by rw [hdist b hab.le, he, he]; omega)
      (by rw [hdist b hab.le, hdist (M a) (hab.trans e6C).le, he, he, he]; omega)
      (by rw [hdist (M a) (hab.trans e6C).le,
        hdist (M b) ((hab.trans e6C).trans nsO).le, he, he, he]; omega)
    have hxA : γ b t ∈ T a := hT ▸ hx.1
    have hxB : γ b t ∈ T b := by
      obtain ⟨u, hu, heq⟩ := aak b ⟨t, ht, rfl⟩
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, heq⟩
    exact Set.disjoint_left.mp (hdis a b (ne_of_gt hab) (ne_of_lt e6C)) hxA hxB
  refine ⟨e, he, M, hnon, heven, htwo, bAh, hwO, ?_, hopen, bcq, hq, hdis, ?_, ?_, ?_⟩
  · intro i hi
    change p w ∈ S i
    rw [(aKF i).2]
    apply hwI (key i).val (key i).property
    rcases adpB B ι M avi i with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl ((hι0 (key i)).symm.trans ((congrArg e h0).symm.trans hi))
    · exact Or.inr ((hι1 (key i)).symm.trans ((congrArg e h1).symm.trans hi))
  · intro i
    change T (M i) = T i
    dsimp only [T]
    rw [hM i, min_comm ((c (e (M i))).val : ℝ) ((c (e i)).val : ℝ),
      max_comm ((c (e (M i))).val : ℝ) ((c (e i)).val : ℝ)]
  · intro i
    change S (M i) = S i
    dsimp only [S]
    rw [hM i, min_comm ((c (e (M i))).val : ℝ) ((c (e i)).val : ℝ),
      max_comm ((c (e (M i))).val : ℝ) ((c (e i)).val : ℝ)]
  · intro i t
    change γ (M i) t = γ i (1 - t)
    simp only [γ, hM i, AffineMap.lineMap_apply_one_sub]
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qd Real (Fin 2)
theorem mpM {M : Type*} [Qe M] [T2Space M]
    {h : M → Real} {c r η : Real}
    (e : Qb E2 M) (hr : 0 < r)
    (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (F : Fin 2 → Qb (Real × Real) M)
    (a b a₀ b₀ : Fin 2 → Real) (hη : 0 < η)
    (hchain : ∀ i, a i < a₀ i ∧ a₀ i < b₀ i ∧ b₀ i < b i)
    (afm : ∀ i, Icc (a i) (b i) ×ˢ Icc (-η) η ⊆ (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → h (F i z) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (agO : (⋃ i, F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {c}) \ e '' aiU r)
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real))) =
        {F i (a₀ i, 0), F i (b₀ i, 0)})
    (sW : h ⁻¹' Icc (c - η) (c + η) ⊆ e '' aiU r ∪
      ⋃ i, F i '' (Icc (a i) (b i) ×ˢ Icc (-η) η)) :
    ∃ (δ : Real) (L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2))
        (A B : Fin 2 → Real → Real),
      0 < δ ∧ δ < η ∧ δ < r ^ 2 ∧
      (∀ k, F k.1 (bng a₀ b₀ k, 0) = e (contact r (L k))) ∧
      (∀ i, A i 0 = a₀ i ∧ B i 0 = b₀ i) ∧
      ∀ t ∈ Icc (-δ) δ,
        (∀ i, ContinuousAt (A i) t ∧ ContinuousAt (B i) t ∧
          a i < A i t ∧ A i t < B i t ∧ B i t < b i ∧
          (Icc (A i t) (B i t) ×ˢ ({t} : Set Real) ⊆ (F i).source) ∧
          F i (A i t, t) = e (bbf r t (L (i, 0))) ∧
          F i (B i t, t) = e (bbf r t (L (i, 1))) ∧
          (∀ s ∈ Icc (a i) (b i),
            F i (s, t) ∉ e '' aiU r ↔ s ∈ Icc (A i t) (B i t))) ∧
        ((h ⁻¹' {c + t}) \ e '' aiU r) =
          ⋃ i, F i '' (Icc (A i t) (B i t) ×ˢ ({t} : Set Real)) := by
  classical
  let U := e '' aiU r
  let C := e '' agC r
  let m : Fin 2 → Real := fun i => (a₀ i + b₀ i) / 2
  have hU : IsOpen U := e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)
  have hC : IsClosed C := ((gNM hr.le).image_of_continuousOn
    (e.continuousOn.mono hrs)).isClosed
  have hzero : (0 : Real) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  have hsource (i : Fin 2) : Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact afm i ⟨hs, hzero⟩
  have cQ (i : Fin 2) : Icc (a₀ i) (b₀ i) ⊆ Icc (a i) (b i) :=
    fun _ hs => ⟨(hchain i).1.le.trans hs.1, hs.2.trans (hchain i).2.2.le⟩
  have dpj (i : Fin 2) : Icc (a₀ i) (b₀ i) ×ˢ ({0} : Set Real) ⊆ (F i).source :=
    (prod_mono (cQ i) Subset.rfl).trans (hsource i)
  obtain ⟨L, hL⟩ := zLO e r F a₀ b₀
    (fun i => (hchain i).2.1) dpj hdisjoint rP
  let u (k : Fin 2 × Fin 2) := eYY e (F k.1) r (L k)
  let lo (k : Fin 2 × Fin 2) := if k.2 = 0 then a k.1 else m k.1
  let hi (k : Fin 2 × Fin 2) := if k.2 = 0 then m k.1 else b k.1
  have hmid (i : Fin 2) : a₀ i < m i ∧ m i < b₀ i := by
    dsimp [m]
    constructor <;> linarith [(hchain i).2.1]
  have hep (k : Fin 2 × Fin 2) :
      (bng a₀ b₀ k, 0) ∈ (F k.1).source := by
    apply dpj k.1
    refine ⟨?_, rfl⟩
    unfold bng
    split_ifs <;> exact ⟨by linarith [(hchain k.1).2.1],
      by linarith [(hchain k.1).2.1]⟩
  have hbounds (k : Fin 2 × Fin 2) :
      lo k < bng a₀ b₀ k ∧ bng a₀ b₀ k < hi k := by
    dsimp [lo, hi, bng]
    split_ifs
    · exact ⟨(hchain k.1).1, (hmid k.1).1⟩
    · exact ⟨(hmid k.1).2, (hchain k.1).2.2⟩
  choose d hd hdr hu0 jU using fun k : Fin 2 × Fin 2 =>
    zLP e (F k.1) hr hrs zF (ju k.1)
      (L k) (hep k) (hbounds k).1 (hbounds k).2 (hL k)
  have aae : ∀ᶠ t in 𝓝 (0 : Real), ∀ k,
      ContinuousAt (u k) t ∧ u k t ∈ Ioo (lo k) (hi k) ∧
      (u k t, t) ∈ (F k.1).source ∧ F k.1 (u k t, t) = e (bbf r t (L k)) := by
    apply Filter.eventually_all.mpr
    intro k
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : Real) ∈ Ioo (-d k) (d k)
      from ⟨by linarith [hd k], hd k⟩)] with t ht
    exact jU k t (Ioo_subset_Icc_self ht)
  have sO (i : Fin 2) (s : Real) (hs : s ∈ Icc (a i) (b i)) :
      ContinuousAt (fun t => F i (s, t)) 0 :=
    ((F i).continuousOn.continuousAt ((F i).open_source.mem_nhds
      (hsource i (show (s, 0) ∈ Icc (a i) (b i) ×ˢ ({0} : Set Real) from ⟨hs, rfl⟩)))).comp
      (f := fun t : Real => (s, t)) (continuous_const.prodMk continuous_id).continuousAt
  have clt : ∀ᶠ t in 𝓝 (0 : Real), ∀ i,
      F i (a i, t) ∈ U ∧ F i (b i, t) ∈ U ∧ F i (m i, t) ∉ C := by
    apply Filter.eventually_all.mpr
    intro i
    have hc := hchain i
    have hab := hc.1.trans (hc.2.1.trans hc.2.2)
    have hm := hmid i
    obtain ⟨ha, hb, hmC⟩ := zLQ e hr hrs zF F a b a₀ b₀
      hchain hsource ju hdisjoint agO rP i
    filter_upwards [(sO i (a i) ⟨le_rfl, hab.le⟩).eventually (hU.mem_nhds ha),
      (sO i (b i) ⟨hab.le, le_rfl⟩).eventually (hU.mem_nhds hb),
      (sO i (m i) ⟨hc.1.le.trans hm.1.le, hm.2.le.trans hc.2.2.le⟩).eventually
        (hC.isOpen_compl.mem_nhds hmC)] with t ha hb hmC
    exact ⟨ha, hb, hmC⟩
  obtain ⟨ε, hε, b4e⟩ := Metric.mem_nhds_iff.mp (aae.and clt)
  let δ := min ε (min η (r ^ 2)) / 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hδ : 0 < δ := half_pos (lt_min hε (lt_min hη hr2))
  have hδε : δ < ε :=
    (half_lt_self (lt_min hε (lt_min hη hr2))).trans_le (min_le_left _ _)
  have hδη : δ < η :=
    (half_lt_self (lt_min hε (lt_min hη hr2))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : δ < r ^ 2 :=
    (half_lt_self (lt_min hε (lt_min hη hr2))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  let A (i : Fin 2) := u (i, 0)
  let B (i : Fin 2) := u (i, 1)
  refine ⟨δ, L, A, B, hδ, hδη, hδr, hL, ?_, ?_⟩
  · intro i
    exact ⟨hu0 (i, 0), hu0 (i, 1)⟩
  intro t ht
  have htδ : |t| ≤ δ := abs_le.mpr ht
  have htη : t ∈ Icc (-η) η := abs_le.mp (htδ.trans hδη.le)
  have htr : |t| < r ^ 2 := htδ.trans_lt hδr
  have iJ := b4e (show t ∈ ball (0 : Real) ε by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact htδ.trans_lt hδε)
  have c3X (i : Fin 2) : a i < A i t ∧ A i t < m i ∧
      m i < B i t ∧ B i t < b i :=
    ⟨(iJ.1 (i, 0)).2.1.1, (iJ.1 (i, 0)).2.1.2,
      (iJ.1 (i, 1)).2.1.1, (iJ.1 (i, 1)).2.1.2⟩
  have fq (i : Fin 2) (s : Real) (hs : s ∈ Icc (a i) (b i))
      (hf : F i (s, t) ∈ frontier U) : s = A i t ∨ s = B i t := by
    have hst : (s, t) ∈ (F i).source := afm i ⟨hs, htη⟩
    obtain ⟨j, hj⟩ := zLR e hr hrs zF htr
      ⟨hf, ju i (s, t) hst⟩
    let k := L.symm j
    have hjk : L k = j := L.apply_symm_apply j
    have hk := iJ.1 k
    have heq : F k.1 (u k t, t) = F i (s, t) := hk.2.2.2.trans (hjk ▸ hj)
    have hki : k.1 = i := by
      by_contra hn
      exact disjoint_left.mp (hdisjoint hn) ((F k.1).map_source hk.2.2.1)
        (heq ▸ (F i).map_source hst)
    have hst' : (s, t) ∈ (F k.1).source := by simpa only [hki] using hst
    have heq' : F k.1 (u k t, t) = F k.1 (s, t) := by simpa only [hki] using heq
    have zLS : (u k t, t) = (s, t) := (F k.1).injOn hk.2.2.1 hst' heq'
    have u7 : u k t = s := congrArg Prod.fst zLS
    have zLT : k.2 = 0 ∨ k.2 = 1 := by omega
    rcases zLT with hk0 | hk1
    · left
      have eRl : k = (i, 0) := Prod.ext hki hk0
      simpa only [eRl] using u7.symm
    · right
      have eRl : k = (i, 1) := Prod.ext hki hk1
      simpa only [eRl] using u7.symm
  have hiff (i : Fin 2) (s : Real) (hs : s ∈ Icc (a i) (b i)) :
      F i (s, t) ∉ U ↔ s ∈ Icc (A i t) (B i t) := by
    have hb := c3X i
    have hγ : Qs (fun s => F i (s, t)) (Icc (a i) (b i)) :=
      (F i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => afm i ⟨hs, htη⟩)
    apply zLU hU hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hγ
      (iJ.2 i).1 (iJ.2 i).2.1
      (fun hc => (iJ.2 i).2.2 (qvZ e hr hrs hc))
      (by rw [(iJ.1 (i, 0)).2.2.2]; exact qv0 e hr hrs htr _)
      (by rw [(iJ.1 (i, 1)).2.2.2]; exact qv0 e hr hrs htr _)
      (fq i) hs
  have hsub (i : Fin 2) : Icc (A i t) (B i t) ⊆ Icc (a i) (b i) :=
    fun s hs => ⟨(c3X i).1.le.trans hs.1, hs.2.trans (c3X i).2.2.2.le⟩
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨(iJ.1 (i, 0)).1, (iJ.1 (i, 1)).1, (c3X i).1,
      (c3X i).2.1.trans (c3X i).2.2.1, (c3X i).2.2.2, ?_,
      (iJ.1 (i, 0)).2.2.2, (iJ.1 (i, 1)).2.2.2, hiff i⟩
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hvt : v = t := hv
    subst v
    exact afm i ⟨hsub i hs, htη⟩
  · ext q
    constructor
    · rintro ⟨a9a, bDc⟩
      have bGH : q ∈ h ⁻¹' Icc (c - η) (c + η) := by
        change h q = c + t at a9a
        change c - η ≤ h q ∧ h q ≤ c + η
        constructor <;> linarith [htη.1, htη.2]
      obtain ⟨i, ⟨s, v⟩, ⟨hs, hv⟩, heq⟩ :=
        mem_iUnion.mp ((sW bGH).resolve_left bDc)
      have iIV := ju i (s, v) (afm i ⟨hs, hv⟩)
      have hvt : v = t := by
        rw [heq] at iIV
        change h q = c + t at a9a
        linarith
      subst v
      exact mem_iUnion_of_mem i ⟨(s, t), ⟨(hiff i s hs).mp (heq ▸ bDc), rfl⟩, heq⟩
    · intro hq
      obtain ⟨i, ⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ := mem_iUnion.mp hq
      have hvt : v = t := hv
      subst v
      exact ⟨ju i (s, t) (afm i ⟨hsub i hs, htη⟩),
        (hiff i s (hsub i hs)).mpr hs⟩
end Poincare.Manifold.kG.ahp
end
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c d : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
  (hd : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = d s)
theorem abAQ :
    ∃ (f g : E → E) (e : K.space ≃ₜ K.space),
      (K.aK3 c hc).n9 f ∧
      (K.aK3 d hd).n9 g ∧
      e.f8 ∧ e.symm.f8 ∧
      (∀ s : K.faces, f (c s) = d s) ∧
      (∀ s : K.faces, g (d s) = c s) ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      (∀ x : K.space, (e.symm x : E) = g x) := by
  classical
  let C := K.aK3 c hc
  let D := K.aK3 d hd
  let v : E → E := Function.extend c d (fun _ => 0)
  let w : E → E := Function.extend d c (fun _ => 0)
  have hv (s : K.faces) : v (c s) = d s :=
    (K.du0 c hc).extend_apply d _ s
  have hw (s : K.faces) : w (d s) = c s :=
    (K.du0 d hd).extend_apply c _ s
  have hCv : C.vertices = range c := K.e4d c hc
  have hDv : D.vertices = range d := K.e4d d hd
  have iXU : ∀ s ∈ C.faces, ∃ t ∈ D.faces,
      v '' (s : Set E) ⊆ (t : Set E) := by
    intro s hs
    obtain ⟨a, ha, hchain, rfl⟩ := (K.bwX c hc s).mp hs
    refine ⟨a.image d, (K.bwX d hd _).mpr
      ⟨a, ha, hchain, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i, hi, (hv i).symm⟩
  have iXV : ∀ s ∈ D.faces, ∃ t ∈ C.faces,
      w '' (s : Set E) ⊆ (t : Set E) := by
    intro s hs
    obtain ⟨a, ha, hchain, rfl⟩ := (K.bwX d hd s).mp hs
    refine ⟨a.image c, (K.bwX c hc _).mpr
      ⟨a, ha, hchain, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i, hi, (hw i).symm⟩
  have hleft : LeftInvOn w v C.vertices := by
    intro x hx
    obtain ⟨i, rfl⟩ := hCv.subset hx
    rw [hv, hw]
  have hright : RightInvOn w v D.vertices := by
    intro x hx
    obtain ⟨i, rfl⟩ := hDv.subset hx
    rw [hw, hv]
  obtain ⟨f, g, H, hf, hg, hfv, hgw, hH, hHi⟩ :=
    C.gWJ D (K.fxf c hc)
      v w iXU iXV hleft hright
  have hC : C.space = K.space := K.e4e c hc
  have hD : D.space = K.space := K.e4e d hd
  let e : K.space ≃ₜ K.space :=
    (Homeomorph.setCongr hC.symm).trans (H.trans (Homeomorph.setCongr hD))
  have he (x : K.space) : (e x : E) = f x :=
    hH ⟨x, hC.symm ▸ x.property⟩
  have hei (x : K.space) : (e.symm x : E) = g x :=
    hHi ⟨x, hD.symm ▸ x.property⟩
  refine ⟨f, g, e, hf, hg,
    ⟨f, ⟨C, K.fxf c hc, hC, hf⟩, he⟩,
    ⟨g, ⟨D, K.fxf d hd, hD, hg⟩, hei⟩,
    ?_, ?_, he, hei⟩
  · intro s
    exact (hfv (hCv.superset ⟨s, rfl⟩)).trans (hv s)
  · intro s
    exact (hgw (hDv.superset ⟨s, rfl⟩)).trans (hw s)
end Geometry.SimplicialComplex
end
section
theorem IsCoveringMap.abDQ
    {E X : Type*} [Qe E] [Qe X] {f : E → X}
    (hf : IsCoveringMap f) {x : X} {a b : E} (p : Path x x) (L : Path a b)
    (hL : ∀ t, f (L t) = p t) (hne : a ≠ b) : ¬p.Homotopic (Path.refl x) := by
  intro hp
  have hzero : p 0 = f a := by simpa using (hL 0).symm
  have hx : x = f a := by simpa using hzero
  have heq : L.toContinuousMap = hf.liftPath p.toContinuousMap a hzero :=
    (hf.eq_liftPath_iff' hzero).mpr ⟨funext hL, L.source⟩
  have j6 := hf.liftPath_apply_one_eq_of_homotopicRel hp a hzero hx
  rw [← heq] at j6
  change L 1 = hf.liftPath (ContinuousMap.const unitInterval x) a hx 1 at j6
  rw [hf.liftPath_const hx] at j6
  exact hne (by simpa using j6.symm)
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qg ι] (A : Qr ι)
theorem abDN
    (c : A.toPreAbstractSimplicialComplex.aAa)
    {u : ι} (w : A.pZ.Walk u u) (hw : c.dZL w ≠ 0) :
    ¬(A.gbM w).Homotopic (Path.refl _) := by
  obtain ⟨L, hL⟩ := A.abDO c w 0
  apply c.isCoveringMap.abDQ (A.gbM w) L hL
  intro heq
  have jU := congrArg (c.bundle.localTriv u).toOpenPartialHomeomorph heq
  have hmem := A.toPreAbstractSimplicialComplex.q8x
    u (A.singleton_mem u)
  have hleft (b : ZMod 2) := (c.bundle.localTriv u).toOpenPartialHomeomorph.right_inv
    (show (A.toPreAbstractSimplicialComplex.cWh u (A.singleton_mem u), b) ∈
      (c.bundle.localTriv u).target from ⟨hmem, Set.mem_univ _⟩)
  rw [hleft, hleft] at jU
  exact hw (by simpa using (congrArg Prod.snd jU).symm)
end AbstractSimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open Classical in
theorem m0C
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    {C L W : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    (H : C ≃ₜ K.space) (g : E → C) (hgc : Qs g K.space)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (hN : N.space = F '' (C \ interior L))
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      MapsTo (fun z => (g z : X)) (K.jZ p).space (interior C ∩ W))
    {beta : ℝ} (aam : 0 < beta) :
    let D := (fun z => (g z : X)) '' (N.space ∩ {z | beta ≤ f z})
    Qk D ∧ D ⊆ interior C ∩ W ∧
      D = (C \ interior L) ∩ {y | beta ≤ f (F y)} ∧
      D ∩ L = frontier L ∩ {y | beta ≤ f (F y)} := by
  classical
  let D := (fun z => (g z : X)) '' (N.space ∩ {z | beta ≤ f z})
  change Qk D ∧ D ⊆ interior C ∩ W ∧
    D = (C \ interior L) ∩ {y | beta ≤ f (F y)} ∧
    D ∩ L = frontier L ∩ {y | beta ≤ f (F y)}
  have m3c : N.space ⊆ K.space := zV hNK
  have hgF (y : X) (hy : y ∈ C) : (g (F y) : X) = y := by
    have h := hg (H ⟨y, hy⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  have hD : D = (C \ interior L) ∩ {y | beta ≤ f (F y)} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzN, hzf⟩, rfl⟩
      obtain ⟨t, ht, htz⟩ := hN.subset hzN
      change (g z : X) ∈ (C \ interior L) ∩ {y | beta ≤ f (F y)}
      rw [← htz, hgF t ht.1]
      refine ⟨ht, ?_⟩
      change beta ≤ f (F t)
      rw [htz]
      exact hzf
    · rintro ⟨hy, hyf⟩
      exact ⟨F y, ⟨hN.symm.subset (mem_image_of_mem F hy), hyf⟩, hgF y hy.1⟩
  have hcompact : Qk D := by
    let : CompactSpace N.space := isCompact_iff_compactSpace.mp
      (N.adC (hK.subset hNK))
    let T : Set N.space := {z | beta ≤ f z}
    have hT : IsClosed T := isClosed_Ici.preimage
      ((hf.continuousOn hK).mono m3c).domRestrict
    have hcont : Ql (fun z : N.space => (g z : X)) :=
      continuous_subtype_val.comp ((hgc.mono m3c).domRestrict)
    have himage : (fun z : N.space => (g z : X)) '' T = D := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z.property, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hzN, hzf⟩, rfl⟩
        exact ⟨⟨z, hzN⟩, hzf, rfl⟩
    rw [← himage]
    exact hT.isCompact.image hcont
  refine ⟨hcompact, ?_, hD, ?_⟩
  · rintro y ⟨z, ⟨hzN, hzf⟩, rfl⟩
    obtain ⟨p, hpK, hpA, O, _, hzO, hOS⟩ :=
      K.m1S hK hf A hzero ⟨z, m3c hzN⟩
        (aam.trans_le hzf).ne'
    exact ac6 p hpK hpA (hOS (mem_image_of_mem Subtype.val hzO))
  · rw [hD]
    ext y
    constructor
    · rintro ⟨⟨hy, hyf⟩, hyL⟩
      exact ⟨⟨subset_closure hyL, hy.2⟩, hyf⟩
    · rintro ⟨auv, hyf⟩
      have hyL := hL.frontier_subset auv
      exact ⟨⟨⟨hLC hyL, auv.2⟩, hyf⟩, hyL⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abfD
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    ∃ (n : ℕ) (f : Fin n → Finset E),
      Function.Injective f ∧ range f = K.faces \ A.faces ∧
      ∀ i j, f j ⊂ f i → j < i := by
  classical
  let F := hK.toFinset.filter (fun s ↦ s ∉ A.faces)
  let rel : Finset E → Finset E → Prop := fun s t ↦ s.card ≤ t.card
  let : Std.Total rel := ⟨fun s t ↦ le_total s.card t.card⟩
  let : IsTrans (Finset E) rel := ⟨fun _ _ _ hst htu ↦ le_trans hst htu⟩
  let l := F.toList.mergeSort (rel · ·)
  have hperm : l.Perm F.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr F.nodup_toList
  have mWS : l.Pairwise rel := List.pairwise_mergeSort' rel _
  have hmem (s : Finset E) : s ∈ l ↔ s ∈ K.faces \ A.faces := by
    rw [hperm.mem_iff]
    simp only [Finset.mem_toList, F, Finset.mem_filter, hK.mem_toFinset, mem_sdiff]
  let f : Fin l.length → Finset E := l.get
  have n8 (i : Fin l.length) : f i ∈ K.faces \ A.faces :=
    (hmem _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hmono : Monotone (fun i : Fin l.length ↦ (f i).card) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact mWS.rel_get_of_lt hij
  refine ⟨l.length, f, hnodup.injective_get, ?_, ?_⟩
  · ext s
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ n8 i,
      fun hs ↦ List.mem_iff_get.mp ((hmem s).mpr hs)⟩
  · intro i j hji
    by_contra hn
    exact (not_lt_of_ge (hmono (le_of_not_gt hn))) (Finset.card_lt_card hji)
theorem abfE
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {n : ℕ} (f : Fin n → Finset E) (q7 : range f = K.faces \ A.faces)
    (aeP : ∀ i j, f j ⊂ f i → j < i) :
    ∃ P : ℕ → SimplicialComplex ℝ E,
      Monotone P ∧ (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧ A ≤ P k) ∧
      P 0 = A ∧ P n = K ∧
      (∀ i : Fin n,
        (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (f i : Set E)) ∧
      ∀ i : Fin n, intrinsicFrontier ℝ (convexHull ℝ (f i : Set E)) ⊆ (P i.val).space := by
  classical
  have n8 (i : Fin n) : f i ∈ K.faces := (q7.subset ⟨i, rfl⟩).1
  let P (k : ℕ) : SimplicialComplex ℝ E :=
    { faces := {σ | σ ∈ K.faces ∧
        (σ ∈ A.faces ∨ ∃ i : Fin n, i.val < k ∧ f i = σ)}
      indep := fun hσ ↦ K.indep hσ.1
      isRelLowerSet_faces := by
        intro σ hσ
        refine ⟨K.nonempty_of_mem_faces hσ.1, ?_⟩
        intro τ hτσ hτ
        have hτK := K.down_closed hσ.1 hτσ hτ
        refine ⟨hτK, ?_⟩
        by_cases hτA : τ ∈ A.faces
        · exact Or.inl hτA
        · right
          rcases hσ.2 with hσA | ⟨i, hi, rfl⟩
          · exact False.elim (hτA (A.down_closed hσA hτσ hτ))
          · by_cases heq : τ = f i
            · exact ⟨i, hi, heq.symm⟩
            · obtain ⟨j, rfl⟩ := q7.symm.subset ⟨hτK, hτA⟩
              exact ⟨j, lt_trans (aeP i j
                (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩)) hi, rfl⟩
      inter_subset_convexHull := fun hσ hτ ↦ K.inter_subset_convexHull hσ.1 hτ.1 }
  have hPK (k : ℕ) : P k ≤ K := fun _ hσ ↦ hσ.1
  have hAP (k : ℕ) : A ≤ P k := fun _ hσ ↦ ⟨hAK hσ, Or.inl hσ⟩
  have hmon : Monotone P := by
    intro k l hkl σ hσ
    refine ⟨hσ.1, hσ.2.imp id ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans_le hkl, rfl⟩
  refine ⟨P, hmon, fun k ↦ ⟨hK.subset (hPK k), hPK k, hAP k⟩, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ (hAP 0)
    intro σ hσ
    rcases hσ.2 with hσ | ⟨i, hi, _⟩
    · exact hσ
    · exact False.elim (Nat.not_lt_zero _ hi)
  · apply le_antisymm (hPK n)
    intro σ hσ
    refine ⟨hσ, ?_⟩
    by_cases hσA : σ ∈ A.faces
    · exact Or.inl hσA
    · obtain ⟨i, rfl⟩ := q7.symm.subset ⟨hσ, hσA⟩
      exact Or.inr ⟨i, i.isLt, rfl⟩
  · intro i
    ext x
    constructor
    · intro hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hx
      rcases hσ.2 with hσA | ⟨j, hj, rfl⟩
      · exact Or.inl (zV (hAP _) (A.convexHull_subset_space hσA hxσ))
      · by_cases hji : j.val < i.val
        · exact Or.inl (mem_space_iff.mpr ⟨f j, ⟨n8 j, Or.inr ⟨j, hji, rfl⟩⟩, hxσ⟩)
        · have heq : j = i := Fin.ext (by omega)
          exact Or.inr (heq ▸ hxσ)
    · rintro (hx | hx)
      · exact zV (hmon (Nat.le_succ _)) hx
      · exact mem_space_iff.mpr
          ⟨f i, ⟨n8 i, Or.inr ⟨i, Nat.lt_succ_self _, rfl⟩⟩, hx⟩
  · intro i x hx
    obtain ⟨a, ha, kZ, hxa⟩ := K.iUn (n8 i) hx
    by_cases haA : a ∈ A.faces
    · exact zV (hAP _) (A.convexHull_subset_space haA hxa)
    · obtain ⟨k, rfl⟩ := q7.symm.subset ⟨ha, haA⟩
      exact mem_space_iff.mpr
        ⟨f k, ⟨n8 k, Or.inr ⟨k, aeP i k kZ, rfl⟩⟩, hxa⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Topology unitInterval
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
theorem aa24
    {X : Type*} [Qe X]
    (T : Qb X V3) (J P : Set V3) {ε : ℝ}
    (H : aCl J P ε) (G : I → X ≃ₜ X)
    (hJT : J ⊆ T.target)
    (oA : ∀ u, EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source) :
    ∀ u, MapsTo (G u) (T.symm '' interior J) (T.symm '' interior J) := by
  intro u x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzT := hJT (interior_subset hz)
  have hm : H.map u z ∈ interior J := by
    have h := ((H.map u).image_interior J).trans (congrArg interior (H.carrier u))
    exact h.subset (mem_image_of_mem (H.map u) hz)
  refine ⟨H.map u z, hm, ?_⟩
  rw [oA u (T.map_target hzT)]
  change T.symm (H.map u z) = T.symm (H.map u (T (T.symm z)))
  rw [T.right_inv hzT]
theorem iQE
    {X : Type*} [Qe X]
    (T : Qb X V3) (A : Set X) (J K P : Set V3)
    (ρ : ℝ) (hclosed : closedBall (0 : V3) ρ ⊆ interior J)
    (hJT : J ⊆ T.target)
    (hK : K = T '' (A ∩ T.source) ∩ J)
    (hP : P = K \ ball (0 : V3) ρ)
    {ε : ℝ} (H : aCl J P ε) (G : I → X ≃ₜ X)
    (oA : ∀ u, EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source)
    (hout : ∀ u, EqOn (G u) id (T.symm '' J)ᶜ)
    (auI : ∀ u, EqOn (G u) id (T.symm '' P)) :
    let S := T.symm '' closedBall (0 : V3) ρ
    Qk S ∧ Qk (S ∪ G 1 '' S) ∧
      S ∪ G 1 '' S ⊆ T.symm '' interior J ∧
      ∀ u, EqOn (G u) id (A \ S) := by
  dsimp only
  obtain ⟨hS, hSJ, hfix⟩ := aa2Z T A J K P ρ
    hclosed hJT hK hP (fun u => G u) hout auI
  refine ⟨hS, hS.union (hS.image (G 1).continuous), ?_, hfix⟩
  apply union_subset hSJ
  rintro x ⟨y, hy, rfl⟩
  exact aa24 T J P H G hJT oA 1 (hSJ hy)
end Geometry
end
section
namespace PreAbstractSimplicialComplex.afK
variable {α β : Type*}
theorem aa3i (i : α ↪ β) :
    Function.Injective (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap :=
  LinearMap.dualMap_injective_of_surjective
    (LinearMap.funLeft_surjective_of_injective _ _ i i.injective)
open Classical in
theorem aa3j (i : α ↪ β)
    (c : Module.Dual (ZMod 2) (α → ZMod 2)) {b : β} (hb : b ∉ Set.range i) :
    (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap c (Pi.single b 1) = 0 := by
  have hzero : (fun x => (Pi.single b 1 : β → ZMod 2) (i x)) = (0 : α → ZMod 2) := by
    funext x
    have hi : i x ≠ b := fun h => hb ⟨x, h⟩
    simp only [Pi.single_apply, if_neg hi, Pi.zero_apply]
  change c (fun x => (Pi.single b 1 : β → ZMod 2) (i x)) = 0
  rw [hzero, map_zero]
open Classical in
theorem aa3k [Finite β] (i : α ↪ β)
    (c : Module.Dual (ZMod 2) (β → ZMod 2)) :
    c ∈ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap ↔
      ∀ b : β, b ∉ Set.range i → c (Pi.single b 1) = 0 := by
  let : Fintype β := Fintype.ofFinite β
  constructor
  · rintro ⟨d, rfl⟩ b hb
    exact aa3j i d hb
  · intro hsupport
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective
      (LinearMap.funLeft (ZMod 2) (ZMod 2) i)
      (LinearMap.funLeft_surjective_of_injective _ _ i i.injective)]
    apply (Submodule.mem_dualAnnihilator c).mpr
    intro f hf
    have hfzero : LinearMap.funLeft (ZMod 2) (ZMod 2) i f = 0 := hf
    rw [gTS]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b ∈ Set.range i
    · obtain ⟨a, rfl⟩ := hb
      have hz : f (i a) = 0 := congrFun hfzero a
      rw [hz, zero_mul]
    · rw [hsupport b hb, mul_zero]
end PreAbstractSimplicialComplex.afK
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qm ι)
open Classical in
theorem aa25
    (B : Triangle A → Prop)
    (k9 : ∀ t : Triangle A,
      (cED A t).card = if B t then 1 else 2)
    (t : Triangle A) (q r : bgo A) (hqr : q ≠ r)
    (htq : t.val ⊆ q.val) (htr : t.val ⊆ r.val) :
    ¬ B t ∧ cED A t = {q, r} := by
  classical
  have hq : q ∈ cED A t := Finset.mem_filter.mpr ⟨Finset.mem_univ q, htq⟩
  have hr : r ∈ cED A t := Finset.mem_filter.mpr ⟨Finset.mem_univ r, htr⟩
  have hpair : {q, r} ⊆ cED A t :=
    Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩
  have hle : 2 ≤ (cED A t).card := by
    simpa only [Finset.card_pair hqr] using Finset.card_le_card hpair
  have hnot : ¬ B t := by
    intro ht
    rw [k9 t, if_pos ht] at hle
    omega
  refine ⟨hnot, (Finset.eq_of_subset_of_card_le hpair ?_).symm⟩
  rw [k9 t, if_neg hnot, Finset.card_pair hqr]
open Classical in
theorem q1q
    (B : Triangle A → Prop)
    (k9 : ∀ t : Triangle A,
      (cED A t).card = if B t then 1 else 2)
    (hconn : (dt4 A).Connected)
    (c : Module.Dual (ZMod 2) (bgo A → ZMod 2))
    (bkK : ∀ t : Triangle A, ¬ B t →
      (cMk A).dualMap c (Pi.single t 1) = 0) :
    ∃ r : ZMod 2, c = r • eCP A ∧
      (cMk A).dualMap c = r • eCQ A B := by
  classical
  have hadj {q r : bgo A} (hqr : (dt4 A).Adj q r) :
      c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨hne, t, htq, htr⟩ := hqr
    obtain ⟨hnot, hpair⟩ :=
      aa25 A B k9 t q r hne htq htr
    have hz := bkK t hnot
    rw [aa26, hpair, Finset.sum_pair hne] at hz
    exact CharTwo.add_eq_zero.mp hz
  have hconstant (q r : bgo A) : c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨p⟩ := hconn.preconnected q r
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨q⟩ := hconn.nonempty
  let r := c (Pi.single q 1)
  have hc : c = r • eCP A :=
    aa27 A c r (fun t => hconstant t q)
  refine ⟨r, hc, ?_⟩
  rw [hc, map_smul, q1r A B k9]
open Classical in
theorem aa28
    (B : Triangle A → Prop)
    (k9 : ∀ t : Triangle A,
      (cED A t).card = if B t then 1 else 2)
    (hconn : (dt4 A).Connected) (hne : ∃ t : Triangle A, B t) :
    Function.Injective (cMk A).dualMap := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨r, hcr, fq⟩ := q1q A B k9
    hconn c (fun t _ => by rw [hc]; rfl)
  obtain ⟨t, ht⟩ := hne
  have hz : (r • eCQ A B) (Pi.single t 1) = 0 := by
    rw [← fq, hc]
    rfl
  have hr : r = 0 := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, q1s,
      if_pos ht, mul_one] using hz
  rw [hcr, hr, zero_smul]
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E)
noncomputable def aFD (n : ℕ) :
    {s : Finset K.vertices // s ∈ K.lJ.faces ∧ s.card = n} ≃
      {s : Finset E // s ∈ K.faces ∧ s.card = n} := by
  classical
  let emb : K.vertices ↪ E := Function.Embedding.subtype _
  let f : {s : Finset K.vertices // s ∈ K.lJ.faces ∧ s.card = n} →
      {s : Finset E // s ∈ K.faces ∧ s.card = n} := fun s =>
    ⟨s.val.map emb, s.property.1, by simpa only [Finset.card_map] using s.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    exact Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
  · intro t
    have hv (x : E) (hx : x ∈ t.val) : x ∈ K.vertices :=
      K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty x)
    let s : Finset K.vertices := t.val.subtype (fun x => x ∈ K.vertices)
    have hmap : s.map emb = t.val := Finset.subtype_map_of_mem hv
    have hs : s ∈ K.lJ.faces := by
      change s.map emb ∈ K.faces
      rw [hmap]
      exact t.property.1
    have hsc : s.card = n := by
      rw [← Finset.card_map emb, hmap]
      exact t.property.2
    exact ⟨⟨s, hs, hsc⟩, Subtype.ext hmap⟩
theorem bQX (n : ℕ)
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = n}) :
    ((K.aFD n).symm s).val.map (Function.Embedding.subtype _) = s.val :=
  congrArg Subtype.val ((K.aFD n).apply_symm_apply s)
theorem aa14
    (hconn : (dt4 K.toPreAbstractSimplicialComplex).Connected) :
    (dt4 K.lJ.toPreAbstractSimplicialComplex).Connected := by
  let e := K.aFD 4
  let f : dt4 K.toPreAbstractSimplicialComplex →g
      dt4 K.lJ.toPreAbstractSimplicialComplex := {
    toFun := e.symm
    map_rel' := by
      intro q r hqr
      obtain ⟨hne, t, htq, htr⟩ := hqr
      refine ⟨fun h => hne (e.symm.injective h), (K.aFD 3).symm t, ?_, ?_⟩
      · apply Finset.map_subset_map.mp
        change ((K.aFD 3).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.aFD 4).symm q).val.map (Function.Embedding.subtype _)
        rw [K.bQX, K.bQX]
        exact htq
      · apply Finset.map_subset_map.mp
        change ((K.aFD 3).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.aFD 4).symm r).val.map (Function.Embedding.subtype _)
        rw [K.bQX, K.bQX]
        exact htr }
  exact hconn.map f e.symm.surjective
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qm ι)
open Classical in
noncomputable def azV (e : Edge A) : Finset (Triangle A) :=
  Finset.univ.filter (fun t => e.val ⊆ t.val)
noncomputable abbrev cWf :
    Module.Dual (ZMod 2) (Triangle A → ZMod 2) :=
  eCQ A (fun _ => True)
open Classical in
noncomputable def dus (B : Edge A → Prop) :
    Module.Dual (ZMod 2) (Edge A → ZMod 2) :=
  ∑ e ∈ Finset.univ.filter B, LinearMap.proj e
open Classical in
theorem kki (c : Triangle A → ZMod 2) :
    cWf A c = ∑ t : Triangle A, c t := by
  simp [cWf, kkj]
open Classical in
theorem mVL (B : Edge A → Prop) (c : Edge A → ZMod 2) :
    dus A B c = ∑ e ∈ Finset.univ.filter B, c e := by
  simp [dus]
open Classical in
theorem abge (t : Triangle A) :
    cWf A (Pi.single t 1) = 1 := by
  rw [kki]
  simp
open Classical in
theorem q7R (e : Edge A) (t : Triangle A) :
    ak5 A (Pi.single e 1) t = if e.val ⊆ t.val then 1 else 0 := by
  rw [f8C, Finset.sum_pi_single']
  simp only [dYN, Finset.mem_filter, Finset.mem_univ, true_and]
open Classical in
theorem f9J
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2)) (e : Edge A) :
    (ak5 A).dualMap c (Pi.single e 1) =
      ∑ t ∈ azV A e, c (Pi.single t 1) := by
  change c (ak5 A (Pi.single e 1)) = _
  rw [gTS]
  simp_rw [q7R]
  rw [azV, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases het : e.val ⊆ t.val <;> simp only [het, ite_true, ite_false, one_mul, zero_mul]
open Classical in
theorem mVM
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2)) (r : ZMod 2)
    (h : ∀ t : Triangle A, c (Pi.single t 1) = r) :
    c = r • cWf A := by
  apply LinearMap.ext
  intro f
  change c f = r * cWf A f
  rw [gTS, kki, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [h t, mul_comm]
open Classical in
theorem q7S (c : Edge A → ZMod 2) :
    (ak5 A).dualMap (cWf A) c =
      ∑ e : Edge A, (azV A e).card • c e := by
  classical
  change cWf A (ak5 A c) = _
  rw [kki]
  simp_rw [f8C]
  calc
    (∑ t : Triangle A, ∑ e ∈ dYN A t, c e) =
        ∑ e : Edge A, ∑ t ∈ azV A e, c e := by
      simp only [dYN, azV, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_const]
open Classical in
theorem abeg (B : Edge A → Prop)
    (k9 : ∀ e : Edge A, (azV A e).card = if B e then 1 else 2) :
    (ak5 A).dualMap (cWf A) = dus A B := by
  classical
  apply LinearMap.ext
  intro c
  rw [q7S, mVL, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [k9 e]
  by_cases he : B e
  · simp only [if_pos he, one_nsmul]
  · simp only [if_neg he]
    exact CharTwo.two_nsmul (c e)
theorem q7T
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    (ak5 A).dualMap (cWf A) = 0 := by
  apply LinearMap.ext
  intro c
  rw [q7S]
  simp only [k9, CharTwo.two_nsmul, Finset.sum_const_zero, LinearMap.zero_apply]
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Polygon
noncomputable def bHb (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  (i : ℝ) / (m + 1 : ℝ)
theorem f9Z (m : ℕ) :
    StrictMono (bHb m) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m + 1)).mpr
    (by exact_mod_cast hij)
theorem e3i (m : ℕ) : bHb m 0 = 0 := by
  simp [bHb]
theorem e3j (m : ℕ) :
    bHb m (Fin.last (m + 1)) = 1 := by
  simp [bHb, Nat.cast_add, Nat.cast_one, show (m + 1 : ℝ) ≠ 0 by positivity]
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem q7P {n : ℕ} (P : Polygon E (n + 3)) (m : ℕ) :
    P.bNB (bHb m) 0 = P 0 := by
  rw [show (0 : Fin ((n + 3) * (m + 1))) =
    finProdFinEquiv ((0 : Fin (n + 3)), (0 : Fin (m + 1))) by
      apply Fin.ext
      simp only [Fin.val_zero, finProdFinEquiv_apply_val, mul_zero, zero_add]]
  rw [P.duC]
  simp [bHb]
theorem abgd
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n m : ℕ}
    (P : Polygon E n) (Q : Polygon F m) (hsize : n = m) (hn : 3 ≤ n)
    (hP : P.vH) (hQ : Q.vH)
    (amM : Function.Injective P) (aOO : Function.Injective Q) :
    ∃ e : P.boundary ℝ ≃ₜ Q.boundary ℝ, e.f8 ∧
      ∀ (i : Fin n) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P i) (P (finRotate n i)) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P i) (P (finRotate n i)) t, hx⟩ : F) =
          AffineMap.lineMap (Q (Fin.cast hsize i))
            (Q (finRotate m (Fin.cast hsize i))) t := by
  subst m
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  subst n
  exact P.q7Q Q hP hQ amM aOO
end Polygon
end
section
open Set Metric
namespace PoincareMT.aY.dO
theorem kcF
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (cW : ∀ x ∈ frontier U, A x < a) : ∀ x ∈ closure U, A x < a := by
  intro x hx
  have hne : U.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  have kZ : U ≠ univ := by
    intro h
    exact NormedSpace.unbounded_univ ℝ E (h ▸ hbounded)
  have edD : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨hne, kZ⟩
  have hcompact : Qk (frontier U) :=
    hbounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn edD
    A.continuous_of_finiteDimensional.continuousOn
  exact (hU.dHS hbounded A v hv hmax x hx).trans_lt
    (cW y hy)
theorem aa0G
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Set ((ι → ℝ) × (κ → ℝ))} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (cW : frontier U ⊆ closedBall (0 : ι → ℝ) a ×ˢ closedBall (0 : κ → ℝ) b) :
    closure U ⊆ closedBall (0 : ι → ℝ) a ×ˢ closedBall (0 : κ → ℝ) b := by
  classical
  intro x hx
  constructor
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ha]
    intro i
    let A : ((ι → ℝ) × (κ → ℝ)) →ᵃ[ℝ] ℝ :=
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).toLinearMap.toAffineMap
    let v : (ι → ℝ) × (κ → ℝ) := (Pi.single i 1, 0)
    have hv : A.linear v = 1 := by simp [A, v]
    have hpos := hU.dHS hbounded A v (by rw [hv]; norm_num)
      (fun y hy ↦ (abs_le.mp ((pi_norm_le_iff_of_nonneg ha).mp
        (mem_closedBall_zero_iff.mp (cW hy).1) i)).2) x hx
    have hneg := hU.dHS hbounded (-A) (-v)
      (by simpa using (show 0 < A.linear v by rw [hv]; norm_num))
      (a := a) (fun y hy ↦ by
        have h := (abs_le.mp ((pi_norm_le_iff_of_nonneg ha).mp
          (mem_closedBall_zero_iff.mp (cW hy).1) i)).1
        change -(y.1 i) ≤ a
        linarith) x hx
    exact abs_le.mpr ⟨by change -(x.1 i) ≤ a at hneg; linarith, hpos⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hb]
    intro i
    let A : ((ι → ℝ) × (κ → ℝ)) →ᵃ[ℝ] ℝ :=
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).toLinearMap.toAffineMap
    let v : (ι → ℝ) × (κ → ℝ) := (0, Pi.single i 1)
    have hv : A.linear v = 1 := by simp [A, v]
    have hpos := hU.dHS hbounded A v (by rw [hv]; norm_num)
      (fun y hy ↦ (abs_le.mp ((pi_norm_le_iff_of_nonneg hb).mp
        (mem_closedBall_zero_iff.mp (cW hy).2) i)).2) x hx
    have hneg := hU.dHS hbounded (-A) (-v)
      (by simpa using (show 0 < A.linear v by rw [hv]; norm_num))
      (a := b) (fun y hy ↦ by
        have h := (abs_le.mp ((pi_norm_le_iff_of_nonneg hb).mp
          (mem_closedBall_zero_iff.mp (cW hy).2) i)).1
        change -(y.2 i) ≤ b
        linarith) x hx
    exact abs_le.mpr ⟨by change -(x.2 i) ≤ b at hneg; linarith, hpos⟩
theorem aa0H
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Set ((ι → ℝ) × (κ → ℝ))} {b : ℝ}
    (hb : 0 < b) (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (cW : frontier U ⊆ (univ : Set (ι → ℝ)) ×ˢ ball (0 : κ → ℝ) b) :
    closure U ⊆ (univ : Set (ι → ℝ)) ×ˢ ball (0 : κ → ℝ) b := by
  classical
  intro x hx
  refine ⟨mem_univ _, ?_⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hb]
  intro i
  let : Nonempty κ := ⟨i⟩
  let A : ((ι → ℝ) × (κ → ℝ)) →ᵃ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ))).toLinearMap.toAffineMap
  let v : (ι → ℝ) × (κ → ℝ) := (0, Pi.single i 1)
  have hv : A.linear v = 1 := by simp [A, v]
  have hpos := kcF hU hbounded A v (by rw [hv]; norm_num)
    (fun y hy ↦ (abs_lt.mp ((pi_norm_lt_iff hb).mp
      (mem_ball_zero_iff.mp (cW hy).2) i)).2) x hx
  have hneg := kcF hU hbounded (-A) (-v)
    (by simpa using (show 0 < A.linear v by rw [hv]; norm_num))
    (a := b) (fun y hy ↦ by
      have h := (abs_lt.mp ((pi_norm_lt_iff hb).mp
        (mem_ball_zero_iff.mp (cW hy).2) i)).1
      change -(y.2 i) < b
      linarith) x hx
  exact abs_lt.mpr ⟨by change -(x.2 i) < b at hneg; linarith, hpos⟩
end PoincareMT.aY.dO
end
section
open Set Metric
namespace PoincareMT.aY.dO
theorem aa0K
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    {U : Set (E × F)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hU : IsOpen U) (hUR : U ⊆ closedBall (0 : E) a ×ˢ (univ : Set F))
    (hdis : Disjoint (frontier U) (ball (0 : E) a ×ˢ ball (0 : F) b))
    (nZ : (frontier U ∩ ((univ : Set E) ×ˢ ball (0 : F) b)).Nonempty) :
    closedBall (0 : E) a ×ˢ closedBall (0 : F) b ⊆ closure U := by
  have hUI : U ⊆ ball (0 : E) a ×ˢ (univ : Set F) := by
    have hi := interior_maximal hUR hU
    simpa only [interior_prod_eq, interior_closedBall _ ha.ne', interior_univ] using hi
  obtain ⟨q, hq, hqV⟩ := nZ
  obtain ⟨x, hxV, hxU⟩ := _root_.mem_closure_iff.mp (frontier_subset_closure hq) _
    (isOpen_univ.prod isOpen_ball) hqV
  have hconn : IsPreconnected (ball (0 : E) a ×ˢ ball (0 : F) b) :=
    ((convex_ball (0 : E) a).prod (convex_ball (0 : F) b)).isPreconnected
  have hsub := hconn.aTT hU hdis
    ⟨x, ⟨(hUI hxU).1, hxV.2⟩, hxU⟩
  have hclosed := closure_mono hsub
  simpa only [closure_prod_eq, closure_ball _ ha.ne', closure_ball _ hb.ne'] using hclosed
theorem aa0L
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    {U K : Set (E × F)} {a b c : ℝ} (ha : 0 < a)
    (hU : IsOpen U) (hUR : U ⊆ closedBall (0 : E) a ×ˢ (univ : Set F))
    (hK : IsClosed K)
    (hdis : Disjoint K (closedBall (0 : E) a ×ˢ closedBall (0 : F) b))
    (cW : frontier U = K ∪ (sphere (0 : E) a ×ˢ closedBall (0 : F) c))
    (lP : closedBall (0 : E) a ×ˢ closedBall (0 : F) b ⊆ closure U) :
    (Subtype.val : (closedBall (0 : E) a ×ˢ (univ : Set F)) → E × F) ⁻¹'
      (closedBall (0 : E) a ×ˢ closedBall (0 : F) b) ⊆
      interior (Subtype.val ⁻¹' closure U) := by
  intro q hq
  apply aa0I
    (isClosed_closedBall.prod isClosed_univ)
    ((convex_closedBall (0 : E) a).prod convex_univ)
    (by
      rw [interior_prod_eq, interior_closedBall _ ha.ne', interior_univ]
      exact ⟨(0, 0), mem_ball_self ha, mem_univ _⟩)
    hU hUR hK.isOpen_compl
    (Set.disjoint_right.mp hdis hq) (lP hq)
  intro x hx
  have kH : x ∈ sphere (0 : E) a ×ˢ closedBall (0 : F) c :=
    (cW.subset hx.1).resolve_left hx.2
  simpa only [frontier_prod_eq, frontier_univ, closure_univ,
    frontier_closedBall _ ha.ne', prod_empty, empty_union] using
      (show x ∈ sphere (0 : E) a ×ˢ (univ : Set F) from ⟨kH.1, mem_univ _⟩)
theorem aa0M
    {E : Type*} [Qe E] {U R A : Set E}
    (hU : IsOpen U) (hUR : U ⊆ R)
    (htrace : frontier U ∩ frontier R = A) :
    closure U ∩ frontier R = A := by
  rw [← htrace]
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨?_, hx.2⟩
    rw [hU.frontier_eq]
    exact ⟨hx.1, fun hxU ↦ hx.2.2 (interior_maximal hUR hU hxU)⟩
  · exact inter_subset_inter_left _ frontier_subset_closure
end PoincareMT.aY.dO
end
section
open Set unitInterval
namespace Geometry.aCl
theorem q8D
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] {C P : Set E} {ε : ℝ}
    (H : aCl C P ε) (ell : E →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) (hC : C ⊆ {x | 0 ≤ ell x}) :
    (∀ t : I, (H.map t) ⁻¹' {x | 0 ≤ ell x} = {x | 0 ≤ ell x}) ∧
      ∀ t : I, EqOn (H.map t) id {x | ell x = 0} := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  constructor
  · intro t
    apply (H.map t).injective.fwc
    intro x hx
    exact H.outside t x (fun hi => hx (hC (interior_subset hi)))
  · intro t x hx
    apply H.outside t x
    intro hi
    have kF : x ∈ interior {z | 0 ≤ ell z} := interior_mono hC hi
    have mo : ell x ∈ interior (Ici (0 : ℝ)) :=
      hopen.interior_preimage_subset_preimage_interior kF
    rw [interior_Ici] at mo
    change 0 < ell x at mo
    change ell x = 0 at hx
    rw [hx] at mo
    exact lt_irrefl _ mo
end Geometry.aCl
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E G : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
  [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
theorem abgT
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P : SimplicialComplex ℝ G) (hP : P.faces.Finite)
    (f : C(K.space, P.space)) :
    ∃ (g : E → G) (L : SimplicialComplex ℝ E),
      L.faces.Finite ∧ L.aqi K ∧ L.n9 g ∧
      ∀ (x : K.space) (t : Finset G), t ∈ P.faces →
        (f x : G) ∈ convexHull ℝ (t : Set G) → g x ∈ convexHull ℝ (t : Set G) := by
  classical
  let : Fintype P.vertices := (P.asy hP).fintype
  let U : P.vertices → Set K.space := fun i => f ⁻¹' P.kkl i
  have hU (i : P.vertices) : IsOpen (U i) :=
    (P.abgv i).preimage f.continuous
  have hcover (x : K.space) : ∃ i, x ∈ U i := P.abgw (f x)
  obtain ⟨L, hL, hLK, ac6⟩ := K.fv8 hK U hU hcover
  choose a ha using fun p : L.vertices => ac6 p.val p.property
  let v : E → G := Function.extend ((↑) : L.vertices → E)
    (fun p => (a p : G)) (fun _ => 0)
  obtain ⟨g, hg, hgv⟩ := L.cMj v
  have hga (p : L.vertices) : g p = (a p : G) :=
    (hgv p.property).trans (Subtype.val_injective.extend_apply _ _ p)
  refine ⟨g, L, hL, hLK, hg, ?_⟩
  intro x t ht hxt
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hLK.aaN.symm.subset x.property)
  apply hg.e3n hs _ hxs
  rintro y ⟨p, hp, rfl⟩
  have hpL : p ∈ L.vertices := L.down_closed hs
    (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
  let pv : L.vertices := ⟨p, hpL⟩
  have ciO : x.val ∈ (L.ags {p}).space := by
    apply (L.ags {p}).convexHull_subset_space (s := s) _ hxs
    refine ⟨hs, ?_⟩
    simpa only [Finset.singleton_union, Finset.insert_eq_of_mem hp] using hs
  change g pv ∈ t
  rw [hga pv]
  exact P.abgx ht hxt (ha pv x ciO)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {X Y E F : Type*} [Qe X] [Qe Y]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem iYS
    (j : Y → X) (hinj : Function.Injective j)
    (e f : Qb Y E)
    (he : e.symm.trans f ∈ jz E)
    (a b : E ≃ᴬ[ℝ] F) (c d : Qb X F)
    (hc : ∀ p ∈ c.target, a.symm p ∈ e.target ∧ c.symm p = j (e.symm (a.symm p)))
    (hd : ∀ x ∈ d.source, ∃ y ∈ f.source, j y = x ∧ d x = b (f y)) :
    c.symm.trans d ∈ jz F := by
  let T := e.symm.trans f
  let U := a.symm ⁻¹' T.source
  have hT : k7 T T.source :=
    (amL _).mp he
  have hpre : k7 (fun p => T (a.symm p)) U := by
    have h := hT.comp
      (adV a.symm.toContinuousAffineMap isOpen_univ)
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap, univ_inter,
      Function.comp_def] using h
  have hPL : k7 (fun p => b (T (a.symm p))) U := by
    have h := (adV b.toContinuousAffineMap isOpen_univ).comp hpre
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap, preimage_univ,
      inter_univ, Function.comp_def] using h
  have hpoint (p : F) (hp : p ∈ (c.symm.trans d).source) :
      p ∈ U ∧ (c.symm.trans d) p = b (T (a.symm p)) := by
    obtain ⟨hpt, anH⟩ := hc p hp.1
    obtain ⟨y, hy, hjy, hdy⟩ := hd (c.symm p) hp.2
    have bx2 : y = e.symm (a.symm p) := hinj (hjy.trans anH)
    refine ⟨⟨hpt, ?_⟩, ?_⟩
    · change e.symm (a.symm p) ∈ f.source
      exact bx2 ▸ hy
    · change d (c.symm p) = b (f (e.symm (a.symm p)))
      rw [hdy, bx2]
  apply (amL _).mpr
  apply (hPL.mono (c.symm.trans d).open_source (fun p hp => (hpoint p hp).1)).congr
  intro p hp
  exact (hpoint p hp).2.symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {X E F : Type*} [Qe X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem aN7 (H : Qb X E)
    {K : Set X} (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : ∀ x ∈ H.source, x ∈ K ↔ 0 ≤ ell (H x)) :
    H.IsImage (frontier K) {z | ell z = 0} := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have cW : frontier {z | 0 ≤ ell z} = {z | ell z = 0} := by
    change frontier ((ell : E → ℝ) ⁻¹' Ici 0) = (ell : E → ℝ) ⁻¹' {0}
    rw [← hopen.preimage_frontier_eq_frontier_preimage ell.continuous, frontier_Ici]
  have himage : H.IsImage K {z | 0 ≤ ell z} := fun {x} hx => (kF x hx).symm
  simpa only [cW] using himage.frontier
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ftk (H : Qb X E)
    {B : Set X} (ell : E →ᴬ[ℝ] ℝ) (himage : H.IsImage B {z | ell z = 0})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hra : Function.LeftInverse r a) (har : LeftInvOn a r {z | ell z = 0})
    (haz : ∀ z, ell (a z) = 0) (b : B) :
    ∃ q : Qb B F,
      q.source = Subtype.val ⁻¹' H.source ∧ q.target = a ⁻¹' H.target ∧
      (∀ x : B, q x = r (H x)) ∧
      ∀ z ∈ q.target, (q.symm z : X) = H.symm (a z) := by
  classical
  let f : B → F := fun x => r (H x)
  let g : F → B := fun z => if hz : a z ∈ H.target then
    ⟨H.symm (a z), (himage.symm_apply_mem_iff hz).mpr (haz z)⟩ else b
  have hg (z : F) (hz : a z ∈ H.target) : (g z : X) = H.symm (a z) := by
    simp only [g, dif_pos hz]
  have hmap : MapsTo f (Subtype.val ⁻¹' H.source) (a ⁻¹' H.target) := by
    intro x hx
    change a (r (H x)) ∈ H.target
    rw [har ((himage.apply_mem_iff hx).mpr x.property)]
    exact H.map_source hx
  have geZ : MapsTo g (a ⁻¹' H.target) (Subtype.val ⁻¹' H.source) := by
    intro z hz
    change (g z : X) ∈ H.source
    rw [hg z hz]
    exact H.map_target hz
  have hleft : LeftInvOn g f (Subtype.val ⁻¹' H.source) := by
    intro x hx
    apply Subtype.ext
    rw [hg (f x) (hmap hx)]
    change H.symm (a (r (H x))) = (x : X)
    rw [har ((himage.apply_mem_iff hx).mpr x.property), H.left_inv hx]
  have hright : LeftInvOn f g (a ⁻¹' H.target) := by
    intro z hz
    change r (H (g z : X)) = z
    rw [hg z hz, H.right_inv hz, hra z]
  have hf : Qs f (Subtype.val ⁻¹' H.source) :=
    r.continuous.comp_continuousOn
      (H.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
  have hgc : Qs g (a ⁻¹' H.target) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (H.continuousOn_invFun.comp a.continuous.continuousOn (fun _ hz => hz)).congr
      (fun z hz => hg z hz)
  let q : Qb B F :=
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' H.source
      target := a ⁻¹' H.target
      map_source' := hmap
      map_target' := geZ
      left_inv' := hleft
      right_inv' := hright
      open_source := H.open_source.preimage continuous_subtype_val
      open_target := H.open_target.preimage a.continuous
      continuousOn_toFun := hf
      continuousOn_invFun := hgc }
  exact ⟨q, rfl, rfl, fun _ => rfl, hg⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Homeomorph
theorem f8.ac1v {E F : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} {t : Set F} {e : frontier s ≃ₜ frontier t} (he : e.f8)
    (hs : Qk s) (ht : Qk t) (hscv : Convex ℝ s) (diB : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : F) ∈ interior t) :
    ∃ H : s ≃ₜ t, H.f8 ∧ ∀ x : frontier s,
      H ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨e x, ht.isClosed.frontier_subset (e x).property⟩ := by
  classical
  obtain ⟨f, ⟨K, hK, gfE, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, gfE ▸ hx⟩ = e ⟨y, gfE ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hf.afc hinj
  have nmb : L.space = frontier t := by
    rw [hf.akX, gfE]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have aS4 := K.cLu hscv hs0 gfE.subset
  have bc9 : InjOn (NormedSpace.normalize : E → E) K.space := by
    rw [gfE]
    exact hscv.bNb hs0
  have a51 := L.cLu diB ht0 nmb.subset
  have bGU : InjOn (NormedSpace.normalize : F → F) L.space := by
    rw [nmb]
    exact diB.bNb ht0
  have c5R := K.ei6 aS4 bc9 hs hscv hs0 gfE
  have cU1 := L.ei6 a51 bGU ht diB ht0 nmb
  obtain ⟨H, ⟨p, hp, hHp⟩, hbase⟩ := hf.rMY hinj hK aS4 bc9 a51 bGU
  let G := (Homeomorph.setCongr c5R.symm).trans (H.trans (Homeomorph.setCongr cU1))
  have hG (x : s) : (G x : F) =
      (H ⟨x, c5R.symm ▸ x.property⟩ : F) := rfl
  refine ⟨G, ⟨p, ?_, fun x => (hG x).trans (hHp _)⟩, ?_⟩
  · rwa [c5R] at hp
  · intro x
    apply Subtype.ext
    rw [hG]
    exact (hbase ⟨x, gfE.symm ▸ x.property⟩).trans (hef x).symm
end Homeomorph
end
section
open Set Geometry
namespace Geometry
theorem k7.rMW
    {E : Type*} [Qa E] [Qc ℝ E]
    {f : E → ℝ} {U : Set E} (hf : k7 f U)
    (ell : E →ᴬ[ℝ] ℝ) (w : E) (c : ℝ) :
    k7 (fun y => (c * (f y - ell y)) • w + y) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  refine ⟨K, hK, hxK, hKU, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := hfK s hs
  let L := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap
  refine ⟨L.comp (c • (a - ell)) + ContinuousAffineMap.id ℝ E, ?_⟩
  intro y hy
  change (c * (f y - ell y)) • w + y = (c * (a y - ell y)) • w + y
  rw [ha hy]
end Geometry
namespace OpenPartialHomeomorph
theorem mJE
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    {f : E → ℝ} {B : Set E} (hf : k7 f B)
    (hB : Convex ℝ B) (A : ι → E →ᴬ[ℝ] ℝ) (w : E)
    (hA : ∀ i, (A i).contLinear w = 1)
    (ao3 : ∀ y ∈ B, ∃ i, f y = A i y)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.contLinear w = 1)
    {x : E} (hx : x ∈ B) (a7N : f x = ell x) :
    ∃ H : Qb E E,
      x ∈ H.source ∧ H x = x ∧ H.source ⊆ B ∧ H.target ⊆ B ∧
      H ∈ jz E ∧
      ((H : E → E) = fun y => (f y - ell y) • w + y) ∧
      ((H.symm : E → E) = fun y => -(f y - ell y) • w + y) ∧
      ∀ y ∈ H.source, ell (H y) = f y := by
  let F : E → E := fun y => (f y - ell y) • w + y
  let G : E → E := fun y => -(f y - ell y) • w + y
  have akw : k7 F B := by
    simpa only [one_mul] using hf.rMW ell w 1
  have anu : k7 G B := by
    simpa only [neg_one_mul] using hf.rMW ell w (-1)
  let U : Set E := B ∩ F ⁻¹' B
  let V : Set E := B ∩ G ⁻¹' B
  have hU : IsOpen U := akw.continuousOn.isOpen_inter_preimage hf.isOpen hf.isOpen
  have hV : IsOpen V := anu.continuousOn.isOpen_inter_preimage hf.isOpen hf.isOpen
  have hdiff {y : E} {t : ℝ} (hy : y ∈ B) (hyt : t • w + y ∈ B) :
      f (t • w + y) - ell (t • w + y) = f y - ell y := by
    rw [hf.continuousOn.ac0P hB A w hA ao3 hy hyt]
    change f y + t - ell (t • w +ᵥ y) = f y - ell y
    rw [ContinuousAffineMap.map_vadd, map_smul, hell]
    change f y + t - (t * 1 + ell y) = f y - ell y
    ring
  have hleft : LeftInvOn G F U := by
    intro y hy
    have hd := hdiff hy.1 hy.2
    change -(f (F y) - ell (F y)) • w + F y = y
    rw [hd]
    change -(f y - ell y) • w + ((f y - ell y) • w + y) = y
    rw [neg_smul, neg_add_cancel_left]
  have hright : LeftInvOn F G V := by
    intro y hy
    have hd := hdiff hy.1 hy.2
    change (f (G y) - ell (G y)) • w + G y = y
    rw [hd]
    change (f y - ell y) • w + (-(f y - ell y) • w + y) = y
    rw [neg_smul, add_neg_cancel_left]
  have hmap : MapsTo F U V := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    change G (F y) ∈ B
    rw [hleft hy]
    exact hy.1
  have geZ : MapsTo G V U := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    change F (G y) ∈ B
    rw [hright hy]
    exact hy.1
  let H : Qb E E :=
    { toFun := F
      invFun := G
      source := U
      target := V
      map_source' := hmap
      map_target' := geZ
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := akw.continuousOn.mono inter_subset_left
      continuousOn_invFun := anu.continuousOn.mono inter_subset_left
      open_source := hU
      open_target := hV }
  have hFx : F x = x := by simp [F, a7N]
  have hxU : x ∈ U := by
    refine ⟨hx, ?_⟩
    change F x ∈ B
    rw [hFx]
    exact hx
  refine ⟨H, hxU, hFx, inter_subset_left, inter_subset_left,
    ?_, rfl, rfl, ?_⟩
  · exact (amL H).mpr (akw.mono hU inter_subset_left)
  · intro y _
    change ell ((f y - ell y) • w +ᵥ y) = f y
    rw [ContinuousAffineMap.map_vadd, map_smul, hell]
    change (f y - ell y) * 1 + ell y = f y
    ring
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem fF.acYO
    {f : E → F} {g : E → ℝ} {S : Set E} (hf : fF f S)
    (A : F →ᴬ[ℝ] ℝ) (B : E →ᴬ[ℝ] ℝ) {k : ℝ} (hk : k ≠ 0)
    (hval : ∀ x ∈ S, A (f x) = B x + k * g x) : fF g S := by
  obtain ⟨K, hK, oD, q7⟩ := hf
  refine ⟨K, hK, oD, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := q7 s hs
  refine ⟨k⁻¹ • (A.comp a - B), fun x hx => ?_⟩
  have hxS : x ∈ S := oD ▸ K.convexHull_subset_space hs hx
  have heq : A (a x) - B x = k * g x := by
    rw [← ha hx]
    linarith [hval x hxS]
  change g x = k⁻¹ * (A (a x) - B x)
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
end Geometry
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
open scoped Classical in
theorem acQI
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces)
    (ell : E →ᵃ[ℝ] ℝ) (aRQ : K.aTV ell) :
    ∃ w : E → ℝ, K.n9 w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
          (∀ x : N, H (0, x) = (x : E)) ∧
          (∀ x : N, H (1, x) ∈ L.space) ∧
          (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
          (∀ (t : I) (x : N), 0 ≤ ell x → 0 ≤ ell (H (t, x))) ∧
          (∀ (t : I) (x : N), ell x = 0 → ell (H (t, x)) = 0) ∧
          ∀ (t : I) (x : N), w (H (t, x)) =
            (1 - (t : ℝ)) * w x + (t : ℝ) := by
  classical
  have hneg : K.aTV (-ell) := by
    intro s hs
    rcases aRQ s hs with h | h
    · right
      intro x hx
      exact neg_nonneg.mpr (h x hx)
    · left
      intro x hx
      exact neg_nonpos.mpr (h x hx)
  let B := K.ehr {-ell}
  let Z := K.f7b ell
  have hBK : B ≤ K := fun _ hs => hs.1
  have hZK : Z ≤ K := fun _ hs => hs.1
  have hBs : B.space = K.space ∩ {x | 0 ≤ ell x} := by
    change (K.ehr {-ell}).space = _
    rw [K.fuU {-ell}
      (by intro a ha; simpa only [Finset.mem_singleton.mp ha] using hneg)]
    simp only [Finset.mem_singleton, forall_eq, AffineMap.coe_neg, Pi.neg_apply, neg_nonpos]
  have hZs : Z.space = K.space ∩ {x | ell x = 0} :=
    K.gSh ell aRQ
  obtain ⟨w, hw, hwv, hwL, dIJ⟩ :=
    K.acN8 L hK hLK kL
  refine ⟨w, hw, hwv, hwL, ?_⟩
  intro c hc hc1
  obtain ⟨_, _, _, _, _, _, H, hHN, hH0, hH1, hfix, bs7, al5⟩ := dIJ c hc hc1
  refine ⟨H, hHN, hH0, hH1, hfix, ?_, ?_, al5⟩
  · intro t x hx
    have hxB : (x : E) ∈ B.space := hBs.symm ▸ ⟨x.property.1, hx⟩
    have hHB := bs7 B hBK t x hxB
    rw [hBs] at hHB
    exact hHB.2
  · intro t x hx
    have hxZ : (x : E) ∈ Z.space := hZs.symm ▸ ⟨x.property.1, hx⟩
    have hHZ := bs7 Z hZK t x hxZ
    rw [hZs] at hHZ
    exact hHZ.2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ i, Qa (E i)] [∀ i, Qc ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, Qa (F i)] [∀ i, Qc ℝ (F i)]
  [∀ i, FiniteDimensional ℝ (F i)]
theorem k7.piMap {f : ∀ i, E i → F i} {U : ∀ i, Set (E i)}
    (hf : ∀ i, k7 (f i) (U i)) :
    k7 (fun x i => f i (x i)) (Set.pi univ U) := by
  have hU : IsOpen (Set.pi univ U) :=
    isOpen_set_pi finite_univ (fun i _ => (hf i).isOpen)
  apply k7.pi hU
  intro i
  let p : (∀ j, E j) →ᴬ[ℝ] E i :=
    (ContinuousLinearMap.proj i).toContinuousAffineMap
  have hp := adV p isOpen_univ
  exact ((hf i).comp hp).mono hU (fun x hx => ⟨mem_univ x, hx i (mem_univ i)⟩)
end Geometry
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem rNL (s : K.faces) :
    ((K.aK3 c hc).link (c s)).vertices =
      c '' {t : K.faces | t ≠ s ∧ (t ≤ s ∨ s ≤ t)} := by
  classical
  have bbZ := K.du0 c hc
  ext x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := (K.e4d c hc).subset hx.1
    have hts : t ≠ s := by
      intro h
      exact hx.2.1 (Finset.mem_singleton.mpr (congrArg c h.symm))
    have n8 : ({s, t} : Finset K.faces).image c ∈ (K.aK3 c hc).faces := by
      simpa only [Finset.image_insert, Finset.image_singleton] using hx.2.2
    have hchain := (K.gfG c hc _).mp n8 |>.2
    exact ⟨t, ⟨hts, hchain t (by simp) s (by simp)⟩, rfl⟩
  · rintro ⟨t, ⟨hts, hcomp⟩, rfl⟩
    refine ⟨(K.e4d c hc).superset ⟨t, rfl⟩, ?_, ?_⟩
    · intro h
      exact hts (bbZ (Finset.mem_singleton.mp h)).symm
    · have n8 : ({s, t} : Finset K.faces).image c ∈ (K.aK3 c hc).faces := by
        apply (K.gfG c hc _).mpr
        refine ⟨Finset.insert_nonempty _ _, ?_⟩
        intro i hi j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact Or.inl le_rfl
        · exact hcomp.symm
        · exact hcomp
        · exact Or.inl le_rfl
      simpa only [Finset.image_insert, Finset.image_singleton] using n8
theorem nmv
    (s t u : K.faces) (ht : t ≠ s) (hu : u ≠ s)
    (hts : t ≤ s ∨ s ≤ t) (hus : u ≤ s ∨ s ≤ u) (htu : t ≤ u ∨ u ≤ t) :
    {c t, c u} ∈ ((K.aK3 c hc).link (c s)).faces := by
  classical
  have bbZ := K.du0 c hc
  refine ⟨?_, ?_, ?_⟩
  · have n8 : ({t, u} : Finset K.faces).image c ∈ (K.aK3 c hc).faces := by
      apply (K.gfG c hc _).mpr
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact Or.inl le_rfl
      · exact htu
      · exact htu.symm
      · exact Or.inl le_rfl
    simpa only [Finset.image_insert, Finset.image_singleton] using n8
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact ht (bbZ h).symm
    · exact hu (bbZ (Finset.mem_singleton.mp h)).symm
  · have n8 : ({s, t, u} : Finset K.faces).image c ∈ (K.aK3 c hc).faces := by
      apply (K.gfG c hc _).mpr
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact hts.symm
      · exact hus.symm
      · exact hts
      · exact Or.inl le_rfl
      · exact htu
      · exact hus
      · exact htu.symm
      · exact Or.inl le_rfl
    simpa only [Finset.image_insert, Finset.image_singleton] using n8
theorem ac3e
    (r s u : K.faces) (hrs : r < s) (hsu : s < u) :
    ((K.aK3 c hc).link (c s)).lJ.pZ.Connected := by
  classical
  let D := (K.aK3 c hc).link (c s)
  have agu (t : K.faces) (ht : t ≠ s) (hcomp : t ≤ s ∨ s ≤ t) : c t ∈ D.vertices :=
    (K.rNL c hc s).superset ⟨t, ⟨ht, hcomp⟩, rfl⟩
  let vr : D.vertices := ⟨c r, agu r hrs.ne (Or.inl hrs.le)⟩
  let vu : D.vertices := ⟨c u, agu u hsu.ne' (Or.inr hsu.le)⟩
  have hru : D.lJ.pZ.Reachable vr vu := by
    apply D.fvP
      (K.nmv c hc s r u hrs.ne hsu.ne'
        (Or.inl hrs.le) (Or.inr hsu.le) (Or.inl (hrs.le.trans hsu.le)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hreach (x : D.vertices) : D.lJ.pZ.Reachable x vu := by
    obtain ⟨t, ⟨ht, hcomp⟩, htx⟩ :=
      (K.rNL c hc s).subset x.property
    rcases hcomp with hts | hst
    · apply D.fvP
        (K.nmv c hc s t u ht hsu.ne'
          (Or.inl hts) (Or.inr hsu.le) (Or.inl (hts.trans hsu.le)))
      · rw [← htx]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · apply SimpleGraph.Reachable.trans ?_ hru
      apply D.fvP
        (K.nmv c hc s t r ht hrs.ne
          (Or.inr hst) (Or.inl hrs.le) (Or.inr (hrs.le.trans hst)))
      · rw [← htx]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let : Nonempty D.vertices := ⟨vr⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem rND
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2) :
    ∀ e ∈ (K.aK3 c hc).faces, e.card = 2 →
      {u : Finset E | u ∈ (K.aK3 c hc).faces ∧
        u.card = 3 ∧ e ⊆ u}.ncard = 2 := by
  classical
  have hcount (s t : K.faces) (hst : s < t) :
      {u : Finset E | u ∈ (K.aK3 c hc).faces ∧
        u.card = 3 ∧ {c s, c t} ⊆ u}.ncard = 2 := by
    rw [K.ac3t c hc hst]
    have z8 : {u : K.faces | u ≠ s ∧ u ≠ t ∧
        (u ≤ s ∨ s ≤ u) ∧ (u ≤ t ∨ t ≤ u)}.ncard =
        {u : Finset E | u ∈ K.faces ∧ u ≠ s.val ∧ u ≠ t.val ∧
          (u ⊆ s.val ∨ s.val ⊆ u) ∧ (u ⊆ t.val ∨ t.val ⊆ u)}.ncard := by
      apply ncard_congr (fun u _ => u.val)
      · rintro u ⟨hus, hut, hsu, htu⟩
        exact ⟨u.property, fun h => hus (Subtype.ext h),
          fun h => hut (Subtype.ext h), hsu, htu⟩
      · intro u v _ _ h
        exact Subtype.ext h
      · rintro u ⟨hu, hus, hut, hsu, htu⟩
        refine ⟨⟨u, hu⟩, ⟨?_, ?_, hsu, htu⟩, rfl⟩
        · intro h
          exact hus (congrArg Subtype.val h)
        · intro h
          exact hut (congrArg Subtype.val h)
    rw [z8]
    exact K.acYc hbound k9 s.property t.property hst
  intro e he hec
  obtain ⟨a, _, hchain, rfl⟩ := (K.bwX c hc e).mp he
  have hac : a.card = 2 :=
    (Finset.card_image_of_injective a (K.du0 c hc)).symm.trans hec
  obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hac
  have hcomp := hchain s (by simp) t (by simp)
  simp only [Finset.image_insert, Finset.image_singleton]
  rcases hcomp with h | h
  · exact hcount s t (lt_iff_le_not_ge.mpr ⟨h, fun h' => hst (le_antisymm h h')⟩)
  · rw [Finset.pair_comm]
    exact hcount t s (lt_iff_le_not_ge.mpr ⟨h, fun h' => hst (le_antisymm h' h)⟩)
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem rNK {p : E} (hp : {p} ∈ K.faces) (f : Finset E) :
    f ∈ ((K.aK3 c hc).link p).faces ↔
      ∃ a : Finset (K.link p).faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        f = a.image (fun s => c ⟨insert p s.val, s.property.2.2⟩) := by
  classical
  let d : (K.link p).faces → E := fun s => c ⟨insert p s.val, s.property.2.2⟩
  have hcp : c ⟨{p}, hp⟩ = p := K.i43 c hc hp
  constructor
  · intro hf
    obtain ⟨b, hb, hchain, hfb, hall⟩ :=
      (K.nmr c hc hp f).mp ⟨hf.1, hf.2.2⟩
    have bM5 (i : K.faces) (hi : i ∈ b) : i.val.erase p ∈ (K.link p).faces := by
      have hnot : i.val ≠ {p} := by
        intro h
        apply hf.2.1
        rw [hfb]
        exact Finset.mem_image.mpr ⟨i, hi,
          (congrArg c (show i = ⟨{p}, hp⟩ from Subtype.ext h)).trans hcp⟩
      have hne : (i.val.erase p).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        apply hnot
        rw [← Finset.insert_erase (hall i hi), he]
        rfl
      refine ⟨K.down_closed i.property (Finset.erase_subset _ _) hne,
        Finset.notMem_erase _ _, ?_⟩
      simpa only [Finset.insert_erase (hall i hi)] using i.property
    let er : b → (K.link p).faces := fun i => ⟨i.val.val.erase p, bM5 i.val i.property⟩
    have hcenter (i : b) : d (er i) = c i.val := by
      apply congrArg c
      apply Subtype.ext
      exact Finset.insert_erase (hall i.val i.property)
    refine ⟨b.attach.image er, hb.attach.image er, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      rcases hchain u.val u.property v.val v.property with h | h
      · exact Or.inl (Finset.erase_subset_erase p h)
      · exact Or.inr (Finset.erase_subset_erase p h)
    · change f = (b.attach.image er).image d
      rw [hfb]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨er ⟨i, hi⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        exact (hcenter ⟨i, hi⟩).trans hix
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨i.val, i.property, (hcenter i).symm.trans hjx⟩
  · rintro ⟨a, ha, hchain, rfl⟩
    let ins : (K.link p).faces → K.faces := fun i => ⟨insert p i.val, i.property.2.2⟩
    have ab8 : a.image d ∈ ((K.aK3 c hc).jZ p).faces := by
      apply (K.nmr c hc hp _).mpr
      refine ⟨a.image ins, ha.image ins, ?_, ?_, ?_⟩
      · intro i hi j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        rcases hchain u hu v hv with h | h
        · exact Or.inl (Finset.insert_subset_insert p h)
        · exact Or.inr (Finset.insert_subset_insert p h)
      · rw [Finset.image_image]
        rfl
      · intro i hi
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_insert_self _ _
    refine ⟨ab8.1, ?_, ab8.2⟩
    intro h
    obtain ⟨i, _, hip⟩ := Finset.mem_image.mp h
    have heq : insert p i.val = {p} :=
      congrArg Subtype.val ((K.du0 c hc) (hip.trans hcp.symm))
    obtain ⟨q, hq⟩ := (K.link p).nonempty_of_mem_faces i.property
    have hqp : q = p := Finset.mem_singleton.mp
      (heq ▸ Finset.mem_insert_of_mem hq)
    exact i.property.2.1 (hqp ▸ hq)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.rJF
    {T R d s : Set E} {A : E → ℝ} (H : E ≃ₜ E)
    (hfix : ∀ x ∈ R, H x = x) (aiW : d ⊆ {x | A x = 0})
    {c : ℝ} (hc : c ≠ 0)
    {F : ((T ∪ R) ∩ {x | A x = c} : Set E) ≃ₜ
      (((H '' (d ∪ T)) ∪ R) ∩ {x | A x = c} : Set E)} (hF : F.f8)
    (hmem : ∀ y : ((T ∪ R) ∩ {x | A x = c} : Set E),
      (y : E) ∈ s ↔ (F y : E) ∈ H '' (s ∪ d))
    (hFR : ∀ x : (R ∩ {x | A x = c} : Set E),
      (F ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = s) :
    ∃ G : (((T ∩ s) ∪ (R ∩ s)) ∩ {x | A x = c} : Set E) ≃ₜ
        (((H '' (d ∪ (T ∩ s))) ∪ (R ∩ s)) ∩ {x | A x = c} : Set E),
      G.f8 ∧ ∀ x : ((R ∩ s) ∩ {x | A x = c} : Set E),
        (G ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x := by
  let S := (T ∪ R) ∩ {x | A x = c}
  let Y := ((H '' (d ∪ T)) ∪ R) ∩ {x | A x = c}
  have af3 (y : S) : (y : E) ∈ S ∩ s ↔ (F y : E) ∈ Y ∩ H '' (s ∪ d) :=
    ⟨fun hy => ⟨(F y).property, (hmem y).mp hy.2⟩,
      fun hy => ⟨y.property, (hmem y).mpr hy.2⟩⟩
  have hcopy := hF
  obtain ⟨_, ⟨J, hJ, hJS, _⟩, _⟩ := hcopy
  obtain ⟨W, hW, hWs⟩ := J.a2f K hJ hK
  have hWX : W.space = S ∩ s := by rw [hWs, hJS, hKs]
  let e := F.aqz inter_subset_left inter_subset_left af3
  have he : e.f8 := hF.aqz inter_subset_left inter_subset_left
    af3 W hW hWX
  have hsource : S ∩ s = ((T ∩ s) ∪ (R ∩ s)) ∩ {x | A x = c} := by
    ext x
    simp only [S, mem_inter_iff, mem_union]
    tauto
  have acSM : (H '' (d ∪ T)) ∩ (H '' (s ∪ d)) = H '' (d ∪ (T ∩ s)) := by
    rw [← image_inter H.injective]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_union]
    tauto
  have htarget : Y ∩ H '' (s ∪ d) =
      ((H '' (d ∪ (T ∩ s))) ∪ (R ∩ s)) ∩ {x | A x = c} := by
    calc
      Y ∩ H '' (s ∪ d) =
          (((H '' (d ∪ T)) ∩ (H '' (s ∪ d))) ∩ {x | A x = c}) ∪
            ((R ∩ {x | A x = c}) ∩ (H '' (s ∪ d))) := by
        ext x
        simp only [Y, mem_inter_iff, mem_union]
        tauto
      _ = ((H '' (d ∪ (T ∩ s))) ∩ {x | A x = c}) ∪
          ((R ∩ {x | A x = c}) ∩ s) := by
        rw [acSM, H.acRg hfix aiW hc]
      _ = ((H '' (d ∪ (T ∩ s))) ∪ (R ∩ s)) ∩ {x | A x = c} := by
        ext x
        simp only [mem_inter_iff, mem_union]
        tauto
  let G := (Homeomorph.setCongr hsource.symm).trans
    (e.trans (Homeomorph.setCongr htarget))
  exact ⟨G, he.setCongr hsource htarget, fun x => hFR ⟨x, x.property.1.1, x.property.2⟩⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
theorem acSh
    {E : Type*} [Qe E]
    {B T b w R s₀ s₁ Y : Set E} {upper A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hcover : T ⊆ s₀ ∪ s₁)
    (hinter : s₀ ∩ s₁ ⊆ b) (aDA : b ⊆ {x | A x = 0})
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x) (hwb : Disjoint w b)
    (f₀ f₁ : E → E)
    (h₀ : ∀ x ∈ w,
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = x ∧ f₀ x = (C p : E))
    (h₁ : ∀ x ∈ w,
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = x ∧ f₁ x = H (C p))
    (F : ((f₀ '' w) ∪ R : Set E) ≃ₜ Y)
    (hFR : ∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x)
    (hFw : ∀ x : w, (F ⟨f₀ x, Or.inl ⟨x, x.property, rfl⟩⟩ : E) = f₁ x) :
    ∀ y : ((f₀ '' w) ∪ R : Set E), (y : E) ∈ s₀ ↔ (F y : E) ∈ H '' s₀ := by
  intro y
  rcases y.property with hyw | hyR
  · obtain ⟨x, hx, hxy⟩ := hyw
    let z : ((f₀ '' w) ∪ R : Set E) := ⟨f₀ x, Or.inl ⟨x, hx, rfl⟩⟩
    have hzy : z = y := Subtype.ext hxy
    rw [← hzy, hFw ⟨x, hx⟩]
    obtain ⟨p₀, hp₀, hf₀⟩ := h₀ x hx
    obtain ⟨p₁, hp₁, hf₁⟩ := h₁ x hx
    have acTL : (p₀ : E × ℝ).1 ∉ b :=
      fun h => disjoint_left.mp hwb hx (hp₀ ▸ h)
    have acTM : (p₁ : E × ℝ).1 ∉ b :=
      fun h => disjoint_left.mp hwb hx (hp₁ ▸ h)
    change f₀ x ∈ s₀ ↔ f₁ x ∈ H '' s₀
    rw [hf₀, hf₁, H.injective.mem_set_image]
    exact ((C.fy7 ju acR hs₀ hs₁ hcover
      hinter aDA p₀ acTL).1.trans (by rw [hp₀])).trans
      ((C.fy7 ju acR hs₀ hs₁ hcover
        hinter aDA p₁ acTM).1.trans (by rw [hp₁])).symm
  · have hFy : (F y : E) = y := hFR ⟨y, hyR⟩
    rw [hFy, ← hfix y hyR, H.injective.mem_set_image, hfix y hyR]
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSi
    {X Y s : Set E} {F : X ≃ₜ Y} (hF : F.f8) (H : E ≃ₜ E)
    (hmem : ∀ x : X, (x : E) ∈ s ↔ (F x : E) ∈ H '' s)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = s) :
    ∃ G : (X ∩ s : Set E) ≃ₜ (Y ∩ (H '' s) : Set E), G.f8 ∧
      ∀ x : (X ∩ s : Set E), (G x : E) = F ⟨x, x.property.1⟩ := by
  have af3 (x : X) : (x : E) ∈ X ∩ s ↔ (F x : E) ∈ Y ∩ (H '' s) :=
    ⟨fun hx => ⟨(F x).property, (hmem x).mp hx.2⟩,
      fun hx => ⟨x.property, (hmem x).mpr hx.2⟩⟩
  have hcopy := hF
  obtain ⟨_, ⟨J, hJ, hJX, _⟩, _⟩ := hcopy
  obtain ⟨W, hW, hWs⟩ := J.a2f K hJ hK
  have hWX : W.space = X ∩ s := by rw [hWs, hJX, hKs]
  let G := F.aqz inter_subset_left inter_subset_left af3
  exact ⟨G, hF.aqz inter_subset_left inter_subset_left af3 W hW hWX,
    fun _ => rfl⟩
end Homeomorph
end
section
open Set Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
noncomputable def br6 (d : ℝ) : Qb ℝ (Qo p) :=
  (openPartialHomeomorphCoe p (-p / 2)).restr (Ioo (-d) d)
theorem d0n {d : ℝ} (hd : d < p / 2) :
    (br6 p d).source = Ioo (-d) d := by
  ext x
  change (x ∈ Ioo (-p / 2) (-p / 2 + p) ∧ x ∈ interior (Ioo (-d) d)) ↔
    x ∈ Ioo (-d) d
  rw [isOpen_Ioo.interior_eq]
  constructor
  · exact And.right
  · intro hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx⟩
theorem eEt {d : ℝ} (hd : d < p / 2) :
    (br6 p d).target = ((↑) : ℝ → Qo p) '' Ioo (-d) d := by
  rw [← (br6 p d).image_source_eq_target, d0n p hd]
  rfl
theorem kua {d x : ℝ} (hd : d < p / 2)
    (hx : x ∈ Ioo (-d) d) :
    (br6 p d).symm (x : Qo p) = x := by
  exact (br6 p d).left_inv (by rwa [d0n p hd])
theorem i3I (d a : ℝ) :
    (openPartialHomeomorphCoe p a).trans (br6 p d).symm ∈
      jz ℝ := by
  let Q := (openPartialHomeomorphCoe p a).trans (br6 p d).symm
  apply (amL Q).mpr
  have hPL := kvO p a (-p / 2)
  exact hPL.mono Q.open_source (fun _ hx => ⟨hx.1, hx.2.1⟩)
end AddCircle
end
section
open Set Geometry
namespace AddMonoidHom
theorem rkK
    {E F X : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup X] [Qe X]
    (p : E →+ X) (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (L : E ≃ᴬ[ℝ] F) :
    ∃ c : E → Qb X F,
      (∀ x : X, ∃ i, x ∈ (c i).source) ∧
      (∀ i j, (c i).symm.trans (c j) ∈ jz F) ∧
      ∀ i y, (c i).symm y = p (L.symm y) := by
  let c : E → Qb X F := fun i =>
    (hp.localInverseAt i).transHomeomorph L.toHomeomorph
  have hinv (i : E) (y : F) : (c i).symm y = p (L.symm y) := by
    change (hp.localInverseAt i).symm (L.symm y) = p (L.symm y)
    rw [hp.localInverseAt_symm]
  refine ⟨c, ?_, ?_, hinv⟩
  · intro x
    obtain ⟨i, rfl⟩ := hsurj x
    exact ⟨i, hp.apply_self_mem_localInverseAt_source⟩
  · intro i j
    apply (amL _).mpr
    apply k7.locality
    intro z hz
    let v := L.symm z
    have hv : p v ∈ (c j).source := by
      have h := hz.2
      change (c i).symm z ∈ (c j).source at h
      rwa [hinv] at h
    let w := L.symm (c j (p v))
    let delta := w - v
    have hw : p w = p v := by
      rw [← hinv j (c j (p v)), (c j).left_inv hv]
    have hdelta : p delta = 0 := by
      change p (w - v) = 0
      rw [map_sub, hw, sub_self]
    let a : F ≃ᴬ[ℝ] F := L.symm.trans
      ((ContinuousAffineEquiv.constVAdd ℝ E delta).trans L)
    have ha (y : F) : L.symm (a y) = delta + L.symm y := by
      change L.symm (L (delta + L.symm y)) = delta + L.symm y
      rw [L.symm_apply_apply]
    have haz : a z = c j (p v) := by
      change L ((w - v) + v) = c j (p v)
      rw [sub_add_cancel]
      exact L.apply_symm_apply _
    have hquot (y : F) : (c j).symm (a y) = (c i).symm y := by
      rw [hinv, hinv, ha, map_add, hdelta, zero_add]
    let U : Set F := a ⁻¹' (c j).target
    have hU : IsOpen U := (c j).open_target.preimage a.continuous
    have hzU : z ∈ U := by
      change a z ∈ (c j).target
      rw [haz]
      exact (c j).mapsTo hv
    refine ⟨U, hzU, ?_⟩
    apply (adV a.toContinuousAffineMap
      (((c i).symm.trans (c j)).open_source.inter hU)).congr
    intro y hy
    change a y = c j ((c i).symm y)
    rw [← hquot y, (c j).right_inv hy.2]
end AddMonoidHom
end
section
open Set Geometry
namespace Homeomorph
variable {E F V : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
theorem f8.rJ1 {S : Set E} {T : Set F} {B : Set V}
    {H : S ≃ₜ T} (hH : H.f8) {r : E → ℝ} {A : F → ℝ}
    (ju : ∀ p : S, A (H p) = r p) {c : ℝ}
    (L : B ≃ₜ (S ∩ {p | r p = c} : Set E)) (hL : L.f8) :
    ∃ G : B ≃ₜ (T ∩ {y | A y = c} : Set F), G.f8 ∧
      ∀ x : B, (G x : F) = H ⟨L x, (L x).property.1⟩ := by
  have hcopy := hL.symm
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := hcopy
  have hmem (p : S) : (p : E) ∈ S ∩ {p | r p = c} ↔
      (H p : F) ∈ T ∩ {y | A y = c} := by
    change ((p : E) ∈ S ∧ r p = c) ↔ (H p : F) ∈ T ∧ A (H p) = c
    simp only [p.property, (H p).property, ju p, true_and]
  let R := H.aqz inter_subset_left inter_subset_left hmem
  have hR : R.f8 :=
    hH.aqz inter_subset_left inter_subset_left hmem J hJ hJs
  exact ⟨L.trans R, hL.trans hR, fun _ => rfl⟩
end Homeomorph
end
section
open Set Geometry
namespace IsLocalHomeomorph
theorem abI8
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X]
    {f : X → E} (hf : IsLocalHomeomorph f) :
    ∃ c : X → Qb X E,
      (∀ x, x ∈ (c x).source) ∧
      (∀ i, EqOn (c i) f (c i).source) ∧
      (∀ i j, EqOn ((c i).symm.trans (c j)) id ((c i).symm.trans (c j)).source) ∧
      ∀ i j, (c i).symm.trans (c j) ∈ jz E := by
  classical
  choose c hc heq using hf
  have adx (i j : X) : EqOn ((c i).symm.trans (c j)) id
      ((c i).symm.trans (c j)).source := by
    intro x hx
    change c j ((c i).symm x) = x
    rw [← heq j, heq i]
    exact (c i).right_inv hx.1
  refine ⟨c, hc, fun i _ _ => (congrFun (heq i) _).symm, adx, ?_⟩
  intro i j
  apply (amL _).mpr
  exact (adV (ContinuousAffineMap.id ℝ E)
    ((c i).symm.trans (c j)).open_source).congr (adx i j).symm
end IsLocalHomeomorph
namespace IsLocalHomeomorphOn
theorem iYP
    {X Y : Type*} [Qe X] [Qe Y]
    {f : X → Y} {U : Set X} (hf : IsLocalHomeomorphOn f U) (hU : IsOpen U) :
    IsLocalHomeomorph (fun x : U => f x) := by
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact hf.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    (fun x _ => x.property)
end IsLocalHomeomorphOn
end
section
open Set
namespace Geometry.SimplicialComplex
section Incidence
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Qg E]
theorem abSZ (K : SimplicialComplex 𝕜 E)
    {s : Finset E} {n : ℕ} (hcard : s.card = n)
    (ace : (K.aaQ s).vertices.ncard = 2) : K.d0U n s := by
  classical
  obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp ace
  have hp : p ∈ (K.aaQ s).vertices := by rw [he]; exact Or.inl rfl
  have hq : q ∈ (K.aaQ s).vertices := by rw [he]; exact Or.inr rfl
  have hps := (K.cwm s hp).2
  have hqs := (K.cwm s hq).2
  have hpt : insert p s ∈ K.faces := by
    simpa only [Finset.union_singleton] using hp.2.2
  have hqu : insert q s ∈ K.faces := by
    simpa only [Finset.union_singleton] using hq.2.2
  refine ⟨insert p s, hpt, insert q s, hqu,
    Finset.subset_insert p s, Finset.subset_insert q s, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hps, hcard]
  · rw [Finset.card_insert_of_notMem hqs, hcard]
  · intro h
    have hp' : p ∈ insert q s := h ▸ Finset.mem_insert_self p s
    exact (Finset.mem_insert.mp hp').elim hpq hps
end Incidence
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aIr (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  by_contra hsub
  have kZ : s ∩ t ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun he => hsub (he ▸ Finset.inter_subset_right)⟩
  have hxi : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull hs ht ⟨intrinsicInterior_subset hxs, hxt⟩
  have cW := (K.indep hs).bGV kZ hxi
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at cW
  exact cW.2 hxs
variable {F : Type*} [FiniteDimensional ℝ E] [Qg E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem ac0a (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces,
      t ⊆ u ∧ u.card = Module.finrank ℝ F + 1)
    {s : Finset E} (hs : s ∈ K.faces)
    (hpair : ∀ t ∈ K.faces, s ⊆ t → t.card = Module.finrank ℝ F →
      K.d0U (Module.finrank ℝ F) t)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (Q : E →L[ℝ] F) (hinj : InjOn Q (K.ags s).space) :
    Q x ∈ interior (Q '' (K.ags s).space) := by
  classical
  have ac5y : ∀ t ∈ (K.ags s).faces,
      ∃ u ∈ (K.ags s).faces, t ⊆ u ∧ u.card = Module.finrank ℝ F + 1 := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := hpure (s ∪ t) ht.2
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have htu : t ⊆ u := Finset.subset_union_right.trans hstu
    refine ⟨u, ⟨hu, ?_⟩, htu, hucard⟩
    simpa only [Finset.union_eq_right.mpr hsu] using hu
  have ac5z : s ∈ (K.ags s).faces :=
    ⟨hs, by simpa only [Finset.union_self] using hs⟩
  have ac5A : x ∈ (K.ags s).space :=
    convexHull_subset_space ac5z (intrinsicInterior_subset hx)
  apply (K.ags s).ac5l
    (gZf hfinite s) Q hinj ac5y ac5A
  intro t ht htcard hxt
  have hst := K.aIr hs ht.1 hx hxt
  obtain ⟨u, hu, v, hv, htu, htv, hucard, hvcard, huv⟩ := hpair t ht.1 hst htcard
  refine ⟨u, ⟨hu, ?_⟩, v, ⟨hv, ?_⟩, htu, htv, hucard, hvcard, huv⟩
  · simpa only [Finset.union_eq_right.mpr (hst.trans htu)] using hu
  · simpa only [Finset.union_eq_right.mpr (hst.trans htv)] using hv
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem acRh
    {M E ι : Type*} [Qe M]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {f : M → ℝ}
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    {R S : Set M} (hS : Qk S) (hSR : S ⊆ frontier R)
    (fq : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : Qb M E),
        psi.contLinear u = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (s : Finset S) (B : s → Qb M E)
      (psi : s → E →ᴬ[ℝ] ℝ) (u : s → E) (K : s → SimplicialComplex ℝ E),
      (∀ i, (psi i).contLinear (u i) = 1) ∧
      (∀ i, (K i).faces.Finite) ∧
      (∀ i, (K i).space ⊆ (B i).target) ∧
      (∀ i, (K i).n9 (f ∘ (B i).symm)) ∧
      (∀ i, (K i).aTV (psi i).toAffineMap) ∧
      (∀ i j, (e j).symm.trans (B i) ∈ jz E) ∧
      (∀ i y, y ∈ (B i).source → (y ∈ R ↔ 0 ≤ psi i (B i y))) ∧
      ∀ x ∈ S, ∃ i, x ∈ (B i).source ∧ B i x ∈ interior (K i).space := by
  classical
  have hchoose (x : S) :
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : Qb M E)
        (K : SimplicialComplex ℝ E),
        psi.contLinear u = 1 ∧ (x : M) ∈ B.source ∧ B x ∈ interior K.space ∧
        K.faces.Finite ∧ K.space ⊆ B.target ∧ K.n9 (f ∘ B.symm) ∧
        K.aTV psi.toAffineMap ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y) := by
    obtain ⟨psi, u, B, hnorm, hxB, _, aXD, hBR⟩ := fq x (hSR x.property)
    obtain ⟨K, hK, hxK, hKt, hfK⟩ :=
      iNQ e hcover hf B aXD
        (B x) (B.mapsTo hxB)
    let N := hK.toFinset.sup Finset.card
    have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
      (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
    obtain ⟨L, hL, hLK, _, ac5o⟩ :=
      K.bNi hK hN {psi.toAffineMap}
    refine ⟨psi, u, B, L, hnorm, hxB, ?_, hL, ?_, hLK.a50 hfK,
      ac5o psi.toAffineMap (Finset.mem_singleton_self _), aXD, hBR⟩
    · rwa [hLK.aaN]
    · rw [hLK.aaN]
      exact hKt
  choose psi u B K hnorm hxB hxK hK hKt hfK m7O aXD hBR using hchoose
  let V : S → Set M := fun x => (B x).source ∩ (B x) ⁻¹' interior (K x).space
  have hV (x : S) : IsOpen (V x) :=
    (B x).continuousOn_toFun.isOpen_inter_preimage (B x).open_source isOpen_interior
  have hxV (x : S) : (x : M) ∈ V x := ⟨hxB x, hxK x⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  refine ⟨s, (fun i => B i.val), (fun i => psi i.val), (fun i => u i.val),
    (fun i => K i.val), (fun i => hnorm i.val), (fun i => hK i.val),
    (fun i => hKt i.val), (fun i => hfK i.val), (fun i => m7O i.val),
    (fun i => aXD i.val), (fun i => hBR i.val), ?_⟩
  intro x hx
  obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨q, hqs⟩, hxq⟩
end OpenPartialHomeomorph
end
section
open Set
namespace aDv
def atV : Polygon (ℝ × ℝ) 3 := ⟨![(0, 0), (1, 0), (0, 1)]⟩
def aON : Polygon (ℝ × ℝ) 3 := ⟨![(0, 1), (-1, 0), (0, 0)]⟩
def bQ3 : Polygon (ℝ × ℝ) 3 := ⟨![(-1, 0), (1, 0), (0, 1)]⟩
private theorem nkp {a b : ℝ} (hab : a ≠ b) :
    Qi ℝ ![(a, (0 : ℝ)), (b, 0), (0, 1)] := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have h : Qi ℝ ![(a, (0 : ℝ)), (0, 1), (b, 0)] := by
    apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
    · simpa only [ne_eq, Prod.mk.injEq, and_true] using hab
    · simp [S]
    · simp [S]
    · simp [S]
  exact h.comm_right
theorem ciL : Qi ℝ atV :=
  nkp (by norm_num)
theorem gTW : Qi ℝ aON :=
  (nkp (a := -1) (b := 0) (by norm_num)).comm_right.comm_left
theorem khU : Qi ℝ bQ3 :=
  nkp (by norm_num)
private theorem i4o (P : Polygon (ℝ × ℝ) 3) (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ i, L (P i) ≤ r) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range P)) : L x ≤ r :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) ((convex_Iic r).linear_preimage L) hx
private theorem kuO (P : Polygon (ℝ × ℝ) 3) (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ i, r ≤ L (P i)) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range P)) : r ≤ L x :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) ((convex_Ici r).linear_preimage L) hx
theorem b7C (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range atV) ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨kuO _ (LinearMap.fst ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [atV]) hx,
      kuO _ (LinearMap.snd ℝ ℝ ℝ) 0
        (by intro i; fin_cases i <;> norm_num [atV]) hx,
      i4o _ (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [atV]) hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype ![1 - x.1 - x.2, x.1, x.2] atV
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, atV]
theorem rIW (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range aON) ↔ x.1 ≤ 0 ∧ 0 ≤ x.2 ∧ x.2 - x.1 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨i4o _ (LinearMap.fst ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [aON]) hx,
      kuO _ (LinearMap.snd ℝ ℝ ℝ) 0
        (by intro i; fin_cases i <;> norm_num [aON]) hx,
      i4o _ (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [aON]) hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype ![x.2, -x.1, 1 + x.1 - x.2] aON
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
      ring
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, aON]
theorem rIX (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range bQ3) ↔
      0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 ∧ x.2 - x.1 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨kuO _ (LinearMap.snd ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [bQ3]) hx,
      i4o _ (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [bQ3]) hx,
      i4o _ (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [bQ3]) hx⟩
  · rintro ⟨hy, hp, hm⟩
    apply mem_convexHull_of_exists_fintype
      ![(1 - x.2 - x.1) / 2, (1 - x.2 + x.1) / 2, x.2] bQ3
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
      ring
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, bQ3]
      ring
theorem mLS (x : ℝ × ℝ) :
    x ∈ segment ℝ (0, 1) (0, 0) ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    change a * 0 + b * 0 = 0 ∧ 0 ≤ a * 1 + b * 0 ∧ a * 1 + b * 0 ≤ 1
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨x.2, 1 - x.2, hy, by linarith, by ring, ?_⟩
    apply Prod.ext <;> simp [hx]
theorem mQR (x : ℝ × ℝ) :
    x ∈ openSegment ℝ (0, 1) (0, 0) ↔ x.1 = 0 ∧ 0 < x.2 ∧ x.2 < 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    change a * 0 + b * 0 = 0 ∧ 0 < a * 1 + b * 0 ∧ a * 1 + b * 0 < 1
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨x.2, 1 - x.2, hy, by linarith, by ring, ?_⟩
    apply Prod.ext <;> simp [hx]
theorem f8N : convexHull ℝ (range atV) ∪ convexHull ℝ (range aON) =
    convexHull ℝ (range bQ3) := by
  ext x
  simp only [mem_union, b7C, rIW, rIX]
  constructor
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩) <;> exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨hy, hp, hm⟩
    rcases le_total 0 x.1 with hx | hx
    · exact Or.inl ⟨hx, hy, hp⟩
    · exact Or.inr ⟨hx, hy, hm⟩
theorem f8L : convexHull ℝ (range atV) ∩ convexHull ℝ (range aON) =
    segment ℝ (0, 1) (0, 0) := by
  ext x
  simp only [mem_inter_iff, b7C, rIW, mLS]
  constructor
  · rintro ⟨⟨hx, hy, hp⟩, ⟨hx', _, hm⟩⟩
    exact ⟨by linarith, hy, by linarith⟩
  · rintro ⟨hx, hy, hy'⟩
    exact ⟨⟨by linarith, hy, by linarith⟩, ⟨by linarith, hy, by linarith⟩⟩
end aDv
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Qa F] [Qc ℝ F]
theorem abSW (K : SimplicialComplex ℝ E)
    (hK : Qi ℝ ((↑) : K.vertices → E)) {p : E} (hp : {p} ∈ K.faces)
    (f : E → F) (hf : (K.ags {p}).n9 f)
    (hinj : InjOn f (K.ags {p}).space)
    (kL : (interior (f '' (K.ags {p}).space)).Nonempty) :
    Nonempty (c5T (Module.finrank ℝ F) (K.ags {p}).space) := by
  obtain ⟨a, hav⟩ := hK.eBT f
  have hva : EqOn a f (K.ags {p}).vertices :=
    fun x hx => hav (K.geg {p} hx)
  have haf := ((K.ags {p}).wY a).c5b hf hva
  have hQ : InjOn a.contLinear (K.ags {p}).space := by
    intro x hx y hy he
    have iFa := a.contLinear_map_vsub x y
    change a.contLinear (x - y) = a x - a y at iFa
    rw [map_sub, he, sub_self] at iFa
    exact hinj hx hy ((haf hx).symm.trans ((sub_eq_zero.mp iFa.symm).trans (haf hy)))
  obtain ⟨c, hc, hb⟩ := K.acKr hK hp a.contLinear hQ
  have adx := Submodule.niF a.contLinear hc hb
  let R : AffineSubspace ℝ F := AffineSubspace.map a.toAffineMap ⊤
  have himage : f '' (K.ags {p}).space ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, AffineSubspace.mem_top ℝ E x, haf hx⟩
  have htop : R = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top kL]
    exact affineSpan_le.mpr (interior_subset.trans himage)
  have njg : Function.Surjective a := by
    intro y
    have hy : y ∈ R := by rw [htop]; trivial
    obtain ⟨x, _, he⟩ := hy
    exact ⟨x, he⟩
  have hsurj : Function.Surjective a.contLinear := a.toAffineMap.linear_surjective_iff.mpr njg
  have hrange : LinearMap.range a.contLinear.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := a.contLinear.toLinearMap.finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hdim
  refine ⟨⟨⟨a.contLinear.ker⟩, ?_, adx⟩⟩
  change Module.finrank ℝ a.contLinear.ker + Module.finrank ℝ F = Module.finrank ℝ E
  omega
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
theorem q4w
    {E F : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : Qs f K.space) {S : Set E}
    (hSK : S ⊆ K.space) (hfS : fF f S)
    {W V : Set F} (hW : IsOpen W) (hfW : MapsTo f K.space W)
    {B : Set E} (hB : Qk B) (hBK : B ⊆ K.space)
    (hV : IsOpen V) (hfV : MapsTo f B V) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      (∀ x ∈ K.space, segment ℝ (f x) (g x) ⊆ W) ∧
      ∀ x ∈ B, segment ℝ (f x) (g x) ⊆ V := by
  have kL : Qk (f '' K.space) :=
    (K.adC hK).image_of_continuousOn hf
  have hpart : Qk (f '' B) := hB.image_of_continuousOn (hf.mono hBK)
  obtain ⟨r, hr, hrW⟩ := kL.exists_thickening_subset_open hW hfW.image_subset
  obtain ⟨s, hs, hsV⟩ := hpart.exists_thickening_subset_open hV hfV.image_subset
  obtain ⟨g, L, hL, hLK, hg, _, hfix, yJ⟩ :=
    K.mLc hK hf hSK hfS (lt_min hr hs)
  have hball (x : E) (hx : x ∈ K.space) :
      segment ℝ (f x) (g x) ⊆ ball (f x) (min r s) :=
    (convex_ball (f x) (min r s)).segment_subset (mem_ball_self (lt_min hr hs))
      (by simpa only [mem_ball, dist_eq_norm] using yJ x hx)
  refine ⟨g, ⟨L, hL, hLK.aaN, hg⟩, hfix, ?_, ?_⟩
  · intro x hx y hy
    apply hrW
    exact mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx,
      lt_of_lt_of_le (hball x hx hy) (min_le_left r s)⟩
  · intro x hx y hy
    apply hsV
    exact mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx,
      lt_of_lt_of_le (hball x (hBK hx) hy) (min_le_right r s)⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
section Algebraic
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Qg E]
theorem bUL (K : SimplicialComplex 𝕜 E) (p : E) :
    K.ags {p} = K.jZ p := by
  ext t
  change (t ∈ K.faces ∧ {p} ∪ t ∈ K.faces) ↔
    (t ∈ K.faces ∧ insert p t ∈ K.faces)
  rw [Finset.singleton_union]
end Algebraic
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [Qg E] [Qg F] {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.df7 (hf : K.n9 f)
    (hinj : InjOn f K.space) {p : E} (hp : {p} ∈ K.faces) :
    ((hf.afc hinj).jZ (f p)).space = f '' (K.jZ p).space := by
  simpa only [Finset.image_singleton, bUL] using
    hf.rHt hinj hp
theorem n9.blI (hf : K.n9 f)
    (hinj : InjOn f K.space) {p : E} (hp : {p} ∈ K.faces) :
    ((hf.afc hinj).link (f p)).space = f '' (K.link p).space := by
  simpa only [Finset.image_singleton, aYo] using
    (hf.gVo hinj hp).1
omit [Qg E] [Qg F] in
theorem n9.ni5 (hf : K.n9 f)
    (hinj : InjOn f K.space) {n k : ℕ}
    (hcount : ∀ s ∈ K.faces, s.card = n →
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s ⊆ t}.ncard = k) :
    ∀ s ∈ (hf.afc hinj).faces, s.card = n →
      {t : Finset F | t ∈ (hf.afc hinj).faces ∧
        t.card = n + 1 ∧ s ⊆ t}.ncard = k := by
  classical
  intro s hs hsc
  rw [hf.aq0 hinj] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  have dgx : (u.image f).card = u.card :=
    Finset.card_image_iff.mpr (hinj.mono (K.subset_space hu))
  have huc : u.card = n := dgx.symm.trans hsc
  have ace := hf.bYK hinj hu
  rw [(hf.afc hinj).a7d,
    K.a7d, hsc, huc] at ace
  exact ace.trans (hcount u hu huc)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F G : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
  [Qa G] [Qc ℝ G]
variable [FiniteDimensional ℝ E]
theorem fF.prod_mk {f : E → F} {g : E → G} {S : Set E}
    (hf : fF f S) (hg : fF g S) :
    fF (fun x => (f x, g x)) S := by
  obtain ⟨K, hK, hKS, hfK⟩ := hf
  obtain ⟨L, hL, hLS, hgL⟩ := hg
  obtain ⟨R, hR, hRK, hRL⟩ :=
    SimplicialComplex.dgp K L hK hL (hKS.trans hLS.symm)
  refine ⟨R, hR, hRK.aaN.trans hKS, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hRK.a50 hfK s hs
  obtain ⟨b, hb⟩ := hRL.a50 hgL s hs
  exact ⟨a.prod b, fun x hx => Prod.ext (ha hx) (hb hx)⟩
theorem fF.add {f g : E → F} {S : Set E}
    (hf : fF f S) (hg : fF g S) :
    fF (fun x => f x + g x) S :=
  (hf.prod_mk hg).postcomp
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap
theorem fF.sub {f g : E → F} {S : Set E}
    (hf : fF f S) (hg : fF g S) :
    fF (fun x => f x - g x) S :=
  (hf.prod_mk hg).postcomp
    (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acKQ
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) {O : Set K.space} (hO : IsOpen O)
    (hJO : ∀ x : K.space, (x : E) ∈ J.space → x ∈ O) :
    ∃ (R L : SimplicialComplex ℝ E) (P : Set E),
      R.faces.Finite ∧ R.aqi K ∧ L ≤ R ∧ L.space = J.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      Qk P ∧ J.space ⊆ P ∧ P ⊆ Subtype.val '' O ∧
      ∀ s ∈ R.faces, (convexHull ℝ (s : Set E) ∩ J.space).Nonempty →
        convexHull ℝ (s : Set E) ⊆ P := by
  classical
  obtain ⟨T, P, hT, hTK, hP, hJP, hPO, q7⟩ :=
    K.acKR hK (J.adC hJ) hJK hO hJO
  obtain ⟨R, L, hR, hRT, hLR, hLJ⟩ :=
    T.eCd J hT hJ
      (fun x hx => hTK.aaN.symm ▸ hJK hx)
  let : Fintype R.faces := hR.fintype
  let : Fintype L.faces := (hR.subset hLR).fintype
  have hsub := R.azA.trans hRT
  refine ⟨R.aaB, L.aaB, P,
    R.buk, hsub.trans hTK,
    L.c44 hLR,
    L.azA.aaN.trans hLJ,
    fun s hs hv => R.kjX hLR hs hv,
    hP, hJP, hPO, ?_⟩
  intro s hs nZ
  obtain ⟨t, ht, hst⟩ := hsub.bDU s hs
  have acKS : (convexHull ℝ (t : Set E) ∩ J.space).Nonempty := by
    obtain ⟨x, hxs, hxJ⟩ := nZ
    exact ⟨x, hst hxs, hxJ⟩
  exact hst.trans (q7 t ht acKS)
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {E F : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qn ℝ F]
  [FiniteDimensional ℝ F]
theorem acL1 (J : F →L[ℝ] E) (hJ : Function.Injective J)
    (P : aLx E) (hP : IsCompl J.range P.subspace) :
    Function.RightInverse J (eEZ J P.subspace.starProjection) ∧
      (eEZ J P.subspace.starProjection).ker = P.subspace := by
  let Q := J.geU hJ ⟨P, hP⟩
  have hker : Q.val.ker = P.subspace := J.niy hJ ⟨P, hP⟩
  have he : eEZ J P.subspace.starProjection = Q.val := by
    simpa only [hker] using Q.val.rHu J Q.property
  rw [he]
  exact ⟨Q.property, hker⟩
end ContinuousLinearMap
namespace Geometry.aLx
variable {E F : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qn ℝ F]
  [FiniteDimensional ℝ F]
theorem a9G.acIi {P : E → aLx E}
    {U : Set E} (hP : a9G P U) (J : F →L[ℝ] E)
    (hJ : Function.Injective J) (hcompl : ∀ x ∈ U, IsCompl J.range (P x).subspace) :
    ∃ Q : E → E →L[ℝ] F, Qt ℝ ∞ Q U ∧
      (∀ x ∈ U, Function.RightInverse J (Q x) ∧ (Q x).ker = (P x).subspace) ∧
      ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y - x ∈ (Q x).ker → Q y = Q x := by
  let Q : E → E →L[ℝ] F := fun x =>
    ContinuousLinearMap.eEZ J (P x).subspace.starProjection
  have hspec (x : E) (hx : x ∈ U) :
      Function.RightInverse J (Q x) ∧ (Q x).ker = (P x).subspace :=
    J.acL1 hJ (P x) (hcompl x hx)
  refine ⟨Q, ?_, hspec, ?_⟩
  · intro x hx
    have hi := (Q x).njH J (hspec x hx).1
    have hi' : Function.Injective (ContinuousLinearMap.cdF J
        (P x).subspace.starProjection) := by
      simpa only [(hspec x hx).2] using hi
    exact (J.acLS _ hi').comp_contDiffWithinAt x
      (hP.gZV x hx)
  · intro x hx
    filter_upwards [hP.eventually_eq x hx] with y hy hxy
    rw [(hspec x hx).2] at hxy
    exact congrArg (fun R : aLx E =>
      ContinuousLinearMap.eEZ J R.subspace.starProjection) (hy hxy)
end Geometry.aLx
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem rhz (K : SimplicialComplex ℝ E)
    (e : Qb E F) (hsource : K.space = e.source)
    (hK : ∀ x ∈ K.space, ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite)
    (hind : ∀ s ∈ K.faces, Qi ℝ ((↑) : ↥(e '' (s : Set E)) → F))
    (aJQ : ∀ s ∈ K.faces,
      e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E))) :
    ∃ p : Qb E F,
      p.source = e.source ∧ p.target = e.target ∧ K.n9 p ∧
      EqOn p e K.vertices ∧ k7 p p.source ∧
      k7 p.symm p.target := by
  classical
  let D := K.eEW e (e.injOn.mono hsource.subset) hind aJQ
  have cMK : D.space = e.target := by
    rw [kt8, hsource, e.image_source_eq_target]
  have bJd := K.ni1 e hsource.subset hind aJQ hK
  have hKopen : IsOpen K.space := hsource ▸ e.open_source
  have bLP : IsOpen D.space := cMK ▸ e.open_target
  have hv : ∀ s ∈ K.faces, ∃ t ∈ D.faces, e '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    refine ⟨s.image e, ?_, ?_⟩
    · exact (K.gZ1 e (e.injOn.mono hsource.subset) hind aJQ) ▸
        mem_image_of_mem _ hs
    · rw [Finset.coe_image]
  have hw : ∀ t ∈ D.faces, ∃ s ∈ K.faces, e.symm '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    rw [gZ1] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨s, hs, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e.left_inv (hsource.subset (K.subset_space hs hx))]
  have hleft : LeftInvOn e.symm e K.vertices :=
    fun _ hx => e.left_inv (hsource.subset (K.vertices_subset_space hx))
  have hright : RightInvOn e.symm e D.vertices :=
    fun _ hy => e.right_inv (cMK.subset (D.vertices_subset_space hy))
  obtain ⟨f, g, q, hf, _, hfv, _, asx, abw, hq, hqi⟩ :=
    K.acM3 D hKopen bLP hK bJd
      e e.symm hv hw hleft hright
  have aEP : MapsTo f K.space D.space := by
    intro x hx
    rw [← hq ⟨x, hx⟩]
    exact (q ⟨x, hx⟩).property
  have aQG : MapsTo g D.space K.space := by
    intro y hy
    rw [← hqi ⟨y, hy⟩]
    exact (q.symm ⟨y, hy⟩).property
  have hgf : LeftInvOn g f K.space := by
    intro x hx
    have he := congrArg Subtype.val (q.symm_apply_apply ⟨x, hx⟩)
    simpa only [hqi, hq] using he
  have hfg : RightInvOn g f D.space := by
    intro y hy
    have he := congrArg Subtype.val (q.apply_symm_apply ⟨y, hy⟩)
    simpa only [hq, hqi] using he
  let p : Qb E F :=
    { toFun := f
      invFun := g
      source := K.space
      target := D.space
      map_source' := fun _ hx => aEP hx
      map_target' := fun _ hy => aQG hy
      left_inv' := fun _ hx => hgf hx
      right_inv' := fun _ hy => hfg hy
      open_source := hKopen
      open_target := bLP
      continuousOn_toFun := asx.continuousOn
      continuousOn_invFun := abw.continuousOn }
  exact ⟨p, hsource, cMK, hf, hfv, asx, abw⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
theorem cji {a b α β : ℝ}
    (hab : a ≤ b) (hαβ : α ≤ β) :
    frontier (Icc a b ×ˢ Icc α β) =
      ((Icc a b ×ˢ {α}) ∪ (Icc a b ×ˢ {β})) ∪
        (({a} ×ˢ Icc α β) ∪ ({b} ×ˢ Icc α β)) := by
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc hab, frontier_Icc hαβ]
  ext x
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  tauto
end Set
namespace Homeomorph
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem n9.nl0
    {K : SimplicialComplex ℝ E} {g : E → ℝ × E} (hg : K.n9 g)
    (aeu : ∀ v ∈ K.vertices, g v = 0 ∨ g v = (1, v))
    {x : E} (hx : x ∈ K.space) :
    0 ≤ (g x).1 ∧ (g x).1 ≤ 1 ∧ ((g x).1 = 1 → (g x).2 = x) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hg s hs
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
  have hv (v : E) (hvs : v ∈ s) : g v = 0 ∨ g v = (1, v) := by
    apply aeu v
    rw [vertices_eq]
    exact mem_biUnion hs hvs
  have oA : g x = ∑ v ∈ s, w v • g v := by
    calc
      g x = a x := ha hxs
      _ = ∑ v ∈ s, w v • a v := by
        change a.toAffineMap x = ∑ v ∈ s, w v • a.toAffineMap v
        have hmap := s.map_affineCombination id w hw1 a.toAffineMap
        simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
          Function.comp_apply, id_eq, hwx] using hmap
      _ = ∑ v ∈ s, w v • g v := by
        apply Finset.sum_congr rfl
        intro v hvs
        rw [ha (subset_convexHull ℝ _ hvs)]
  have hfst : (g x).1 = ∑ v ∈ s, w v * (g v).1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using
      congrArg Prod.fst oA
  have hunit (v : E) (hvs : v ∈ s) : 0 ≤ (g v).1 ∧ (g v).1 ≤ 1 := by
    rcases hv v hvs with hzero | r7
    · simp [hzero]
    · simp [r7]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfst]
    exact Finset.sum_nonneg (fun v hvs => mul_nonneg (hw v hvs) (hunit v hvs).1)
  · rw [hfst, ← hw1]
    apply Finset.sum_le_sum
    intro v hvs
    exact (mul_le_mul_of_nonneg_left (hunit v hvs).2 (hw v hvs)).trans_eq (mul_one _)
  · intro hone
    have hsum : ∑ v ∈ s, w v * (1 - (g v).1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hw1, ← hfst, hone, sub_self]
    have aiL (v : E) (hvs : v ∈ s) (hzero : g v = 0) : w v = 0 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v hvs => mul_nonneg (hw v hvs) (sub_nonneg.mpr (hunit v hvs).2))).mp
          hsum v hvs
      simpa [hzero] using hterm
    have hsnd : (g x).2 = ∑ v ∈ s, w v • (g v).2 := by
      simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd oA
    rw [hsnd, ← hwx]
    apply Finset.sum_congr rfl
    intro v hvs
    rcases hv v hvs with hzero | r7
    · simp [aiL v hvs hzero]
    · simp [r7]
variable [FiniteDimensional ℝ E]
theorem ac3Y (J K : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hK : K.faces.Finite) (hJK : J.space ⊆ K.space)
    {U : Set E} (hU : IsOpen U) (hJU : J.space ⊆ U) :
    ∃ g : E → ℝ × E, fF g K.space ∧
      EqOn g (fun x => (1, x)) J.space ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) ∧
      (∀ x, 0 ≤ (g x).1 ∧ (g x).1 ≤ 1) ∧
      (∀ x, (g x).1 = 1 → (g x).2 = x) := by
  classical
  let a : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have ha : fF (fun x : E => ((1 : ℝ), x)) J.space :=
    ⟨J, hJ, rfl, J.wY a⟩
  obtain ⟨g, R, hR, hRK, hg, hgv, heq, aO7, cla⟩ :=
    ha.rF0 K hK hJK ha.isCompact
      (fun _ hx hn => False.elim (hn hx)) hU hJU
  have aeu (v : E) (hv : v ∈ R.vertices) : g v = 0 ∨ g v = (1, v) := by
    rw [hgv hv]
    by_cases hvJ : v ∈ J.space
    · exact Or.inr (indicator_of_mem hvJ _)
    · exact Or.inl (indicator_of_notMem hvJ _)
  refine ⟨g, ⟨R, hR, hRK, hg⟩, heq, aO7, cla, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K.space
    · have hbounds := hg.nl0 aeu (hRK.symm ▸ hx)
      exact ⟨hbounds.1, hbounds.2.1⟩
    · simp [cla x hx]
  · intro x bTG
    by_cases hx : x ∈ K.space
    · exact (hg.nl0 aeu (hRK.symm ▸ hx)).2.2 bTG
    · simp [cla x hx] at bTG
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem fF.c4Q
    {f : E → F} {s U : Set E} (hf : fF f s)
    (hU : IsOpen U) (hUs : U ⊆ interior s) : k7 f U := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  intro x hx
  obtain ⟨R, hR, hxR, hRU, hfR⟩ := hfK.e3k hK
    isCompact_singleton hU (singleton_subset_iff.mpr ⟨hUs hx, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRU hy).2, hfR⟩
end Geometry
namespace OpenPartialHomeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem iMM
    (e : Qb E E)
    (he : ∀ x ∈ e.source, ∃ s : Set E,
      x ∈ interior s ∧ fF (e : E → E) s) :
    e ∈ jz E := by
  apply (amL e).mpr
  intro x hx
  obtain ⟨s, hxs, K, hK, rfl, hfK⟩ := he x hx
  obtain ⟨R, hR, hxR, hRU, hfR⟩ := hfK.e3k hK
    isCompact_singleton e.open_source (singleton_subset_iff.mpr ⟨hxs, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRU hy).2, hfR⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
open scoped NNReal
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.kcg
    {f : E → E} {C : Set E} (hf : fF f C) (hcv : Convex ℝ C)
    (hzero : ∀ x ∈ frontier C, f x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
      Ql (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
      Ql (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
      (∀ (t : Icc (-ε) ε) (x : E), H t x = x + (t : ℝ) • C.indicator f x) ∧
      ∀ t : Icc (-ε) ε, (∀ x, x ∉ interior C → H t x = x) ∧ H t '' C = C ∧
        ∃ e : C ≃ₜ C, e.f8 ∧ ∀ x : C, (e x : E) = H t x := by
  classical
  obtain ⟨δ, hδ, dIJ⟩ := hf.rhD hcv hzero
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith hcv
  have hcopy := hf
  obtain ⟨K, hK, hKC, _⟩ := hcopy
  have hCc : IsClosed C := by
    rw [← hKC]
    exact (K.adC hK).isClosed
  have hu := hL.rFU hCc hzero
  let η : ℝ := ((L : ℝ) + 1)⁻¹ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have b8W : η * ((L : ℝ) + 1) = 1 / 2 := by
    have hpos : 0 < (L : ℝ) + 1 := by positivity
    dsimp [η]
    field_simp
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have htδ (t : Icc (-ε) ε) : |(t : ℝ)| ≤ δ :=
    (abs_le.mpr t.property).trans (min_le_left _ _)
  choose H hH using fun t : Icc (-ε) ε => dIJ t (htδ t)
  have oA (t : Icc (-ε) ε) (x : E) :
      H t x = x + (t : ℝ) • C.indicator f x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      exact (hH t).1 x hx
    · rw [indicator_of_notMem hx, smul_zero, add_zero]
      exact (hH t).2.1 x (fun hi => hx (interior_subset hi))
  have hcont : Ql (fun p : Icc (-ε) ε × E => H p.1 p.2) := by
    simp_rw [oA]
    exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul
      (hu.continuous.comp continuous_snd))
  have hanti (t : Icc (-ε) ε) : AntilipschitzWith 2 (H t) := by
    have htη : |(t : ℝ)| ≤ η := (abs_le.mpr t.property).trans (min_le_right _ _)
    have cQ : |(t : ℝ)| * (L : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right htη L.coe_nonneg).trans (by nlinarith)
    have heq : (H t : E → E) = fun x => x + (t : ℝ) • C.indicator f x :=
      funext (oA t)
    rw [heq]
    exact hu.acIM cQ
  exact ⟨ε, hε, H, hcont, Homeomorph.acL6 H hcont hanti,
    oA, fun t => (hH t).2⟩
end Geometry
end
section
open Set Geometry
namespace Submodule
end Submodule
namespace AbstractSimplicialComplex
variable {ι E F : Type*} [Finite ι]
  [Qa E] [Qn ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem acH8
    (A : Qr ι) (V : Submodule ℝ E)
    (b : Module.Basis ι ℝ V) (Q : E →L[ℝ] F) :
    A.bVf (fun i => Q (b i)) ↔
      Q.ker.aHD (V.subtype '' (A.dva b).cone.space) := by
  classical
  let := Fintype.ofFinite ι
  constructor
  · intro h
    obtain ⟨c, hc, hb⟩ := e4G.acH9
      (⟨Q.comp V.subtypeL, h⟩ : A.e4G b F)
    apply Submodule.niF Q hc
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hb x hx y hy
  · intro h
    apply A.rFt b (Q.comp V.subtypeL)
    intro x hx y hy he
    apply Subtype.ext
    exact h.injOn Q rfl ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he
theorem abT9
    (A : Qr ι) (V : Submodule ℝ E)
    (b : Module.Basis ι ℝ V) (Q : E →L[ℝ] F) :
    A.bVf (fun i => Q (b i)) ↔
      InjOn Q (V.subtype '' (A.dva b).cone.space) := by
  constructor
  · intro h
    exact ((A.acH8 V b Q).mp h).injOn Q rfl
  · intro h
    apply A.rFt b (Q.comp V.subtypeL)
    intro x hx y hy he
    exact Subtype.ext (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he)
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace ContinuousLinearMap
variable {E F : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
noncomputable def acHO (J : F →L[ℝ] E)
    (hJ : Function.Injective J) (A : Set E) :
    J.range.ktY A ≃ₜ
      {Q : E →L[ℝ] F // Function.RightInverse J Q ∧ Q.ker.aHD A} := by
  let e : {Q : J.gcH // Q.val.ker.aHD A} ≃ₜ
      {Q : E →L[ℝ] F // Function.RightInverse J Q ∧ Q.ker.aHD A} := {
    toFun := fun Q => ⟨Q.val.val, Q.val.property, Q.property⟩
    invFun := fun Q => ⟨⟨Q.val, Q.property.1⟩, Q.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ |>.subtype_mk _ }
  refine ((J.geU hJ).subtype ?_).trans e
  intro P
  rw [J.niy hJ]
theorem acHP (J : F →L[ℝ] E)
    (hJ : Function.Injective J) (A : Set E)
    (hdisjoint : ∀ P : Submodule ℝ E, P.aHD A → Disjoint J.range P)
    [ContractibleSpace (c5T (Module.finrank ℝ F) A)] :
    ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse J Q ∧
      Q.ker.aHD A} := by
  have hdim : Module.finrank ℝ J.range = Module.finrank ℝ F :=
    LinearMap.finrank_range_of_inj hJ
  exact ((rFm (Module.finrank ℝ F) A J.range hdim hdisjoint).trans
    (J.acHO hJ A)).symm.contractibleSpace
end ContinuousLinearMap
end
section
open Set Geometry
open scoped NNReal
theorem LipschitzOnWith.acQF {f : ℝ → ℝ} {s : Set ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f s) {ε : ℝ} (hε : |ε| * (L : ℝ) < 1) :
    StrictMonoOn (fun t => t + ε * f t) s := by
  intro u hu v hv huv
  have hd : |f v - f u| ≤ (L : ℝ) * (v - u) := by
    have h := hf.dist_le_mul v hv u hu
    simpa only [Real.dist_eq, abs_of_pos (sub_pos.mpr huv)] using h
  have he : |ε * (f v - f u)| ≤ (|ε| * (L : ℝ)) * (v - u) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg ε)
  have jG := (abs_le.mp he).1
  have hstrict := mul_lt_mul_of_pos_right hε (sub_pos.mpr huv)
  nlinarith
namespace Geometry
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [Qg E]
  [Qa F] [Qc ℝ F]
  {K : SimplicialComplex ℝ E}
theorem n9.niG
    {hlin : ∀ s ∈ K.faces, Qq ℝ ((↑) : s → E)}
    {hrad : InjOn (NormedSpace.normalize : E → E) K.space}
    {g : E → F} (hg : (K.aNl hlin hrad).n9 g) (hg0 : g 0 = 0)
    (x : E) (hx : x ∈ K.space) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    g (r • x) = r • g x := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hg (insert 0 s) (e29 hlin hrad hs)
  have h0 : (0 : E) ∈ convexHull ℝ ((insert 0 s : Finset E) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  have hx' : x ∈ convexHull ℝ ((insert 0 s : Finset E) : Set E) :=
    convexHull_mono (Finset.subset_insert _ _) hxs
  have hrx : r • x ∈ convexHull ℝ ((insert 0 s : Finset E) : Set E) := by
    rw [Finset.coe_insert]
    exact i3A hxs hr
  have ha0 : a 0 = 0 := (ha h0).symm.trans hg0
  have rFE (y : E) : a y = a.contLinear y := by
    have h := congrFun (a : E →ᵃ[ℝ] F).decomp y
    change a y = a.contLinear y + a 0 at h
    rwa [ha0, add_zero] at h
  calc
    g (r • x) = a (r • x) := ha hrx
    _ = r • a x := by rw [rFE, rFE, map_smul]
    _ = r • g x := congrArg (fun y => r • y) (ha hx').symm
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Qg F]
  {f : E → F}
theorem n9.acIv
    (hf : K.n9 f) (hinj : InjOn f K.space) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, Qq ℝ ((↑) : s → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ s ∈ (hf.afc hinj).faces, Qq ℝ ((↑) : s → F))
    (bGU : InjOn (NormedSpace.normalize : F → F) (hf.afc hinj).space)
    (A : E →ₗ[ℝ] ℝ) (B C : F →ₗ[ℝ] ℝ)
    (ju : ∀ x ∈ K.space, B (f x) = A x)
    {P : Set E} (hPK : P ⊆ K.space) (bIh : P.Nonempty)
    (adH : ∀ x ∈ K.space, C (f x) = 0 ↔ x ∈ P) :
    ∃ e : (K.aNl aS4 bc9).space ≃ₜ
        ((hf.afc hinj).aNl a51 bGU).space,
      e.f8 ∧
      (e ⟨0, vertices_subset_space (dJm aS4 bc9)⟩ : F) = 0 ∧
      (∀ x, B (e x) = A x) ∧
      (∀ x, C (e x) = 0 ↔ (x : E) ∈ convexJoin ℝ {0} P) ∧
      (∀ x : K.space,
        (e ⟨x, zV (dhh aS4 bc9) x.property⟩ : F) = f x) ∧
      ∃ g : E → F, (K.aNl aS4 bc9).n9 g ∧
        g 0 = 0 ∧ EqOn g f K.space ∧ ∀ x, (e x : F) = g x := by
  obtain ⟨g, e, hg, hg0, hbase, he⟩ :=
    hf.fsz hinj hK aS4 bc9 a51 bGU
  have acX (y : E) (hy : y ∈ K.space) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      g (r • y) = r • f y :=
    (hg.niG hg0 y hy r hr).trans (congrArg (fun z => r • z) (hbase hy))
  have hcone := K.coL aS4 bc9 (bIh.mono hPK)
  have h0P : (0 : E) ∈ convexJoin ℝ {0} P :=
    subset_convexJoin_left bIh (mem_singleton 0)
  refine ⟨e, ⟨g, hg.afb (cU2 hK aS4 bc9), he⟩,
    (he _).trans hg0, ?_, ?_, ?_, g, hg, hg0, hbase, he⟩
  · intro x
    obtain ⟨y, hy, r, hr, hxy⟩ :=
      (aTU K.space (x : E)).mp (hcone ▸ x.property)
    rw [he, hxy, acX y hy r hr, map_smul, ju y hy, map_smul]
  · intro x
    rw [he]
    constructor
    · intro hxC
      obtain ⟨y, hy, r, hr, hxy⟩ :=
        (aTU K.space (x : E)).mp (hcone ▸ x.property)
      by_cases hr0 : r = 0
      · simpa only [hxy, hr0, zero_smul] using h0P
      · have hyC : C (f y) = 0 := by
          rw [hxy, acX y hy r hr, map_smul, smul_eq_mul] at hxC
          exact (mul_eq_zero.mp hxC).resolve_left hr0
        exact (aTU P (x : E)).mpr
          ⟨y, (adH y hy).mp hyC, r, hr, hxy⟩
    · intro hxP
      obtain ⟨y, hy, r, hr, hxy⟩ := (aTU P (x : E)).mp hxP
      rw [hxy, acX y (hPK hy) r hr, map_smul, (adH y (hPK hy)).mpr hy, smul_zero]
  · intro x
    exact (he _).trans (hbase x.property)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem fF.dYf
    {f : E → F} {S : Set E} (hf : fF f S) :
    ∃ (g : E → F) (U : Set E), IsOpen U ∧ S ⊆ U ∧
      k7 g U ∧ EqOn g f S := by
  classical
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  obtain ⟨N, r, hN, hKN, _, hr, hrK, a2N⟩ :=
    K.niJ hK isOpen_univ (subset_univ _)
  let g := f ∘ r
  have hg : fF g N.space :=
    (hfK.afb hK).comp (hr.afb hN) hrK
  obtain ⟨R, hR, hRN, hgR⟩ := hg
  let : Fintype R.faces := hR.fintype
  have hlocal : k7 g (interior R.space) :=
    hgR.mJB
      (locallyFinite_of_finite (fun s : R.faces => convexHull ℝ (s.val : Set E)))
  refine ⟨g, interior R.space, isOpen_interior, ?_, hlocal, ?_⟩
  · rwa [hRN]
  · intro x hx
    change f (r x) = f x
    rw [a2N hx]
    rfl
end Geometry
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem fF.iUnion {ι : Type*} [Finite ι]
    {f : E → F} {s : ι → Set E} (hs : ∀ i, fF f (s i)) :
    fF f (⋃ i, s i) := by
  choose J hJ oD q7 using hs
  obtain ⟨K, hK, btX, _⟩ := SimplicialComplex.bcW J hJ
  have hfK := kqx K hK J hJ q7
    (fun _ hx => btX ▸ hx)
  simpa only [btX, oD] using hfK
theorem bJZ {f : E → F} {s u : Set E}
    (hs : fF f s) (hu : fF f u) :
    fF f (s ∪ u) := by
  let S : Bool → Set E := fun b => if b then s else u
  have hS (b : Bool) : fF f (S b) := by cases b <;> assumption
  have hcover : (⋃ b, S b) = s ∪ u := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, S, Bool.false_eq_true, if_false, if_true,
      mem_union]
    exact or_comm
  rw [← hcover]
  exact fF.iUnion hS
end Geometry
namespace Homeomorph
theorem a8h {E F : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F]
    {s u : Set E} {t v : Set F} (e : s ≃ₜ t) (d : u ≃ₜ v)
    (he : e.f8) (hd : d.f8)
    (adq : ∀ x : s, (x : E) ∈ u ↔ (e x : F) ∈ v)
    (hagree : ∀ (x : E) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : F) = (d ⟨x, hxu⟩ : F)) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set F), H.f8 ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : F) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : F) = d x) := by
  have bjN := he
  have cDY := hd
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := bjN
  obtain ⟨_, ⟨J, hJ, hJu, _⟩, _⟩ := cDY
  obtain ⟨L, hL, oD⟩ := K.a8k J hK hJ
  rw [hKs, hJu] at oD
  exact kgI e d he hd L hL oD adq hagree
end Homeomorph
end
section
open Set Filter
open scoped Topology
private theorem acUG {q : ℝ × ℝ} (hx : q.1 ≤ 1) (hy : q.2 ≤ 1) :
    q ∈ segment ℝ (1, 0) (0, 0) ∪ segment ℝ (0, 0) (0, 1) ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
  constructor
  · rintro (hq | hq)
    · have hp := Prod.segment_subset (𝕜 := ℝ) (1, 0) (0, 0) hq
      norm_num [segment_eq_uIcc] at hp
      exact ⟨hp.1.1, by rw [hp.2], Or.inr hp.2⟩
    · have hp := Prod.segment_subset (𝕜 := ℝ) (0, 0) (0, 1) hq
      norm_num [segment_eq_uIcc] at hp
      exact ⟨by rw [hp.1], hp.2.1, Or.inl hp.1⟩
  · rintro ⟨hqx, hqy, hzero | hzero⟩
    · right
      refine ⟨1 - q.2, q.2, by linarith, hqy, by ring, ?_⟩
      ext <;> simp [hzero]
    · left
      refine ⟨q.1, 1 - q.1, hqx, by linarith, by ring, ?_⟩
      ext <;> simp [hzero]
namespace Polygon
theorem acUH {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 3))
    (aeH : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (abH : ∀ t : ℝ, 0 < t → (-t, -t) ∈ P.outside) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo 0 δ ×ˢ Ioo 0 δ ⊆ P.inside := by
  apply acUI (P.c4H hP hinj) (P.aP6 hP hinj)
    P.bjK.symm
    (by rw [P.cwy, union_comm]) _ _ abH
  · rw [← hcenter]
    apply frontier_subset_closure
    rw [P.aDc hP hinj]
    exact mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
  · have hlocal := P.nk9 hP hinj i
    rw [hcenter] at hlocal
    have jU : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.1 < 1 ∧ q.2 < 1 :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds (by norm_num)
    filter_upwards [hlocal, jU] with q hq hc
    rw [hq, edgeSet, edgeSet, Equiv.apply_symm_apply, aeH, hcenter, hnext,
      affineSegment_eq_segment, affineSegment_eq_segment]
    exact acUG hc.1.le hc.2.le
theorem rKD {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 3))
    (aeH : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    {h : ℝ} (hpos : 0 < h) (hle : h ≤ 1)
    (aeu : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 < h)) :
    {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} ⊆ P.inside := by
  obtain ⟨δ, hδ, aek⟩ := P.acUH hP hinj i aeH hcenter hnext
    (P.acUJ L hL hdir)
  have hdis := P.rKE hP hinj i aeH hcenter hnext hle aeu
  have hconv : Convex ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} :=
    ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      (((convex_Ioi (𝕜 := ℝ) 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Iio (𝕜 := ℝ) h).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)))
  apply P.acUK hconv.isPreconnected
    (fun _ hq hb => Set.disjoint_left.mp hdis hq hb)
  let t := min δ h / 4
  have ht : 0 < t := div_pos (lt_min hδ hpos) (by norm_num)
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ h]
  have hth : t + t < h := by dsimp [t]; linarith [min_le_right δ h]
  exact ⟨(t, t), ⟨ht, ht, hth⟩, aek ⟨⟨ht, htδ⟩, ht, htδ⟩⟩
end Polygon
end
section
open Set
namespace Polygon
theorem rKA {n m k : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (R : Polygon (ℝ × ℝ) (k + 3))
    (hP : P.vH) (hiP : Function.Injective P) (hvP : P.cjG)
    (hQ : Q.vH) (hiQ : Function.Injective Q) (hvQ : Q.cjG)
    (hR : R.vH) (hiR : Function.Injective R) (hvR : R.cjG)
    (hQP : Q.boundary ℝ ⊆ closure P.inside) (hRP : R.boundary ℝ ⊆ closure P.inside)
    (hcover : P.boundary ℝ ⊆ Q.boundary ℝ ∪ R.boundary ℝ)
    (hsum : ∀ q, P.aV3 q = Q.aV3 q + R.aV3 q) :
    Disjoint Q.inside R.inside ∧ closure P.inside = closure Q.inside ∪ closure R.inside := by
  have ccC := P.iN2 Q hP hiP hQ hiQ hQP
  have acVp := P.iN2 R hP hiP hR hiR hRP
  constructor
  · refine Set.disjoint_left.mpr fun q hqQ hqR => ?_
    have bGc := P.nlq hP hiP hvP (ccC hqQ)
    have bIj := Q.nlq hQ hiQ hvQ hqQ
    have f7V := R.nlq hR hiR hvR hqR
    have heq := hsum q
    omega
  · apply Subset.antisymm
    · intro q hq
      by_cases hqQ : q ∈ Q.boundary ℝ
      · left
        exact frontier_subset_closure (by rwa [Q.aDc hQ hiQ])
      by_cases hqR : q ∈ R.boundary ℝ
      · right
        exact frontier_subset_closure (by rwa [R.aDc hR hiR])
      have hqP : q ∉ P.boundary ℝ := fun h => (hcover h).elim hqQ hqR
      have kmt : q ∈ P.inside := by
        rw [closure_eq_self_union_frontier, P.aDc hP hiP] at hq
        exact hq.resolve_right hqP
      have hpne := (P.kvw hP hiP hvP hqP).mp kmt
      by_cases hqi : q ∈ Q.inside
      · exact Or.inl (subset_closure hqi)
      · right
        apply subset_closure
        apply (R.kvw hR hiR hvR hqR).mpr
        have ajO : Q.aV3 q = 0 := by
          by_contra hn
          exact hqi ((Q.kvw hQ hiQ hvQ hqQ).mpr hn)
        have heq := hsum q
        omega
    · exact union_subset (closure_mono ccC) (closure_mono acVp)
end Polygon
end
section
open Set Geometry
namespace Polygon
theorem acVz (P : Polygon (ℝ × ℝ) 3)
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), P.e5U K := by
  classical
  let V := Finset.univ.image P
  have hV : (V : Set (ℝ × ℝ)) = range P := by simp [V]
  have hind : Qi ℝ ((↑) : V → ℝ × ℝ) := by
    change Qi ℝ ((↑) : ↥(V : Set (ℝ × ℝ)) → ℝ × ℝ)
    rw [hV]
    exact (P.bRu hP hinj).range
  have hgen : ∀ s ∈ ({V} : Set (Finset (ℝ × ℝ))),
      Qi ℝ ((↑) : s → ℝ × ℝ) := by
    rintro s rfl
    exact hind
  have hinter : ∀ s ∈ ({V} : Set (Finset (ℝ × ℝ))), ∀ t ∈ ({V} : Set (Finset (ℝ × ℝ))),
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    rintro s rfl t rfl
    simp
  let K := SimplicialComplex.dYo {V} hgen hinter
  have q7 (s) : s ∈ K.faces ↔ s.Nonempty ∧ s ⊆ V := by
    simp [K, SimplicialComplex.acVA]
  have hcard : V.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  refine ⟨K, ?_⟩
  constructor
  · exact SimplicialComplex.gcD (finite_singleton V) hgen hinter
  · rw [SimplicialComplex.gXB]
    simp only [biUnion_singleton]
    rw [hV, P.rJi hP hinj]
  · intro x hx
    have hxV : x ∈ V := (q7 {x}).mp hx |>.2 (Finset.mem_singleton_self x)
    exact hV ▸ hxV
  · intro i
    apply (q7 _).mpr
    constructor
    · simp [aq4]
    · simp [aq4, V, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  · intro s hs
    refine ⟨V, (q7 V).mpr ⟨?_, Finset.Subset.refl V⟩, (q7 s).mp hs |>.2, hcard⟩
    exact Finset.card_pos.mp (by omega)
end Polygon
end
section
open Set
private theorem acUA (n : ℕ) :
    (⋃ i : Fin (n + 1), Icc (i : ℝ) ((i : ℝ) + 1)) = Icc (0 : ℝ) ((n : ℝ) + 1) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    have hsplit :
        (⋃ i : Fin (n + 2), Icc (i : ℝ) ((i : ℝ) + 1)) =
          (⋃ i : Fin (n + 1), Icc (i : ℝ) ((i : ℝ) + 1)) ∪
            Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
      ext x
      simp only [mem_iUnion, Fin.exists_iff_castSucc, Fin.val_last,
        Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mem_union, or_comm]
    rw [hsplit, ih, Icc_union_Icc_eq_Icc (by positivity) (by linarith)]
    simp only [Nat.cast_add, Nat.cast_one]
private theorem acUB (n : ℕ) :
    (⋃ i : Fin (n + 1), segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0)) =
      segment ℝ (0, 0) ((n : ℝ) + 1, 0) := by
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0).toAffineMap
  have hi (a b : ℝ) (hab : a ≤ b) :
      f '' Icc a b = segment ℝ (a, 0) (b, 0) := by
    rw [← segment_eq_Icc hab, image_segment]
    rfl
  simp_rw [← hi _ _ (le_add_of_nonneg_right zero_le_one)]
  rw [← image_iUnion, acUA, hi _ _ (by positivity)]
namespace Polygon
def dh6 (n : ℕ) : Polygon (ℝ × ℝ) 3 :=
  ⟨![(0, 0), ((n : ℝ) + 1, 0), (0, 1)]⟩
theorem gdE (n : ℕ) :
    Qi ℝ (dh6 n) := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have h : Qi ℝ
      ![((n : ℝ) + 1, (0 : ℝ)), (0, 1), (0, 0)] := by
    apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
    · have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
      simpa only [ne_eq, Prod.mk.injEq, and_true] using hn
    · simp [S]
    · simp [S]
    · simp [S]
  exact h.comm_right.comm_left
theorem acUC (n : ℕ) :
    (cdG n).boundary ℝ = (dh6 n).boundary ℝ := by
  have hsplit : (cdG n).boundary ℝ =
      (⋃ i : Fin (n + 1), segment ℝ ((i : ℝ), 0) ((i : ℝ) + 1, 0)) ∪
        segment ℝ ((n : ℝ) + 1, 0) (0, 1) ∪ segment ℝ (0, 1) (0, 0) := by
    ext x
    simp only [boundary, mem_iUnion, Fin.exists_iff_castSucc,
      i4H, i4I,
      g0p, mem_union]
    tauto
  rw [hsplit, acUB]
  ext x
  simp [boundary, dh6, edgeSet, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]
theorem rIS (n : ℕ) :
    (cdG n).boundary ℝ =
      frontier (convexHull ℝ (range (dh6 n))) := by
  rw [acUC,
    (dh6 n).dgk (gdE n)]
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
theorem f6B
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : ι → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      ∀ i, L i ≤ R ∧ (L i).space = (J i).space := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (J i).faces := (hJ i).fintype
  choose H hH using fun t : Σ i, (J i).faces =>
    t.2.val.cLO ((J t.1).indep t.2.property)
  let ccW := Finset.univ.biUnion H
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.bNi hK hn ccW
  let L (i : ι) : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ R.faces ∧ convexHull ℝ (s : Set E) ⊆ (J i).space}
      indep := fun hs => R.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨R.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨R, L, hR, hRK, fun i => ⟨fun _ hs => hs.1, ?_⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  · intro hx
    have hxR : x ∈ R.space := hRK.aaN.symm ▸ hJK i hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    let j : Σ i, (J i).faces := ⟨i, t, ht⟩
    have hHi : ∀ A ∈ H j, R.aTV A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hA⟩)
    have hxH : ∀ A ∈ H j, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H j, A y ≤ 0}
      rw [← hH j]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.eD8 (H j) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH j]
      exact hsH v hv
    have hsJ : convexHull ℝ (s : Set E) ⊆ (J i).space :=
      (convexHull_min hst (convex_convexHull ℝ _)).trans ((J i).convexHull_subset_space ht)
    exact mem_space_iff.mpr ⟨s, ⟨hs, hsJ⟩, hxs⟩
theorem b27
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : ι → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      ∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces := by
  classical
  obtain ⟨R, L, hR, hRK, hL⟩ :=
    K.f6B hK J hJ hJK
  let : Fintype R.faces := hR.fintype
  let (i : ι) : Fintype (L i).faces := (hR.subset (hL i).1).fintype
  refine ⟨R.aaB, fun i => (L i).aaB,
    R.buk, R.azA.trans hRK,
    fun i => ⟨(L i).c44 (hL i).1,
      (L i).azA.aaN.trans (hL i).2, ?_⟩⟩
  exact fun s hs hv => R.kjX (hL i).1 hs hv
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem a7f
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x : K.space) {O : Set K.space} (hO : IsOpen O) (xQ : x ∈ O) :
    ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧
      (Subtype.val : K.space → E) ⁻¹' J.space ⊆ O := by
  classical
  let U : Bool → Set K.space := fun b => if b then O else {x}ᶜ
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact isClosed_singleton.isOpen_compl
    · exact hO
  have hcover (y : K.space) : ∃ b, y ∈ U b := by
    by_cases hy : y = x
    · refine ⟨true, ?_⟩
      change y ∈ O
      rwa [hy]
    · exact ⟨false, hy⟩
  obtain ⟨L, hL, hLK, ac6⟩ := K.fv8 hK U hU hcover
  let H : L.space ≃ₜ K.space := Homeomorph.setCongr hLK.aaN
  let xL : L.space := H.symm x
  obtain ⟨s, hs, hxs, V, hV, hxV, hVS⟩ :=
    L.acWx hL xL
  obtain ⟨p, hps⟩ := L.nonempty_of_mem_faces hs
  have hp : {p} ∈ L.faces :=
    L.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  have hSP : (L.ags s).space ⊆ (L.ags {p}).space :=
    zV (L.rFg (Finset.singleton_subset_iff.mpr hps))
  have hxS : (x : E) ∈ (L.ags s).space :=
    hVS (mem_image_of_mem Subtype.val hxV)
  obtain ⟨b, hb⟩ := ac6 p hp
  have nlE : b = true := by
    cases b
    · exact False.elim ((hb x (hSP hxS)) (mem_singleton x))
    · rfl
  have hSO : (Subtype.val : K.space → E) ⁻¹' (L.ags s).space ⊆ O := by
    intro y hy
    have h := hb y (hSP hy)
    simpa only [nlE, U, if_true] using h
  refine ⟨L.ags s, H '' V, gZf hL s,
    ?_, H.isOpenMap V hV, ⟨xL, hxV, H.apply_symm_apply x⟩, ?_, hSO⟩
  · intro y hy
    exact hLK.aaN.subset (zV (L.geg s) hy)
  · rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hVS (mem_image_of_mem Subtype.val hz)
theorem duf
    [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F}
    (hf : ∀ x : K.space, ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧ J.n9 f) :
    fF f K.space := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  choose J V hJ hV hxV hVJ hfJ using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  apply Geometry.kqx K hK
    (fun x : t => J x) (fun x => hJ x) (fun x => hfJ x)
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : K.space)))
  exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hVJ y (mem_image_of_mem Subtype.val hxy)⟩
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem acJk
    (K : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hJ : J.faces.Finite)
    {f : E → F} (hf : Qs f K.space) (hfJ : MapsTo f K.space J.space)
    {S : Set E} (hSK : S ⊆ K.space) (hfS : fF f S) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      MapsTo g K.space J.space ∧
      ∃ H : C(I × K.space, F), (∀ z, H z ∈ J.space) ∧
        (∀ x : K.space, H (0, x) = f x) ∧
        (∀ x : K.space, H (1, x) = g x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ S → H (t, x) = f x := by
  obtain ⟨N, r, hN, hJN, _, hr, hrJ, a2N⟩ :=
    J.niJ hJ isOpen_univ (subset_univ _)
  obtain ⟨a, ha, haS, ahG⟩ := K.acL2
    hK hf hSK hfS isOpen_interior (fun _ hx => hJN (hfJ hx))
  have haN : MapsTo a K.space N.space := fun x hx =>
    interior_subset (ahG x hx (right_mem_segment ℝ (f x) (a x)))
  let g := r ∘ a
  have hg : fF g K.space :=
    (hr.afb hN).comp ha haN
  have hgS : EqOn g f S := by
    intro x hx
    change r (a x) = f x
    rw [haS hx]
    exact a2N (hfJ (hSK hx))
  let B : I × K.space → F := fun z =>
    (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • a z.2
  have ht : Ql (fun z : I × K.space => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hfc : Ql (fun z : I × K.space => f z.2) :=
    (hf.comp_continuous continuous_subtype_val (fun x => x.property)).comp continuous_snd
  have hac : Ql (fun z : I × K.space => a z.2) :=
    (ha.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)).comp
      continuous_snd
  have hB : Ql B := ((continuous_const.sub ht).smul hfc).add (ht.smul hac)
  have hBN (z : I × K.space) : B z ∈ N.space := by
    apply interior_subset
    apply ahG z.2 z.2.property
    exact ⟨1 - (z.1 : ℝ), (z.1 : ℝ), sub_nonneg.mpr z.1.property.2,
      z.1.property.1, sub_add_cancel 1 (z.1 : ℝ), rfl⟩
  let H : C(I × K.space, F) :=
    ⟨r ∘ B, (hr.continuousOn hN).comp_continuous hB hBN⟩
  refine ⟨g, hg, hgS, hrJ.comp haN, H, fun z => hrJ (hBN z), ?_, ?_, ?_⟩
  · intro x
    change r ((1 - (0 : ℝ)) • f x + 0 • a x) = f x
    simpa only [sub_zero, one_smul, zero_smul, add_zero, id_eq] using a2N (hfJ x.property)
  · intro x
    change r ((1 - (1 : ℝ)) • f x + 1 • a x) = r (a x)
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · intro t x hx
    change r ((1 - (t : ℝ)) • f x + (t : ℝ) • a x) = f x
    rw [haS hx, ← add_smul, sub_add_cancel, one_smul]
    exact a2N (hfJ x.property)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
theorem acSz
    {E : Type*} [Qe E] {B T s₀ s₁ : Set E} {upper : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hcover : T ⊆ s₀ ∪ s₁)
    (hdisj : T ∩ (s₀ ∩ s₁) = ∅)
    (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)}) :
    ((C p : E) ∈ s₀ ↔ (p : E × ℝ).1 ∈ s₀) ∧
      ((C p : E) ∈ s₁ ↔ (p : E × ℝ).1 ∈ s₁) := by
  let x := (p : E × ℝ).1
  let I := Icc (0 : ℝ) (upper x)
  let P : I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
    fun z => ⟨(x, z), p.property.1, z.property⟩
  let f : I → E := fun z => C (P z)
  have hP : Ql P :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : Ql f := continuous_subtype_val.comp (C.continuous.comp hP)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  have hrange : range f ⊆ T := by
    rintro y ⟨z, rfl⟩
    exact (C (P z)).property
  have j8 : range f ∩ (s₀ ∩ s₁) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx =>
      (hdisj.subset ⟨hrange hx.1, hx.2⟩).elim)
  have hmem : (C p : E) ∈ range f := ⟨⟨(p : E × ℝ).2, p.property.2⟩, rfl⟩
  have hx : x ∈ range f := by
    let z : I := ⟨0, le_rfl, p.property.2.1.trans p.property.2.2⟩
    exact ⟨z, acR (P z) rfl⟩
  exact hpre.rJ0 hs₀ hs₁ (hrange.trans hcover) j8 hmem hx
theorem f8.eBy
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s b : Set E} {t c : Set F} {e : s ≃ₜ t} (he : e.f8)
    (hb : b ⊆ s) (hc : c ⊆ t)
    (hmem : ∀ x : s, (x : E) ∈ b ↔ (e x : F) ∈ c)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (oD : J.space = c) :
    (e.aqz hb hc hmem).f8 := by
  have hinv (y : t) : (y : F) ∈ c ↔ (e.symm y : E) ∈ b := by
    simpa only [e.apply_symm_apply] using (hmem (e.symm y)).symm
  let G := e.symm.aqz hc hb hinv
  have hG : G.f8 := he.symm.aqz hc hb hinv J hJ oD
  have heq : G.symm = e.aqz hb hc hmem := by
    ext x
    rfl
  exact heq ▸ hG.symm
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
structure gbO (S : Set E) (A : E →ᵃ[ℝ] ℝ) (q : E) (β : ℝ) where
  anr : 0 < β
  cWE : q ∈ S
  cpV : A q = 0
  upper : E → ℝ
  collar : Set E
  residual : Set E
  b3I : SimplicialComplex ℝ E
  chart : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (upper p.1)} ≃ₜ collar
  bG9 : chart.f8
  cpW : b3I.faces.Finite
  cpX : b3I.space = residual
  cover : collar ∪ residual = S ∩ {x | A x ∈ Icc 0 β}
  cWF : residual ∩ {x | A x = 0} ⊆ {q}
  avx_contact : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)},
    (chart p : E) ∈ residual ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1
  rhH : Set E
  rhI : Set E
  abEz : ∀ c ∈ Ioo 0 β, residual ∩ {x | A x = c} =
    AffineMap.homothety q (c / β) '' rhH
  abEA : ∀ c ∈ Ioo 0 β, (collar ∩ residual) ∩ {x | A x = c} =
    AffineMap.homothety q (c / β) '' rhI
  cE1 : fF upper (S ∩ {x | A x = 0})
  bzr : ∀ x ∈ S ∩ {x | A x = 0}, upper x ∈ Icc 0 β
  cpY : upper q = 0
  bVb : ∀ x ∈ S ∩ {x | A x = 0}, x ≠ q → 0 < upper x
  height : ∀ p, A (chart p) = (p : E × ℝ).2
  bottom : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)},
    (p : E × ℝ).2 = 0 → (chart p : E) = (p : E × ℝ).1
  du4 : S ∩ {x | A x = 0} ⊆ collar
end Geometry
end
section
open Set
namespace ContinuousLinearMap
variable {E F T : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [Qa T] [Qc ℝ T]
def cNe (B : E →L[ℝ] F) (A : E →L[ℝ] T) : (E × T) →L[ℝ] (F × T) :=
  (B.comp (fst ℝ E T)).prod (snd ℝ E T + A.comp (fst ℝ E T))
theorem ac2J (B : E →L[ℝ] F) (A : E →L[ℝ] T) (x : E) (t : T) :
    cNe B A (x, t) = (B x, t + A x) := rfl
theorem rNo (B : E →L[ℝ] F) (A : E →L[ℝ] T) (S : Set E) :
    InjOn (cNe B A) (S ×ˢ (univ : Set T)) ↔ InjOn B S := by
  constructor
  · intro h x hx y hy he
    have hxy := h (x₁ := (x, -A x)) (x₂ := (y, -A y)) ⟨hx, mem_univ _⟩
      ⟨hy, mem_univ _⟩ (by simp only [ac2J, neg_add_cancel, he])
    exact congrArg Prod.fst hxy
  · intro h x hx y hy he
    have hn : x.1 = y.1 := h hx.1 hy.1 (congrArg Prod.fst he)
    apply Prod.ext hn
    have ht := congrArg Prod.snd he
    change x.2 + A x.1 = y.2 + A y.1 at ht
    rw [hn] at ht
    exact add_right_cancel ht
theorem rNn (J : F →L[ℝ] E)
    (B : E →L[ℝ] F) (A : E →L[ℝ] T) :
    Function.RightInverse (J.prodMap (ContinuousLinearMap.id ℝ T)) (cNe B A) ↔
      Function.RightInverse J B ∧ A.comp J = 0 := by
  constructor
  · intro h
    refine ⟨fun f => congrArg Prod.fst (h (f, 0)), ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    have ht := congrArg Prod.snd (h (f, 0))
    change (0 : T) + A (J f) = 0 at ht
    change A (J f) = 0
    simpa only [zero_add] using ht
  · rintro ⟨hB, hA⟩ ⟨f, t⟩
    change (B (J f), t + A (J f)) = (f, t)
    have hz : A (J f) = 0 := congrArg (fun L : F →L[ℝ] T => L f) hA
    rw [hB f, hz, add_zero]
theorem nlW (Q : (E × T) →L[ℝ] (F × T))
    (hT : ∀ t : T, Q (0, t) = (0, t)) :
    Q = cNe ((fst ℝ F T).comp (Q.comp (inl ℝ E T)))
      ((snd ℝ F T).comp (Q.comp (inl ℝ E T))) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, t⟩
  change Q (x, t) = ((Q (x, 0)).1, t + (Q (x, 0)).2)
  have he : (x, t) = (x, (0 : T)) + (0, t) := by simp
  rw [he, map_add, hT]
  ext <;> simp [add_comm]
theorem nlX (J : F →L[ℝ] E)
    (Q : (E × T) →L[ℝ] (F × T))
    (hQ : Function.RightInverse (J.prodMap (ContinuousLinearMap.id ℝ T)) Q) (t : T) :
    Q (0, t) = (0, t) := by
  have he := hQ (0, t)
  change Q (J 0, t) = (0, t) at he
  simpa only [map_zero] using he
end ContinuousLinearMap
end
section
open Set NormedSpace
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem mD3
    {s b : Set E} (hb : b ⊆ s) (hbne : b.Nonempty)
    (hs0 : (0 : E) ∉ s) (hrad : InjOn (normalize : E → E) s)
    {y : E} (hy : y ∈ s) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • y ∈ s ∪ convexJoin ℝ {0} b ↔ r = 0 ∨ r = 1 ∨ y ∈ b := by
  have hy0 : y ≠ 0 := fun he => hs0 (he ▸ hy)
  constructor
  · intro h
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rcases h with hs | hs
    · have heq : r • y = y := hrad hs hy (normalize_smul_of_pos hrpos y)
      exact Or.inr (Or.inl (smul_left_injective ℝ hy0
        (by simpa only [one_smul] using heq)))
    · obtain ⟨z, hz, t, ht, heq⟩ := (aTU b _).mp hs
      have ht0 : t ≠ 0 := by
        intro he
        rw [he, zero_smul] at heq
        exact hy0 ((smul_eq_zero.mp heq).resolve_left hr0)
      have htpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
      have hyz : y = z := hrad hy (hb hz) (by
        have h := congrArg (NormedSpace.normalize : E → E) heq
        rwa [normalize_smul_of_pos hrpos, normalize_smul_of_pos htpos] at h)
      exact Or.inr (Or.inr (hyz.symm ▸ hz))
  · rintro (hr0 | hr1 | hyb)
    · right
      obtain ⟨z, hz⟩ := hbne
      exact (aTU b _).mpr
        ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp [hr0]⟩
    · left
      simpa only [hr1, one_smul] using hy
    · right
      exact (aTU b _).mpr ⟨y, hyb, r, hr, rfl⟩
namespace Geometry.SimplicialComplex
variable {F : Type*} [Qa F] [Qc ℝ F]
  [Qg E] {K : SimplicialComplex ℝ E} {f g : E → F}
theorem n9.iLZ
    {hlin : ∀ s ∈ K.faces, Qq ℝ ((↑) : s → E)}
    {hrad : InjOn (normalize : E → E) K.space}
    (hg : (K.aNl hlin hrad).n9 g)
    (hg0 : g 0 = 0) (hbase : EqOn g f K.space)
    {y : E} (hy : y ∈ K.space) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    g (r • y) = r • f y := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
  obtain ⟨a, ha⟩ := hg _ (e29 hlin hrad hs)
  have hz : (0 : E) ∈ convexHull ℝ (insert 0 s : Finset E) :=
    subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
  have hy' : y ∈ convexHull ℝ (insert 0 s : Finset E) :=
    convexHull_mono (by simp only [Finset.coe_insert]; exact subset_insert _ _) hys
  have acX : r • y ∈ convexHull ℝ (insert 0 s : Finset E) := by
    rw [Finset.coe_insert]
    exact i3A hys hr
  have ha0 : a 0 = 0 := (ha hz).symm.trans hg0
  have hay : a y = f y := (ha hy').symm.trans (hbase hy)
  have w8 : r • y = AffineMap.lineMap 0 y r := by
    simp [AffineMap.lineMap_apply]
  rw [ha acX, w8]
  change a.toAffineMap (AffineMap.lineMap 0 y r) = _
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap (a 0) (a y) r = _
  rw [ha0, hay]
  simp [AffineMap.lineMap_apply]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E ι : Type*} [Qa E] [Qc ℝ E] [Qg E]
  [Finite ι]
theorem acXK
    (n : ι → ℕ) (p : (a : ι) → Fin (n a + 2) → E)
    (hpi : ∀ a, Function.Injective (p a))
    (hself : ∀ a, ∀ i j : Fin (n a + 1),
      segment ℝ (p a i.castSucc) (p a i.succ) ∩
          segment ℝ (p a j.castSucc) (p a j.succ) ⊆
        convexHull ℝ (({p a i.castSucc, p a i.succ} : Set E) ∩
          {p a j.castSucc, p a j.succ}))
    (agu : ∀ a, ∀ (i : Fin (n a + 1)) (j : Fin (n a + 2)),
      p a j ∈ segment ℝ (p a i.castSucc) (p a i.succ) →
        p a j = p a i.castSucc ∨ p a j = p a i.succ)
    (mD : ∀ a b, a ≠ b →
      auJ (p a) ∩ auJ (p b) ⊆ range (p a) ∩ range (p b)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      (∀ (a : ι) (i : Fin (n a + 1)),
        ({p a i.castSucc, p a i.succ} : Finset E) ∈ K.faces) ∧
      K.space = ⋃ a, auJ (p a) := by
  classical
  let I := (a : ι) × Fin (n a + 1)
  let u : I → E := fun i => p i.1 i.2.castSucc
  let v : I → E := fun i => p i.1 i.2.succ
  have hne (i : I) : u i ≠ v i :=
    (hpi i.1).ne (ne_of_lt Fin.castSucc_lt_succ)
  have hinter (i j : I) : segment ℝ (u i) (v i) ∩ segment ℝ (u j) (v j) ⊆
      convexHull ℝ (({u i, v i} : Set E) ∩ {u j, v j}) := by
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    intro x hx
    by_cases hab : a = b
    · subst b
      exact hself a i j hx
    · have hxab : x ∈ auJ (p a) ∩ auJ (p b) :=
        ⟨mem_iUnion.mpr ⟨i, hx.1⟩, mem_iUnion.mpr ⟨j, hx.2⟩⟩
      obtain ⟨hxa, hxb⟩ := mD a b hab hxab
      obtain ⟨k, hk⟩ := hxa
      obtain ⟨l, hl⟩ := hxb
      apply subset_convexHull ℝ _
      constructor
      · have hk' := agu a i k (hk.symm ▸ hx.1)
        simpa only [u, v, hk, mem_insert_iff, mem_singleton_iff] using hk'
      · have hl' := agu b j l (hl.symm ▸ hx.2)
        simpa only [u, v, hl, mem_insert_iff, mem_singleton_iff] using hl'
  obtain ⟨K, hK, q7, oD⟩ :=
    SimplicialComplex.gQZ u v hne hinter
  refine ⟨K, hK, ?_, ?_⟩
  · intro a i
    exact (q7 _).mpr
      ⟨Finset.insert_nonempty _ _, ⟨a, i⟩, Finset.Subset.refl _⟩
  · simpa only [I, u, v, iUnion_sigma, auJ] using oD
end Polygon
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem qQD
    (B : Qb V3 V3) (hB : B ∈ jz V3)
    (U : Set V3) (hU : IsOpen U) :
    B.restrOpen U hU ∈ jz V3 := by
  apply (amL _).mpr
  exact ((amL B).mp hB).mono
    (B.restrOpen U hU).open_source inter_subset_left
theorem aapP
    (A R : Set V3) (D : Fin 2 → Set V3) (p : Fin 2 → V3)
    (W : Set V3) (hW : IsOpen W) (hAW : A ⊆ W) (hAR : A ⊆ R)
    (aZ6 : ∀ x ∈ W, x ∈ A ↔ x ∈ D 0 ∧ x ∈ D 1)
    (B : Fin 2 → Qb V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (V : Fin 2 → Set V3) (hV : ∀ i, IsOpen (V i)) (hpV : ∀ i, p i ∈ V i)
    (hVB : ∀ i, V i ⊆ (B i).source)
    (wD : ∀ i x, x ∈ V i → (x ∈ R ↔ 0 ≤ B i x 2))
    (cW : ∀ i x, x ∈ V i → (x ∈ frontier R ↔ B i x 2 = 0))
    (adp : ∀ i x, x ∈ (B i).source →
      (x ∈ D 0 ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2))
    (aaW : ∀ i x, x ∈ (B i).source → (x ∈ D 1 ↔ B i x 1 = 0))
    (hinterior : A \ {p 0, p 1} ⊆ interior R)
    (C : ↥(A \ {p 0, p 1}) → Qb V3 V3)
    (hC : ∀ q, C q ∈ jz V3)
    (hqC : ∀ q, (q : V3) ∈ (C q).source)
    (mD : ∀ q i x, x ∈ (C q).source → (x ∈ D i ↔ C q x i.castSucc = 0)) :
    ∃ G : A → Qb V3 V3, ∀ q,
      (q : V3) ∈ (G q).source ∧ (G q).source ⊆ W ∧
      G q ∈ jz V3 ∧
      (∀ x ∈ (G q).source,
        x ∈ A ↔ x ∈ R ∧ G q x 0 = 0 ∧ G q x 1 = 0) ∧
      (∀ i x, x ∈ (G q).source →
        (x ∈ R ∩ D i ↔ x ∈ R ∧ G q x i.castSucc = 0)) ∧
      ((G q).source ⊆ interior R ∨
        (∀ x ∈ (G q).source, x ∈ R ↔ 0 ≤ G q x 2) ∧
        (∀ x ∈ (G q).source, x ∈ frontier R ↔ G q x 2 = 0)) := by
  classical
  have mJ (G : Qb V3 V3) (hGW : G.source ⊆ W)
      (hGD : ∀ i x, x ∈ G.source → (x ∈ R ∩ D i ↔ x ∈ R ∧ G x i.castSucc = 0)) :
      ∀ x ∈ G.source, x ∈ A ↔ x ∈ R ∧ G x 0 = 0 ∧ G x 1 = 0 := by
    intro x hx
    constructor
    · intro hxA
      have hxD := (aZ6 x (hGW hx)).mp hxA
      exact ⟨hAR hxA, ((hGD 0 x hx).mp ⟨hAR hxA, hxD.1⟩).2,
        ((hGD 1 x hx).mp ⟨hAR hxA, hxD.2⟩).2⟩
    · rintro ⟨hxR, hx0, hx1⟩
      exact (aZ6 x (hGW hx)).mpr
        ⟨((hGD 0 x hx).mpr ⟨hxR, hx0⟩).2, ((hGD 1 x hx).mpr ⟨hxR, hx1⟩).2⟩
  suffices hpoint : ∀ q : A, ∃ G : Qb V3 V3,
      (q : V3) ∈ G.source ∧ G.source ⊆ W ∧ G ∈ jz V3 ∧
      (∀ i x, x ∈ G.source → (x ∈ R ∩ D i ↔ x ∈ R ∧ G x i.castSucc = 0)) ∧
      (G.source ⊆ interior R ∨
        (∀ x ∈ G.source, x ∈ R ↔ 0 ≤ G x 2) ∧
        (∀ x ∈ G.source, x ∈ frontier R ↔ G x 2 = 0)) by
    choose G hq hGW anu hGD hGR using hpoint
    exact ⟨G, fun q => ⟨hq q, hGW q, anu q, mJ (G q) (hGW q) (hGD q), hGD q, hGR q⟩⟩
  have j6 (q : A) (i : Fin 2) (hqi : (q : V3) = p i) :
      ∃ G : Qb V3 V3,
      (q : V3) ∈ G.source ∧ G.source ⊆ W ∧ G ∈ jz V3 ∧
      (∀ j x, x ∈ G.source → (x ∈ R ∩ D j ↔ x ∈ R ∧ G x j.castSucc = 0)) ∧
      (G.source ⊆ interior R ∨
        (∀ x ∈ G.source, x ∈ R ↔ 0 ≤ G x 2) ∧
        (∀ x ∈ G.source, x ∈ frontier R ↔ G x 2 = 0)) := by
    let G := (B i).restrOpen (V i ∩ W) ((hV i).inter hW)
    have hqV : (q : V3) ∈ V i := hqi.symm ▸ hpV i
    refine ⟨G, ⟨hVB i hqV, hqV, hAW q.property⟩, fun _ hx => hx.2.2,
      qQD (B i) (hB i) _ _, ?_, Or.inr ?_⟩
    · intro j x hx
      fin_cases j
      · change (x ∈ R ∧ x ∈ D 0) ↔ x ∈ R ∧ B i x 0 = 0
        rw [adp i x hx.1]
        exact ⟨fun hh => ⟨hh.1, hh.2.1⟩,
          fun hh => ⟨hh.1, hh.2, (wD i x hx.2.1).mp hh.1⟩⟩
      · change (x ∈ R ∧ x ∈ D 1) ↔ x ∈ R ∧ B i x 1 = 0
        rw [aaW i x hx.1]
    · exact ⟨fun x hx => wD i x hx.2.1, fun x hx => cW i x hx.2.1⟩
  intro q
  by_cases hq0 : (q : V3) = p 0
  · exact j6 q 0 hq0
  by_cases hq1 : (q : V3) = p 1
  · exact j6 q 1 hq1
  have jvO : (q : V3) ∈ A \ {p 0, p 1} :=
    ⟨q.property, by simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hq0, hq1⟩⟩
  let q' : ↥(A \ {p 0, p 1}) := ⟨q, jvO⟩
  let G := (C q').restrOpen (interior R ∩ W) (isOpen_interior.inter hW)
  refine ⟨G, ⟨hqC q', hinterior jvO, hAW q.property⟩, fun _ hx => hx.2.2,
    qQD (C q') (hC q') _ _, ?_, Or.inl (fun _ hx => hx.2.1)⟩
  intro i x hx
  change (x ∈ R ∧ x ∈ D i) ↔ x ∈ R ∧ C q' x i.castSucc = 0
  rw [mD q' i x hx.1]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem dXw
    {X E : Type*} [Qe X] [Qa E] [Qc ℝ E]
    {D : Set X} (hD : IsClosed D) (hreg : closure (interior D) = D)
    {p : X} (hp : p ∈ frontier D) (H : Qb X E)
    (hpH : p ∈ H.source) (ell : E →L[ℝ] ℝ) (hcv : Convex ℝ H.target)
    (cW : ∀ x ∈ H.source, x ∈ frontier D ↔ ell (H x) = 0) :
    (∀ x ∈ H.source, x ∈ D ↔ 0 ≤ ell (H x)) ∨
      (∀ x ∈ H.source, x ∈ D ↔ ell (H x) ≤ 0) := by
  let P := H.symm '' (H.target ∩ ell ⁻¹' Ioi 0)
  let N := H.symm '' (H.target ∩ ell ⁻¹' Iio 0)
  have hP : IsPreconnected P :=
    (hcv.inter ((convex_Ioi (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image
      H.symm (H.continuousOn_symm.mono inter_subset_left)
  have hN : IsPreconnected N :=
    (hcv.inter ((convex_Iio (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image
      H.symm (H.continuousOn_symm.mono inter_subset_left)
  have baD (x : X) (hx : x ∈ H.source) : x ∈ P ↔ 0 < ell (H x) := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have cEf (x : X) (hx : x ∈ H.source) : x ∈ N ↔ ell (H x) < 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have hcover : H.source \ frontier D = P ∪ N := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      have hne : ell (H x) ≠ 0 := fun h => hn ((cW x hx).mpr h)
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact Or.inr ((cEf x hx).mpr ht)
      · exact Or.inl ((baD x hx).mpr ht)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_gt hy.2) heq
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_lt hy.2) heq
  have hzero (x : X) (hx : x ∈ H.source) (ht : ell (H x) = 0) : x ∈ D :=
    hD.frontier_subset ((cW x hx).mpr ht)
  rcases hD.kdL hreg hp H.open_source hpH hP hN hcover with h | h
  · left
    intro x hx
    constructor
    · intro hxD
      by_contra hn
      exact h.2 ((cEf x hx).mpr (lt_of_not_ge hn)) hxD
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq.symm
      · exact interior_subset (h.1 ((baD x hx).mpr hlt))
  · right
    intro x hx
    constructor
    · intro hxD
      by_contra hn
      exact h.2 ((baD x hx).mpr (lt_of_not_ge hn)) hxD
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq
      · exact interior_subset (h.1 ((cEf x hx).mpr hlt))
end PoincareMT.aY
end
section
open CategoryTheory Limits
open scoped Simplicial BigOperators
universe u
namespace PreAbstractSimplicialComplex.aAa
open PoincareMT.aY.a2b
variable {ι : Type u} [Fintype ι] {A : Qm ι}
noncomputable def egy (c : A.aAa) (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R).X 1 ⟶ R :=
  _root_.CategoryTheory.Limits.Sigma.desc (fun s => c.dH6 s • 𝟙 R)
theorem iOd (c : A.aAa) (R : ModuleCat.{u} (ZMod 2))
    (s : (TopCat.toSSet.obj (TopCat.of A.asf)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of A.asf)).ιChainComplex s ≫
      c.egy R = c.dH6 s • 𝟙 R := Sigma.ι_desc _ _
theorem mH3 (c : A.aAa) (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R).d 2 1 ≫
      c.egy R = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, iOd, comp_zero]
  simp_rw [← smul_assoc]
  rw [← Finset.sum_smul, c.mH2 s, zero_smul]
noncomputable def e08 (c : A.aAa)
    (R : ModuleCat.{u} (ZMod 2)) :
    (TopCat.toSSet.obj (TopCat.of A.asf)).homology R 1 ⟶ R := by
  let C := (TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R
  have h : C.toCycles 2 1 ≫ (C.iCycles 1 ≫ c.egy R) = 0 := by
    rw [← Category.assoc, HomologicalComplex.toCycles_i]
    exact c.mH3 R
  exact (C.homologyIsCokernel 2 1 (by simp)).desc
    (CokernelCofork.ofπ (C.iCycles 1 ≫ c.egy R) h)
theorem mH4 (c : A.aAa) (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R).homologyπ 1 ≫
      c.e08 R =
    ((TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R).iCycles 1 ≫
      c.egy R := by
  unfold e08
  exact Cofork.IsColimit.π_desc
    (((TopCat.toSSet.obj (TopCat.of A.asf)).chainComplex R).homologyIsCokernel
      2 1 (by simp))
theorem aazK (c : A.aAa)
    (R : ModuleCat.{u} (ZMod 2))
    {V I : Type*} [Fintype V] [Fintype I] [Qg V] [Qg I]
    (ends : I → Bool → V) (a : V → A.asf)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true)))
    (z : LinearMap.ker (ccY (K := ZMod 2) ends)) :
    qQR R (TopCat.of A.asf) ends a p z ≫
      c.e08 R = (∑ i, z.val i * c.bpy (p i)) • 𝟙 R := by
  change (mH6 R (TopCat.of A.asf) ends a p z ≫ _) ≫ _ = _
  rw [Category.assoc, mH4, ← Category.assoc]
  dsimp only [mH6, LinearMap.coe_mk, AddHom.coe_mk]
  rw [HomologicalComplex.liftCycles_i]
  simp only [iOe, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Preadditive.sum_comp, Linear.smul_comp,
    iOd, mH1, smul_smul]
  exact Finset.sum_smul.symm
end PreAbstractSimplicialComplex.aAa
end
section
open Set bnj
namespace PoincareMT.aY.a2b
variable {V I : Type*} [Fintype V] [Fintype I] [Qg V] [Qg I]
def fsE (ends : I → Bool → V) : V ⊕ (I × Option Bool) → Finset (Coordinate V I)
  | .inl v => {Sum.inl v}
  | .inr l => {eZ3 ends l, eZ4 l}
def dHI (ends : I → Bool → V) : Qr (Coordinate V I) where
  faces := {s | s.Nonempty ∧ ∃ j, s ⊆ fsE ends j}
  isRelLowerSet_faces := by
    rintro s ⟨hs, j, hj⟩
    exact ⟨hs, fun t ht hne => ⟨hne, j, ht.trans hj⟩⟩
  singleton_mem := by
    intro j
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    cases j with
    | inl v => exact ⟨.inl v, Finset.Subset.refl _⟩
    | inr ib =>
      exact ⟨.inr (ib.1, some ib.2), by
        simp [fsE, eZ3, eZ4]⟩
omit [Fintype V] [Fintype I] in
theorem aalg (ends : I → Bool → V)
    {s : Finset (Coordinate V I)} (hs : s ∈ (dHI ends).faces) : s.card ≤ 2 := by
  obtain ⟨_, j, hj⟩ := hs
  apply (Finset.card_le_card hj).trans
  cases j with
  | inl v => simp [fsE]
  | inr l => exact Finset.card_le_two
omit [Fintype V] [Fintype I] in
theorem mCT (ends : I → Bool → V) (j : V ⊕ (I × Option Bool)) :
    fsE ends j ∈ (dHI ends).faces := by
  refine ⟨?_, j, Finset.Subset.refl _⟩
  cases j <;> simp [fsE]
omit [Fintype V] [Fintype I] in
theorem qLn (ends : I → Bool → V) (i : I) (b : Bool) :
    ({Sum.inl (ends i b), Sum.inr (i, b)} : Finset (Coordinate V I)) ∈
      (dHI ends).faces := mCT ends (.inr (i, some b))
omit [Fintype V] [Fintype I] in
theorem aalh (ends : I → Bool → V) (i : I) :
    ({Sum.inr (i, false), Sum.inr (i, true)} : Finset (Coordinate V I)) ∈
      (dHI ends).faces := mCT ends (.inr (i, none))
theorem aali (ends : I → Bool → V) :
    (dHI ends).toPreAbstractSimplicialComplex.asf = carrier ends := by
  rw [← qLi]
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨_, j, hsj⟩, hxs⟩ := mem_iUnion₂.mp hx
    have hxj : x ∈ aSo (fsE ends j) :=
      ⟨hxs.1, fun k hk => hxs.2 k (fun hks => hk (hsj hks))⟩
    cases j with
    | inl v =>
      have he : x = Pi.single (Sum.inl v) 1 := by
        simpa [fsE, f5x] using hxj
      exact Or.inl ⟨Sum.inl v, he.symm⟩
    | inr l => exact Or.inr (mem_iUnion.mpr ⟨l, hxj⟩)
  · rintro (⟨j, rfl⟩ | hx)
    · exact (dHI ends).toPreAbstractSimplicialComplex.efV
        ((dHI ends).singleton_mem j) (dHJ (by simp))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨fsE ends (.inr l), mCT ends (.inr l), hl⟩
noncomputable def f5y (ends : I → Bool → V) :
    carrier ends ≃ₜ (dHI ends).toPreAbstractSimplicialComplex.asf :=
  Homeomorph.setCongr (aali ends).symm
end PoincareMT.aY.a2b
end
section
namespace PoincareMT.aY.a2b
variable {V I X : Type*} [Fintype V] [Fintype I] [Qg V] [Qg I]
  [Qe X] [PreconnectedSpace X]
theorem aamK (ends : I → Bool → V)
    (q : C(X, carrier ends))
    (hq : ∀ v, ∃ x, (q x : Ambient V I) = vertex v) :
    ∀ v w, Relation.EqvGen
      (fun a b => ∃ i, ends i false = a ∧ ends i true = b) v w := by
  classical
  intro v w
  let rel := Relation.EqvGen
    (fun a b => ∃ i, ends i false = a ∧ ends i true = b)
  let : Qe Bool := ⊥
  let : DiscreteTopology Bool := ⟨rfl⟩
  let a : V → Bool := fun u => decide (rel v u)
  let u : I → Bool → Bool := fun i b => a (ends i b)
  have hab (i : I) : a (ends i false) = a (ends i true) := by
    have hi : rel (ends i false) (ends i true) :=
      Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩
    change decide (rel v (ends i false)) = decide (rel v (ends i true))
    rw [decide_eq_decide]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hi,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hi)⟩
  let arms : ∀ i b, Path (a (ends i b)) (u i b) := fun i b => Path.refl _
  let cores : ∀ i, Path (u i false) (u i true) := fun i =>
    (Path.refl (u i false)).cast rfl (hab i).symm
  obtain ⟨F, hF, _, _⟩ := mCR ends a u arms cores
  obtain ⟨x, hx⟩ := hq v
  obtain ⟨y, hy⟩ := hq w
  have he : F (q x) = F (q y) :=
    TotallyDisconnectedSpace.eq_of_continuous (F ∘ q) (F.continuous.comp q.continuous) x y
  rw [hF v (q x) hx, hF w (q y) hy] at he
  have hv : a v = true := by simp [a, rel, Relation.EqvGen.refl]
  have hw : a w = true := he.symm.trans hv
  exact of_decide_eq_true hw
end PoincareMT.aY.a2b
end
section
open Set bnj
namespace PoincareMT.aY.a2b
variable {V I : Type*} [Fintype V] [Fintype I] [Qg V] [Qg I]
private theorem aanq {X : Type*} [Qe X] {a b c d : X}
    (p : Path a b) (q : Path b c) (r : Path c d) (t : unitInterval) :
    ((p.trans q).trans r).extend ((t : ℝ) / 4) = p t := by
  rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
    Path.extend_trans_of_le_half _ _ (by linarith [t.property.2])]
  convert Path.extend_apply p t.property using 1
  congr 1
  ring
private theorem aanr {X : Type*} [Qe X] {a b c d : X}
    (p : Path a b) (q : Path b c) (r : Path c d) (t : unitInterval) :
    ((p.trans q).trans r).extend (1 / 4 + (t : ℝ) / 4) = q t := by
  rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
    Path.extend_trans_of_half_le _ _ (by linarith [t.property.1])]
  convert Path.extend_apply q t.property using 1
  congr 1
  ring
private theorem aans {X : Type*} [Qe X] {a b c d : X}
    (p : Path a b) (q : Path b c) (r : Path c d) (t : unitInterval) :
    ((p.trans q).trans r).extend (1 - (t : ℝ) / 2) = r (unitInterval.symm t) := by
  rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.2])]
  convert Path.extend_apply r (unitInterval.symm t).property using 1
  congr 1
  change 2 * (1 - (t : ℝ) / 2) - 1 = 1 - (t : ℝ)
  ring
theorem aant (ends : I → Bool → V) (i : I) (b : Bool)
    (t : unitInterval) :
    ((edgePath ends i).extend (if b then 1 - (t : ℝ) / 2 else (t : ℝ) / 4) : Ambient V I) =
      AffineMap.lineMap (vertex (ends i b)) (e0a i b) (t : ℝ) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, edgePath, aanq,
      Path.mDz]
  · simp only [if_true, edgePath, aans, Path.mDz,
      unitInterval.coe_symm_eq]
    exact AffineMap.lineMap_apply_one_sub _ _ _
theorem aanu (ends : I → Bool → V) (i : I) (t : unitInterval) :
    ((edgePath ends i).extend (1 / 4 + (t : ℝ) / 4) : Ambient V I) =
      AffineMap.lineMap (e0a i false) (e0a i true) (t : ℝ) := by
  simp only [edgePath, aanr, Path.mDz]
theorem qMe {J : Type*} [Fintype J] [Qg J]
    {a b : J} (hab : a ≠ b) (x : aSo {a, b}) :
    AffineMap.lineMap (Pi.single a 1 : J → ℝ) (Pi.single b 1 : J → ℝ)
      (cwg {a, b} b x : ℝ) = x := by
  have hx : (x : J → ℝ) ∈ AffineMap.lineMap (Pi.single a 1 : J → ℝ)
      (Pi.single b 1) '' Icc (0 : ℝ) 1 := by
    simpa only [f5x, Finset.coe_pair, image_pair,
      convexHull_pair, segment_eq_image_lineMap] using x.property
  obtain ⟨t, _, ht⟩ := hx
  have jU : (x : J → ℝ) b = t := by
    rw [← ht]
    simp [AffineMap.lineMap_apply, Pi.single_eq_of_ne hab.symm]
  change AffineMap.lineMap _ _ ((x : J → ℝ) b) = (x : J → ℝ)
  rw [jU]
  exact ht
theorem qMf (ends : I → Bool → V) (i : I) (b : Bool)
    (x : arm ends i b) :
    ((edgePath ends i).extend (if b then 1 - (cwg _ (Sum.inr (i, b)) x : ℝ) / 2
      else (cwg _ (Sum.inr (i, b)) x : ℝ) / 4) : Ambient V I) = x := by
  rw [aant]
  exact qMe (Sum.inl_ne_inr) x
theorem aanv (ends : I → Bool → V) (i : I)
    (x : (bridge i : Set (Ambient V I))) :
    ((edgePath ends i).extend (1 / 4 +
      (cwg (J := Coordinate V I) _ (Sum.inr (i, true)) x : ℝ) / 4) : Ambient V I) = x := by
  rw [aanu]
  exact qMe (by simp) x
theorem aam8 (ends : I → Bool → V)
    (g : C(carrier ends, carrier ends))
    (hgv : ∀ v (x : carrier ends), (x : Ambient V I) = vertex v →
      (g x : Ambient V I) = vertex v)
    (hga : ∀ i b (x : carrier ends), (x : Ambient V I) ∈ arm ends i b →
      (g x : Ambient V I) = vertex (ends i b))
    (hgb : ∀ i (x : carrier ends) (hx : (x : Ambient V I) ∈ bridge i),
      g x = edgePath ends i (cwg (J := Coordinate V I)
        {Sum.inr (i, false), Sum.inr (i, true)} (Sum.inr (i, true))
        ⟨(x : Ambient V I), hx⟩)) :
    g.Homotopic (ContinuousMap.id (carrier ends)) := by
  let a (v : V) : C(unitInterval, carrier ends) :=
    ContinuousMap.const _ ⟨vertex v, fsA ends v⟩
  let u (i : I) (b : Bool) : C(unitInterval, carrier ends) :=
    ⟨fun t => (edgePath ends i).extend (if b then 1 - (t : ℝ) / 2 else (t : ℝ) / 4), by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop⟩
  let A (i : I) (b : Bool) : Path (a (ends i b)) (u i b) := {
    toFun := fun r => ⟨fun t => (edgePath ends i).extend
      (if b then 1 - (t : ℝ) * (r : ℝ) / 2 else (t : ℝ) * (r : ℝ) / 4), by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop⟩
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      cases b <;> dsimp [Function.uncurry] <;> fun_prop
    source' := by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      cases b <;> simp [a]
    target' := by
      apply ContinuousMap.ext
      intro t
      simp [u] }
  let K (i : I) : Path (u i false) (u i true) := {
    toFun := fun r => ⟨fun t => (edgePath ends i).extend
      ((1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (1 / 4 + (r : ℝ) / 4)), by fun_prop⟩
    continuous_toFun := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp [Function.uncurry]
      fun_prop
    source' := by
      apply ContinuousMap.ext
      intro t
      change (edgePath ends i).extend _ = (edgePath ends i).extend _
      congr 1
      change (1 - (t : ℝ)) * 0 + (t : ℝ) * (1 / 4 + 0 / 4) = (t : ℝ) / 4
      ring
    target' := by
      apply ContinuousMap.ext
      intro t
      change (edgePath ends i).extend _ = (edgePath ends i).extend _
      congr 1
      change (1 - (t : ℝ)) * 1 + (t : ℝ) * (1 / 4 + 1 / 4) = 1 - (t : ℝ) / 2
      ring }
  obtain ⟨G, hGv, hGa, hGb⟩ := mCR ends a u A K
  refine ⟨{
    toFun := fun z => G z.2 z.1
    continuous_toFun := G.uncurry.continuous.comp continuous_swap
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    rcases x.property with ⟨v, hv⟩ | hx
    · change G x 0 = g x
      rw [hGv v x hv.symm]
      apply Subtype.ext
      exact (hgv v x hv.symm).symm
    · obtain ⟨i, (hx | hx) | hx⟩ := mem_iUnion.mp hx
      · change G x 0 = g x
        rw [hGa i false x hx]
        apply Subtype.ext
        simpa [A, Path.extend_zero] using (hga i false x hx).symm
      · change G x 0 = g x
        rw [hGb i x hx]
        simpa [K, Path.extend_apply] using (hgb i x hx).symm
      · change G x 0 = g x
        rw [hGa i true x hx]
        apply Subtype.ext
        simpa [A, Path.extend_one] using (hga i true x hx).symm
  · intro x
    change G x 1 = x
    rcases x.property with ⟨v, hv⟩ | hx
    · rw [hGv v x hv.symm]
      apply Subtype.ext
      exact hv
    · obtain ⟨i, (hx | hx) | hx⟩ := mem_iUnion.mp hx
      · rw [hGa i false x hx]
        apply Subtype.ext
        dsimp only [A]
        convert qMf ends i false ⟨(x : Ambient V I), hx⟩ using 1
        simp [cwg]
      · rw [hGb i x hx]
        apply Subtype.ext
        dsimp only [K]
        convert aanv ends i ⟨(x : Ambient V I), hx⟩ using 1
        simp [cwg]
      · rw [hGa i true x hx]
        apply Subtype.ext
        dsimp only [A]
        convert qMf ends i true ⟨(x : Ambient V I), hx⟩ using 1
        simp [cwg]
end PoincareMT.aY.a2b
end
section
open Set
namespace PoincareMT.aY
theorem mC2
    {X A : Type*} [Qe X] [Qe A]
    {C B : Set X} (W : (A × unitInterval) ≃ₜ C) (H : A ≃ₜ B)
    (t : unitInterval) (hW : ∀ a, (W (a, t) : X) = H a) (z : A × unitInterval) :
    (W z : X) ∈ B ↔ z.2 = t := by
  constructor
  · intro hz
    let a := H.symm ⟨W z, hz⟩
    have he : W (a, t) = W z := by
      apply Subtype.ext
      exact (hW a).trans (congrArg Subtype.val (H.apply_symm_apply ⟨W z, hz⟩))
    exact (congrArg Prod.snd (W.injective he)).symm
  · intro hz
    have he : z = (z.1, t) := Prod.ext rfl hz
    rw [he, hW]
    exact (H z.1).property
theorem mC3
    {X κ : Type*} [Qe X]
    {A : κ → Type*} [∀ i, Qe (A i)]
    (R Q : Set X) (O : κ → Set X) (B : κ × Bool → Set X)
    (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (H : ∀ i b, A i ≃ₜ B (i, b))
    (hQ : Q = R \ ⋃ i, O i)
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hinc : ∀ i, closure (O i) ∩ Q = B (i, false) ∪ B (i, true))
    (hW : ∀ i a, (W i (a, 0) : X) = H i false a ∧
      (W i (a, 1) : X) = H i true a)
    (i : κ) (z : A i × unitInterval) :
    (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 := by
  have acg : (W i z : X) ∈ ⋃ j, O j ↔ (W i z : X) ∈ O i := by
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact False.elim (disjoint_left.mp (hdis hij) (W i z).property
          (subset_closure hj))
    · exact fun hx => mem_iUnion.mpr ⟨i, hx⟩
  have hnot : (W i z : X) ∈ Q ↔ (W i z : X) ∉ O i := by
    rw [hQ]
    simp only [mem_sdiff, hCR i (W i z).property, true_and, acg]
  have j6 : (W i z : X) ∈ Q ↔ z.2 = 0 ∨ z.2 = 1 := by
    have hb : (W i z : X) ∈ Q ↔
        (W i z : X) ∈ B (i, false) ∪ B (i, true) := by
      rw [← hinc]
      exact (and_iff_right (W i z).property).symm
    rw [hb, mem_union,
      mC2 (W i) (H i false) 0 (fun a => (hW i a).1),
      mC2 (W i) (H i true) 1 (fun a => (hW i a).2)]
  have hyes : (W i z : X) ∈ O i ↔ ¬ (z.2 = 0 ∨ z.2 = 1) := by
    rw [← j6, hnot, not_not]
  rw [hyes]
  constructor
  · intro hz
    have hz0 : (z.2 : ℝ) ≠ 0 := fun h => hz (Or.inl (Subtype.ext h))
    have hz1 : (z.2 : ℝ) ≠ 1 := fun h => hz (Or.inr (Subtype.ext h))
    exact ⟨lt_of_le_of_ne z.2.property.1 (Ne.symm hz0),
      lt_of_le_of_ne z.2.property.2 hz1⟩
  · rintro ⟨h0, h1⟩ (hz | hz)
    · have h : (z.2 : ℝ) = 0 := congrArg Subtype.val hz
      linarith
    · have h : (z.2 : ℝ) = 1 := congrArg Subtype.val hz
      linarith
end PoincareMT.aY
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
theorem kce (p : Fin (n + 2) → E)
    (hp : Function.Injective p)
    (hinter : ∀ i j : Fin (n + 1),
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}))
    (k : Fin (n + 2)) (i : Fin (n + 1)) :
    p k ∈ segment ℝ (p i.castSucc) (p i.succ) ↔
      p k = p i.castSucc ∨ p k = p i.succ := by
  classical
  have hne (j : Fin (n + 1)) : p j.castSucc ≠ p j.succ := by
    intro h
    have hv := congrArg Fin.val (hp h)
    change j.val = j.val + 1 at hv
    omega
  obtain ⟨K, _, q7, _⟩ := SimplicialComplex.gQZ
    (fun j : Fin (n + 1) => p j.castSucc) (fun j => p j.succ) hne hinter
  have u6 (j : Fin (n + 1)) : ({p j.castSucc, p j.succ} : Finset E) ∈ K.faces :=
    (q7 _).mpr ⟨Finset.insert_nonempty _ _, j, Finset.Subset.refl _⟩
  have hv (j : Fin (n + 2)) : p j ∈ K.vertices := by
    induction j using Fin.lastCases with
    | last =>
      exact K.ala (u6 (Fin.last n))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    | cast j => exact K.ala (u6 j) (Finset.mem_insert_self _ _)
  simpa only [Finset.coe_pair, convexHull_pair, Finset.mem_insert, Finset.mem_singleton]
    using K.vertex_mem_convexHull_iff (hv k) (u6 i)
end Polygon
end
section
open Set Metric
namespace Set
theorem IsOpen.aaqP
    {E : Type*} [Qa E] [Qc ℝ E]
    {κ : Type*} [Fintype κ] [Nonempty κ]
    {A : Set E} (hA : interior A = ∅)
    {U : Set (E × (κ → ℝ))} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (cW : frontier U ⊆ A ×ˢ univ) :
    U = ∅ := by
  classical
  by_contra hne
  have hnot : ¬ U ⊆ A ×ˢ univ := by
    intro hsub
    have hi := interior_mono hsub
    rw [hU.interior_eq, interior_prod_eq, hA, empty_prod] at hi
    exact hne (subset_empty_iff.mp hi)
  obtain ⟨x, hx, hxA⟩ := not_subset.mp hnot
  have hxnot : x.1 ∉ A := fun h => hxA ⟨h, mem_univ _⟩
  let f : ℝ → E × (κ → ℝ) := fun t => (x.1, fun j => x.2 j + t)
  have hf : Continuous f := by fun_prop
  have hconn : IsPreconnected (range f) := isPreconnected_range hf
  have hdis : Disjoint (frontier U) (range f) := by
    apply disjoint_left.mpr
    rintro y hy ⟨t, rfl⟩
    exact hxnot (cW hy).1
  have hsub : range f ⊆ U := hconn.aTT hU hdis
    ⟨x, ⟨0, by ext <;> simp [f]⟩, hx⟩
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  let j : κ := Classical.choice inferInstance
  have hnorm : ‖f (r + 1 - x.2 j)‖ ≤ r := by
    simpa only [mem_closedBall, dist_zero_right] using
      hr (hsub (mem_range_self (r + 1 - x.2 j)))
  have jU := (norm_le_pi_norm (f (r + 1 - x.2 j)).2 j).trans
    ((norm_snd_le (f (r + 1 - x.2 j))).trans hnorm)
  change |x.2 j + (r + 1 - x.2 j)| ≤ r at jU
  have := le_abs_self (x.2 j + (r + 1 - x.2 j))
  linarith
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem b3b
    {X ι : Type*} [Qe X]
    (e : ι → Qb X V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (F G : X ≃ₜ X)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) :
    ∀ i j, (e i).symm.trans ((F.trans G).toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3 := by
  intro i j
  let D := (e i).symm.trans ((F.trans G).toOpenPartialHomeomorph.trans (e j))
  apply (amL D).mpr
  apply k7.locality
  intro x hx
  obtain ⟨k, hk⟩ := hcover (F ((e i).symm x))
  let A := (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e k))
  let B := (e k).symm.trans (G.toOpenPartialHomeomorph.trans (e j))
  have hxA : x ∈ A.source := ⟨hx.1, mem_univ _, hk⟩
  have hcomp := ((amL B).mp (hG k j)).comp
    ((amL A).mp (hF i k))
  refine ⟨A.source, hxA, ?_⟩
  have hsub : D.source ∩ A.source ⊆ A.source ∩ A ⁻¹' B.source := by
    intro y hy
    have hyk : F ((e i).symm y) ∈ (e k).source := hy.2.2.2
    refine ⟨hy.2, (e k).map_source hyk, mem_univ _, ?_⟩
    change G ((e k).symm ((e k) (F ((e i).symm y)))) ∈ (e j).source
    rw [(e k).left_inv hyk]
    exact hy.1.2.2
  apply (hcomp.mono (D.open_source.inter A.open_source) hsub).congr
  intro y hy
  have hyk : F ((e i).symm y) ∈ (e k).source := hy.2.2.2
  change (e j) (G ((e k).symm ((e k) (F ((e i).symm y))))) =
    (e j) (G (F ((e i).symm y)))
  rw [(e k).left_inv hyk]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem achS
    {X : Type*} [Qe X] {D : Set X}
    (hD : IsClosed D) (hreg : closure (interior D) = D)
    {p : X} (hp : p ∈ frontier D) {M : Set C3}
    (r : Qb X M) (hpR : p ∈ r.source)
    (hcv : Convex ℝ ((Subtype.val : M → C3) '' r.target))
    (cW : ∀ x ∈ r.source, x ∈ frontier D ↔ (r x : C3).2 = 0) :
    (∀ x ∈ r.source, x ∈ D ↔ 0 ≤ (r x : C3).2) ∨
      (∀ x ∈ r.source, x ∈ D ↔ (r x : C3).2 ≤ 0) := by
  let P : Set M := r.target ∩ {y | 0 < (y : C3).2}
  let N : Set M := r.target ∩ {y | (y : C3).2 < 0}
  have kH (S : Set ℝ) (hS : Convex ℝ S) :
      IsPreconnected (r.target ∩ {y : M | (y : C3).2 ∈ S}) := by
    have himage : (Subtype.val : M → C3) ''
        (r.target ∩ {y : M | (y : C3).2 ∈ S}) =
        ((Subtype.val : M → C3) '' r.target) ∩
          (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        exact ⟨z, ⟨hz, hy⟩, rfl⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact (hcv.inter (hS.linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ))).isPreconnected
  have hP : IsPreconnected (r.symm '' P) :=
    (kH (Ioi 0) (convex_Ioi 0)).image r.symm
      (r.continuousOn_symm.mono inter_subset_left)
  have hN : IsPreconnected (r.symm '' N) :=
    (kH (Iio 0) (convex_Iio 0)).image r.symm
      (r.continuousOn_symm.mono inter_subset_left)
  have baD (x : X) (hx : x ∈ r.source) :
      x ∈ r.symm '' P ↔ 0 < (r x : C3).2 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [r.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨r x, ⟨r.map_source hx, ht⟩, r.left_inv hx⟩
  have cEf (x : X) (hx : x ∈ r.source) :
      x ∈ r.symm '' N ↔ (r x : C3).2 < 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [r.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨r x, ⟨r.map_source hx, ht⟩, r.left_inv hx⟩
  have hcover : r.source \ frontier D = (r.symm '' P) ∪ (r.symm '' N) := by
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      have hne : (r x : C3).2 ≠ 0 := fun h => hxf ((cW x hx).mpr h)
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact Or.inr ((cEf x hx).mpr ht)
      · exact Or.inl ((baD x hx).mpr ht)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨r.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (r.symm y) (r.map_target hy.1)).mp hf
        rw [r.right_inv hy.1] at heq
        exact (ne_of_gt hy.2) heq
      · refine ⟨r.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (r.symm y) (r.map_target hy.1)).mp hf
        rw [r.right_inv hy.1] at heq
        exact (ne_of_lt hy.2) heq
  have hzero (x : X) (hx : x ∈ r.source) (ht : (r x : C3).2 = 0) : x ∈ D :=
    hD.frontier_subset ((cW x hx).mpr ht)
  rcases hD.kdL hreg hp r.open_source hpR hP hN hcover with h | h
  · left
    intro x hx
    constructor
    · intro hxD
      by_contra hn
      exact h.2 ((cEf x hx).mpr (lt_of_not_ge hn)) hxD
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq.symm
      · exact interior_subset (h.1 ((baD x hx).mpr hlt))
  · right
    intro x hx
    constructor
    · intro hxD
      by_contra hn
      exact h.2 ((baD x hx).mpr (lt_of_not_ge hn)) hxD
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq
      · exact interior_subset (h.1 ((cEf x hx).mpr hlt))
theorem mLf
    {X : Type*} [Qe X] {R K : Set X} (hKR : K ⊆ R)
    (hK : IsClosed ((Subtype.val : R → X) ⁻¹' K))
    (hreg : closure (interior ((Subtype.val : R → X) ⁻¹' K)) =
      (Subtype.val : R → X) ⁻¹' K)
    {p : R} (hp : p ∈ frontier ((Subtype.val : R → X) ⁻¹' K))
    (H : Qb X C3) (hpH : (p : X) ∈ H.source)
    {M : Set C3} (himage : H.IsImage R M) (hcv : Convex ℝ (H.target ∩ M))
    (cW : ∀ x : R, (x : X) ∈ H.source →
      (x ∈ frontier ((Subtype.val : R → X) ⁻¹' K) ↔ (H x).2 = 0)) :
    (∀ x ∈ H.source, x ∈ K ↔ x ∈ R ∧ 0 ≤ (H x).2) ∨
      (∀ x ∈ H.source, x ∈ K ↔ x ∈ R ∧ (H x).2 ≤ 0) := by
  obtain ⟨r, hrS, hrT, aDn, _⟩ := himage.kfd p hpH
  have htarget : (Subtype.val : M → C3) '' r.target = H.target ∩ M := by
    rw [hrT]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · intro hy
      exact ⟨⟨y, hy.2⟩, hy.1, rfl⟩
  have hrcv : Convex ℝ ((Subtype.val : M → C3) '' r.target) := htarget.symm ▸ hcv
  have hrf : ∀ x ∈ r.source,
      x ∈ frontier ((Subtype.val : R → X) ⁻¹' K) ↔ (r x : C3).2 = 0 := by
    intro x hx
    rw [aDn x hx]
    exact cW x (hrS.subset hx)
  have aE3 (q : ℝ → Prop)
      (hq : ∀ x ∈ r.source, x ∈ (Subtype.val : R → X) ⁻¹' K ↔ q (r x : C3).2) :
      ∀ x ∈ H.source, x ∈ K ↔ x ∈ R ∧ q (H x).2 := by
    intro x hx
    by_cases hxR : x ∈ R
    · have hxs : (⟨x, hxR⟩ : R) ∈ r.source := hrS.symm.subset hx
      have h := hq ⟨x, hxR⟩ hxs
      rw [aDn ⟨x, hxR⟩ hxs] at h
      exact h.trans (and_iff_right hxR).symm
    · constructor
      · intro hxK
        exact False.elim (hxR (hKR hxK))
      · intro h
        exact False.elim (hxR h.1)
  rcases achS hK hreg hp r
      (hrS.symm.subset hpH) hrcv hrf with h | h
  · exact Or.inl (aE3 (fun t => 0 ≤ t) h)
  · exact Or.inr (aE3 (fun t => t ≤ 0) h)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem abUR
    {X E ι : Type*} [Qe X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb X E)
    (p : ℝ) [Fact (0 < p)] {R : Set X} (q : R → Qo p)
    {a b theta d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (lX : theta = a ∨ theta = b) (hd : (d : Qo p) = (theta : Qo p))
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (T : Qb X E)
    (hlv : ell.contLinear v = 1) {x : X} (hx : x ∈ T.source)
    (hlx : ell (T x) = 0) (hTR : T.source ⊆ R)
    (hT : ∀ i, (e i).symm.trans T ∈ jz E)
    (hq : ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : Qo p)) :
    ∃ (lambda : E →ᴬ[ℝ] ℝ) (w : E) (G : Qb X E),
      lambda.contLinear w = 1 ∧ x ∈ G.source ∧ G.source ⊆ T.source ∧
      lambda (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      ∀ y ∈ G.source,
        (∃ hy : y ∈ R, q ⟨y, hy⟩ ∈ AddCircle.nV p a b) ↔
          0 ≤ lambda (G y) := by
  classical
  let q' : X → Qo p := fun y => if hy : y ∈ R then q ⟨y, hy⟩ else 0
  have hq' (y : X) (hy : y ∈ T.source) :
      q' y = ((ell (T y) + d : ℝ) : Qo p) := by
    simpa only [q', dif_pos (hTR hy)] using hq ⟨y, hTR hy⟩ hy
  obtain ⟨lambda, w, G0, hlw, hxG, m7X, hG0, kF⟩ :=
    OpenPartialHomeomorph.rnC e p q'
      ha hab hb lX hd ell v T hlv hx hlx hT hq'
  obtain ⟨G, hGs, hGG, hG⟩ := m7W e G0 hG0 T.open_source
  refine ⟨lambda, w, G, hlw, hGs.symm.subset ⟨hxG, hx⟩,
    hGs.subset.trans inter_subset_right, ?_, hG, ?_⟩
  · rw [hGG]
    exact m7X
  · intro y hy
    have hy0 := (hGs.subset hy).1
    have hyR := hTR (hGs.subset hy).2
    rw [hGG, ← kF y hy0]
    change (∃ h : y ∈ R, q ⟨y, h⟩ ∈ AddCircle.nV p a b) ↔
      q' y ∈ AddCircle.nV p a b
    simp only [q', dif_pos hyR]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hyR, h⟩⟩
end PoincareMT.aY.acr
end
section
open Set bnj
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : Qm ι}
theorem abYC (c : A.aAa)
    {x y : A.asf} (p : Path.Homotopic.Quotient x y) :
    c.cxl p.symm = -c.cxl p := by
  have h := c.kpt p p.symm
  rw [Path.Homotopic.Quotient.trans_symm, c.ro2] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem abYD (c : A.aAa)
    (x : A.asf) (hzero : ∀ g, c.kps x g = 1)
    {y : A.asf} (p q : Path x y) : c.bpy p = c.bpy q := by
  have h := congrArg Multiplicative.toAdd
    (hzero ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q).symm))
  change c.cxl
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q).symm) = 0 at h
  rw [c.kpt, c.abYC] at h
  simp only [ro1, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h
theorem roZ
    [PathConnectedSpace A.asf] (c : A.aAa)
    (agu : ∀ i : ι, {i} ∈ A.faces) (x : A.asf)
    (hzero : ∀ g, c.kps x g = 1) : c.IsCoboundary := by
  classical
  let q (i : ι) := A.cWh i (agu i)
  let P (i : ι) : Path x (q i) := PathConnectedSpace.somePath x (q i)
  refine ⟨fun i => c.bpy (P i) + c.value i (c.bundle.indexAt (q i)), ?_⟩
  intro s hs i hi j hj
  have hqi : (q i).val ∈ aSo s := dHJ hi
  have hqj : (q j).val ∈ aSo s := dHJ hj
  have acW := ((e1c s).segment_subset hqi hqj).trans
    (A.efV hs)
  let e : Path (q i) (q j) := Path.cU9 _ _ _ acW
  have he : ∀ t, (e t).val ∈ aSo s :=
    Path.f6S (e1c s) _ _ _ hqi hqj
  obtain ⟨L, hL⟩ := c.mIj hs hi hj 0 e he
  have hval := c.dXV e L hL
  change c.bpy e = (0 + c.value i j + c.value j (c.bundle.indexAt (q j))) -
    (0 + c.value i (c.bundle.indexAt (q i))) at hval
  have arf := c.abYD x hzero ((P i).trans e) (P j)
  rw [c.mHX, hval] at arf
  simp only [zero_add, sub_eq_add_neg, CharTwo.neg_eq] at arf
  linear_combination (norm := ring_nf) arf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, neg_zero, sub_zero]
end PreAbstractSimplicialComplex.aAa
end
section
open Set
namespace Geometry.SimplicialComplex
theorem rpJ
    {E X : Type*} [Qa E] [Qc ℝ E] [Qe X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S M : Set X} (HB : K.space ≃ₜ S) (hMS : M ⊆ S)
    (hclopen : IsClopen ((Subtype.val : S → X) ⁻¹' M))
    (b : E → X) (hb : ∀ x : K.space, b x = (HB x : X)) :
    ∃ (J : SimplicialComplex ℝ E) (H : J.space ≃ₜ M),
      J.faces.Finite ∧ J ≤ K ∧ J.space = K.space ∩ b ⁻¹' M ∧
      (∀ x : J.space, (H x : X) = b x) ∧
      IsClopen ((Subtype.val : K.space → E) ⁻¹' (b ⁻¹' M)) := by
  classical
  let U : Set E := b ⁻¹' M
  have hU : IsClopen ((Subtype.val : K.space → E) ⁻¹' U) := by
    convert hclopen.preimage HB.continuous using 1
    ext x
    change b x ∈ M ↔ (HB x : X) ∈ M
    rw [hb x]
  have agN : Qs U.boolIndicator K.space :=
    (continuousOn_boolIndicator_iff_isClopen K.space U).mpr hU
  let J := K.ayT {x | U.boolIndicator x = true}
  have hJs : J.space = K.space ∩ U := by
    rw [K.i0d agN (finite_univ : (univ : Set Bool).Finite)
      (mapsTo_univ _ _) true, preimage_boolIndicator_true]
  have hJK : J ≤ K := K.ciX _
  have hsub : J.space ⊆ K.space := zV hJK
  let i : J.space → K.space := Set.inclusion hsub
  let t : J.space → X := fun x => (HB (i x) : X)
  have ht : Topology.IsEmbedding t := Topology.IsEmbedding.subtypeVal.comp
    (HB.isEmbedding.comp (Topology.IsEmbedding.inclusion hsub))
  have htM (x : J.space) : t x ∈ M := by
    rw [show t x = b x from (hb (i x)).symm]
    exact (hJs.subset x.property).2
  let f : J.space → M := fun x => ⟨t x, htM x⟩
  have hf : Topology.IsEmbedding f := ht.codRestrict _ htM
  have hsurj : Function.Surjective f := by
    intro y
    let x := HB.symm ⟨y, hMS y.property⟩
    have hxb : b x = (y : X) := (hb x).trans
      (congrArg Subtype.val (HB.apply_symm_apply ⟨y, hMS y.property⟩))
    have hxJ : (x : E) ∈ J.space := hJs.symm.subset
      ⟨x.property, by change b x ∈ M; rw [hxb]; exact y.property⟩
    refine ⟨⟨x, hxJ⟩, ?_⟩
    apply Subtype.ext
    change (HB (i ⟨x, hxJ⟩) : X) = y
    exact (hb (i ⟨x, hxJ⟩)).symm.trans hxb
  exact ⟨J, hf.toHomeomorphOfSurjective hsurj,
    K.bUR _ hK, hJK, hJs, fun x => (hb (i x)).symm, hU⟩
end Geometry.SimplicialComplex
end
section
open Set Metric PoincareMT.aY.dO
namespace PreAbstractSimplicialComplex.aAa
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem aciD
    {ι : Type*} [Fintype ι] {A : Qm ι}
    (c : A.aAa) (γ : C(Q2, A.asf))
    (hγ : c.bpy (acZ.map γ.continuous) = 0) :
    ∃ q : C(Q2, c.bundle.TotalSpace), ∀ u, c.bundle.proj (q u) = γ u := by
  let p := acZ.map γ.continuous
  let a := c.cVg (γ ajf) 0
  let L := c.isCoveringMap.liftPath p.toContinuousMap a p.source
  have hL (t) : c.bundle.proj (L t) = p t :=
    congr_fun (c.isCoveringMap.liftPath_lifts p.toContinuousMap a p.source) t
  have hL0 : L 0 = a := c.isCoveringMap.liftPath_zero p.toContinuousMap a p.source
  have hL1 : L 1 = a := by
    have hbase : (L 1).proj = γ ajf := (hL 1).trans p.target
    have aer : c.cEh (L 1) = 0 := hγ
    change (L 1 : Bundle.TotalSpace (ZMod 2) (fun _ : A.asf => ZMod 2)) =
      ⟨γ ajf, (0 : ZMod 2)⟩
    cases h : L 1 with
    | mk x b =>
      rw [h] at hbase aer
      change x = γ ajf at hbase
      change b = (0 : ZMod 2) at aer
      subst x
      subst b
      rfl
  let LP : Path a a := ⟨L, hL0, hL1⟩
  obtain ⟨q, hq⟩ := iSq LP
  refine ⟨q, ?_⟩
  intro u
  obtain ⟨t, rfl⟩ := f9b u
  rw [hq]
  exact hL t
end PreAbstractSimplicialComplex.aAa
end
section
open Set Geometry
namespace PoincareMT.aY
private def acpM : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun z := ((z.2,z.1.2),z.1.1)
  invFun z := ((z.2,z.1.2),z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def aes.swap
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    {S T : Set X} {y : X} {boundary : Bool}
    (C : aes e S T y boundary) :
    aes e T S y boundary := by
  let P := acpM
  let H := C.coordinates.trans P.toHomeomorph.toOpenPartialHomeomorph
  have hsource : H.source = C.coordinates.source := by
    simp [H]
  have yI : k7 H H.source := by
    have hh := (adV
      P.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp C.bwO
    simpa [H] using hh
  have yQ : k7 H.symm H.target := by
    have hh := C.bQR.comp (adV
      P.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ)
    simpa [H] using hh
  refine {
    chart := C.chart
    coordinates := H
    compatible := C.compatible
    a3y := C.a3y
    bnt := hsource.symm ▸ C.bnt
    center_zero := ?_
    ayI := hsource ▸ C.ayI
    bwO := yI
    bQR := yQ
    bnu := ?_
    bpz := ?_ }
  · change P (C.coordinates (C.chart y)) = 0
    rw [C.center_zero]
    exact P.map_zero
  · intro z hz
    exact C.bpz z (hsource ▸ hz)
  · intro z hz
    exact C.bnu z (hsource ▸ hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aes.rzH
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    {S T S' T' W : Set X} {y : X} {boundary : Bool}
    (C : aes e S T y boundary)
    (hW : IsOpen W) (hyW : y ∈ W)
    (hS : ∀ z ∈ W, z ∈ S' ↔ z ∈ S)
    (hT : ∀ z ∈ W, z ∈ T' ↔ z ∈ T) :
    ∃ C' : aes e S' T' y boundary,
      ∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ W := by
  let V := C.chart '' (C.chart.source ∩ W)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source
    (C.chart.open_source.inter hW) inter_subset_left
  have hVW (z : Fin 3 → ℝ) (hz : z ∈ V) : C.chart.symm z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := hz
    rw [C.chart.left_inv hx.1]
    exact hx.2
  let C' : aes e S' T' y boundary := {
    chart := C.chart
    coordinates := C.coordinates.restrOpen V hV
    compatible := C.compatible
    a3y := C.a3y
    bnt := ⟨C.bnt,⟨y,⟨C.a3y,hyW⟩,rfl⟩⟩
    center_zero := C.center_zero
    ayI := fun _ hz => C.ayI hz.1
    bwO := C.bwO.mono (C.coordinates.restrOpen V hV).open_source inter_subset_left
    bQR := C.bQR.mono (C.coordinates.restrOpen V hV).open_target inter_subset_left
    bnu := fun z hz => (hS _ (hVW z hz.2)).trans (C.bnu z hz.1)
    bpz := fun z hz => (hT _ (hVW z hz.2)).trans (C.bpz z hz.1) }
  exact ⟨C',fun z hz => hVW z hz.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
theorem acui
    {p : ℝ} (hp : 0 < p) {r : ℝ → ℝ × ℝ}
    (hr : fF r (Icc (0 : ℝ) 1))
    (hne : (r '' Icc (0 : ℝ) 1).Nontrivial)
    {W : Set (ℝ × ℝ)} (hW : Qk W) :
    ∃ L : SimplicialComplex ℝ (ℝ × ℝ), L.faces.Finite ∧
      (∀ s ∈ L.faces, s.card ≤ 2) ∧ Preperfect L.space ∧
      ∀ z ∈ W, ((z.1 : Qo p), (z.2 : Qo p)) ∈
        (fun t => (((r t).1 : Qo p), ((r t).2 : Qo p))) '' Icc (0 : ℝ) 1 ↔
        z ∈ L.space := by
  classical
  have hcompact := isCompact_Icc.image_of_continuousOn hr.continuousOn
  obtain ⟨J, hJ⟩ := acuk hp hcompact hW
  let A (n : J) : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineMap.id ℝ (ℝ × ℝ) +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) ((n.val.1 : ℝ) * p, (n.val.2 : ℝ) * p)
  have hA (n : J) : Function.Injective (A n) := by
    intro x y hxy
    exact add_right_cancel hxy
  have graphs (n : J) := (hr.postcomp (A n)).q1t ∅ (by simp)
  choose K hK hKs hdim _ using graphs
  obtain ⟨L, hL, hLs, q7⟩ := SimplicialComplex.bcW K hK
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨n, t, ht, hst⟩ := q7 s hs
    have hspan : (s : Set (ℝ × ℝ)) ⊆ affineSpan ℝ (t : Set (ℝ × ℝ)) :=
      (subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _))
    exact ((L.indep hs).card_le_card_of_subset_affineSpan hspan).trans (hdim n t ht)
  · intro x hx
    rw [hLs] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hpre : IsPreconnected (K n).space := by
      rw [hKs n]
      exact isPreconnected_Icc.image _ (hr.postcomp (A n)).continuousOn
    have hnontriv : (K n).space.Nontrivial := by
      rw [hKs n, image_comp]
      exact hne.image (hA n)
    exact (hpre.preperfect_of_nontrivial hnontriv x hn).mono
      (Filter.principal_mono.mpr (fun y hy => hLs.symm ▸ mem_iUnion.mpr ⟨n, hy⟩))
  · intro z hz
    rw [show (fun t => (((r t).1 : AddCircle p), ((r t).2 : AddCircle p))) '' Icc (0 : ℝ) 1 =
        (fun x : ℝ × ℝ => ((x.1 : AddCircle p), (x.2 : AddCircle p))) ''
          (r '' Icc (0 : ℝ) 1) from image_comp
            (fun x : ℝ × ℝ => ((x.1 : AddCircle p), (x.2 : AddCircle p))) r _,
      hJ z hz, hLs]
    simp only [hKs, image_comp]
    rfl
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
def aes.kfb
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) :
    aes e S T y b := by
  let V := C.chart.target ∩ C.chart.symm ⁻¹' U
  have hV : IsOpen V := C.chart.symm.isOpen_inter_preimage hU
  let H := C.coordinates.restr V
  have hsource : H.source = C.coordinates.source ∩ V :=
    C.coordinates.restr_source' V hV
  refine {
    chart := C.chart
    coordinates := H
    compatible := C.compatible
    a3y := C.a3y
    bnt := ?_
    center_zero := C.center_zero
    ayI := fun z hz => C.ayI (hsource.subset hz).1
    bwO := C.bwO.mono H.open_source (fun _ hz => (hsource.subset hz).1)
    bQR := C.bQR.mono H.open_target (fun _ hz => hz.1)
    bnu := fun z hz => C.bnu z (hsource.subset hz).1
    bpz := fun z hz => C.bpz z (hsource.subset hz).1 }
  rw [hsource]
  refine ⟨C.bnt, C.chart.map_source C.a3y, ?_⟩
  change C.chart.symm (C.chart y) ∈ U
  rwa [C.chart.left_inv C.a3y]
theorem aes.qUk
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) :
    ∀ z ∈ (C.kfb hU hyU).coordinates.source,
      (C.kfb hU hyU).chart.symm z ∈ U := by
  intro z hz
  have hV : IsOpen (C.chart.target ∩ C.chart.symm ⁻¹' U) :=
    C.chart.symm.isOpen_inter_preimage hU
  change z ∈ (C.coordinates.restr _).source at hz
  rw [C.coordinates.restr_source' _ hV] at hz
  exact hz.2.2
theorem aes.acta
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)} {S T R : Set X} {y : X} {b : Bool}
    (C : aes e S T y b) (hyR : y ∈ interior R) :
    ∃ (D : aes e S T y b) (A : Set (ℝ × ℝ)),
      ∀ z ∈ D.coordinates.source, D.chart.symm z ∈ R ↔ (D.coordinates z).1 ∈ A := by
  refine ⟨C.kfb isOpen_interior hyR, univ, ?_⟩
  intro z hz
  exact iff_of_true (interior_subset (C.qUk isOpen_interior hyR z hz))
    (mem_univ _)
end PoincareMT.aY
end
section
open Set Geometry Module
namespace Geometry.SimplicialComplex
theorem aaOD
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (A T : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hT : T.faces.Finite)
    (hAc : ∀ a ∈ A.faces, a.card ≤ 3) (hTc : ∀ t ∈ T.faces, t.card ≤ 3)
    {Z : Set E} (Q : Finset (AffineSubspace ℝ E))
    (hQ : ∀ L ∈ Q, finrank ℝ L.direction ≤ 1)
    (auI : ∀ x ∈ Z ∩ T.space, ∃ L ∈ Q, x ∈ L)
    (arx : ∀ a ∈ A.faces, convexHull ℝ (a : Set E) ⊆ Z ∨
      ∀ t ∈ T.faces, affineSpan ℝ ((a : Set E) ∪ (t : Set E)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
          (convexHull ℝ (t : Set E))) :
    ∃ G : SimplicialComplex ℝ E, G.faces.Finite ∧ G.space = A.space ∩ T.space ∧
      ∀ face ∈ G.faces, face.card ≤ 2 := by
  classical
  have aRR (t : T.faces) : ∃ L : Finset (AffineSubspace ℝ E),
      (∀ V ∈ L, finrank ℝ V.direction ≤ 1) ∧
      ∀ x ∈ A.space ∩ convexHull ℝ (t.val : Set E), ∃ V ∈ L, x ∈ V := by
    exact A.qQH hA hdim hAc
      (T.nonempty_of_mem_faces t.property) (hTc t t.property) Q hQ
      (fun x hx => auI x ⟨hx.1, T.convexHull_subset_space t.property hx.2⟩)
      (fun a ha => (arx a ha).imp_right (fun hh => hh t t.property))
  choose L hL hcover using aRR
  let : Fintype T.faces := hT.fintype
  let lines := Finset.univ.biUnion L
  have acsg : ∀ V ∈ lines, finrank ℝ V.direction ≤ 1 := by
    intro V hV
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hV
    exact hL t V ht
  obtain ⟨G, hG, hGs⟩ := A.a2f T hA hT
  refine ⟨G, hG, hGs, ?_⟩
  intro face n8
  apply G.cLB lines acsg _ n8
  intro x hx
  have rAe := hGs.subset hx
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp rAe.2
  obtain ⟨V, hVL, hxV⟩ := hcover ⟨t, ht⟩ x ⟨rAe.1, hxt⟩
  exact ⟨V, Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hVL⟩, hxV⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acq3
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)} {S T R : Set X}
    (hcompact : Qk ((S ∩ T) ∩ frontier R))
    (abp : ∀ y ∈ (S ∩ T) ∩ frontier R,
      ∃ C : aes e S T y true,
        ∀ z ∈ C.coordinates.source,
          C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0) :
    ((S ∩ T) ∩ frontier R).Finite := by
  classical
  let cnC := (S ∩ T) ∩ frontier R
  choose C cW using fun p : cnC => abp p p.property
  let U (p : cnC) : Set X :=
    (C p).chart.source ∩ (C p).chart ⁻¹' (C p).coordinates.source
  have hU (p : cnC) : IsOpen (U p) :=
    (C p).chart.isOpen_inter_preimage (C p).coordinates.open_source
  have hpU (p : cnC) : (p : X) ∈ U p :=
    ⟨(C p).a3y, (C p).bnt⟩
  have hlocal (p : cnC) (y : X) (hy : y ∈ cnC) (hyU : y ∈ U p) : y = p := by
    have hS := ((C p).bnu _ hyU.2).mp
      (by simpa only [(C p).chart.left_inv hyU.1] using hy.1.1)
    have hT := ((C p).bpz _ hyU.2).mp
      (by simpa only [(C p).chart.left_inv hyU.1] using hy.1.2)
    have hR := (cW p _ hyU.2).mp
      (by simpa only [(C p).chart.left_inv hyU.1] using hy.2)
    have hzero : (C p).coordinates ((C p).chart y) = 0 :=
      Prod.ext (Prod.ext hT.1 hR) hS.1
    exact (C p).chart.injOn hyU.1 (C p).a3y
      ((C p).coordinates.injOn hyU.2 (C p).bnt
        (hzero.trans (C p).center_zero.symm))
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover U hU
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hpU ⟨y, hy⟩⟩)
  apply (I.finite_toSet.image (Subtype.val : cnC → X)).subset
  intro y hy
  obtain ⟨p, hp, hyU⟩ := mem_iUnion₂.mp (hI hy)
  exact ⟨p, hp, (hlocal p y hy hyU).symm⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def aes.acrp
    {X ι : Type*} [Qe X]
    {e : ι → Qb X V3} {S T : Set X} {y x : X}
    (C : aes e S T y true)
    (hx : x ∈ C.chart.source) (hxC : C.chart x ∈ C.coordinates.source)
    (hxS : x ∈ S) (hxT : x ∈ T)
    (mo : 0 < (C.coordinates (C.chart x)).1.2) :
    aes e S T x false := by
  let U : Set V3 := C.coordinates.source ∩
    C.coordinates ⁻¹' {z : C3 | 0 < z.1.2}
  have hU : IsOpen U := C.coordinates.isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_fst.snd))
  let H := C.coordinates.restr U
  have hHs : H.source = C.coordinates.source ∩ U := C.coordinates.restr_source' U hU
  let A : C3 ≃ᴬ[ℝ] C3 := ContinuousAffineEquiv.constVAdd ℝ C3
    (-(C.coordinates (C.chart x)))
  let B := H.trans A.toHomeomorph.toOpenPartialHomeomorph
  have eIw (z : V3) (hz : z ∈ B.source) : z ∈ C.coordinates.source ∧
      0 < (C.coordinates z).1.2 := by
    have hh : z ∈ H.source := hz.1
    exact ⟨(hHs.subset hh).1, (hHs.subset hh).2.2⟩
  have cAY : (C.coordinates (C.chart x)).2 = 0 := by
    have h := (C.bnu (C.chart x) hxC).mp
      (by simpa only [C.chart.left_inv hx] using hxS)
    exact h.1
  have dP4 : (C.coordinates (C.chart x)).1.1 = 0 := by
    have h := (C.bpz (C.chart x) hxC).mp
      (by simpa only [C.chart.left_inv hx] using hxT)
    exact h.1
  refine {
    chart := C.chart
    coordinates := B
    compatible := C.compatible
    a3y := hx
    bnt := ?_
    center_zero := ?_
    ayI := fun z hz => C.ayI (eIw z hz).1
    bwO := ?_
    bQR := ?_
    bnu := ?_
    bpz := ?_ }
  · exact ⟨hHs.symm.subset ⟨hxC, hxC, mo⟩, mem_univ _⟩
  · change -(C.coordinates (C.chart x)) + C.coordinates (C.chart x) = 0
    exact neg_add_cancel _
  · exact (adV A.toContinuousAffineMap isOpen_univ).comp
      (C.bwO.mono H.open_source (fun _ hz => (hHs.subset hz).1))
  · exact ((C.bQR.mono H.open_target (fun _ hz => hz.1)).comp
      (adV A.symm.toContinuousAffineMap isOpen_univ)).mono
        B.open_target (fun _ hz => ⟨mem_univ _, hz.2⟩)
  · intro z hz
    have h := C.bnu z (eIw z hz).1
    have hpos := (eIw z hz).2.le
    change C.chart.symm z ∈ S ↔
      (-(C.coordinates (C.chart x)) + C.coordinates z).2 = 0 ∧ (false = true → _)
    simpa only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, cAY,
      neg_zero, zero_add, Bool.false_eq_true, IsEmpty.forall_iff, and_true,
      true_implies, hpos] using h
  · intro z hz
    have h := C.bpz z (eIw z hz).1
    have hpos := (eIw z hz).2.le
    change C.chart.symm z ∈ T ↔
      (-(C.coordinates (C.chart x)) + C.coordinates z).1.1 = 0 ∧ (false = true → _)
    simpa only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, dP4,
      neg_zero, zero_add, Bool.false_eq_true, IsEmpty.forall_iff, and_true,
      true_implies, hpos] using h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
def aes.kr8
    {X ι : Type*} [Qe X]
    {e : ι → Qb X (Fin 3 → ℝ)} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b) (F : X ≃ₜ X)
    {W : Set X} (hW : IsOpen W) (hyW : y ∈ W) (hfix : EqOn F id W) :
    aes e (F '' S) T y b := by
  let U := C.chart.target ∩ C.chart.symm ⁻¹' W
  have hU : IsOpen U := C.chart.symm.isOpen_inter_preimage hW
  let H := C.coordinates.restr U
  have hsource : H.source = C.coordinates.source ∩ U :=
    C.coordinates.restr_source' U hU
  have fO (z : Fin 3 → ℝ) (hz : z ∈ H.source) :
      C.chart.symm z ∈ F '' S ↔ C.chart.symm z ∈ S := by
    have hzW : C.chart.symm z ∈ W := (hsource.subset hz).2.2
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injective (heq.trans (hfix hzW).symm) ▸ hw
    · exact fun hw => ⟨C.chart.symm z, hw, hfix hzW⟩
  refine {
    chart := C.chart
    coordinates := H
    compatible := C.compatible
    a3y := C.a3y
    bnt := ?_
    center_zero := C.center_zero
    ayI := fun z hz => C.ayI (hsource.subset hz).1
    bwO := C.bwO.mono H.open_source (fun _ hz => (hsource.subset hz).1)
    bQR := C.bQR.mono H.open_target (fun _ hz => hz.1)
    bnu := fun z hz => (fO z hz).trans (C.bnu z (hsource.subset hz).1)
    bpz := fun z hz => C.bpz z (hsource.subset hz).1 }
  rw [hsource]
  refine ⟨C.bnt, C.chart.map_source C.a3y, ?_⟩
  change C.chart.symm (C.chart y) ∈ W
  rwa [C.chart.left_inv C.a3y]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
theorem ackI
    {Y E ι : Type*} [Qe Y] [Nonempty Y]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : IsOpen Q) (J : Q ≃ₜ Y)
    (q : ι → Qb Y E) (f : ι → E → E)
    (hf : ∀ i (z : Q), f i z = q i (J z))
    (hPL : ∀ i, k7 (f i)
      ((Subtype.val : Q → E) '' (J ⁻¹' (q i).source))) :
    ∃ b : Qb Y E,
      b.source = univ ∧ b.target = Q ∧ (∀ z : Q, b (J z) = z) ∧
      (∀ i, IsOpen ((Subtype.val : Q → E) '' (J ⁻¹' (q i).source))) ∧
      ∀ i, (q i).symm.trans b ∈ jz E := by
  classical
  have bb6 : Nonempty Q := ⟨J.symm (Classical.choice inferInstance)⟩
  let inclusion := (⟨Q, hQ⟩ : TopologicalSpace.Opens E).openPartialHomeomorphSubtypeCoe bb6
  let b : Qb Y E := J.symm.toOpenPartialHomeomorph.trans inclusion
  have hsource : b.source = univ := by
    simp [b, inclusion]
  have htarget : b.target = Q := by
    simp [b, inclusion]
  have hvalue (z : Q) : b (J z) = z := by
    change (J.symm (J z) : E) = z
    rw [J.symm_apply_apply]
  have yQ (z : Q) : b.symm z = J z := by
    rw [← hvalue z]
    exact b.left_inv (hsource.symm ▸ mem_univ _)
  have hdomain (i : ι) : (b.symm.trans (q i)).source =
      (Subtype.val : Q → E) '' (J ⁻¹' (q i).source) := by
    ext z
    constructor
    · intro hz
      have hzQ : z ∈ Q := htarget ▸ hz.1
      refine ⟨⟨z, hzQ⟩, ?_, rfl⟩
      change J ⟨z, hzQ⟩ ∈ (q i).source
      rw [← yQ]
      exact hz.2
    · rintro ⟨z, hz, rfl⟩
      refine ⟨htarget.symm ▸ z.property, ?_⟩
      change b.symm z ∈ (q i).source
      rw [yQ]
      exact hz
  refine ⟨b, hsource, htarget, hvalue, ?_, ?_⟩
  · intro i
    rw [← hdomain]
    exact (b.symm.trans (q i)).open_source
  · intro i
    have yI : b.symm.trans (q i) ∈ jz E := by
      apply (amL _).mpr
      rw [hdomain]
      apply (hPL i).congr
      rintro z ⟨u, hu, rfl⟩
      change f i u = q i (b.symm u)
      rw [yQ]
      exact hf i u
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz E).symm yI
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
theorem acbw (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) (hK : K.faces.Finite)
    (hne : K.faces.Nonempty)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) :
    ∃ e ∈ K.faces, e.card = 2 ∧
      ∃ t ∈ K.faces, t.card = 3 ∧ e ⊆ t ∧
        ∀ u ∈ K.faces, u.card = 3 → e ⊆ u → u = t := by
  classical
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht, _, htcard⟩ := hpure s hs
  have htne : (convexHull ℝ (t : Set E)).Nonempty := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    exact ⟨v, subset_convexHull ℝ (t : Set E) hv⟩
  obtain ⟨y, hy⟩ := htne.intrinsicInterior (convex_convexHull ℝ _)
  have hinterior : (interior K.space).Nonempty :=
    ⟨y, K.fwq ht (by omega) hy⟩
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hdim]
    norm_num
  obtain ⟨x, ag8, hxv⟩ :=
    Poincare.Topology.IsCompact.acbx
      (K.adC hK) hinterior
      (K.asy hK) hrank
  have hxK : x ∈ K.space := (K.adC hK).isClosed.closure_subset
    (frontier_subset_closure ag8)
  obtain ⟨e, he, hxe⟩ := K.aYl hK hxK
  obtain ⟨t, ht, het, htcard⟩ := hpure e he
  have hle : e.card ≤ 3 := htcard ▸ Finset.card_le_card het
  have hpos : 0 < e.card := (K.nonempty_of_mem_faces he).card_pos
  have hnotone : e.card ≠ 1 := by
    intro hone
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    have hx : x = v := by
      simpa using (intrinsicInterior_subset hxe)
    subst x
    exact hxv (mem_vertices.mpr he)
  have afAM : e.card ≠ 3 := by
    intro aGy
    exact ag8.2
      (K.fwq he (by omega) hxe)
  have bgi : e.card = 2 := by omega
  refine ⟨e, he, bgi, t, ht, htcard, het, ?_⟩
  intro u hu hucard heu
  by_contra hne
  exact ag8.2
    (K.fte (by omega) ht hu (by omega)
      (by omega) het heu (Ne.symm hne) hxe)
theorem acby (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) (hK : K.faces.Finite)
    (F : Set (Finset E)) (hFK : F ⊆ K.faces) (hne : F.Nonempty)
    (hcard : ∀ t ∈ F, t.card = 3) :
    ∃ e ∈ K.faces, e.card = 2 ∧
      ∃ t ∈ F, e ⊆ t ∧ ∀ u ∈ F, e ⊆ u → u = t := by
  classical
  let hind := fun (t : Finset E) (ht : t ∈ F) => K.indep (hFK ht)
  let hinter := fun (t : Finset E) (ht : t ∈ F) (u : Finset E) (hu : u ∈ F) =>
    K.inter_subset_convexHull (hFK ht) (hFK hu)
  let J := dYo F hind hinter
  have hJK : J ≤ K := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K.down_closed (hFK ht) hst hs
  have hgen : ∀ t ∈ F, t ∈ J.faces := by
    intro t ht
    exact ⟨K.nonempty_of_mem_faces (hFK ht), t, ht, Finset.Subset.refl _⟩
  have bWx : J.faces.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, hgen t ht⟩
  have hpure : ∀ s ∈ J.faces, ∃ t ∈ J.faces, s ⊆ t ∧ t.card = 3 := by
    rintro s ⟨_, t, ht, hst⟩
    exact ⟨t, hgen t ht, hst, hcard t ht⟩
  obtain ⟨e, he, bgi, t, ht, htcard, het, huniq⟩ :=
    J.acbw hdim (hK.subset hJK) bWx hpure
  obtain ⟨_, u, hu, htu⟩ := ht
  have afAN : t = u := Finset.eq_of_subset_of_card_le htu (by rw [htcard, hcard u hu])
  subst u
  exact ⟨e, hJK he, bgi, t, hu, het,
    fun u hu heu => huniq u (hgen u hu) (hcard u hu) heu⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [Qc ℝ E]
noncomputable def cWP {n : ℕ} (b : Module.Basis (Fin (n + 3)) ℝ E) :
    ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight (b 0) + Complex.imCLM.smulRight (b 1)
theorem abT4 {n : ℕ} (b : Module.Basis (Fin (n + 3)) ℝ E) :
    cWP b 1 = b 0 := by simp [cWP]
theorem abT5 {n : ℕ} (b : Module.Basis (Fin (n + 3)) ℝ E) :
    cWP b Complex.I = b 1 := by simp [cWP]
theorem abTv {n : ℕ} (b : Module.Basis (Fin (n + 3)) ℝ E) :
    Function.Injective (cWP b) := by
  have hne : (0 : Fin (n + 3)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one] at hv
    omega
  intro z w h
  apply Complex.ext
  · have he := congrArg (fun x => b.repr x 0) h
    simpa [cWP, hne, Ne.symm hne] using he
  · have he := congrArg (fun x => b.repr x 1) h
    simpa [cWP, hne, Ne.symm hne] using he
theorem abT6 {n : ℕ}
    (b : Module.Basis (Fin (n + 3)) ℝ E) (Q : E →L[ℝ] ℂ) :
    Function.RightInverse (cWP b) Q ↔ Q (b 0) = 1 ∧ Q (b 1) = Complex.I := by
  constructor
  · intro h
    exact ⟨by simpa only [abT4] using h 1,
      by simpa only [abT5] using h Complex.I⟩
  · rintro ⟨hzero, hone⟩ z
    change Q (z.re • b 0 + z.im • b 1) = z
    rw [map_add, map_smul, map_smul, hzero, hone, Complex.real_smul, Complex.real_smul,
      mul_one, Complex.re_add_im]
theorem rne {n : ℕ}
    (b : Module.Basis (Fin (n + 3)) ℝ E)
    (Q : (bbA n).e4G b ℂ) :
    Function.RightInverse (cWP b) Q.val ↔
      EqOn (fun i => Q.val (b i)) (dJX n (Real.pi / 2)) ({0, 1} : Set (Fin (n + 3))) := by
  rw [abT6]
  have he : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  simpa only [he] using (rnf (theta := Real.pi / 2)
    (⟨fun i => Q.val (b i), Q.property⟩ : (bbA n).aKx ℂ)).symm
noncomputable def abT7 (n : ℕ)
    (b : Module.Basis (Fin (n + 3)) ℝ E) :
    {Q : (cWP b).gcH //
      (bbA n).bVf (fun i => Q.val (b i))} ≃ₜ
      koT n b (Real.pi / 2) where
  toFun Q := ⟨⟨Q.val.val, Q.property⟩,
    (rne b ⟨Q.val.val, Q.property⟩).mp Q.val.property⟩
  invFun Q := ⟨⟨Q.val.val, (rne b Q.val).mpr Q.property⟩,
    Q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun _ => _) |>.subtype_mk (fun _ => _)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun _ => _) |>.subtype_mk (fun _ => _)
end PoincareMT.aY.Smoothing
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def efM (t : ℝ) : ℝ :=
  t * Real.smoothTransition (4 * t - 5)
theorem mBM (t : ℝ) (ht : t ≤ 5 / 4) :
    efM t = 0 := by
  simp [efM, Real.smoothTransition.zero_of_nonpos (by linarith :
    4 * t - 5 ≤ 0)]
theorem aaf9 (t : ℝ) (ht : 3 / 2 ≤ t) :
    efM t = t := by
  simp [efM, Real.smoothTransition.one_of_one_le (by linarith :
    1 ≤ 4 * t - 5)]
theorem qJu (t : ℝ) : 0 ≤ efM t := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht (Real.smoothTransition.nonneg _)
  · simpa only [mBM t (by linarith)] using (le_refl (0 : ℝ))
theorem qJv : Monotone efM := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (ha.trans hab)
  · rw [mBM a (by linarith)]
    exact qJu b
theorem mAL : Qf ℝ ∞ efM :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
noncomputable def bwD (c t : ℝ) : ℝ :=
  c * t + (1 - c) * efM t
theorem eZy (c t : ℝ) (ht : t ≤ 5 / 4) :
    bwD c t = c * t := by
  rw [bwD, mBM t ht, mul_zero, add_zero]
@[simp] theorem z8x (c : ℝ) : bwD c 0 = 0 := by
  rw [eZy c 0 (by norm_num), mul_zero]
theorem j99 (c t : ℝ) (ht : 3 / 2 ≤ t) :
    bwD c t = t := by
  rw [bwD, aaf9 t ht]
  ring
theorem iK6 (c : ℝ) : Qf ℝ ∞ (bwD c) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul mAL)
theorem eZz {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    StrictMono (bwD c) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hc)
    (mul_le_mul_of_nonneg_left (qJv hab.le)
      (sub_nonneg.mpr hc1.le))
theorem qHh {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    0 < deriv (bwD c) t := by
  have hd := ((hasDerivAt_id t).const_mul c).add
    (((mAL.differentiable (by simp)) t).hasDerivAt.const_mul (1 - c))
  have hderiv : deriv (bwD c) t =
      c + (1 - c) * deriv efM t := by
    convert hd.deriv using 1 <;> first | rfl | simp only [mul_one]
  rw [hderiv]
  exact add_pos_of_pos_of_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hc1.le) qJv.deriv_nonneg)
theorem aaga {c : ℝ} (hc1 : c < 1) (t : ℝ) :
    c * t ≤ bwD c t := by
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hc1.le) (qJu t))
theorem aagb {c : ℝ} (hc1 : c < 1) (t : ℝ) (ht : 0 ≤ t) :
    bwD c t ≤ t := by
  have aNA : efM t ≤ t := by
    simpa only [efM, mul_one] using
      mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (4 * t - 5)) ht
  have hterm := mul_le_mul_of_nonneg_left aNA (sub_nonneg.mpr hc1.le)
  dsimp only [bwD]
  nlinarith
theorem qHe {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Function.Surjective (bwD c) := by
  intro y
  by_cases hy : 0 ≤ y
  · have hab : y ≤ y / c := (le_div_iff₀ hc).mpr (by nlinarith)
    have j4 : y ≤ bwD c (y / c) := by
      calc
        y = c * (y / c) := (mul_div_cancel₀ y hc.ne').symm
        _ ≤ bwD c (y / c) := aaga hc1 (y / c)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
      (iK6 c).continuous.continuousOn
        ⟨aagb hc1 y hy, j4⟩
    exact ⟨t, ht⟩
  · refine ⟨y / c, ?_⟩
    have atw : y / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    rw [eZy c (y / c) (by linarith), mul_div_cancel₀ _ hc.ne']
noncomputable def dsN (c : ℝ) (hc : 0 < c) (hc1 : c < 1) : ℝ ≃o ℝ :=
  (eZz hc hc1).orderIsoOfSurjective _
    (qHe hc hc1)
@[simp] theorem qJw (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    dsN c hc hc1 t = bwD c t := rfl
@[simp] theorem qHf {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    (dsN c hc hc1).symm 0 = 0 := by
  apply (dsN c hc hc1).injective
  simp
theorem aagc {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Qf ℝ ∞ (dsN c hc hc1).symm := by
  apply (dsN c hc hc1).toHomeomorph.contDiff_symm_deriv
    (fun t => (qHh hc hc1 t).ne')
    (fun t => ((iK6 c).differentiable (by simp) t).hasDerivAt)
    (iK6 c)
theorem aagd {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) (ht : t ≤ c * (5 / 4)) :
    (dsN c hc hc1).symm t = t / c := by
  apply (dsN c hc hc1).injective
  rw [OrderIso.apply_symm_apply, qJw,
    eZy c (t / c) ((div_le_iff₀ hc).mpr (by nlinarith))]
  exact (mul_div_cancel₀ t hc.ne').symm
noncomputable def dsQ (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    Qj (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := bwF (dsN c hc hc1)
  invFun := bwF (dsN c hc hc1).symm
  left_inv := fsc _ (by simp)
  right_inv := fsc _ (qHf hc hc1)
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (fsd _ (iK6 c) (5 / 4) c (by norm_num)
      (fun t ht => eZy c t ht))
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    (fsd _ (aagc hc hc1) (c * (5 / 4)) c⁻¹
      (by positivity) (fun t ht => by
        rw [aagd hc hc1 t ht]
        exact div_eq_inv_mul t c))
theorem aage {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (x : cZ) :
    ‖dsQ c hc hc1 x‖ = bwD c ‖x‖ := by
  apply gPT _ (by simp)
  intro t ht
  simpa using (eZz hc hc1).monotone ht
theorem aagf {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (x : cZ) (hx : ‖x‖ ≤ 5 / 4) :
    dsQ c hc hc1 x = c • x :=
  iLl _ c x (eZy c ‖x‖ hx)
theorem qJx {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (x : cZ) (hx : 3 / 2 ≤ ‖x‖) :
    dsQ c hc hc1 x = x := by
  change bwF (dsN c hc hc1) x = x
  simpa only [one_smul] using iLl
    (dsN c hc hc1) 1 x (by
      rw [qJw, j99 c ‖x‖ hx, one_mul])
theorem aagg {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (r : ℝ) (hr : r ≤ 5 / 4) :
    dsQ c hc hc1 '' Metric.closedBall 0 r = Metric.closedBall 0 (c * r) := by
  ext y
  obtain ⟨x, rfl⟩ := (dsQ c hc hc1).surjective y
  have himage : dsQ c hc hc1 x ∈
      dsQ c hc hc1 '' Metric.closedBall 0 r ↔ x ∈ Metric.closedBall 0 r := by
    constructor
    · rintro ⟨z, hz, heq⟩
      exact (dsQ c hc hc1).injective heq ▸ hz
    · exact Set.mem_image_of_mem _
  change dsQ c hc hc1 x ∈
      dsQ c hc hc1 '' Metric.closedBall 0 r ↔
    dsQ c hc hc1 x ∈ Metric.closedBall 0 (c * r)
  rw [himage]
  simp only [Metric.mem_closedBall, dist_zero_right, aage]
  rw [← eZy c r hr, (eZz hc hc1).le_iff_le]
variable {A : l5.{u}} (B : ahm A)
noncomputable def gQn (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    Qj (𝓡 3) (𝓡 3) A.carrier A.carrier ∞ :=
  fsf (dsQ c hc hc1)
    (qJx hc hc1) B
theorem aagh {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (x : cZ) (hx : ‖x‖ ≤ 5 / 4) :
    gQn B c hc hc1 (B.map x) = B.map (c • x) := by
  have apn : x ∈ Metric.ball 0 2 := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  change fsf (dsQ c hc hc1)
      (qJx hc hc1) B (B.map x) = B.map (c • x)
  rw [qJt _ _ _ apn, aagf hc hc1 x hx]
theorem aagi {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    gQn B c hc hc1 '' (B.map '' Metric.closedBall 0 (5 / 4)) =
      B.map '' Metric.closedBall 0 (c * (5 / 4)) := by
  calc
    gQn B c hc hc1 '' (B.map '' Metric.closedBall 0 (5 / 4)) =
        B.map '' (dsQ c hc hc1 '' Metric.closedBall 0 (5 / 4)) := by
      rw [Set.image_image, Set.image_image]
      apply Set.image_congr
      intro x hx
      exact qJt _ _ B
        (Metric.closedBall_subset_ball (by norm_num : (5 / 4 : ℝ) < 2) hx)
    _ = B.map '' Metric.closedBall 0 (c * (5 / 4)) := by
      rw [aagg hc hc1 (5 / 4) le_rfl]
theorem aagj {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {x : A.carrier} (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    gQn B c hc hc1 x = x :=
  qHx _ _ B hx
theorem aagk {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {x : A.carrier} (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    (gQn B c hc hc1).symm x = x :=
  aaf8 _ _ B hx
theorem mBv (rho : ℝ) (jD : 0 < rho) :
    ∃ e : Qj (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c * (5 / 4) < rho ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 → e (B.map x) = B.map (c • x)) ∧
      e '' (B.map '' Metric.closedBall 0 (5 / 4)) ⊆ B.map '' Metric.ball 0 rho ∧
      (∀ x : A.carrier, x ∉ B.map '' Metric.closedBall 0 (3 / 2) → e x = x) ∧
      (∀ x : A.carrier, x ∉ B.map '' Metric.closedBall 0 (3 / 2) → e.symm x = x) := by
  let c : ℝ := min (1 / 2) (rho / 4)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcr : c ≤ rho / 4 := min_le_right _ _
  have cQ : c * (5 / 4) < rho := by
    calc
      c * (5 / 4) ≤ (rho / 4) * (5 / 4) :=
        mul_le_mul_of_nonneg_right hcr (by norm_num)
      _ < rho := by nlinarith
  refine ⟨gQn B c hc hc1, c, hc, hc1, cQ,
    aagh B hc hc1, ?_,
    (fun _ hx => aagj B hc hc1 hx),
    (fun _ hx => aagk B hc hc1 hx)⟩
  rw [aagi B hc hc1]
  exact Set.image_mono (Metric.closedBall_subset_ball cQ)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
noncomputable def qG4 {A B : l5.{u}}
    (e : Qj (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) (x : A.carrier) :
    Qj (𝓡 3) (𝓡 3) (av7 A x).carrier
      (av7 B (e x)).carrier ∞ := by
  let forward : (av7 A x).carrier → (av7 B (e x)).carrier :=
    fun y => ⟨e y.1, e.continuous.image_connectedComponent_subset x
      (Set.mem_image_of_mem e y.property)⟩
  let inverse : (av7 B (e x)).carrier → (av7 A x).carrier :=
    fun y => ⟨e.symm y.1, by
      have hy := e.symm.continuous.image_connectedComponent_subset (e x)
        (Set.mem_image_of_mem e.symm y.property)
      change e.symm y.1 ∈ connectedComponent x
      simpa only [Diffeomorph.symm_apply_apply] using hy⟩
  refine {
    toEquiv := {
      toFun := forward
      invFun := inverse
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff (bDL B (e x)) forward).mp
    exact e.contMDiff.comp (contMDiff_subtype_val (U := bDL A x))
  · apply (ContMDiff.subtypeVal_comp_iff (bDL A x) inverse).mp
    exact e.symm.contMDiff.comp (contMDiff_subtype_val (U := bDL B (e x)))
noncomputable def aabw {A B : l5.{u}}
    (P : aYj B)
    (e : Qj (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) : aYj A := by
  let Q : dcw.{u} := {
    carrier := B.carrier
    bXs := inferInstance
    fj9 := inferInstance
    fka := inferInstance
    projection := P.projection
    cSw := P.cSw
    dGF := P.dGF
    a12 := P.a12
    dTl := P.dTl }
  exact qG5 Q e
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (G : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
  e8 e8 ∞)
  (hG : G '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) = Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
include hG
theorem qEw {p : e8}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    G p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := hG.subset ⟨p, hp, rfl⟩
theorem mzq {p : e8}
    (hp : p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) :
    G.symm p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨q, hq, hqp⟩ := hG.symm.subset hp
  rw [← hqp, G.symm_apply_apply]
  exact hq
noncomputable def qEx :
    (aZ × Set.Ioo (0 : ℝ) 1) ≃ₜ (aZ × Set.Ioo (0 : ℝ) 1) where
  toFun z := ((G (z.1, z.2.val)).1,
    ⟨(G (z.1, z.2.val)).2,
      (qEw G hG ⟨Set.mem_univ _, z.2.property⟩).2⟩)
  invFun z := ((G.symm (z.1, z.2.val)).1,
    ⟨(G.symm (z.1, z.2.val)).2,
      (mzq G hG ⟨Set.mem_univ _, z.2.property⟩).2⟩)
  left_inv z := by
    apply Prod.ext
    · change (G.symm (G (z.1, z.2.val))).1 = z.1
      exact congrArg (fun p : e8 => p.1) (G.symm_apply_apply (z.1, z.2.val))
    · apply Subtype.ext
      change (G.symm (G (z.1, z.2.val))).2 = z.2.val
      exact congrArg (fun p : e8 => p.2) (G.symm_apply_apply (z.1, z.2.val))
  right_inv z := by
    apply Prod.ext
    · change (G (G.symm (z.1, z.2.val))).1 = z.1
      exact congrArg (fun p : e8 => p.1) (G.apply_symm_apply (z.1, z.2.val))
    · apply Subtype.ext
      change (G (G.symm (z.1, z.2.val))).2 = z.2.val
      exact congrArg (fun p : e8 => p.2) (G.apply_symm_apply (z.1, z.2.val))
  continuous_toFun := by
    have h : Ql (fun z : aZ × Set.Ioo (0 : ℝ) 1 =>
        G (z.1, z.2.val)) := G.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.fst.prodMk (h.snd.subtype_mk _)
  continuous_invFun := by
    have h : Ql (fun z : aZ × Set.Ioo (0 : ℝ) 1 =>
        G.symm (z.1, z.2.val)) := G.symm.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact h.fst.prodMk (h.snd.subtype_mk _)
variable {A : l5.{u}} {U : Set A.carrier}
  (C : ae2 U)
noncomputable def mzr : ae2 U where
  homeomorph := (qEx G hG).symm.trans C.homeomorph
  coordinate := C.coordinate ∘ G.symm
  aLn z := C.aLn ((qEx G hG).symm z)
  av5 := C.av5.comp G.symm.contMDiff.contMDiffOn
    (fun _ hp => mzq G hG hp)
  inverse := G ∘ C.inverse
  auh x hx := qEw G hG (C.auh x hx)
  tA := by
    intro p hp
    change G (C.inverse (C.coordinate (G.symm p))) = p
    rw [C.tA (mzq G hG hp), G.apply_symm_apply]
  z7 := by
    intro x hx
    change C.coordinate (G.symm (G (C.inverse x))) = x
    rw [G.symm_apply_apply, C.z7 hx]
  yF := G.contMDiff.comp_contMDiffOn C.yF
@[simp] theorem afwZ (p : e8) :
    (mzr G hG C).coordinate p = C.coordinate (G.symm p) := rfl
@[simp] theorem qEy (x : A.carrier) :
    (mzr G hG C).inverse x = G (C.inverse x) := rfl
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff NNReal
universe u
namespace PoincareMT.M38
noncomputable def bpo : ContDiffBump (0 : cZ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem mAV :
    Qf ℝ ∞ (bpo : cZ → ℝ) :=
  bpo.contDiff
theorem qHu (x : cZ) (hx : ‖x‖ ≤ 1 / 2) :
    bpo x = 1 :=
  bpo.one_of_mem_closedBall (by
    simpa only [bpo, Metric.mem_closedBall, dist_zero_right] using hx)
theorem kaO (x : cZ) (hx : 1 ≤ ‖x‖) :
    bpo x = 0 :=
  bpo.zero_of_le_dist (by
    simpa only [bpo, dist_zero_right] using hx)
theorem qHv :
    ∃ K : ℝ≥0, LipschitzWith K (bpo : cZ → ℝ) :=
  ContDiff.lipschitzWith_of_hasCompactSupport bpo.hasCompactSupport
    mAV (by simp)
noncomputable def bQG : ℝ≥0 :=
  Classical.choose qHv
theorem mAU :
    LipschitzWith bQG (bpo : cZ → ℝ) :=
  Classical.choose_spec qHv
noncomputable def dsO : ℝ :=
  min (1 / 4) (1 / (2 * ((bQG : ℝ) + 1)))
theorem aacn : 0 < dsO := by
  unfold dsO
  apply lt_min (by norm_num)
  positivity
noncomputable def iLd (v x : cZ) : cZ :=
  bpo x • v
theorem aaco (v : cZ) :
    Qf ℝ ∞ (iLd v) :=
  mAV.smul contDiff_const
theorem aacp (v : cZ) :
    LipschitzWith (bQG * ‖v‖₊) (iLd v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := mAU.dist_le_mul x y
  simp only [dist_eq_norm, Real.norm_eq_abs] at hb
  calc
    dist (iLd v x) (iLd v y) =
        |bpo x - bpo y| * ‖v‖ := by
      change dist (bpo x • v) (bpo y • v) = _
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ((bQG : ℝ) * ‖x - y‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg v)
    _ = (bQG * ‖v‖₊ : ℝ≥0) * dist x y := by
      simp only [NNReal.coe_mul, coe_nnnorm, dist_eq_norm]
      ring
theorem aacq (v : cZ)
    (hv : ‖v‖ < dsO) : bQG * ‖v‖₊ < 1 := by
  have hden : 0 < 2 * ((bQG : ℝ) + 1) := by positivity
  have hv' : ‖v‖ < 1 / (2 * ((bQG : ℝ) + 1)) :=
    hv.trans_le (min_le_right _ _)
  have ad7 := (lt_div_iff₀ hden).mp hv'
  have hnorm : 0 ≤ ‖v‖ := norm_nonneg v
  have hK : 0 ≤ (bQG : ℝ) := bQG.property
  have hstrict : (bQG : ℝ) * ‖v‖ < 1 := by nlinarith
  exact_mod_cast hstrict
noncomputable def gP5 (v : cZ)
    (hv : ‖v‖ < dsO) :
    Qj (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  mAW (iLd v)
    (aacp v) (aacq v hv)
    (aaco v)
theorem qHw (v : cZ) (hv : ‖v‖ < dsO)
    (x : cZ) :
    gP5 v hv x = x + bpo x • v := rfl
theorem aacr (v : cZ) (hv : ‖v‖ < dsO)
    (x : cZ) (hx : 1 ≤ ‖x‖) : gP5 v hv x = x := by
  rw [qHw, kaO x hx, zero_smul, add_zero]
theorem aacs (v : cZ)
    (hv : ‖v‖ < dsO) (x : cZ) (hx : 3 / 2 ≤ ‖x‖) :
    gP5 v hv x = x :=
  aacr v hv x (by linarith)
variable {A : l5.{u}} (B : ahm A)
noncomputable def gP6 (v : cZ)
    (hv : ‖v‖ < dsO) :
    Qj (𝓡 3) (𝓡 3) A.carrier A.carrier ∞ :=
  fsf (gP5 v hv)
    (aacs v hv) B
theorem aact (v : cZ) (hv : ‖v‖ < dsO)
    (x : A.carrier) :
    gP6 B v hv x = cDO B (gP5 v hv) x := rfl
theorem aacu (v : cZ) (hv : ‖v‖ < dsO)
    (x : cZ) (hx : x ∈ Metric.ball 0 2) :
    gP6 B v hv (B.map x) = B.map (x + bpo x • v) := by
  rw [aact,
    dHw B (gP5 v hv) (Set.mem_image_of_mem B.map hx),
    B.tA hx, qHw]
theorem aacv (v : cZ) (hv : ‖v‖ < dsO)
    (x : cZ) (hx : ‖x‖ ≤ 1 / 2) :
    gP6 B v hv (B.map x) = B.map (x + v) := by
  have apn : x ∈ Metric.ball 0 2 := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  rw [aacu B v hv x apn, qHu x hx, one_smul]
theorem aacw (v : cZ)
    (hv : ‖v‖ < dsO) :
    gP6 B v hv (B.map 0) = B.map v := by
  simpa only [zero_add] using aacv B v hv 0 (by simp)
theorem aacx (v : cZ)
    (hv : ‖v‖ < dsO) {x : A.carrier}
    (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    gP6 B v hv x = x :=
  qHx _ _ B hx
theorem aacy :
    ∃ r : ℝ, 0 < r ∧ ∀ v : cZ, ‖v‖ < r →
      ∃ e : Qj (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
        e (B.map 0) = B.map v ∧
          ∀ x : A.carrier, x ∉ B.map '' Metric.ball 0 2 → e x = x := by
  refine ⟨dsO, aacn, ?_⟩
  intro v hv
  refine ⟨gP6 B v hv, aacw B v hv, ?_⟩
  intro x hx
  apply aacx B v hv
  intro hcompact
  exact hx ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2)))
    hcompact)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
theorem kby (n : ℤ) (x : aVW) :
    mq (bQH phi n x) = mq x :=
  (f5v phi _ _).mpr ⟨n, rfl⟩
theorem aajG {x y : aVW}
    (hxy : mq x = mq y) (hlog : a3p x = a3p y) : x = y := by
  obtain ⟨n, hn⟩ := (f5v phi x y).mp hxy
  have heq := congrArg a3p hn
  rw [dHx] at heq
  have hnzero : n = 0 := Int.cast_eq_zero.mp (by linarith : (n : ℝ) = 0)
  simpa only [hnzero, qHJ] using hn.symm
noncomputable def efR (s : ℝ) (q : aSY phi) :
    aVW :=
  bQH phi (⌊s - a3p (dsV phi q)⌋)
    (dsV phi q)
theorem mCn (s : ℝ) (q : aSY phi) :
    mq (efR phi s q) = q :=
  (kby phi _ _).trans (gQs phi q)
theorem mCm (s : ℝ) (q : aSY phi)
    (hq : bGS phi q = coC s) :
    a3p (efR phi s q) = s := by
  have he : coC (a3p (dsV phi q)) =
      bGS phi q :=
    congrArg (bGS phi) (gQs phi q)
  obtain ⟨n, hn⟩ := (kaj s
    (a3p (dsV phi q))).mp (hq.symm.trans he.symm)
  have hd : s - a3p (dsV phi q) = (n : ℝ) := by
    linarith
  rw [efR, dHx, hd, Int.floor_intCast]
  linarith
theorem qKP {s : ℝ} {q : aSY phi}
    {x : aVW} (hx : mq x = q) (hlog : a3p x = s) :
    efR phi s q = x := by
  have hq : bGS phi q = coC s := by
    have he := congrArg (bGS phi) hx
    rw [iLR, hlog] at he
    exact he.symm
  apply aajG phi ((mCn phi s q).trans hx.symm)
  exact (mCm phi s q hq).trans hlog.symm
theorem aajH {W : Set (aSY phi)}
    (hW : IsOpen W) {s : aSY phi → ℝ}
    (hs : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ s W)
    (p8 : ∀ q ∈ W, bGS phi q = coC (s q)) :
    Qh (𝓡 3) (𝓡 3) ∞ (fun q => efR phi (s q) q) W := by
  intro p hp
  let e := (bBk phi).localInverseAt
    (dsV phi p)
  have he : p ∈ e.source := by
    rw [← gQs phi p]
    exact (bBk phi).apply_self_mem_localInverseAt_source
  let V : Set (aSY phi) := W ∩ e.source
  have hV : IsOpen V := hW.inter e.open_source
  have hpV : p ∈ V := ⟨hp, he⟩
  let d : aSY phi → ℝ := fun q => s q - a3p (e q)
  have hd : ContinuousAt d p :=
    (hs.contMDiffAt (hW.mem_nhds hp)).continuousAt.sub
      (f5c.continuous.continuousAt.comp
        (kbx phi p).continuousAt)
  have hint (q : aSY phi) (hq : q ∈ V) : ∃ n : ℤ, d q = (n : ℝ) := by
    have heq : mq (e q) = q :=
      (bBk phi).apply_localInverseAt_of_mem hq.2
    have mCu : coC (a3p (e q)) =
        bGS phi q := congrArg (bGS phi) heq
    obtain ⟨n, hn⟩ := (kaj (s q) (a3p (e q))).mp
      ((p8 q hq.1).symm.trans mCu.symm)
    exact ⟨n, by dsimp [d]; linarith⟩
  obtain ⟨n, hn⟩ := hint p hpV
  have iJ : d ⁻¹' Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ∈ 𝓝 p :=
    hd (isOpen_Ioo.mem_nhds (by rw [hn]; constructor <;> linarith))
  have nT : (fun q => efR phi (s q) q) =ᶠ[𝓝 p]
      (fun q => bQH phi n (e q)) := by
    filter_upwards [hV.mem_nhds hpV, iJ] with q hq hbound
    obtain ⟨m, hm⟩ := hint q hq
    change (n : ℝ) - 1 / 2 < d q ∧ d q < (n : ℝ) + 1 / 2 at hbound
    rw [hm] at hbound
    have hlo : n - 1 < m := by
      have hh : (n : ℝ) - 1 < (m : ℝ) := by linarith [hbound.1]
      exact_mod_cast hh
    have hhi : m < n + 1 := by
      have hh : (m : ℝ) < (n : ℝ) + 1 := by linarith [hbound.2]
      exact_mod_cast hh
    have hmn : m = n := by omega
    have heq : mq (e q) = q :=
      (bBk phi).apply_localInverseAt_of_mem hq.2
    apply qKP phi ((kby phi n (e q)).trans heq)
    rw [dHx]
    dsimp [d] at hm
    rw [hmn] at hm
    linarith
  exact (((mA1 phi n).contMDiffAt.comp p
    (kbx phi p)).congr_of_eventuallyEq nT).contMDiffWithinAt
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
def mzC {A B : l5.{u}}
    (e : Qb A.carrier B.carrier)
    (he : Qh (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ak4 A B e.source e.target where
  map := e
  inverse := e.symm
  aoi := e.image_source_eq_target
  axZ := e.symm.image_source_eq_target
  tA := fun _ hx => e.left_inv hx
  z7 := fun _ hx => e.right_inv hx
  agA := he
  yF := hi
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
theorem qIm (a : vG) :
    blF a 0 = -a := by
  apply Subtype.ext
  rw [qIP]
  simp [stereoInvFunAux_apply]
theorem aaeX (a : vG)
    (z : Qd ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) (blF a) z).IsInvertible := by
  change ((efG a).mfderivToContinuousLinearEquiv
    (by simp) z).toContinuousLinearMap.IsInvertible
  exact ContinuousLinearMap.isInvertible_equiv
variable {M : Type*} [Qe M]
  [Qp (Qd ℝ (Fin 3)) M] [Qu (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem aaeY (a : vG)
    (D : aO g) {f : Qd ℝ (Fin 3) → M}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f 0)
    (hinv : ∀ᶠ z in 𝓝 0, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible)
    (d7 : ∀ᶠ z in 𝓝 0, ∀ u v : Qd ℝ (Fin 3),
      (eBd a).inner z u v =
        g.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v))
    (u v w z : Qd ℝ (Fin 3)) :
    D.jW (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 u)
      (mfderiv (𝓡 3) (𝓡 3) f 0 v) (mfderiv (𝓡 3) (𝓡 3) f 0 w)
      (mfderiv (𝓡 3) (𝓡 3) f 0 z) =
        inner ℝ v z * inner ℝ u w - inner ℝ u z * inner ℝ v w := by
  let DE := (eBd a).a6k
  rw [← DE.cqU D hf hinv d7,
    aO.jW, aaeZ,
    ka7]
  norm_num [inner_sub_left, real_inner_smul_left]
theorem qIn (a : vG)
    (D : aO g) {f : Qd ℝ (Fin 3) → M}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f 0)
    (hinv : ∀ᶠ z in 𝓝 0, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible)
    (d7 : ∀ᶠ z in 𝓝 0, ∀ u v : Qd ℝ (Fin 3),
      (eBd a).inner z u v =
        g.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v))
    (u v : TangentSpace (𝓡 3) (f 0))
    (hu : g.inner (f 0) u u = 1) (hv : g.inner (f 0) v v = 1)
    (huv : g.inner (f 0) u v = 0) : D.oH (f 0) u v = 1 := by
  obtain ⟨e, he⟩ := hinv.self_of_nhds
  let u₀ := e.symm u
  let v₀ := e.symm v
  have heu : mfderiv (𝓡 3) (𝓡 3) f 0 u₀ = u := by
    rw [← he]
    exact e.apply_symm_apply u
  have hev : mfderiv (𝓡 3) (𝓡 3) f 0 v₀ = v := by
    rw [← he]
    exact e.apply_symm_apply v
  have hm (b c : Qd ℝ (Fin 3)) :
      inner ℝ b c = g.inner (f 0)
        (mfderiv (𝓡 3) (𝓡 3) f 0 b) (mfderiv (𝓡 3) (𝓡 3) f 0 c) := by
    have h := d7.self_of_nhds b c
    norm_num [ka7] at h
    exact h
  have hc := aaeY a D hf hinv d7 u₀ v₀ u₀ v₀
  rw [heu, hev, hm, hm, hm, hm, heu, hev, hu, hv, huv, g.symm (f 0) v u, huv]
    at hc
  rw [aO.oH, hc, hu, hv, huv]
  norm_num
theorem qGn
    (D : aO cwc) :
    aC7 cwc D := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro x u v hu hv huv
  have hcenter : blF (-x) 0 = x := by
    rw [qIm, neg_neg]
  have hi : ∀ᶠ z in 𝓝 (0 : Qd ℝ (Fin 3)),
      (mfderiv (𝓡 3) (𝓡 3) (blF (-x)) z).IsInvertible :=
    Filter.Eventually.of_forall (aaeX (-x))
  have hm : ∀ᶠ z in 𝓝 (0 : Qd ℝ (Fin 3)),
      ∀ b c : Qd ℝ (Fin 3),
        (eBd (-x)).inner z b c =
          cwc.inner (blF (-x) z)
            (mfderiv (𝓡 3) (𝓡 3) (blF (-x)) z b)
            (mfderiv (𝓡 3) (𝓡 3) (blF (-x)) z c) :=
    Filter.Eventually.of_forall (fun _ _ _ => rfl)
  have hc := qIn (-x) D
    ((efG (-x)).contMDiff 0) hi hm
  rw [hcenter] at hc
  exact hc u v hu hv huv
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A B : l5.{u}}
def brF
    (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 A.carrier ∞) : Set A.carrier :=
  c '' (Set.univ ×ˢ ({0} : Set ℝ))
section mBu
variable
  (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 A.carrier ∞)
  {a : ℝ} (ha : 0 < a) (hc : c.source = Set.univ ×ˢ Set.Ioo (-a) a)
include ha hc
theorem iLv :
    Set.univ ×ˢ ({0} : Set ℝ) ⊆ c.source := by
  rintro z ⟨hz, hs⟩
  have hs0 : z.2 = 0 := hs
  rw [hc]
  exact ⟨hz, by simpa only [hs0] using neg_neg_of_pos ha,
    by simpa only [hs0] using ha⟩
theorem qIX : brF c ⊆ c.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact c.map_source (iLv c ha hc hz)
theorem aafc : IsClosed (brF c) := by
  apply IsCompact.isClosed
  exact (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
    (c.contMDiffOn_toFun.continuousOn.mono (iLv c ha hc))
theorem qIY {z : e8} (hz : z ∈ c.source) :
    c z ∈ brF c ↔ z.2 = 0 := by
  constructor
  · rintro ⟨w, hw, hmap⟩
    have heq : w = z := c.toPartialEquiv.injOn
      (iLv c ha hc hw) hz hmap
    have hw0 : w.2 = 0 := hw.2
    simpa only [heq] using hw0
  · intro hz0
    exact ⟨z, ⟨Set.mem_univ _, hz0⟩, rfl⟩
end mBu
variable
  (cA : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 A.carrier ∞)
  (cB : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 B.carrier ∞)
  (E : ak4 A B
    (brF cA)ᶜ (brF cB)ᶜ)
end PoincareMT.M38
end
section
universe u
namespace PoincareMT.b66
variable {G H K : Type u} [Group G] [Group H] [Group K]
def ofRetraction (r : G →* H) (j : H →* G)
    (h : r.comp j = MonoidHom.id H) : b66 G H where
  factor_map := r
  pUp := r.ker
  x8a := rfl
  factor_surjective y := ⟨j y, DFunLike.congr_fun h y⟩
  edd := j
  pUq := by
    intro a b hab
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    exact ha.symm.trans ((congrArg r hab).trans hb)
  l6k := h
def ofMulEquiv (e : G ≃* H) : b66 G H :=
  ofRetraction e.toMonoidHom e.symm.toMonoidHom (by ext x; exact e.apply_symm_apply x)
def trans (D : b66 G H) (E : b66 H K) :
    b66 G K :=
  ofRetraction (E.factor_map.comp D.factor_map)
    (D.edd.comp E.edd) (by
      ext x
      change E.factor_map (D.factor_map (D.edd
        (E.edd x))) = x
      rw [show D.factor_map (D.edd (E.edd x)) =
        E.edd x from
          DFunLike.congr_fun D.l6k (E.edd x)]
      exact DFunLike.congr_fun E.l6k x)
end PoincareMT.b66
end
section
universe u
namespace PoincareMT
theorem z3O
    (F : kW.{u}) (T : ℝ)
    (component : ∀ s : Set.Icc (0 : ℝ) T,
      aAY (F.slice s.1))
    (I : izY F T component) :
    Nonempty (l6n F T component I) := by
  classical
  have j9m (t : ℝ) : t ∈ I.lG ↔
      t ∈ F.lG ∧ t ∈ Set.Icc (0 : ℝ) T := by
    change t ∈ (↑I.lG : Set ℝ) ↔ _
    rw [I.esH]
    rfl
  have regular (a b : Set.Icc (0 : ℝ) T) (hab : a.1 ≤ b.1)
      (hdisjoint : Disjoint F.lG (Set.Ioc a.1 b.1))
      (ha : Subsingleton (dq4 (component a))) :
      Subsingleton (dq4 (component b)) := by
    rcases hab.eq_or_lt with hab | hab
    · have : a = b := Subtype.ext hab
      cases this
      exact ha
    · obtain ⟨e⟩ := I.pUr a b hab hdisjoint
      let := ha
      exact e.symm.toEquiv.subsingleton
  suffices h : ∀ n : ℕ, ∀ s : Set.Icc (0 : ℝ) T,
      (I.lG.filter (· ≤ s.1)).card = n →
        Subsingleton (dq4 (component s)) from
    ⟨⟨fun s => h _ s rfl⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hn
    let E := I.lG.filter (· ≤ s.1)
    by_cases hE : E.Nonempty
    · have heE : E.max' hE ∈ E := E.max'_mem hE
      have frQ := (Finset.mem_filter.mp heE).1
      have hes := (Finset.mem_filter.mp heE).2
      let e : Set.Icc (0 : ℝ) T := ⟨E.max' hE, ((j9m _).mp frQ).2⟩
      have he : e.1 ∈ F.lG := ((j9m _).mp frQ).1
      let hpost : Nonempty (F.slice e.1).carrier :=
        ⟨(component e).inclusion (component e).basepoint⟩
      let := hpost
      let a : Set.Icc (0 : ℝ) T :=
        ⟨(F.event e.1 he).kQ, (F.event e.1 he).ayz,
          (F.event e.1 he).ag9.le.trans e.2.2⟩
      have hae : a.1 < e.1 := (F.event e.1 he).ag9
      have haE : I.lG.filter (· ≤ a.1) ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro t ht
          obtain ⟨ht, hta⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨ht, hta.trans (hae.le.trans hes)⟩
        · intro hEq
          have hmem : e.1 ∈ I.lG.filter (· ≤ a.1) := hEq.symm ▸ heE
          exact (not_le_of_gt hae) (Finset.mem_filter.mp hmem).2
      have hcount : (I.lG.filter (· ≤ a.1)).card < n := by
        rw [← hn]
        exact Finset.card_lt_card haE
      have ha := ih _ hcount a rfl
      obtain ⟨D⟩ := I.pUs e he hpost
      have z3P : Subsingleton (dq4 (component e)) := by
        let := ha
        exact D.jW5
      apply regular e s hes _ z3P
      refine Set.disjoint_left.mpr ?_
      intro t ht hts
      have htE : t ∈ E := Finset.mem_filter.mpr
        ⟨(j9m t).mpr ⟨ht, e.2.1.trans hts.1.le, hts.2.trans s.2.2⟩, hts.2⟩
      exact (not_le_of_gt hts.1) (E.le_max' t htE)
    · apply regular ⟨0, le_rfl, I.l6m⟩ s s.2.1 _ I.jzG
      refine Set.disjoint_left.mpr ?_
      intro t ht hts
      exact hE ⟨t, Finset.mem_filter.mpr
        ⟨(j9m t).mpr ⟨ht, hts.1.le, hts.2.trans s.2.2⟩, hts.2⟩⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure dBp : Prop where
  effects : ∀ {A B : l5.{u}}
      (C : a8b A B),
      Nonempty (fZs.{u} C)
  daK : ∀ (F : kW.{u}) (T : ℝ)
      (component : ∀ s : Set.Icc (0 : ℝ) T,
        aAY (F.slice s.1))
      (I : izY F T component),
      Nonempty (l6n F T component I)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.a66
local notation "ICollar" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {A B C : l5.{u}} (S : a66 A B C)
noncomputable def b7v : Qb e8 C.carrier where
  toFun := S.collar
  invFun := S.bYe
  source := univ ×ˢ Ioo (-1 : ℝ) 1
  target := S.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  map_source' _ hp := mem_image_of_mem _ hp
  map_target' x hx := by
    obtain ⟨p, hp, rfl⟩ := hx
    simpa only [S.cC8 hp] using hp
  left_inv' _ hp := S.cC8 hp
  right_inv' _ hx := S.drP hx
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := S.bMk
  continuousOn_toFun := S.b7j.continuousOn
  continuousOn_invFun := S.b7k.continuousOn
theorem frX {a : ℝ} (ha : a ≤ 1) :
    (univ ×ˢ Ioo (-a) a : Set e8) ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := by
  intro p hp
  exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
noncomputable def frW (a : ℝ) (ha : a ≤ 1) :
    Qb e8 C.carrier where
  toFun := S.collar
  invFun := S.bYe
  source := univ ×ˢ Ioo (-a) a
  target := S.collar '' (univ ×ˢ Ioo (-a) a)
  map_source' _ hp := mem_image_of_mem _ hp
  map_target' x hx := by
    obtain ⟨p, hp, rfl⟩ := hx
    simpa only [S.cC8 (frX ha hp)] using hp
  left_inv' _ hp := S.cC8 (frX ha hp)
  right_inv' _ hx := S.drP (image_mono (frX ha) hx)
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := S.b7v.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) (frX ha)
  continuousOn_toFun := S.b7j.continuousOn.mono (frX ha)
  continuousOn_invFun :=
    S.b7k.continuousOn.mono (image_mono (frX ha))
@[simp] theorem afwL (a : ℝ) (ha : a ≤ 1) :
    (S.frW a ha).source = univ ×ˢ Ioo (-a) a := rfl
@[simp] theorem afwM (a : ℝ) (ha : a ≤ 1) (p : e8) :
    S.frW a ha p = S.collar p := rfl
@[simp] theorem afwN (a : ℝ) (ha : a ≤ 1) (x : C.carrier) :
    (S.frW a ha).symm x = S.bYe x := rfl
theorem z6p (a : ℝ) (ha : a ≤ 1) :
    Qh ICollar (𝓡 3) ∞ (S.frW a ha)
      (S.frW a ha).source :=
  S.b7j.mono (frX ha)
theorem z6q (a : ℝ) (ha : a ≤ 1) :
    Qh (𝓡 3) ICollar ∞ (S.frW a ha).symm
      (S.frW a ha).target :=
  S.b7k.mono (image_mono (frX ha))
end PoincareMT.a66
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M74
local notation "ICollar" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def cLe (s : ℝ) : ℝ := 2 * (Real.sqrt (1 + s ^ 2) + s)
noncomputable def a9h (r : ℝ) : ℝ := r / 4 - r⁻¹
theorem gPA (s : ℝ) : 0 < cLe s := by
  have hs : |s| < Real.sqrt (1 + s ^ 2) := by
    apply (Real.lt_sqrt (abs_nonneg s)).mpr
    rw [sq_abs]
    linarith
  have h := lt_of_le_of_lt (neg_le_abs s) hs
  unfold cLe
  linarith
theorem qEb (s : ℝ) : cLe s * cLe (-s) = 4 := by
  simp only [cLe, neg_sq]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)]
@[simp] theorem z6U : cLe 0 = 2 := by norm_num [cLe]
@[simp] theorem qDy : a9h 2 = 0 := by norm_num [a9h]
@[simp] theorem qEl (s : ℝ) : a9h (cLe s) = s := by
  have hn : cLe s ≠ 0 := (gPA s).ne'
  have hi : (cLe s)⁻¹ = cLe (-s) / 4 := by
    field_simp
    exact (qEb s).symm
  rw [a9h, hi]
  simp only [cLe, neg_sq]
  ring
private theorem z64 : StrictMonoOn a9h (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have hi : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb ha).mpr hab
  unfold a9h
  linarith
@[simp] theorem z65 {r : ℝ} (hr : 0 < r) :
    cLe (a9h r) = r := by
  apply z64.injOn (gPA _) hr
  rw [qEl]
theorem z66 : Qf ℝ ∞ cLe := by
  have hs : Qf ℝ ∞ (fun s : ℝ => Real.sqrt (1 + s ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro s; positivity)
  exact contDiff_const.mul (hs.add contDiff_id)
theorem z67 {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ a9h r :=
  (contDiffAt_id.div_const 4).sub (contDiffAt_id.inv hr)
noncomputable def cDD (p : e8) : cZ :=
  cLe p.2 • p.1.1
noncomputable def dWZ (q0 : aZ) (z : cZ) :
    e8 := (bDK q0 z, a9h ‖z‖)
theorem j9V (p : e8) :
    ‖cDD p‖ = cLe p.2 := by
  rw [cDD, norm_smul, Real.norm_eq_abs, abs_of_pos (gPA p.2),
    mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
theorem qEe (p : e8) : cDD p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [j9V]
  exact gPA p.2
theorem qEf (q0 : aZ) (p : e8) :
    dWZ q0 (cDD p) = p := by
  change (bDK q0 (cLe p.2 • p.1.1),
    a9h ‖cDD p‖) = p
  rw [j9x q0 p.1 (gPA p.2),
    j9V, qEl]
theorem mzb (q0 : aZ) {z : cZ} (hz : z ≠ 0) :
    cDD (dWZ q0 z) = z := by
  change cLe (a9h ‖z‖) • (bDK q0 z).1 = z
  rw [z65 (norm_pos_iff.mpr hz)]
  simp only [bDK, dif_neg hz]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
theorem qDx :
    ContMDiff ICollar (𝓡 3) ∞ cDD := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  exact (z66.contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst)
theorem qDz (q0 : aZ) :
    Qh (𝓡 3) ICollar ∞ (dWZ q0) {0}ᶜ := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  exact (myw q0 hz).prodMk
    ((z67 (norm_ne_zero_iff.mpr hz)).contMDiffAt.comp z
      (contDiffAt_norm ℝ hz).contMDiffAt)
noncomputable def j92 (q0 : aZ) :
    Qb e8 cZ where
  toFun := cDD
  invFun := dWZ q0
  source := univ
  target := {0}ᶜ
  map_source' p _ := qEe p
  map_target' _ _ := mem_univ _
  left_inv' p _ := qEf q0 p
  right_inv' _ hz := mzb q0 hz
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  continuousOn_toFun := qDx.continuous.continuousOn
  continuousOn_invFun := (qDz q0).continuousOn
@[simp] theorem afwO (q0 : aZ) :
    (j92 q0).source = univ := rfl
@[simp] theorem afwP (q0 : aZ) :
    (j92 q0).target = {0}ᶜ := rfl
@[simp] theorem afwQ (q0 : aZ) (p : e8) :
    j92 q0 p = cDD p := rfl
@[simp] theorem afwR (q0 : aZ) (z : cZ) :
    (j92 q0).symm z = dWZ q0 z := rfl
private theorem qEm (q : aZ) {s : ℝ} (hs : 0 < s) :
    ccK (s⁻¹ • q.1) = (2 / (Real.sqrt (1 + s ^ 2) + s)) • q.1 := by
  have hn : ‖s⁻¹ • q.1‖ = s⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
  have hr : Real.sqrt (1 + (s⁻¹) ^ 2) = Real.sqrt (1 + s ^ 2) / s := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [ccK, hn, hr, smul_smul]
  congr 1
  field_simp
theorem z6Q (q : aZ) {s : ℝ} (hs : s < 0) :
    ccK ((-1 / s) • q.1) = cDD (q, s) := by
  have hi : -1 / s = (-s)⁻¹ := by simp [div_eq_mul_inv]
  rw [hi, qEm q (neg_pos.mpr hs)]
  simp only [neg_sq]
  change (2 / (Real.sqrt (1 + s ^ 2) - s)) • q.1 =
    (2 * (Real.sqrt (1 + s ^ 2) + s)) • q.1
  congr 1
  have hd : 0 < Real.sqrt (1 + s ^ 2) - s := by
    linarith [Real.sqrt_nonneg (1 + s ^ 2)]
  apply (div_eq_iff hd.ne').mpr
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)]
theorem z6R (q : aZ) {s : ℝ} (hs : 0 < s) :
    EuclideanGeometry.inversion (0 : cZ) 2
      (ccK ((1 / s) • q.1)) = cDD (q, s) := by
  rw [one_div, qEm q hs, EuclideanGeometry.inversion]
  have hd : 0 < 2 / (Real.sqrt (1 + s ^ 2) + s) := by positivity
  simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos hd, mem_sphere_zero_iff_norm.mp q.2, mul_one,
    smul_smul]
  change ((2 / (2 / (Real.sqrt (1 + s ^ 2) + s))) ^ 2 *
    (2 / (Real.sqrt (1 + s ^ 2) + s))) • q.1 =
      (2 * (Real.sqrt (1 + s ^ 2) + s)) • q.1
  congr 1
  field_simp
end PoincareMT.M74
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M74
variable {Y : l5.{u}}
private noncomputable def iKj (v : aBi)
    (e0 e1 : Qb Y.carrier cZ) (x : Y.carrier) :
    aBi := by
  classical
  exact if x ∈ e0.source then (bbl v).symm (e0 x)
    else (buc v).symm (e1 x)
private noncomputable def iKk (v : aBi)
    (e0 e1 : Qb Y.carrier cZ) (x : aBi) :
    Y.carrier := by
  classical
  exact if x ∈ (bbl v).source then e0.symm (bbl v x)
    else e1.symm (buc v x)
private theorem j9W (v : aBi)
    (e0 e1 : Qb Y.carrier cZ) {x : Y.carrier}
    (hx : x ∈ e0.source) :
    iKj v e0 e1 x = (bbl v).symm (e0 x) := by
  simp only [iKj, if_pos hx]
private theorem j9X (v : aBi)
    (e0 e1 : Qb Y.carrier cZ) {x : aBi}
    (hx : x ∈ (bbl v).source) :
    iKk v e0 e1 x = e0.symm (bbl v x) := by
  simp only [iKk, if_pos hx]
private theorem z6B (v : aBi)
    (e0 e1 : Qb Y.carrier cZ)
    (hover : ∀ x ∈ e0.source, x ∈ e1.source ↔ e0 x ≠ 0)
    (aNA : ∀ x ∈ e0.source, x ∈ e1.source →
      e1 x = EuclideanGeometry.inversion 0 2 (e0 x))
    {x : Y.carrier} (hx : x ∈ e1.source) :
    iKj v e0 e1 x = (buc v).symm (e1 x) := by
  by_cases hx0 : x ∈ e0.source
  · rw [j9W v e0 e1 hx0, aNA x hx0 hx]
    exact (qD3 v ((hover x hx0).mp hx)).symm
  · simp only [iKj, if_neg hx0]
private theorem z6C (v : aBi)
    (e0 e1 : Qb Y.carrier cZ)
    (ht0 : e0.target = univ)
    (hover : ∀ x ∈ e0.source, x ∈ e1.source ↔ e0 x ≠ 0)
    (aNA : ∀ x ∈ e0.source, x ∈ e1.source →
      e1 x = EuclideanGeometry.inversion 0 2 (e0 x))
    {x : aBi} (hx : x ∈ (buc v).source) :
    iKk v e0 e1 x = e1.symm (buc v x) := by
  by_cases hx0 : x ∈ (bbl v).source
  · rw [j9X v e0 e1 hx0]
    have hz : bbl v x ≠ 0 :=
      (qD2 v hx0).mp hx
    have hzt : bbl v x ∈ e0.target := by rw [ht0]; trivial
    have hy0 := e0.map_target hzt
    have hy1 : e0.symm (bbl v x) ∈ e1.source := by
      apply (hover _ hy0).mpr
      rwa [e0.right_inv hzt]
    have heq : e1 (e0.symm (bbl v x)) = buc v x := by
      rw [aNA _ hy0 hy1, e0.right_inv hzt]
      exact (z6k v hx0 hx).symm
    have hleft := e1.left_inv hy1
    rw [heq] at hleft
    exact hleft.symm
  · simp only [iKk, if_neg hx0]
noncomputable def z5u (Y : l5.{u})
    (v : aBi) (e0 e1 : Qb Y.carrier cZ)
    (ht0 : e0.target = univ) (ht1 : e1.target = univ)
    (hcover : e0.source ∪ e1.source = univ)
    (hover : ∀ x ∈ e0.source, x ∈ e1.source ↔ e0 x ≠ 0)
    (aNA : ∀ x ∈ e0.source, x ∈ e1.source →
      e1 x = EuclideanGeometry.inversion 0 2 (e0 x))
    (hs0 : Qh (𝓡 3) (𝓡 3) ∞ e0 e0.source)
    (hs1 : Qh (𝓡 3) (𝓡 3) ∞ e1 e1.source)
    (hi0 : ContMDiff (𝓡 3) (𝓡 3) ∞ e0.symm)
    (hi1 : ContMDiff (𝓡 3) (𝓡 3) ∞ e1.symm) :
    Qj (𝓡 3) (𝓡 3) Y.carrier aBi ∞ := by
  have kJ {x : Y.carrier} (hx : x ∈ e1.source) :=
    z6B v e0 e1 hover aNA hx
  have my8 {x : aBi} (hx : x ∈ (buc v).source) :=
    z6C v e0 e1 ht0 hover aNA hx
  refine {
    toFun := iKj v e0 e1
    invFun := iKk v e0 e1
    left_inv := ?_
    right_inv := ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro x
    by_cases hx0 : x ∈ e0.source
    · have ht : e0 x ∈ (bbl v).target := by simp
      rw [j9W v e0 e1 hx0,
        j9X v e0 e1 ((bbl v).map_target ht),
        (bbl v).right_inv ht, e0.left_inv hx0]
    · have hx1 : x ∈ e1.source := by
        have hc : x ∈ e0.source ∪ e1.source := by rw [hcover]; trivial
        exact hc.resolve_left hx0
      have ht : e1 x ∈ (buc v).target := by simp
      rw [kJ hx1, my8 ((buc v).map_target ht),
        (buc v).right_inv ht, e1.left_inv hx1]
  · intro x
    by_cases hx0 : x ∈ (bbl v).source
    · have ht : bbl v x ∈ e0.target := by rw [ht0]; trivial
      rw [j9X v e0 e1 hx0,
        j9W v e0 e1 (e0.map_target ht),
        e0.right_inv ht, (bbl v).left_inv hx0]
    · have hx1 : x ∈ (buc v).source := by
        have hc : x ∈ (bbl v).source ∪ (buc v).source := by
          rw [qD1]; trivial
        exact hc.resolve_left hx0
      have ht : buc v x ∈ e1.target := by rw [ht1]; trivial
      rw [my8 hx1, kJ (e1.map_target ht),
        e1.right_inv ht, (buc v).left_inv hx1]
  · intro x
    by_cases hx0 : x ∈ e0.source
    · have hlocal := (qDZ v).contMDiffAt.comp x
        (hs0.contMDiffAt (e0.open_source.mem_nhds hx0))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [e0.open_source.mem_nhds hx0] with y hy
      exact j9W v e0 e1 hy
    · have hx1 : x ∈ e1.source := by
        have hc : x ∈ e0.source ∪ e1.source := by rw [hcover]; trivial
        exact hc.resolve_left hx0
      have hlocal := (z6i v).contMDiffAt.comp x
        (hs1.contMDiffAt (e1.open_source.mem_nhds hx1))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [e1.open_source.mem_nhds hx1] with y hy
      exact kJ hy
  · intro x
    by_cases hx0 : x ∈ (bbl v).source
    · have hlocal := hi0.contMDiffAt.comp x
        ((qDY v).contMDiffAt
          ((bbl v).open_source.mem_nhds hx0))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [(bbl v).open_source.mem_nhds hx0] with y hy
      exact j9X v e0 e1 hy
    · have hx1 : x ∈ (buc v).source := by
        have hc : x ∈ (bbl v).source ∪ (buc v).source := by
          rw [qD1]; trivial
        exact hc.resolve_left hx0
      have hlocal := hi1.contMDiffAt.comp x
        ((z6h v).contMDiffAt
          ((buc v).open_source.mem_nhds hx1))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [(buc v).open_source.mem_nhds hx1] with y hy
      exact my8 hy
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a66
variable {A B C : l5.{u}} (S : a66 A B C)
def cUI (U : Set A.carrier) : Set C.carrier :=
  S.ayh ∩ S.bet.inverse ⁻¹' U
def cUJ (V : Set B.carrier) : Set C.carrier :=
  S.aGn ∩ S.bbe.inverse ⁻¹' V
def gPy (U : Set A.carrier) (V : Set B.carrier) : Set C.carrier :=
  S.cUI U ∪ S.cUJ V ∪
    S.collar '' (univ ×ˢ ({0} : Set ℝ))
theorem qDQ (U : Set A.carrier) :
    S.cUI U =
      S.bet.map '' (S.aP1.closedBallᶜ ∩ U) := by
  ext x
  constructor
  · rintro ⟨hx, hU⟩
    refine ⟨S.bet.inverse x, ⟨?_, hU⟩, S.bet.z7 hx⟩
    exact S.bet.axZ.subset (mem_image_of_mem _ hx)
  · rintro ⟨a, ⟨ha, hU⟩, rfl⟩
    refine ⟨S.bet.aoi.subset (mem_image_of_mem _ ha), ?_⟩
    change S.bet.inverse (S.bet.map a) ∈ U
    rw [S.bet.tA ha]
    exact hU
theorem qDR (V : Set B.carrier) :
    S.cUJ V =
      S.bbe.map '' (S.aYi.closedBallᶜ ∩ V) := by
  ext x
  constructor
  · rintro ⟨hx, hV⟩
    refine ⟨S.bbe.inverse x, ⟨?_, hV⟩, S.bbe.z7 hx⟩
    exact S.bbe.axZ.subset (mem_image_of_mem _ hx)
  · rintro ⟨b, ⟨hb, hV⟩, rfl⟩
    refine ⟨S.bbe.aoi.subset (mem_image_of_mem _ hb), ?_⟩
    change S.bbe.inverse (S.bbe.map b) ∈ V
    rw [S.bbe.tA hb]
    exact hV
theorem myV {U : Set A.carrier} (hU : IsOpen U) :
    IsOpen (S.cUI U) :=
  S.bet.yF.continuousOn.isOpen_inter_preimage S.bC6 hU
theorem myW {V : Set B.carrier} (hV : IsOpen V) :
    IsOpen (S.cUJ V) :=
  S.bbe.yF.continuousOn.isOpen_inter_preimage S.bAM hV
theorem myX (U : Set A.carrier) (V : Set B.carrier) :
    (S.gPy U V)ᶜ =
      S.cUI Uᶜ ∪ S.cUJ Vᶜ := by
  ext x
  constructor
  · intro hx
    have bci : x ∈ S.ayh ∪ S.aGn ∪
        S.collar '' (univ ×ˢ ({0} : Set ℝ)) := S.cover.symm ▸ mem_univ x
    rcases bci with (fO | kJ) | agO
    · exact Or.inl ⟨fO, fun hU => hx (Or.inl (Or.inl ⟨fO, hU⟩))⟩
    · exact Or.inr ⟨kJ, fun hV => hx (Or.inl (Or.inr ⟨kJ, hV⟩))⟩
    · exact False.elim (hx (Or.inr agO))
  · rintro (hx | hx) ((hy | hy) | hy)
    · exact hx.2 hy.2
    · exact Set.disjoint_left.mp S.b2H hx.1 hy.1
    · exact Set.disjoint_left.mp S.b2I hy (Or.inl hx.1)
    · exact Set.disjoint_left.mp S.b2H hy.1 hx.1
    · exact hx.2 hy.2
    · exact Set.disjoint_left.mp S.b2I hy (Or.inr hx.1)
theorem z51 {U : Set A.carrier} {V : Set B.carrier}
    (hU : IsClosed U) (hV : IsClosed V) :
    IsClosed (S.gPy U V) := by
  rw [← isOpen_compl_iff, S.myX]
  exact (S.myV hU.isOpen_compl).union
    (S.myW hV.isOpen_compl)
theorem z52 {U : Set A.carrier}
    (hU : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (z : aZ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 0) :
    S.collar (z, s) ∈ S.cUI U := by
  refine ⟨S.j9n z hs, ?_⟩
  change S.bet.inverse (S.collar (z, s)) ∈ U
  rw [S.cKM z s hs]
  have hr : 1 - s ∈ Ioo (1 : ℝ) 2 := by
    constructor <;> linarith [hs.1, hs.2]
  rw [S.bet.tA (S.aP1.dWX z hr)]
  apply hU
  apply mem_image_of_mem
  simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one hr.1), mem_sphere_zero_iff_norm.mp z.property,
    mul_one] using hr.2
theorem z53 {V : Set B.carrier}
    (hV : S.aYi.map '' ball (0 : cZ) 2 ⊆ V)
    (z : aZ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    S.collar (z, s) ∈ S.cUJ V := by
  refine ⟨S.j9o z hs, ?_⟩
  change S.bbe.inverse (S.collar (z, s)) ∈ V
  rw [S.deS z s hs]
  have hr : 1 + s ∈ Ioo (1 : ℝ) 2 := by
    constructor <;> linarith [hs.1, hs.2]
  rw [S.bbe.tA
    (S.aYi.dWX (S.bMX z) hr)]
  apply hV
  apply mem_image_of_mem
  simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one hr.1),
    mem_sphere_zero_iff_norm.mp (S.bMX z).property, mul_one] using hr.2
theorem qDS {U : Set A.carrier} {V : Set B.carrier}
    (hU : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (hV : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    S.dWW (-1) 1 ⊆ S.gPy U V := by
  rintro _ ⟨⟨z, s⟩, hs, rfl⟩
  rcases lt_trichotomy s 0 with h | h | h
  · exact Or.inl (Or.inl (S.z52 hU z ⟨hs.2.1, h⟩))
  · subst s
    exact Or.inr (mem_image_of_mem _ ⟨mem_univ z, mem_singleton 0⟩)
  · exact Or.inl (Or.inr (S.z53 hV z ⟨h, hs.2.2⟩))
theorem z54 {U : Set A.carrier} {V : Set B.carrier}
    (hU : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (hV : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    S.gPy U V =
      S.cUI U ∪ S.cUJ V ∪ S.dWW (-1) 1 := by
  ext x
  constructor
  · rintro ((hx | hx) | ⟨⟨z, s⟩, hs, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · have hs0 : s = 0 := hs.2
      subst s
      exact Or.inr (mem_image_of_mem _ ⟨mem_univ z, by constructor <;> norm_num⟩)
  · rintro ((hx | hx) | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact S.qDS hU hV hx
theorem j9M {U : Set A.carrier} {V : Set B.carrier}
    (hU : IsClopen U) (hV : IsClopen V)
    (fO : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (kJ : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    IsClopen (S.gPy U V) := by
  refine ⟨S.z51 hU.isClosed hV.isClosed, ?_⟩
  rw [S.z54 fO kJ]
  exact ((S.myV hU.isOpen).union
    (S.myW hV.isOpen)).union S.bMk
end PoincareMT.a66
end
section
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M74
theorem bQC.z6s {ι : Type v} [Finite ι]
    (pieces : ι → l5.{u}) {C : l5.{u}}
    (region : ι → Set C.carrier)
    (hopen : ∀ i, IsOpen (region i)) (hclosed : ∀ i, IsClosed (region i))
    (identify : ∀ i, ak4 (pieces i) C Set.univ (region i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hcover : (⋃ i, region i) = Set.univ)
    (aiE : ∀ i,
      Nonempty (Qj (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)) :
    bQC C := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let D : aAF
      (fun j : Fin (Fintype.card ι) => pieces (e j)) C := {
    region := fun j => region (e j)
    aKS := fun j => hopen (e j)
    by2 := fun j => hclosed (e j)
    identify := fun j => identify (e j)
    pairwise_disjoint := fun i j hij =>
      hdisjoint (e i) (e j) (fun h => hij (e.injective h))
    cover := (e.surjective.iUnion_comp region).trans hcover }
  exact bQC.qD4 D (fun j => aiE (e j))
end PoincareMT.M74
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace M74
theorem bQC.z6y
    (hstep : ∀ A C : l5.{u},
      bhQ A C → bQC A → bQC C)
    {A C : l5.{u}}
    (h : Relation.ReflTransGen bhQ A C) (hA : bQC A) :
    bQC C := by
  induction h with
  | refl => exact hA
  | tail _ hnext ih => exact hstep _ _ hnext ih
theorem bQC.z6z
    (hstep : ∀ A C : l5.{u},
      bhQ A C → bQC A → bQC C)
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}} (A : aAG pieces C)
    (aiE : ∀ i,
      Nonempty (Qj (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)) :
    bQC C :=
  bQC.z6y hstep A.operations (bQC.initial A aiE)
theorem z6A
    (hstep : ∀ A C : l5.{u},
      bhQ A C → bQC A → bQC C) :
    j9w.{u} := by
  intro n pieces C I
  refine ⟨⟨?_⟩⟩
  exact bQC.iKi
    (bQC.z6z hstep I.assembly I.iGB) I.iGF
end M74
end PoincareMT
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
variable {A : l5.{u}} (B : ahm A)
  (d : Qj (𝓡 3) (𝓡 3) A.carrier aBi ∞)
noncomputable def brE (p : e8) : cZ :=
  B.aDb d (B.map ((1 + p.2) • p.1.1))
private theorem j9J (q : aZ) {s : ℝ} (hs : -1 < s) :
    ‖(1 + s) • q.1‖ = 1 + s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
    mem_sphere_zero_iff_norm.mp q.2, mul_one]
private theorem gPv {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : (1 + p.2) • p.1.1 ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, j9J p.1 hp.2.1]
  linarith [hp.2.2]
private theorem myJ {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : (1 + p.2) • p.1.1 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [j9J p.1 hp.2.1]
  linarith [hp.2.1]
theorem myK :
    Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (B.brE d)
      (univ ×ˢ Ioo (-1) 1) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hr : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun p : e8 => (1 + p.2) • p.1.1) :=
    (contMDiff_const.add contMDiff_snd).smul
      ((contMDiff_coe_sphere (E := cZ) (n := 2)).comp contMDiff_fst)
  apply (B.qDn d).comp
    (B.agA.comp hr.contMDiffOn (fun _ hp => gPv hp))
  intro p hp
  exact (B.eAV d (gPv hp)).mpr
    (myJ hp)
theorem z5y :
    InjOn (B.brE d) (univ ×ˢ Ioo (-1) 1) := by
  intro p hp q hq hpq
  have hmap := (B.aDb d).injOn
    ((B.eAV d (gPv hp)).mpr (myJ hp))
    ((B.eAV d (gPv hq)).mpr (myJ hq)) hpq
  have hr := B.tA.injOn (gPv hp) (gPv hq) hmap
  have hn := congrArg norm hr
  rw [j9J p.1 hp.2.1, j9J q.1 hq.2.1] at hn
  have hs : p.2 = q.2 := by linarith
  apply Prod.ext _ hs
  apply Subtype.ext
  rw [hs] at hr
  exact (smul_right_injective _ (by linarith [hq.2.1] : (1 : ℝ) + q.2 ≠ 0)) hr
end PoincareMT.ahm
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
variable {A : l5.{u}} (B : ahm A)
theorem z68 : B.closedBallᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := exists_norm_eq cZ (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have apn : x ∈ ball (0 : cZ) 2 := by
    rw [mem_ball_zero_iff, hx]
    norm_num
  refine ⟨B.map x, (B.j9p apn).mpr ?_⟩
  rw [hx]
  norm_num
variable (d : Qj (𝓡 3) (𝓡 3) A.carrier aBi ∞)
theorem z5U :
    IsOpen ((B.aDb d) '' B.closedBallᶜ) :=
  (B.aDb d).isOpen_image_of_subset_source B.efy.isOpen_compl
    (B.gPt d)
theorem z5Y :
    ((B.aDb d) '' B.closedBallᶜ).Nonempty :=
  B.z68.image _
end PoincareMT.ahm
end
section
noncomputable section
open Set
universe u
namespace Poincare.Topology
theorem eya
    {M : Type u} [Qe M] [T2Space M] [CompactSpace M]
    [Qp (Qd Real (Fin 3)) M]
    [SimplyConnectedSpace M] (x0 : M) :
    Nonempty (ayQ M 3 ≃ₗ[Int] Int) := by
  obtain ⟨omega, hgen, hlocal⟩ :=
    eyw x0
  obtain ⟨e⟩ := gO7 x0 3
    (fun K hK => (edE K hK).2) omega hgen hlocal
  exact ⟨(f4h M 3).toLinearEquiv.trans e⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace Poincare.Topology
private def qBC (n : Nat) :
    Qd Real (Fin n) →ₗ[Real] Qd Real (Fin (n + 4)) where
  toFun x := WithLp.toLp 2 (fun i => if h : i.val < n then x ⟨i.val, h⟩ else 0)
  map_add' := by
    intro x y
    ext i
    change (if h : i.val < n then (x + y) ⟨i.val, h⟩ else 0) =
      (if h : i.val < n then x ⟨i.val, h⟩ else 0) +
        (if h : i.val < n then y ⟨i.val, h⟩ else 0)
    split_ifs
    · rfl
    · exact (zero_add 0).symm
  map_smul' := by
    intro r x
    ext i
    change (if h : i.val < n then (r • x) ⟨i.val, h⟩ else 0) =
      r • (if h : i.val < n then x ⟨i.val, h⟩ else 0)
    split_ifs
    · rfl
    · exact (smul_zero r).symm
private theorem z0O (n : Nat) :
    Function.Injective (qBC n) := by
  intro x y hxy
  ext i
  have h := congrArg (fun z : Qd Real (Fin (n + 4)) =>
    z ⟨i.val, by omega⟩) hxy
  change (if h : i.val < n then x ⟨i.val, h⟩ else 0) =
    (if h : i.val < n then y ⟨i.val, h⟩ else 0) at h
  simpa only [dif_pos i.isLt] using h
theorem frJ
    {M : Type u} [Qe M]
    [Qp (Qd Real (Fin 3)) M]
    [Qu (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] :
    ∃ (I : Type) (_ : PartialOrder I) (_ : Fintype I),
      Nonempty ((aJm I).space ≃ₜ M) ∧
        ∀ t ∈ (aJm I).faces, t.card ≤ 4 := by
  obtain ⟨n, f, hs, he, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let L := (qBC n).toContinuousLinearMap
  let e : C(M, Qd Real (Fin (n + 4))) :=
    ⟨L ∘ f, L.continuous.comp hs.continuous⟩
  have hL : Function.Injective L := z0O n
  have hs' : ContMDiff (𝓡 3) (𝓘(Real, Qd Real (Fin (n + 4)))) ∞ e :=
    L.contMDiff.comp hs
  have he' : _root_.Topology.IsClosedEmbedding e :=
    hs'.continuous.isClosedEmbedding (hL.comp he.injective)
  have hi' (p : M) : Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qd Real (Fin (n + 4)))) e p) := by
    change Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qd Real (Fin (n + 4)))) (L ∘ f) p)
    rw [mfderiv_comp _ L.mdifferentiableAt (hs.mdifferentiable (by simp)).mdifferentiableAt,
      L.mfderiv_eq]
    exact hL.comp (hi p)
  exact zYQ (by omega) e hs' he' hi'
end Poincare.Topology
end
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.aeO
universe u
variable {M : Type u} [Qe M]
  [Qp (Qd ℝ (Fin 2)) M] {r : M → ℝ} {p : M}
variable (P : aeO r p)
noncomputable def dK8 (d : Bool × Bool) (t : ℝ) : M :=
  P.aBb (d.2, d.2) (if d.1 then (t, 0) else (0, t))
def bKy (d : Bool × Bool) (ε : ℝ) : Set M := P.dK8 d '' Icc (0 : ℝ) ε
theorem ghB (d : Bool × Bool) : P.dK8 d 0 = p := by
  rw [dK8]
  simp only [ite_self]
  exact P.c8m (d.2, d.2)
theorem kzS (i : Bool × Bool) (ε : ℝ) :
    P.a7B i ε = P.bKy (true, i.1) ε :=
  P.jlV (i := i) (j := (i.1, i.1)) rfl ε
theorem kzT (i : Bool × Bool) (ε : ℝ) :
    P.a7C i ε = P.bKy (false, i.2) ε :=
  P.jlX (i := i) (j := (i.2, i.2)) rfl ε
private theorem ghC (d : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) P.width) :
    (if d.1 then (t, 0) else (0, t)) ∈
      Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width := by
  cases d.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨⟨le_rfl, P.anr.le⟩, ht⟩
  · exact ⟨ht, le_rfl, P.anr.le⟩
theorem adLk (d : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) P.width) : P.dK8 d t ∈ P.carrier := by
  apply P.i8D (d.2, d.2)
  rw [← P.g2v]
  exact mem_image_of_mem _ (P.ghC d ht)
theorem adLl (d : Bool × Bool) :
    InjOn (P.dK8 d) (Icc (0 : ℝ) P.width) := by
  intro s hs t ht heq
  have h := (P.aBb (d.2, d.2)).injOn
    (P.dNZ _ (P.ghC d hs))
    (P.dNZ _ (P.ghC d ht)) heq
  cases hd : d.1
  · simpa only [hd, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and] using h
  · simpa only [hd, ite_true, Prod.mk.injEq, and_true] using h
theorem r2z (d : Bool × Bool) :
    Qs (P.dK8 d) (Icc (0 : ℝ) P.width) := by
  apply (P.aBb (d.2, d.2)).continuousOn.comp
  · cases d.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  · intro t ht
    exact P.dNZ _ (P.ghC d ht)
theorem r2A (d : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) P.width) : P.dK8 d t = p ↔ t = 0 := by
  constructor
  · intro h
    exact P.adLl d ht ⟨le_rfl, P.anr.le⟩
      (h.trans (P.ghB d).symm)
  · rintro rfl
    exact P.ghB d
theorem adLm (d : Bool × Bool) {ε : ℝ} (hε : ε ≤ P.width) :
    P.bKy d ε ⊆ P.carrier := by
  rintro _ ⟨t, ht, rfl⟩
  exact P.adLk d ⟨ht.1, ht.2.trans hε⟩
theorem r2B (d : Bool × Bool) {ε : ℝ} (hε : ε ≤ P.width) :
    P.bKy d ε \ {p} = P.dK8 d '' Ioc (0 : ℝ) ε := by
  ext q
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hne⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
    intro heq
    exact hne (by rw [← heq, P.ghB]; exact mem_singleton _)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, ?_⟩
    intro heq
    exact ht.1.ne' ((P.r2A d ⟨ht.1.le, ht.2.trans hε⟩).mp heq)
theorem adLn (d : Bool × Bool) {ε : ℝ}
    (hε : ε ≤ P.width) : IsPreconnected (P.bKy d ε \ {p}) := by
  rw [P.r2B d hε]
  exact (convex_Ioc (0 : ℝ) ε).isPreconnected.image _
    ((P.r2z d).mono (fun _ ht => ⟨ht.1.le, ht.2.trans hε⟩))
theorem r2C (d : Bool × Bool) {ε : ℝ}
    (hε : 0 < ε) (oT : ε ≤ P.width) : p ∈ closure (P.bKy d ε \ {p}) := by
  rw [P.r2B d oT]
  have hc : P.dK8 d 0 ∈ closure (P.dK8 d '' Ioc (0 : ℝ) ε) := by
    apply ((P.r2z d) 0 ⟨le_rfl, P.anr.le⟩).mono
      (show Ioc (0 : ℝ) ε ⊆ Icc (0 : ℝ) P.width from
        fun _ ht => ⟨ht.1.le, ht.2.trans oT⟩) |>.mem_closure_image
    rw [closure_Ioc hε.ne]
    exact left_mem_Icc.mpr hε.le
  simpa only [P.ghB] using hc
theorem nxc {d e : Bool × Bool} (hde : d ≠ e)
    {ε : ℝ} (oT : ε ≤ P.width) :
    P.bKy d ε ∩ P.bKy e ε ⊆ {p} := by
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hs0 : s = 0
  · simpa only [hs0, P.ghB] using mem_singleton p
  by_cases ht0 : t = 0
  · simpa only [ht0, P.ghB, mem_singleton_iff] using heq.symm
  have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hds := (P.dNZ (d.2, d.2)
    (P.ghC d ⟨hs.1, hs.2.trans oT⟩)).2
  have hes := (P.dNZ (e.2, e.2)
    (P.ghC e ⟨ht.1, ht.2.trans oT⟩)).2
  have aae := P.bxL.injOn hes hds heq
  change aey P.center (e.2, e.2) (if e.1 then (t, 0) else (0, t)) =
    aey P.center (d.2, d.2) (if d.1 then (s, 0) else (0, s)) at aae
  have hfst := congrArg Prod.fst aae
  have hsnd := congrArg Prod.snd aae
  exfalso
  rcases d with ⟨d₁, d₂⟩
  rcases e with ⟨e₁, e₂⟩
  cases d₁ <;> cases d₂ <;> cases e₁ <;> cases e₂ <;>
    simp at hde <;>
    simp [awP] at hfst hsnd <;> linarith
theorem adLo (d : Bool × Bool) {ε : ℝ}
    (oT : ε ≤ P.width) {q : M} (hq : q ∈ P.bKy d ε)
    (hne : q ≠ p) (a8Y : q ∈ P.circles) : P.bKy d ε ⊆ P.circles := by
  obtain ⟨s, hs, rfl⟩ := hq
  have hs0 : s ≠ 0 := fun h => hne (h ▸ P.ghB d)
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) :=
    P.nxa
      ((P.dNZ (d.2, d.2)
        (P.ghC d ⟨ht.1, ht.2.trans oT⟩)).2.2)
  have adLp := (hmem s hs).mp a8Y
  have r2D (z : ℝ × ℝ) : (m8.symm z) 0 = z.1 := rfl
  have adLq (z : ℝ × ℝ) : (m8.symm z) 1 = z.2 := rfl
  rintro _ ⟨t, ht, rfl⟩
  apply (hmem t ht).mpr
  cases P with
  | single x Q =>
    cases hd : d.1 <;> cases he : d.2 <;>
      simp [axes, awP, center, hd, he, r2D] at adLp ⊢ <;>
      contradiction
  | crossing x y hxy Q =>
    cases hd : d.1 <;> cases he : d.2 <;>
      simp [axes, awP, center, r2D, adLq]
end PoincareMT.Topology.Surface.aeO
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
namespace aeO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qp (Qd ℝ (Fin 2)) M] [Qu (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M}
structure aqm (P : aeO r p)
    (x : Bool × Bool → M) where
  scale : ℝ
  iO : 0 < scale
  c8r : scale < P.width
  aC0 : Bool × Bool →
    Qb (ℝ × ℝ) (Qd ℝ (Fin 2))
  coordinates : Bool × Bool → Qb (Qd ℝ (Fin 2)) M
  face : Bool × Bool → auq M
  crE : ∀ i, {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ scale} ⊆
    (aC0 i).source
  fbt : ∀ i, (aC0 i).target ⊆
    (chartAt (Qd ℝ (Fin 2)) (x i)).target
  jlN : ∀ i, Qt ℝ ∞ (aC0 i) (aC0 i).source
  kQ8 : ∀ i, Qt ℝ ∞ (aC0 i).symm (aC0 i).target
  dyp : ∀ i s, s ∈ Icc (0 : ℝ) scale → aC0 i (s, 0) =
    chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (s, 0))
  dyq : ∀ i t, t ∈ Icc (0 : ℝ) scale → aC0 i (0, t) =
    chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, t))
  fbs : ∀ i t, aC0 i ((1 - t) * scale, t * scale) =
    (1 - t) • aC0 i (scale, 0) + t • aC0 i (0, scale)
  a33 : ∀ i z, coordinates i z =
    (chartAt (Qd ℝ (Fin 2)) (x i)).symm (aC0 i (m8 z))
  aVt : ∀ i, convexHull ℝ (range (afS iO)) ⊆
    (coordinates i).source
  eoP : ∀ i, (coordinates i).target ⊆
    (chartAt (Qd ℝ (Fin 2)) (x i)).source
  bLd : ∀ i, Qh (𝓡 2) (𝓡 2) ∞ (coordinates i) (coordinates i).source
  cYR : ∀ i,
    Qh (𝓡 2) (𝓡 2) ∞ (coordinates i).symm (coordinates i).target
  face_map : ∀ i, (face i).map = coordinates i
  adMw : ∀ i, (face i).source = convexHull ℝ (range (afS iO))
  aCZ : ∀ i, (face i).carrier =
    coordinates i '' convexHull ℝ (range (afS iO))
  jlJ : ∀ i, (face i).carrier =
    (chartAt (Qd ℝ (Fin 2)) (x i)).symm ''
      (aC0 i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ scale})
  mWQ : ∀ i, InjOn (face i).map (face i).source
  amf : ∀ i (k : Fin 3), ((face i).boundary k).map = coordinates i ∘
    adz (afS iO (k.succAbove 0))
      (afS iO (k.succAbove 1))
  bH3 : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1)
  ckL : ∀ i t, ((face i).boundary 0).map t =
    (chartAt (Qd ℝ (Fin 2)) (x i)).symm
      ((1 - t) • chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (scale, 0)) +
        t • chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, scale)))
  dkV : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
    ((face i).boundary 1).map t = P.aBb i (0, t * scale)
  c8l : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
    ((face i).boundary 2).map t = P.aBb i (t * scale, 0)
  gpu : ∀ i, ((face i).boundary 0).map '' Icc (0 : ℝ) 1 =
    (chartAt (Qd ℝ (Fin 2)) (x i)).symm '' affineSegment ℝ
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (scale, 0)))
      (chartAt (Qd ℝ (Fin 2)) (x i) (P.aBb i (0, scale)))
  dkX : ∀ i, ((face i).boundary 1).map '' Icc (0 : ℝ) 1 = P.a7C i scale
  c8t : ∀ i, ((face i).boundary 2).map '' Icc (0 : ℝ) 1 = P.a7B i scale
  c1g_sector : ∀ i, (face i).carrier ⊆ P.a3F i
  c1g_sector_sides : ∀ i, (face i).carrier ⊆
    P.ab0 i ∪ (P.a7B i scale ∪ P.a7C i scale)
  neighborhood : Set M
  nxt : IsOpen neighborhood
  nxu : p ∈ neighborhood
  nxv : neighborhood ⊆ ⋃ i, (face i).carrier
theorem adMx (P : aeO r p)
    (x : Bool × Bool → M)
    (lC : ∀ i, P.a3F i ⊆ (chartAt (Qd ℝ (Fin 2)) (x i)).source) :
    ∃ ρ > 0, ∀ ε : ℝ, 0 < ε → ε < ρ → ∃ B : aqm P x, B.scale = ε := by
  classical
  choose δ hδ nxq adJ using fun i => P.adMq i (x i) (lC i)
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hμ : 0 < μ := by simpa [μ] using hδ
  have hμle (i : Bool × Bool) : μ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  refine ⟨μ, hμ, ?_⟩
  intro ε hε hεμ
  have hεδ (i : Bool × Bool) : ε < δ i := hεμ.trans_le (hμle i)
  have nxp : ε < P.width := (hεδ (false, false)).trans_le (nxq (false, false))
  choose F C face bLS daR hF hFI kz3 kz4 nxr
    bvz hsource bXX hC hCI hmap adMA
    o7 adMB hinj fq nxw ahd kJ fO
    adMC adMD adME aus ao6 V hVopen hVp bV6 using
      fun i => adJ i ε hε (hεδ i)
  obtain ⟨U, hUopen, hUp, hUcover⟩ := P.adLu
    (fun i => (face i).carrier) (fun i => ⟨V i, hVopen i, hVp i, bV6 i⟩)
  exact ⟨{
    scale := ε
    iO := hε
    c8r := nxp
    aC0 := F
    coordinates := C
    face := face
    crE := bLS
    fbt := daR
    jlN := hF
    kQ8 := hFI
    dyp := kz3
    dyq := kz4
    fbs := nxr
    a33 := bvz
    aVt := hsource
    eoP := bXX
    bLd := hC
    cYR := hCI
    face_map := hmap
    adMw := adMA
    aCZ := o7
    jlJ := adMB
    mWQ := hinj
    amf := fq
    bH3 := nxw
    ckL := ahd
    dkV := kJ
    c8l := fO
    gpu := adMC
    dkX := fun i => by
      simpa only [singleton_prod, image_image, a7C, Function.comp_def] using adMD i
    c8t := fun i => by
      simpa only [prod_singleton, image_image, a7B, Function.comp_def] using adME i
    c1g_sector := aus
    c1g_sector_sides := fun i => by
      simpa only [image_union, prod_singleton, singleton_prod, image_image, a7B, a7C,
        Function.comp_def] using ao6 i
    neighborhood := U
    nxt := hUopen
    nxu := hUp
    nxv := hUcover }, rfl⟩
namespace aqm
variable {P : aeO r p} {x : Bool × Bool → M}
  (B : aqm P x)
theorem jlU (i : Bool × Bool) : P.a7B i B.scale ⊆ (B.face i).carrier := by
  rw [← B.c8t i]
  exact ((B.face i).aPE 2).trans (B.face i).aoL.frontier_subset
theorem jlW (i : Bool × Bool) : P.a7C i B.scale ⊆ (B.face i).carrier := by
  rw [← B.dkX i]
  exact ((B.face i).aPE 1).trans (B.face i).aoL.frontier_subset
omit [T2Space M] in
theorem d1r (i : Bool × Bool) : (B.face i).carrier ⊆ P.carrier :=
  (B.c1g_sector i).trans (P.i8D i)
omit [T2Space M] in
theorem cGO (i : Bool × Bool) : (B.face i).carrier ⊆
    (chartAt (Qd ℝ (Fin 2)) (x i)).source := by
  rw [B.aCZ i]
  rintro _ ⟨z, hz, rfl⟩
  exact B.eoP i ((B.coordinates i).map_source (B.aVt i hz))
omit [T2Space M] in
theorem hp7 {i j : Bool × Bool} (hij : i.1 = j.1) :
    EqOn ((B.face i).boundary 2).map ((B.face j).boundary 2).map (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [B.c8l i t ht, B.c8l j t ht]
  change P.bxL (aey P.center i (t * B.scale, 0)) =
    P.bxL (aey P.center j (t * B.scale, 0))
  simp only [awP, hij, neg_zero, ite_self]
omit [T2Space M] in
theorem hp9 {i j : Bool × Bool} (hij : i.2 = j.2) :
    EqOn ((B.face i).boundary 1).map ((B.face j).boundary 1).map (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [B.dkV i t ht, B.dkV j t ht]
  change P.bxL (aey P.center i (0, t * B.scale)) =
    P.bxL (aey P.center j (0, t * B.scale))
  simp only [awP, hij, neg_zero, ite_self]
theorem intersections {i j : Bool × Bool} (hij : i ≠ j) :
    (i.1 = j.1 → (B.face i).carrier ∩ (B.face j).carrier = P.a7B i B.scale) ∧
    (i.2 = j.2 → (B.face i).carrier ∩ (B.face j).carrier = P.a7C i B.scale) ∧
    (i.1 ≠ j.1 → i.2 ≠ j.2 → (B.face i).carrier ∩ (B.face j).carrier = {p}) :=
  P.adLt B.iO.le B.c8r.le (fun i => (B.face i).carrier)
    B.c1g_sector B.c1g_sector_sides B.jlU
    B.jlW hij
theorem adMF {i j : Bool × Bool} (hij : i ≠ j) :
    (∃ k : Fin 3, (B.face i).carrier ∩ (B.face j).carrier =
        ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 =
        ((B.face j).boundary k).map '' Icc (0 : ℝ) 1) ∨
      (B.face i).carrier ∩ (B.face j).carrier = {p} := by
  by_cases hfst : i.1 = j.1
  · left
    refine ⟨2, ?_, ?_⟩
    · rw [B.c8t]
      exact (B.intersections hij).1 hfst
    · rw [B.c8t, B.c8t]
      exact P.jlV hfst B.scale
  by_cases hsnd : i.2 = j.2
  · left
    refine ⟨1, ?_, ?_⟩
    · rw [B.dkX]
      exact (B.intersections hij).2.1 hsnd
    · rw [B.dkX, B.dkX]
      exact P.jlX hsnd B.scale
  exact Or.inr ((B.intersections hij).2.2 hfst hsnd)
end aqm
end aeO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped ContDiff Topology Manifold
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qp (Qd ℝ (Fin 2)) M] [Qu (𝓡 2) ∞ M]
noncomputable def cy1
    (C : Qb (Qd ℝ (Fin 2)) M)
    (L : Qd ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) :
    Qb (Qd ℝ (Fin 2)) M :=
  (m8.trans L.symm).toHomeomorph.toOpenPartialHomeomorph.trans C
omit [T2Space M] [Qp (Qd ℝ (Fin 2)) M] [Qu (𝓡 2) ∞ M] in
theorem d4B
    (C : Qb (Qd ℝ (Fin 2)) M)
    (L : Qd ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) (z : Qd ℝ (Fin 2)) :
    cy1 C L z = C (L.symm (m8 z)) := rfl
omit [T2Space M] [Qp (Qd ℝ (Fin 2)) M] [Qu (𝓡 2) ∞ M] in
theorem adOu
    (C : Qb (Qd ℝ (Fin 2)) M)
    (L : Qd ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) :
    (cy1 C L).target = C.target := by
  ext z
  simp [cy1]
omit [T2Space M] [Qu (𝓡 2) ∞ M] in
theorem bH0
    (C : Qb (Qd ℝ (Fin 2)) M)
    (L : Qd ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (hC : Qh (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qh (𝓡 2) (𝓡 2) ∞ C.symm C.target) :
    Qh (𝓡 2) (𝓡 2) ∞ (cy1 C L)
      (cy1 C L).source ∧
    Qh (𝓡 2) (𝓡 2) ∞ (cy1 C L).symm
      (cy1 C L).target := by
  let A := m8.trans L.symm
  constructor
  · exact hC.comp A.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  · exact A.symm.contDiff.contMDiff.comp_contMDiffOn (aHi.mono (fun _ hz => hz.1))
namespace afO
variable (D : afO (M := M))
omit [T2Space M] in
theorem adOv (e : D.ajr)
    (C : Qb (Qd ℝ (Fin 2)) M)
    (aHi : Qh (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {a b : ℝ} (hab : a ≤ b)
    (lC : (D.edge e.1 e.2).map '' Icc a b ⊆ C.target) :
    ∃ (g : ℝ → Qd ℝ (Fin 2)) (l r : ℝ),
      Qf ℝ ∞ g ∧ l < a ∧ b < r ∧
      Ioo l r ⊆ (D.edge e.1 e.2).map ⁻¹' C.target ∧
      EqOn g (C.symm ∘ (D.edge e.1 e.2).map) (Ioo l r) := by
  exact Poincare.Analysis.adOw
    (C.open_target.preimage (D.c8n e).continuous)
    (D.nxH e C aHi) hab
    (fun t ht => lC ⟨t, ht, rfl⟩)
omit [T2Space M] in
theorem adOj (e : D.ajr)
    (C : Qb (Qd ℝ (Fin 2)) M)
    (hC : Qh (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qh (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {a b : ℝ} (hab : a < b) (u7 : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (lC : (D.edge e.1 e.2).map '' Icc a b ⊆ C.target) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      (∀ i, c i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i : Fin n, ∃ (v : Qd ℝ (Fin 2))
        (L : Qd ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
        (G : Qb ℝ ℝ) (h : ℝ → ℝ) (l r : ℝ),
        v ≠ 0 ∧ (∀ z, L z = (inner ℝ v z, inner ℝ (ajJ v) z)) ∧
        l < c i.castSucc ∧ c i.succ < r ∧ G.source = Ioo l r ∧
        G.source ⊆ (D.edge e.1 e.2).map ⁻¹' C.target ∧
        (∀ t ∈ G.source, G t = inner ℝ v (C.symm ((D.edge e.1 e.2).map t))) ∧
        StrictMonoOn G G.source ∧
        Qt ℝ ∞ G G.source ∧ Qt ℝ ∞ G.symm G.target ∧
        Qt ℝ ∞ h G.target ∧
        (∀ t ∈ G.target,
          h t = inner ℝ (ajJ v) (C.symm ((D.edge e.1 e.2).map (G.symm t)))) ∧
        (∀ t ∈ G.source, L (C.symm ((D.edge e.1 e.2).map t)) = (G t, h (G t))) ∧
        G '' Icc (c i.castSucc) (c i.succ) = Icc (G (c i.castSucc)) (G (c i.succ)) ∧
        Icc (G (c i.castSucc)) (G (c i.succ)) ⊆ G.target ∧
        (∀ t ∈ Icc (c i.castSucc) (c i.succ),
          0 < inner ℝ v (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)) ∧
        (fun t => L (C.symm ((D.edge e.1 e.2).map t))) ''
          Icc (c i.castSucc) (c i.succ) =
            (fun t => (t, h t)) '' Icc (G (c i.castSucc)) (G (c i.succ)) ∧
        (fun t => m8.symm (t, h t)) ''
          G.target ⊆ (cy1 C L).source ∧
        (D.edge e.1 e.2).map '' Icc (c i.castSucc) (c i.succ) =
          (fun t => cy1 C L (m8.symm (t, h t))) ''
            Icc (G (c i.castSucc)) (G (c i.succ)) := by
  obtain ⟨g, l₀, r₀, hg, hl₀, hr₀, hdomain, heq⟩ :=
    D.adOv e C aHi hab.le lC
  have hI : Icc a b ⊆ Ioo l₀ r₀ :=
    fun t ht => ⟨hl₀.trans_le ht.1, ht.2.trans_lt hr₀⟩
  have hderiv := heq.deriv isOpen_Ioo
  have l7 (t : ℝ) (ht : t ∈ Icc a b) : deriv g t ≠ 0 := by
    rw [hderiv (hI ht)]
    exact D.r3X e C hC aHi (hdomain (hI ht))
  obtain ⟨n, c, v, hn, hmono, hzero, hlast, hv⟩ :=
    oDw hg hab l7
  have eFA (i : Fin (n + 1)) : c i ∈ Icc a b := by
    rw [← hzero, ← hlast]
    exact ⟨hmono.monotone (Fin.zero_le i), hmono.monotone (Fin.le_last i)⟩
  refine ⟨n, c, hn, hmono, hzero, hlast, fun i => u7 (eFA i), ?_⟩
  intro i
  have aqP : Icc (c i.castSucc) (c i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (eFA i.castSucc).1 (eFA i.succ).2
  have hstep : c i.castSucc < c i.succ := hmono Fin.castSucc_lt_succ
  obtain ⟨l₁, r₁, G₀, L, h, hl₁, hr₁, hsource, hG, hL, iJw,
    c70, adOx, adOy, kLG, r7, a15, _, _⟩ :=
      feU hg hstep.le (hv i).2.2.1
  let G := G₀.restrOpen (Ioo l₀ r₀) isOpen_Ioo
  have caK : G.source = Ioo (max l₁ l₀) (min r₁ r₀) := by
    change G₀.source ∩ Ioo l₀ r₀ = _
    rw [hsource, Ioo_inter_Ioo]
  have hl : max l₁ l₀ < c i.castSucc :=
    max_lt hl₁ (hl₀.trans_le (eFA i.castSucc).1)
  have hr : c i.succ < min r₁ r₀ :=
    lt_min hr₁ ((eFA i.succ).2.trans_lt hr₀)
  have kAj : Icc (c i.castSucc) (c i.succ) ⊆ G.source := by
    rw [caK]
    exact fun t ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
  have aQ4 (t : ℝ) (ht : t ∈ G.source) :
      G t = inner ℝ (v i) (C.symm ((D.edge e.1 e.2).map t)) := by
    change G₀ t = _
    rw [hG, heq ht.2]
    rfl
  have adD (t : ℝ) (ht : t ∈ G.source) :
      L (C.symm ((D.edge e.1 e.2).map t)) = (G t, h (G t)) := by
    change L ((C.symm ∘ (D.edge e.1 e.2).map) t) = _
    rw [← heq ht.2]
    exact r7 t ht.1
  have himage : G '' Icc (c i.castSucc) (c i.succ) =
      Icc (G (c i.castSucc)) (G (c i.succ)) := a15
  have htarget : Icc (G (c i.castSucc)) (G (c i.succ)) ⊆ G.target := by
    rw [← himage]
    rintro _ ⟨t, ht, rfl⟩
    exact G.map_source (kAj ht)
  have jU : (fun t => L (C.symm ((D.edge e.1 e.2).map t))) ''
      Icc (c i.castSucc) (c i.succ) =
        (fun t => (t, h t)) '' Icc (G (c i.castSucc)) (G (c i.succ)) := by
    rw [← himage, image_image]
    exact image_congr (fun t ht => adD t (kAj ht))
  refine ⟨v i, L, G, h, max l₁ l₀, min r₁ r₀, (hv i).1, hL, hl, hr,
    caK, (fun t ht => hdomain ht.2), aQ4, ?_, ?_, ?_, ?_, ?_, adD,
    himage, htarget, ?_, jU, ?_, ?_⟩
  · intro s hs t ht hst
    simpa only [G, OpenPartialHomeomorph.coe_restrOpen, hG] using iJw hs.1 ht.1 hst
  · exact c70.mono (fun _ ht => ht.1)
  · exact adOx.mono (fun _ ht => ht.1)
  · exact kLG.mono (fun _ ht => ht.1)
  · intro t ht
    exact (adOy t).trans
      (congrArg (fun z => inner ℝ (ajJ (v i)) z) (heq (G.map_target ht).2))
  · intro t ht
    rw [← hderiv (hI (aqP ht))]
    exact (hv i).2.2.1 t ht
  · rintro z ⟨t, ht, rfl⟩
    have yQ : L (C.symm ((D.edge e.1 e.2).map (G.symm t))) = (t, h t) := by
      simpa only [G.right_inv ht] using adD (G.symm t) (G.map_target ht)
    refine ⟨mem_univ _, ?_⟩
    change L.symm (m8 (m8.symm (t, h t))) ∈ C.source
    rw [m8.apply_symm_apply, ← yQ, L.symm_apply_apply]
    exact C.map_target (hdomain (G.map_target ht).2)
  · rw [← himage, image_image]
    apply image_congr
    intro t ht
    rw [d4B, m8.apply_symm_apply,
      ← adD t (kAj ht), L.symm_apply_apply]
    exact (C.right_inv (hdomain (kAj ht).2)).symm
end afO
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qp (Qd ℝ (Fin 2)) M] [Qu (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem r3W (a : D.ajr) (t : ℝ) :
    (D.edge a.1 a.2).map t ∈ acU D.centers D.radius := by
  rw [nxb D.centers D.radius
    D.radius_pos D.closedBall_subset_target]
  apply mem_iUnion₂.mpr
  refine ⟨a.1.1, a.1.1.property, D.e63 a t, ?_, (D.kAf a t).symm⟩
  exact fAl _ (D.radius_pos a.1.1 a.1.1.property).le _ _
noncomputable def d1s {p : M}
    (P : aeO D.radius p) (a : D.ajr) (t₀ d t : ℝ) :
    ℝ × ℝ :=
  m8 (P.coordinates.symm ((D.edge a.1 a.2).map (t₀ + d * t))) - P.center
theorem adNN {p : M}
    (P : aeO D.radius p)
    (hlocal : ∀ q ∈ P.carrier,
      q ∈ acU D.centers D.radius ↔ q ∈ P.circles)
    (a : D.ajr) {t₀ d : ℝ} (hd : d ≠ 0)
    (hp : (D.edge a.1 a.2).map t₀ = p) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      Qt ℝ ∞ (D.d1s P a t₀ d) U ∧
      D.d1s P a t₀ d 0 = 0 ∧
      deriv (D.d1s P a t₀ d) 0 ≠ 0 ∧
      ∀ t ∈ U, (D.d1s P a t₀ d t).1 = 0 ∨
        (D.d1s P a t₀ d t).2 = 0 := by
  let η (t : ℝ) := (D.edge a.1 a.2).map (t₀ + d * t)
  have hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ η :=
    (D.c8n a).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
  let U := η ⁻¹' P.bcU
  have hU : IsOpen U := P.ghz.preimage hη.continuous
  have hη0 : η 0 = p := by simpa [η] using hp
  have hU0 : 0 ∈ U := by
    change η 0 ∈ P.bcU
    rw [hη0]
    exact P.eld
  have htarget : MapsTo η U P.coordinates.target :=
    fun _ ht => P.dys (P.dK7 ht)
  have aak : Qt ℝ ∞ (P.coordinates.symm ∘ η) U :=
    (P.ce9.comp hη.contMDiffOn htarget).contDiffOn
  have hsmooth : Qt ℝ ∞ (D.d1s P a t₀ d) U :=
    (m8.contDiff.comp_contDiffOn aak).sub contDiffOn_const
  have hzero : D.d1s P a t₀ d 0 = 0 := by
    change m8 (P.coordinates.symm (η 0)) - P.center = 0
    rw [hη0, P.bfG, m8.apply_symm_apply, sub_self]
  let g := P.coordinates.symm ∘ (D.edge a.1 a.2).map
  have hpC : (D.edge a.1 a.2).map t₀ ∈ P.coordinates.target :=
    hp ▸ P.dys (P.dK7 P.eld)
  have hV : IsOpen ((D.edge a.1 a.2).map ⁻¹' P.coordinates.target) :=
    P.coordinates.open_target.preimage (D.c8n a).continuous
  have hg : HasDerivAt g (deriv g t₀) t₀ :=
    ((D.nxH a P.coordinates P.ce9).contDiffAt
      (hV.mem_nhds hpC)).differentiableAt (by simp) |>.hasDerivAt
  have abf : HasDerivAt (fun t : ℝ => t₀ + d * t) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add t₀
  have hcomp : HasDerivAt (fun t => g (t₀ + d * t)) (d • deriv g t₀) 0 :=
    hg.scomp_of_eq 0 abf (by simp)
  have hder : HasDerivAt (D.d1s P a t₀ d)
      (m8 (d • deriv g t₀)) 0 :=
    (m8.hasFDerivAt.comp_hasDerivAt 0 hcomp).sub_const P.center
  have l7 : deriv (D.d1s P a t₀ d) 0 ≠ 0 := by
    rw [hder.deriv]
    intro hz
    have hdz : d • deriv g t₀ = 0 :=
      m8.injective (hz.trans (map_zero m8).symm)
    exact smul_ne_zero hd (D.r3X a P.coordinates
      P.smooth P.ce9 hpC) hdz
  refine ⟨U, hU, hU0, hsmooth, hzero, l7, ?_⟩
  intro t ht
  have o7 := P.dK7 ht
  have aQm := (P.nxa
    (P.coordinates.map_target (htarget ht))).mp
      (by simpa only [P.coordinates.right_inv (htarget ht)] using
        (hlocal (η t) o7).mp (D.r3W a (t₀ + d * t)))
  have jU : (P.coordinates.symm (η t)) 0 = P.center.1 ∨
      (P.coordinates.symm (η t)) 1 = P.center.2 := by
    cases P with
    | single x Q => exact Or.inl aQm
    | crossing x y hxy Q => exact aQm
  change ((P.coordinates.symm (η t)) 0 - P.center.1 = 0) ∨
    ((P.coordinates.symm (η t)) 1 - P.center.2 = 0)
  simpa only [sub_eq_zero] using jU
end afO
end PoincareMT.Topology.Surface
end
