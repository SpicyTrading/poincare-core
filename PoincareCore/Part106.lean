/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PoincareCore.Part103
import PoincareCore.Part104
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => DecidableEq
local notation:max "Qg" => Continuous
local notation:max "Qh" => IsLocalHomeomorphOn
local notation:max "Qi" => PreAbstractSimplicialComplex
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => AddCircle
local notation:max "Ql" => ContractibleSpace
local notation:max "Qm" => LocallyPathConnectedSpace
local notation:max "Qn" => AbstractSimplicialComplex
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
private theorem rUU {n : ℕ}
    (hdim : Module.finrank ℝ E = 2)
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (H : ℝ → Polygon E (n + 3))
    (cFw : ∀ j, ContDiff ℝ ∞ (fun t => H t j))
    (cNi : ∀ t, aq8 (H t) ∧ H t 0 = A ∧
      H t (Fin.last (n + 2)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
        X A < X (H t j) ∧ X (H t j) < X B)
    (i : Fin (n + 1))
    (t0 r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (aQu : ∀ t, |t - t0| ≤ r →
      H t i.castSucc.succ ∈ segment ℝ
        (H t ((finRotate (n + 3)).symm i.castSucc.succ))
        (H t (finRotate (n + 3) i.castSucc.succ))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ F : ℝ × ℝ → Polygon E (n + 3),
      (∀ v, ContDiff ℝ ∞ (fun z => F z v)) ∧
      (∀ s t, aq8 (F (s, t)) ∧ F (s, t) 0 = A ∧
        F (s, t) (Fin.last (n + 2)) = B ∧
        ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
          X A < X (F (s, t) v) ∧ X (F (s, t) v) < X B) ∧
      (∀ s t, s ≤ 0 → F (s, t) = H t) ∧
      (∀ s t, 1 ≤ s → F (s, t) = F (1, t)) ∧
      (∀ s t, δ ≤ |t - t0| → F (s, t) = H t) ∧
      (∀ t, |t - t0| < ε → ∀ v, F (1, t) v ∈ segment ℝ A B) ∧
      ∀ s t,
        (H t i.castSucc.succ ∈ segment ℝ
            (H t ((finRotate (n + 3)).symm i.castSucc.succ))
            (H t (finRotate (n + 3) i.castSucc.succ)) →
          F (s, t) i.castSucc.succ ∈ segment ℝ
            (F (s, t) ((finRotate (n + 3)).symm i.castSucc.succ))
            (F (s, t) (finRotate (n + 3) i.castSucc.succ))) := by
  classical
  let k : Fin (n + 3) := i.castSucc.succ
  have hk0 : k ≠ 0 := by
    dsimp [k]
    exact Fin.succ_ne_zero _
  have hkl : k ≠ Fin.last (n + 2) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [k, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
    omega
  let d : ℝ := min δ r / 8
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hdδ : 4 * d < δ := by
    have hle : 8 * d ≤ δ := by
      dsimp [d]
      linarith [min_le_left δ r]
    linarith
  have hdr : 4 * d < r := by
    have hle : 8 * d ≤ r := by
      dsimp [d]
      linarith [min_le_right δ r]
    linarith
  let a : ℝ := t0 - 2 * d
  let b : ℝ := t0 + 2 * d
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨θ, djv, b7l, cDc⟩ :=
    i66 (a := a) (b := b) (d := d) hab hd
  let K : Set ℝ := Icc (t0 - d) (t0 + d)
  let U : Set ℝ := Ioo (t0 - 2 * d) (t0 + 2 * d)
  have hKU : K ⊆ U := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hθU (t : ℝ) (ht : t ∈ U) : θ t = t := by
    apply cDc t
    dsimp [a, b]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have nsg (t : ℝ) :
      H (θ t) k ∈ segment ℝ (H (θ t) ((finRotate (n + 3)).symm k))
        (H (θ t) (finRotate (n + 3) k)) := by
    apply aQu
    have hrange := b7l t
    dsimp [a, b] at hrange
    have hbound : |θ t - t0| ≤ 3 * d := by
      rw [abs_le]
      constructor <;> linarith [hrange.1, hrange.2]
    linarith [hbound, hdr]
  have iBP : k.succAbove i.castSucc =
      (finRotate (n + 3)).symm k := by
    have hleft : k.succAbove i.castSucc = i.castSucc.castSucc := by
      dsimp [k]
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      rw [if_pos (by omega)]
      rfl
    rw [hleft]
    apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact finRotate_of_lt i.castSucc.isLt
  have nsi : k.succAbove i.succ = finRotate (n + 3) k := by
    have hright : k.succAbove i.succ = i.succ.succ := by
      dsimp [k]
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      rw [if_neg (by omega)]
      rfl
    rw [hright]
    exact (finRotate_of_lt i.succ.isLt).symm
  let q : ℝ → Polygon E (n + 2) := fun t =>
    bKw (H (θ t)) k
  have kx4 (j : Fin (n + 2)) :
      ContDiff ℝ ∞ (fun t => q t j) := by
    exact (cFw (k.succAbove j)).comp djv
  have g1t (t : ℝ) : aq8 (q t) ∧ q t 0 = A ∧
      q t (Fin.last (n + 1)) = B ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (q t j) ∧ X (q t j) < X B := by
    obtain ⟨hp, hp0, dQp, hpX⟩ := cNi (θ t)
    have j6 := kx6 (H (θ t)) k hk0 hkl
    refine ⟨hp.kx7 k hk0 hkl (nsg t),
      j6.1.trans hp0, j6.2.trans dQp, ?_⟩
    intro j hj0 hjl
    exact hpX _ (Fin.succAbove_ne_zero hk0 hj0) (Fin.succAbove_ne_last hkl hjl)
  obtain ⟨ε, hε, hεδ, Q, fON, adnc, hQzero, i7a, a16, dKT⟩ :=
    adl5 hdim A B X hAB q kx4 g1t t0 hd
  obtain ⟨w, nsf, a94, nsj⟩ :=
    nsb H i cFw (a := a) (b := b) (d := d)
      hab hd (fun t _ => (cNi t).1) (fun t ht => by
        rw [iBP, nsi]
        apply aQu
        have hbound : |t - t0| ≤ 3 * d := by
          dsimp [a, b] at ht
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
        linarith [hbound, hdr])
  have i7b (t : ℝ) (ht : t ∈ U) :
      q t = bKw (H t) k := by
    dsimp [q]
    rw [hθU t ht]
  have aiL (t : ℝ) (ht : t ∈ U) :
      H t k = AffineMap.lineMap (H t (k.succAbove i.castSucc))
        (H t (k.succAbove i.succ)) (w t) := by
    simpa [k] using nsj t ⟨by dsimp [a]; linarith [ht.1], by dsimp [b]; linarith [ht.2]⟩
  obtain ⟨R, i7c, cjI, fTL, adnd, aFu, d5f, bfi, _,
      adne⟩ :=
    kx0 A B X hAB i H Q w
      (K := K) (U := U) isClosed_Icc isOpen_Ioo hKU cFw cNi
      fON adnc nsf a94
      (fun s t hs => (hQzero s t hs).trans (hQzero 0 t le_rfl).symm)
      i7a
      (fun s t ht => by
        have acH : d ≤ |t - t0| := by
          by_contra hn
          have hh := abs_lt.mp (lt_of_not_ge hn)
          exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩
        rw [a16 s t acH, hQzero 0 t le_rfl])
      (fun t ht => (hQzero 0 t le_rfl).trans (i7b t ht)) aiL
  have hflat (t : ℝ) (ht : |t - t0| < ε) :
      ∀ v, R (1, t) v ∈ segment ℝ A B := by
    have hU : t ∈ U := by
      have hh := abs_lt.mp ht
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [i7c 1 t hU]
    obtain ⟨hc, hret, _, _, _⟩ := d1a (Q (1, t)) i (w t)
    intro v
    rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ v with rfl | ⟨v, rfl⟩
    · rw [hc]
      exact (convex_segment (𝕜 := ℝ) A B).lineMap_mem
        (dKT t ht i.castSucc) (dKT t ht i.succ) ⟨(a94 t).1.le, (a94 t).2.le⟩
    · rw [hret]
      exact dKT t ht v
  refine ⟨ε, hε, lt_trans hεδ (by linarith), R, fTL, adnd,
    aFu, d5f, ?_, hflat, ?_⟩
  · intro s t ht
    apply bfi
    intro hm
    have hh : |t - t0| ≤ d := abs_le.mpr
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    linarith
  · intro s t hst
    by_cases ht : t ∈ U
    · exact (adne s t ht).2.2.2.1
    · rw [cjI s t ht]
      exact hst
private theorem adnf {n : ℕ}
    (k l : Fin (n + 3))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 2))
    (hl0 : l ≠ 0) (hll : l ≠ Fin.last (n + 2))
    (hne : l ≠ k)
    (aeH : l ≠ (finRotate (n + 3)).symm k)
    (hnext : l ≠ finRotate (n + 3) k) :
    2 ≤ n ∧ ∃ j' : Fin n,
      k.succAbove j'.castSucc.succ = l ∧
      k.succAbove ((finRotate (n + 2)).symm j'.castSucc.succ) =
        (finRotate (n + 3)).symm l ∧
      k.succAbove (finRotate (n + 2) j'.castSucc.succ) =
        finRotate (n + 3) l := by
  have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
  have eoE : k.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hkl
  have bsA : 0 < l.val := Fin.pos_iff_ne_zero.mpr hl0
  have hllt : l.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hll
  have hkp := coe_finRotate_symm_of_ne_zero hk0
  have hks := coe_finRotate_of_ne_last hkl
  have hnev : l.val ≠ k.val := fun h => hne (Fin.ext h)
  have hpv : l.val ≠ k.val - 1 := by
    intro h
    exact aeH (Fin.ext (h.trans hkp.symm))
  have hsv : l.val ≠ k.val + 1 := by
    intro h
    exact hnext (Fin.ext (h.trans hks.symm))
  have hn : 2 ≤ n := by omega
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
  have hq0 : q ≠ 0 := by
    intro h
    apply hl0
    rw [← hq, h, Fin.succAbove_ne_zero_zero hk0]
  have hql : q ≠ Fin.last (n + 1) := by
    intro h
    apply hll
    rw [← hq, h, Fin.succAbove_ne_last_last hkl]
  have hqpos : 0 < q.val := Fin.pos_iff_ne_zero.mpr hq0
  have rp4 : q.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hql
  let j' : Fin n := ⟨q.val - 1, by omega⟩
  have hjq : j'.castSucc.succ = q := by
    apply Fin.ext
    change q.val - 1 + 1 = q.val
    omega
  have hval (a : Fin (n + 2)) :
      (k.succAbove a).val = if a.val < k.val then a.val else a.val + 1 := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> rfl
  have hqv : (if q.val < k.val then q.val else q.val + 1) = l.val := by
    simpa only [hval] using congrArg Fin.val hq
  refine ⟨hn, j', ?_, ?_, ?_⟩
  · rw [hjq]
    exact hq
  · rw [hjq]
    apply Fin.ext
    rw [hval, coe_finRotate_symm_of_ne_zero hq0, coe_finRotate_symm_of_ne_zero hl0]
    split_ifs at hqv ⊢ <;> omega
  · rw [hjq]
    apply Fin.ext
    rw [hval, coe_finRotate_of_ne_last hql, coe_finRotate_of_ne_last hll]
    split_ifs at hqv ⊢ <;> omega
theorem admu {n : ℕ}
    (hdim : Module.finrank ℝ E = 2)
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (H : ℝ → Polygon E (n + 3))
    (cFw : ∀ v, ContDiff ℝ ∞ (fun t => H t v))
    (cNi : ∀ t, aq8 (H t) ∧ H t 0 = A ∧
      H t (Fin.last (n + 2)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
        X A < X (H t v) ∧ X (H t v) < X B)
    (i j : Fin (n + 1))
    (lV : i.castSucc.succ = j.castSucc.succ ∨
      (j.castSucc.succ ≠ i.castSucc.succ ∧
        j.castSucc.succ ≠ (finRotate (n + 3)).symm i.castSucc.succ ∧
        j.castSucc.succ ≠ finRotate (n + 3) i.castSucc.succ))
    (t0 : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (aQu : ∀ t, |t - t0| ≤ r →
      (H t i.castSucc.succ ∈ segment ℝ
        (H t ((finRotate (n + 3)).symm i.castSucc.succ))
        (H t (finRotate (n + 3) i.castSucc.succ))) ∧
      (H t j.castSucc.succ ∈ segment ℝ
        (H t ((finRotate (n + 3)).symm j.castSucc.succ))
        (H t (finRotate (n + 3) j.castSucc.succ)))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ F : ℝ × ℝ → Polygon E (n + 3),
      (∀ v, ContDiff ℝ ∞ (fun z => F z v)) ∧
      (∀ s t, aq8 (F (s, t)) ∧ F (s, t) 0 = A ∧
        F (s, t) (Fin.last (n + 2)) = B ∧
        ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
          X A < X (F (s, t) v) ∧ X (F (s, t) v) < X B) ∧
      (∀ s t, s ≤ 0 → F (s, t) = H t) ∧
      (∀ s t, 1 ≤ s → F (s, t) = F (1, t)) ∧
      (∀ s t, δ ≤ |t - t0| → F (s, t) = H t) ∧
      (∀ t, |t - t0| < ε → ∀ v, F (1, t) v ∈ segment ℝ A B) ∧
      ∀ s t,
        (H t i.castSucc.succ ∈ segment ℝ
            (H t ((finRotate (n + 3)).symm i.castSucc.succ))
            (H t (finRotate (n + 3) i.castSucc.succ)) →
          F (s, t) i.castSucc.succ ∈ segment ℝ
            (F (s, t) ((finRotate (n + 3)).symm i.castSucc.succ))
            (F (s, t) (finRotate (n + 3) i.castSucc.succ))) ∧
        (H t j.castSucc.succ ∈ segment ℝ
            (H t ((finRotate (n + 3)).symm j.castSucc.succ))
            (H t (finRotate (n + 3) j.castSucc.succ)) →
          F (s, t) j.castSucc.succ ∈ segment ℝ
            (F (s, t) ((finRotate (n + 3)).symm j.castSucc.succ))
            (F (s, t) (finRotate (n + 3) j.castSucc.succ))) := by
  classical
  rcases lV with heq | ⟨hne, aeH, hnext⟩
  · have hij : i = j := by
      apply Fin.ext
      have hh := congrArg Fin.val heq
      simp only [Fin.val_succ, Fin.val_castSucc] at hh
      omega
    subst j
    obtain ⟨ε, hε, hεδ, F, hFs, hFg, hF0, hF1, arE, g1s, eDf⟩ :=
      rUU hdim A B X hAB H cFw cNi i t0 r δ hr hδ
        (fun t ht => (aQu t ht).1)
    exact ⟨ε, hε, hεδ, F, hFs, hFg, hF0, hF1, arE, g1s,
      fun s t => ⟨eDf s t, eDf s t⟩⟩
  · have hk0 : i.castSucc.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero _
    have hl0 : j.castSucc.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero _
    have hkl : i.castSucc.succ ≠ Fin.last (n + 2) := by
      apply Fin.lt_last_iff_ne_last.mp
      change i.val + 1 < n + 2
      omega
    have hll : j.castSucc.succ ≠ Fin.last (n + 2) := by
      apply Fin.lt_last_iff_ne_last.mp
      change j.val + 1 < n + 2
      omega
    obtain ⟨hn, j', hcenter, hpre, gbF⟩ := adnf
      i.castSucc.succ j.castSucc.succ hk0 hkl hl0 hll hne aeH hnext
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    subst n
    let k : Fin (m + 5) := i.castSucc.succ
    let d : ℝ := min δ r / 8
    have hd : 0 < d := div_pos (lt_min hδ hr) (by norm_num)
    have hdδ : 4 * d < δ := by
      have hh : 8 * d ≤ δ := by dsimp [d]; linarith [min_le_left δ r]
      linarith
    have hdr : 4 * d < r := by
      have hh : 8 * d ≤ r := by dsimp [d]; linarith [min_le_right δ r]
      linarith
    let a : ℝ := t0 - 2 * d
    let b : ℝ := t0 + 2 * d
    have hab : a ≤ b := by dsimp [a, b]; linarith
    obtain ⟨θ, hθs, b7l, cDc⟩ :=
      i66 (a := a) (b := b) hab hd
    have ko (t : ℝ) (ht : t ∈ Icc (a - d) (b + d)) : |t - t0| ≤ r := by
      dsimp [a, b] at ht
      have hh : |t - t0| ≤ 3 * d :=
        abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    let q : ℝ → Polygon E (m + 4) := fun t => bKw (H (θ t)) k
    have hqs (v : Fin (m + 4)) : ContDiff ℝ ∞ (fun t => q t v) :=
      (cFw (k.succAbove v)).comp hθs
    have hqg (t : ℝ) : aq8 (q t) ∧ q t 0 = A ∧
        q t (Fin.last (m + 3)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (m + 3) →
          X A < X (q t v) ∧ X (q t v) < X B := by
      obtain ⟨hp, hp0, hpl, hpX⟩ := cNi (θ t)
      have he := kx6 (H (θ t)) k hk0 hkl
      exact ⟨hp.kx7 k hk0 hkl
          (aQu _ (ko _ (b7l t))).1,
        he.1.trans hp0, he.2.trans hpl, fun v hv0 hvl =>
          hpX _ (Fin.succAbove_ne_zero hk0 hv0) (Fin.succAbove_ne_last hkl hvl)⟩
    have rUV (t : ℝ) : q t j'.castSucc.succ ∈ segment ℝ
        (q t ((finRotate (m + 4)).symm j'.castSucc.succ))
        (q t (finRotate (m + 4) j'.castSucc.succ)) := by
      change H (θ t) (i.castSucc.succ.succAbove j'.castSucc.succ) ∈ segment ℝ
        (H (θ t) (i.castSucc.succ.succAbove ((finRotate (m + 4)).symm j'.castSucc.succ)))
        (H (θ t) (i.castSucc.succ.succAbove (finRotate (m + 4) j'.castSucc.succ)))
      rw [hcenter, hpre, gbF]
      exact (aQu _ (ko _ (b7l t))).2
    obtain ⟨ε, hε, hεd, Q, hQs, hQg, hQ0, hQ1, a16, dKT, adng⟩ :=
      rUU hdim A B X hAB q hqs hqg j' t0 d d hd hd
        (fun t _ => rUV t)
    have hleft : k.succAbove i.castSucc = (finRotate (m + 5)).symm k := by
      apply Fin.ext
      rw [coe_finRotate_symm_of_ne_zero hk0]
      simp only [k, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ] <;> omega
    have hright : k.succAbove i.succ = finRotate (m + 5) k := by
      apply Fin.ext
      rw [coe_finRotate_of_ne_last hkl]
      simp only [k, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all only [Fin.val_castSucc, Fin.val_succ]
      omega
    obtain ⟨w, hws, hw, aMW⟩ := nsb H i cFw
      hab hd (fun t _ => (cNi t).1) (fun t ht => by
        rw [hleft, hright]
        exact (aQu t (ko t ht)).1)
    let K : Set ℝ := Icc (t0 - d) (t0 + d)
    let U : Set ℝ := Ioo a b
    have hKU : K ⊆ U := by
      intro t ht
      dsimp [U, a, b]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have iyz (s t : ℝ) (ht : t ∉ K) : Q (s, t) = Q (0, t) := by
      have acH : d ≤ |t - t0| := by
        by_contra hn
        have hh := abs_lt.mp (lt_of_not_ge hn)
        exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [a16 s t acH, hQ0 0 t le_rfl]
    have i7b (t : ℝ) (ht : t ∈ U) :
        q t = bKw (H t) i.castSucc.succ := by
      dsimp only [q]
      rw [cDc t ⟨ht.1.le, ht.2.le⟩]
    obtain ⟨F, aL7, ayo, hFs, hFg, hF0, hF1, arE, _, b0K⟩ :=
      kx0 A B X hAB i H Q w
        (K := K) (U := U) isClosed_Icc isOpen_Ioo hKU cFw cNi hQs hQg hws hw
        (fun s t hs => (hQ0 s t hs).trans (hQ0 0 t le_rfl).symm) hQ1 iyz
        (fun t ht => (hQ0 0 t le_rfl).trans (i7b t ht))
        (fun t ht => aMW t ⟨ht.1.le, ht.2.le⟩)
    refine ⟨ε, hε, by linarith, F, hFs, hFg, hF0, hF1, ?_, ?_, ?_⟩
    · intro s t ht
      apply arE
      intro hm
      have hh : |t - t0| ≤ d := abs_le.mpr
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      linarith
    · intro t ht
      have hU : t ∈ U := by
        have hh := abs_lt.mp ht
        dsimp [U, a, b]
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [aL7 1 t hU]
      obtain ⟨hc, hret, _, _, _⟩ := d1a (Q (1, t)) i (w t)
      intro v
      rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ v with rfl | ⟨v, rfl⟩
      · rw [hc]
        exact (convex_segment (𝕜 := ℝ) A B).lineMap_mem
          (dKT t ht i.castSucc) (dKT t ht i.succ) ⟨(hw t).1.le, (hw t).2.le⟩
      · rw [hret]
        exact dKT t ht v
    · intro s t
      by_cases ht : t ∈ U
      · obtain ⟨_, _, hret, adnh, _⟩ := b0K s t ht
        refine ⟨fun _ => adnh, fun _ => ?_⟩
        rw [← hpre, ← gbF, ← hcenter, hret, hret, hret]
        exact adng s t (rUV t)
      · rw [ayo s t ht]
        exact ⟨fun h => h, fun h => h⟩
end PoincareMT.M25.abJ
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open Classical in
theorem abtY
    {E V X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qb ℝ V]
    [FiniteDimensional ℝ V] [Qd X]
    (e : ι → Qc X V)
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    {C L W : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    (H : C ≃ₜ K.space) (g : E → C) (hgc : Qj g K.space)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (hN : N.space = F '' (C \ interior L))
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : Qc X V,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V) ∧
        G.source ⊆ interior C ∩ W)
    (x : K.space) (hxL : (g x : X) ∉ L) (hpos : 0 < f x)
    (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    let R := (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z})
    ∃ (b : V →ᴬ[ℝ] ℝ) (w : V) (P : Qc X V),
      b.contLinear w = 1 ∧ (g x : X) ∈ P.source ∧ b (P (g x)) = 0 ∧
      P.source ⊆ (interior C ∩ W) ∩ Lᶜ ∧
      (∀ i, (e i).symm.trans P ∈ jz V) ∧
      (∀ y ∈ P.source, y ∈ R ↔ 0 ≤ b (P y)) ∧
      (∀ y ∈ P.source, y ∈ L ∪ R ↔ 0 ≤ b (P y)) ∧
      (∀ y ∈ P.source, y ∈ frontier R ↔ f (F y) = f x) ∧
      ∀ y ∈ P.source, y ∈ frontier (L ∪ R) ↔ f (F y) = f x := by
  classical
  let R := (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z})
  have hsupport : ∀ p ∈ K.vertices, p ∈ A →
      MapsTo (fun z => (g z : X)) (K.jZ p).space (interior C ∩ W) := by
    intro p hpK hpA
    obtain ⟨G, hsource, _, _, lU⟩ := ac6 p hpK hpA
    exact fun z hz => lU (hsource hz)
  obtain ⟨_, _, hR, _⟩ := m0C K N hK hNK hL hLC
    H g hgc hg F hHF hN A hf hzero hsupport hpos
  obtain ⟨b, w, Q, hbw, hxQ, hbQ, hsource, _, hQ, ju⟩ :=
    abyF e K hK H g hg F hHF A hf hzero
      ac6 x hpos.ne' hreg
  let P := Q.restrOpen Lᶜ hL.isOpen_compl
  have cK9 : ∀ y ∈ P.source, y ∈ R ↔ 0 ≤ b (P y) := by
    intro y hy
    change y ∈ (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z}) ↔ _
    rw [hR]
    change (y ∈ C \ interior L ∧ f x ≤ f (F y)) ↔ 0 ≤ b (Q y)
    rw [ju y hy.1, sub_nonneg]
    exact and_iff_right ⟨interior_subset (hsource hy.1).1,
      fun hyL => hy.2 (interior_subset hyL)⟩
  have dtT : ∀ y ∈ P.source, y ∈ L ∪ R ↔ 0 ≤ b (P y) := by
    intro y hy
    rw [mem_union]
    exact (or_iff_right hy.2).trans (cK9 y hy)
  have hbne : b.toAffineMap.linear ≠ 0 := by
    intro heq
    have hval : b.toAffineMap.linear w = 1 := hbw
    rw [heq] at hval
    norm_num at hval
  have bpA := P.aN7 b hbne cK9
  have cLr := P.aN7 b hbne dtT
  refine ⟨b, w, P, hbw, ⟨hxQ, hxL⟩, hbQ,
    (fun y hy => ⟨hsource hy.1, hy.2⟩), ?_, cK9, dtT, ?_, ?_⟩
  · intro i
    exact (e i).blG Q (hQ i) hL.isOpen_compl
  · intro y hy
    change y ∈ frontier R ↔ f (F y) = f x
    rw [← bpA.apply_mem_iff hy]
    change b (Q y) = 0 ↔ f (F y) = f x
    rw [ju y hy.1, sub_eq_zero]
  · intro y hy
    change y ∈ frontier (L ∪ R) ↔ f (F y) = f x
    rw [← cLr.apply_mem_iff hy]
    change b (Q y) = 0 ↔ f (F y) = f x
    rw [ju y hy.1, sub_eq_zero]
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open Classical in
theorem abvy
    {E V X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qb ℝ V]
    [FiniteDimensional ℝ V] [Qd X]
    (e : ι → Qc X V)
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D ≤ K)
    {C L W : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (hD : D.space = F '' frontier L)
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : Qc X V,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (psi : V →ᴬ[ℝ] ℝ) (u : V),
          psi.contLinear u = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ psi (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ psi (G y) = 0))
    (x : K.space) (hxD : (x : E) ∈ D.space) (hx : f x ≠ 0)
    (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    ∃ (a b : V →ᴬ[ℝ] ℝ) (u w : V) (Q : Qc X V),
      a.contLinear u = 1 ∧ b.contLinear w = 1 ∧ a.contLinear w = 0 ∧
      (g x : X) ∈ Q.source ∧ a (Q (g x)) = 0 ∧ b (Q (g x)) = 0 ∧
      Q.source ⊆ interior C ∩ W ∧
      (∀ i, (e i).symm.trans Q ∈ jz V) ∧
      (∀ y ∈ Q.source, b (Q y) = f (F y) - f x) ∧
      (∀ y ∈ Q.source, y ∈ L ↔ 0 ≤ a (Q y)) ∧
      ∀ y ∈ Q.source, y ∈ frontier L ↔ a (Q y) = 0 := by
  classical
  have hgF (y : X) (hy : y ∈ C) : (g (F y) : X) = y := by
    have h := hg (H ⟨y, hy⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  have hDg : MapsTo (fun z => (g z : X)) D.space (frontier L) := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hD.subset hz
    change (g z : X) ∈ frontier L
    rw [← hyz, hgF y (hLC (hL.frontier_subset hy))]
    exact hy
  obtain ⟨p, hpK, hpA, O, hO, xQ, hOT⟩ :=
    K.m1S hK hf A hzero x hx
  obtain ⟨G, hsource, jU, lV, lU, wD⟩ := ac6 p hpK hpA
  let T := K.jZ p
  have hTK : T ≤ K := fun _ hs => hs.1
  have hxT : (x : E) ∈ T.space := hOT (mem_image_of_mem Subtype.val xQ)
  rcases wD with hout | ⟨psi, u, hu, kF, cW⟩
  · exact False.elim ((hout (hsource hxT)) (hL.frontier_subset (hDg hxD)))
  let B := T ⊓ D
  have hBT : B ≤ T := inf_le_left
  have hBD : B ≤ D := inf_le_right
  have hxB : (x : E) ∈ B.space := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxT
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxD
    have hxu : (x : E) ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using
        K.inter_subset_convexHull (hTK hs) (hDK ht) ⟨hxs, hxt⟩
    have hne : (s ∩ t).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨(x : E), hxu⟩)
    exact mem_space_iff.mpr ⟨s ∩ t,
      ⟨T.down_closed hs Finset.inter_subset_left hne,
        D.down_closed ht Finset.inter_subset_right hne⟩, hxu⟩
  have gby : psi (G (g x)) = 0 := (cW _ (hsource hxT)).mp (hDg hxD)
  have aad : ∀ z ∈ B.space, psi (G (g z)) = psi (G (g x)) := by
    intro z hz
    rw [gby]
    exact (cW _ (hsource (zV hBT hz))).mp
      (hDg (zV hBD hz))
  have hfT : T.n9 f := fun s hs => hf s (hTK hs)
  have iJ3 : ∀ v ∈ T.vertices, f v ≠ f x := fun v hv => hreg v (hTK hv)
  obtain ⟨b, w, Q, hbw, cpe, hxQ, _, hbQ, hQG, _, akn,
    ju, bs7, _⟩ :=
    K.rfA e hK H g hg F hHF T B hTK hBT
      x hxB hO xQ hOT G hsource (fun y hy => (lU hy).1)
      jU lV hfT iJ3 psi aad
  refine ⟨psi, b, u, w, Q, hu, hbw, cpe, hxQ, ?_, hbQ,
    (fun y hy => lU (hQG hy).1), akn, ju, ?_, ?_⟩
  · rw [bs7 _ hxQ]
    exact gby
  · intro y hy
    rw [bs7 y hy]
    exact kF y (hQG hy).1
  · intro y hy
    rw [bs7 y hy]
    exact cW y (hQG hy).1
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {Y : Type*} [Qd Y] [T2Space Y]
  [LocallyConnectedSpace Y] [PreconnectedSpace Y]
theorem bKn.abt0
    (j6 : bKn Y) {K : Set Y}
    (hK : Qe K) (hconn : IsConnected K) :
    ∃ x ∈ Kᶜ,
      let U := connectedComponentIn Kᶜ x
      IsOpen U ∧ IsConnected U ∧ K ⊆ Uᶜ ∧ Qe Uᶜ ∧ IsConnected Uᶜ ∧
        frontier U ⊆ frontier K ∧ ¬ Qe (closure U) ∧
        ∀ y ∈ Kᶜ, connectedComponentIn Kᶜ y ≠ U →
          Qe (closure (connectedComponentIn Kᶜ y)) := by
  obtain ⟨D, hD, hKD, htail, _⟩ := j6 K hK
  obtain ⟨x, hxD⟩ := htail.nonempty
  have hxK : x ∈ Kᶜ := fun hx => hxD (interior_subset (hKD hx))
  let U := connectedComponentIn Kᶜ x
  have hopen : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have eDX : Dᶜ ⊆ U := htail.isPreconnected.subset_connectedComponentIn hxD
    (fun _ hy hk => hy (interior_subset (hKD hk)))
  have czN : Qe Uᶜ := hD.of_isClosed_subset hopen.isClosed_compl
    (fun y hy => by
      by_contra hyD
      exact hy (eDX hyD))
  have hKU : K ⊆ Uᶜ := fun _ hy hU => connectedComponentIn_subset Kᶜ x hU hy
  refine ⟨x, hxK, hopen, isConnected_connectedComponentIn_iff.mpr hxK,
    hKU, czN, hK.isClosed.abt1 hconn x,
    hK.isClosed.abt2 x, ?_, ?_⟩
  · intro hcl
    apply j6.fjR
    have heq : Uᶜ ∪ closure U = univ := by
      apply eq_univ_of_forall
      intro y
      by_cases hy : y ∈ U
      · exact Or.inr (subset_closure hy)
      · exact Or.inl hy
    exact heq ▸ czN.union hcl
  · intro y _ hne
    have hsub : connectedComponentIn Kᶜ y ⊆ Uᶜ := by
      intro z hzY hzU
      exact hne ((connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzU).symm)
    exact czN.of_isClosed_subset isClosed_closure
      (closure_minimal hsub hopen.isClosed_compl)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abtQ
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {R K L S : Set X}
    (hR : j3 e R) (hK : j3 e K)
    (hL : IsClosed L) (hLR : L ⊆ R) (hS : S ⊆ interior R)
    (hSK : S ⊆ frontier K)
    (aHb : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' L))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' L) =
      (Subtype.val : R → X) ⁻¹' S)
    (hlocal : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ L ↔ y ∈ K) :
    j3 e L ∧ frontier L = frontier R ∪ S := by
  have cW := Set.abtR
    hR.closed hL hLR hS aHb hrel
  refine ⟨⟨hR.cover, hR.compatible, hL, ?_⟩, cW⟩
  intro x hx
  rw [cW] at hx
  rcases hx with hxR | hxS
  · have hxmem : x ∈ R := hR.closed.frontier_subset hxR
    obtain ⟨U, hU, hxU, hUL⟩ := Set.abtS
      (Subset.rfl : L ⊆ L) hLR (⟨x, hxmem⟩ : R) (aHb hxR)
    obtain ⟨ell, v, B, hv, hxB, hzero, hBe, kF⟩ := hR.halfspace x hxR
    refine ⟨ell, v, B.restrOpen U hU, hv, ⟨hxB, hxU⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG B (hBe i) hU
    · intro y hy
      exact (hUL y hy.2).trans (kF y hy.1)
  · obtain ⟨U, hU, hxU, hUL⟩ := hlocal x hxS
    obtain ⟨ell, v, B, hv, hxB, hzero, hBe, kF⟩ := hK.halfspace x (hSK hxS)
    refine ⟨ell, v, B.restrOpen U hU, hv, ⟨hxB, hxU⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG B (hBe i) hU
    · intro y hy
      exact (hUL y hy.2).trans (kF y hy.1)
end PoincareMT.aY
end
section
open Set Geometry
namespace ContinuousLinearMap
theorem qTW
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ ell : E →L[ℝ] ℝ, ell u < 0 ∧ ell v = 1 := by
  obtain ⟨psi, aad⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let P : Submodule ℝ E := Submodule.span ℝ {v}
  have hvP : v ∈ P := Submodule.mem_span_singleton_self v
  by_cases huP : u ∈ P
  · obtain ⟨t, htu⟩ := Submodule.mem_span_singleton.mp huP
    have ht0 : t ≠ 0 := by
      intro ht
      exact hu (by simpa only [ht, zero_smul] using htu.symm)
    have ht : t < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun ht => hne t ht htu.symm)) ht0
    refine ⟨psi.toContinuousLinearMap, ?_, aad⟩
    change psi u < 0
    rw [← htu, map_smul, aad, smul_eq_mul, mul_one]
    exact ht
  · obtain ⟨phi, jw, kML⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem huP inferInstance
    have abuH : phi v = 0 := by
      have hm : phi v ∈ P.map phi := ⟨v, hvP, rfl⟩
      rw [kML] at hm
      exact hm
    let eta : E →ₗ[ℝ] ℝ := (phi u)⁻¹ • phi
    have abuI : eta u = 1 := by
      simp only [eta, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ jw]
    have abuJ : eta v = 0 := by
      simp only [eta, LinearMap.smul_apply, abuH, smul_zero]
    let ell : E →ₗ[ℝ] ℝ := psi - (psi u + 1) • eta
    refine ⟨ell.toContinuousLinearMap, ?_, ?_⟩
    · change ell u < 0
      simp only [ell, LinearMap.sub_apply, LinearMap.smul_apply, abuI,
        smul_eq_mul, mul_one]
      linarith
    · change ell v = 1
      simp only [ell, LinearMap.sub_apply, LinearMap.smul_apply, abuJ,
        smul_zero, sub_zero, aad]
theorem q8R
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (ell : E →L[ℝ] ℝ) (w : E), ell u < 0 ∧ ell v = 1 ∧ ell w = 1 ∧
      ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ jz E ∧
        H 0 = 0 ∧ (∀ x, ell (H x) = ell x) ∧
        (∀ t : ℝ, 0 ≤ t → H (t • u) = (t * ell u) • w) ∧
        ∀ t : ℝ, 0 ≤ t → H (t • v) = t • w := by
  obtain ⟨ell, dtG, b5D⟩ := qTW hu hv hne
  obtain ⟨w, hw, H, hPL, hzero, ju, abH, mo⟩ :=
    ell.mQo u v dtG (by rw [b5D]; exact zero_lt_one)
  refine ⟨ell, w, dtG, b5D, hw, H, hPL, hzero, ju, abH, ?_⟩
  intro t ht
  simpa only [b5D, mul_one] using mo t ht
end ContinuousLinearMap
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
  {e : ι → Qc X V3} {P L : Set X}
theorem j3.gQF (hP : j3 e P)
    (hLP : L ⊆ P) (hL : IsClosed L)
    (hopen : IsOpen ((Subtype.val : P → X) ⁻¹' L)) : j3 e L := by
  obtain ⟨U, hU, hLU⟩ := Set.b2Z hLP hopen
  have cW := Set.b20 hP.closed hL hU hLU
  refine ⟨hP.cover, hP.compatible, hL, ?_⟩
  intro x hx
  rw [cW] at hx
  have hxLU : x ∈ P ∩ U := by
    rw [← hLU]
    exact hx.1
  obtain ⟨ell, v, B, hv, hxB, hzero, hBe, kF⟩ := hP.halfspace x hx.2
  let H := B.restrOpen U hU
  refine ⟨ell, v, H, hv, ⟨hxB, hxLU.2⟩, hzero, ?_, ?_⟩
  · intro i
    exact (e i).blG B (hBe i) hU
  · intro y hy
    change y ∈ L ↔ 0 ≤ ell (B y)
    rw [hLU]
    exact ⟨fun h => (kF y hy.1).mp h.1,
      fun h => ⟨(kF y hy.1).mpr h, hy.2⟩⟩
theorem j3.connectedComponentIn [T2Space X] (hP : j3 e P)
    (hPc : Qe P) {x : X} (hxP : x ∈ P) :
    j3 e (connectedComponentIn P x) := by
  let : Qm P := hP.locallyPathConnectedSpace
  exact hP.gQF (connectedComponentIn_subset P x)
    (Set.bnk hPc hxP).isClosed
    (Set.bNc hxP)
end PoincareMT.aY
end
section
open Set
namespace Geometry
theorem e5.abBi
    {E V X ι κ μ : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qb ℝ V]
    [FiniteDimensional ℝ V] [Qd X] [Finite κ] [Finite μ]
    {e : ι → Qc X V} {f : E → X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    (B : κ → Qc X V)
    (lV : ∀ j i, (e i).symm.trans (B j) ∈ jz V)
    (hsource : ∀ i, MapsTo f (J i).space (B i).source)
    (P : μ → SimplicialComplex ℝ E) (hP : ∀ j, (P j).faces.Finite)
    (hPK : ∀ j, (P j).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E)
      (Q : μ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
        (L i).n9 (B i ∘ f)) ∧
      ∀ j, Q j ≤ R ∧ (Q j).space = (P j).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (Q j).vertices) → s ∈ (Q j).faces := by
  have aae (i : κ) : fF (B i ∘ f) (J i).space :=
    hf.gVk (B i) (lV i) (J i) (hJ i)
      (hJK i) (hsource i)
  exact K.abBj hK J hJ hJK
    (fun i => B i ∘ f) aae P hP hPK
end Geometry
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
theorem rdH
    {ι : Type*} [Fintype ι] [Qf ι] (A : Qn ι)
    (hconn : A.pZ.Connected)
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 2)
    (htri : (bNt A.toPreAbstractSimplicialComplex).Connected) :
    ∃ P : SimpleGraph ι, P ≤ A.pZ ∧ P.IsTree ∧
      ∃ D : SimpleGraph (Triangle A.toPreAbstractSimplicialComplex),
        D ≤ ayq A.toPreAbstractSimplicialComplex P ∧ D.IsTree ∧
        ∃ L : Finset (Edge A.toPreAbstractSimplicialComplex),
          (∀ e, e ∈ L ↔
            ∃ s : (ayq A.toPreAbstractSimplicialComplex P).edgeSet,
              (br2 A.toPreAbstractSimplicialComplex
                P k9 s).val = e ∧ s.val ∉ D.edgeSet) ∧
          (∀ e ∈ L, ¬bEb A.toPreAbstractSimplicialComplex P e) ∧
          Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) + L.card =
            Nat.card (Edge A.toPreAbstractSimplicialComplex) + 2 := by
  classical
  obtain ⟨P, hP, duN⟩ := hconn.exists_isTree_le
  let G := ayq A.toPreAbstractSimplicialComplex P
  have hG : G.Connected := q95
    A.toPreAbstractSimplicialComplex P duN.isAcyclic k9 htri
  obtain ⟨D, hD, dhB⟩ := hG.exists_isTree_le
  let q := br2 A.toPreAbstractSimplicialComplex P k9
  let label : G.edgeSet → Edge A.toPreAbstractSimplicialComplex := fun s => (q s).val
  have agN : Function.Injective label := by
    intro s t h
    exact q.injective (Subtype.ext h)
  let U : Finset G.edgeSet := Finset.univ.filter (fun s => s.val ∉ D.edgeSet)
  let L := U.image label
  have hL (e : Edge A.toPreAbstractSimplicialComplex) :
      e ∈ L ↔ ∃ s : G.edgeSet, label s = e ∧ s.val ∉ D.edgeSet := by
    simp only [L, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s, he, hs⟩
    · rintro ⟨s, he, hs⟩
      exact ⟨s, hs, he⟩
  have aIs : L.card = Nat.card {s : G.edgeSet // s.val ∉ D.edgeSet} := by
    change (U.image label).card = _
    rw [Finset.card_image_of_injective U agN,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have afzZ : Nat.card P.edgeSet + Nat.card G.edgeSet =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) := by
    change Nat.card P.edgeSet +
      Nat.card (ayq A.toPreAbstractSimplicialComplex P).edgeSet = _
    rw [A.mTF P hP,
      q7O A.toPreAbstractSimplicialComplex P k9,
      ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl
      (bEb A.toPreAbstractSimplicialComplex P))
  let abAT : {s : G.edgeSet // s.val ∈ D.edgeSet} ≃ D.edgeSet :=
    { toFun := fun s => ⟨s.val.val, s.property⟩
      invFun := fun s => ⟨⟨s.val, SimpleGraph.edgeSet_mono hD s.property⟩, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have afz0 : Nat.card D.edgeSet +
      Nat.card {s : G.edgeSet // s.val ∉ D.edgeSet} = Nat.card G.edgeSet := by
    rw [← Nat.card_congr abAT, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun s : G.edgeSet => s.val ∈ D.edgeSet))
  have afz1 := (SimpleGraph.isTree_iff_connected_and_card.mp duN).2
  have rgq := (SimpleGraph.isTree_iff_connected_and_card.mp dhB).2
  refine ⟨P, hP, duN, D, hD, dhB, L, hL, ?_, ?_⟩
  · intro e he
    obtain ⟨s, rfl, _⟩ := (hL e).mp he
    exact (q s).property
  · omega
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rd4
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (j8 : Y ∩ frontier K = F) :
    ∃ d : ι × Y → Qc Y V3,
      j3 d ((Subtype.val : Y → X) ⁻¹' K) ∧
      j3 d ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) ∧
      (∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source) ∧
      (∀ k, (d k).target ⊆ (e k.1).target) ∧
      (∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val) ∧
      (∀ k, EqOn ((Subtype.val : Y → X) ∘ (d k).symm)
        (e k.1).symm (d k).target) ∧
      frontier ((Subtype.val : Y → X) ⁻¹' K) = (Subtype.val : Y → X) ⁻¹' F ∧
      frontier ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) =
        (Subtype.val : Y → X) ⁻¹' F ∧
      ((Subtype.val : Y → X) ⁻¹' K) ∪
        ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) = univ ∧
      ((Subtype.val : Y → X) ⁻¹' K) ∩
        ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) =
          (Subtype.val : Y → X) ⁻¹' F ∧
      Disjoint (interior ((Subtype.val : Y → X) ⁻¹' K))
        (interior ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ)) ∧
      interior ((Subtype.val : Y → X) ⁻¹' K) ∪
        interior ((Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) =
          ((Subtype.val : Y → X) ⁻¹' F)ᶜ := by
  let v : Y → X := Subtype.val
  have hv : IsLocalHomeomorph v := hY.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨d, ch3, _, a8z, bQl, aSG, bzI, c5a⟩ :=
    hv.iQZ e hK.cover hK.compatible
  obtain ⟨hQ, bd0⟩ := hK.compl_interior
  have aeB : j3 d (v ⁻¹' K) :=
    ⟨ch3, c5a, hK.closed.preimage hv.continuous,
      hv.khz e d Prod.fst bQl bzI hK.halfspace⟩
  have aec : j3 d (v ⁻¹' (interior K)ᶜ) :=
    ⟨ch3, c5a, hQ.closed.preimage hv.continuous,
      hv.khz e d Prod.fst bQl bzI hQ.halfspace⟩
  have iWl : v ⁻¹' frontier K = v ⁻¹' F := by
    ext y
    constructor
    · intro hy
      have h : v y ∈ Y ∩ frontier K := ⟨y.property, hy⟩
      rw [j8] at h
      exact h
    · intro hy
      have h : v y ∈ Y ∩ frontier K := by
        rw [j8]
        exact hy
      exact h.2
  have dfP : frontier (v ⁻¹' K) = v ⁻¹' F := by
    rw [← hv.isOpenMap.preimage_frontier_eq_frontier_preimage hv.continuous, iWl]
  have c2O : frontier (v ⁻¹' (interior K)ᶜ) = v ⁻¹' F := by
    rw [← hv.isOpenMap.preimage_frontier_eq_frontier_preimage hv.continuous,
      bd0, iWl]
  have hunion : (v ⁻¹' K) ∪ (v ⁻¹' (interior K)ᶜ) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : v y ∈ K
    · exact Or.inl hy
    · exact Or.inr (fun hi => hy (interior_subset hi))
  have hinter : (v ⁻¹' K) ∩ (v ⁻¹' (interior K)ᶜ) = v ⁻¹' F := by
    rw [← preimage_inter, ← iWl]
    congr 1
    simp only [frontier, hK.closed.closure_eq, sdiff_eq]
  have hdisj : Disjoint (interior (v ⁻¹' K)) (interior (v ⁻¹' (interior K)ᶜ)) := by
    apply Set.disjoint_left.mpr
    intro y hp hm
    have hy : y ∈ v ⁻¹' F := by
      rw [← hinter]
      exact ⟨interior_subset hp, interior_subset hm⟩
    have auv : y ∈ frontier (v ⁻¹' K) := by
      rw [dfP]
      exact hy
    exact Set.disjoint_left.mp disjoint_interior_frontier hp auv
  refine ⟨d, aeB, aec, a8z, bQl, aSG, bzI,
    dfP, c2O, hunion, hinter, hdisj, ?_⟩
  ext y
  constructor
  · rintro (hp | hm) hy
    · have auv : y ∈ frontier (v ⁻¹' K) := by
        rw [dfP]
        exact hy
      exact Set.disjoint_left.mp disjoint_interior_frontier hp auv
    · have auv : y ∈ frontier (v ⁻¹' (interior K)ᶜ) := by
        rw [c2O]
        exact hy
      exact Set.disjoint_left.mp disjoint_interior_frontier hm auv
  · intro hy
    change y ∉ v ⁻¹' F at hy
    have kH : y ∈ (v ⁻¹' K) ∪ (v ⁻¹' (interior K)ᶜ) := by
      rw [hunion]
      exact mem_univ y
    rcases kH with hp | hm
    · apply Or.inl
      apply (mem_interior_iff_notMem_frontier hp).mpr
      simpa only [dfP] using hy
    · apply Or.inr
      apply (mem_interior_iff_notMem_frontier hm).mpr
      simpa only [c2O] using hy
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rfq
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {L W : Set X}
    (hL : j3 e L) (hW : IsOpen W)
    {x : X} (hx : x ∈ frontier L) (hxW : x ∈ W) :
    ∃ q : ℝ → X, e5 e q (Icc (0 : ℝ) 1) ∧
      q 0 = x ∧ MapsTo q (Icc (0 : ℝ) 1) W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ L ↔ t = 0 := by
  classical
  obtain ⟨ell, v, B, hv, hxB, hzero, lV, kF⟩ := hL.halfspace x hx
  have hadd (z : V3) (t : ℝ) : ell (z + t • v) = ell z + t := by
    simpa only [vadd_eq_add, map_smul, hv, smul_eq_mul, mul_one, add_comm]
      using ell.map_vadd z (t • v)
  let V : Set V3 := B.target ∩ B.symm ⁻¹' W
  have hV : IsOpen V := B.isOpen_inter_preimage_symm hW
  have hxV : B x ∈ V := ⟨B.mapsTo hxB, by
    change B.symm (B x) ∈ W
    rw [B.left_inv hxB]
    exact hxW⟩
  let r : ℝ → V3 := fun t => B x - t • v
  have hrc : Qg r := continuous_const.sub (continuous_id.smul continuous_const)
  have hV0 : r ⁻¹' V ∈ nhds (0 : ℝ) :=
    (hV.preimage hrc).mem_nhds (by
      change B x - (0 : ℝ) • v ∈ V
      simpa only [zero_smul, sub_zero] using hxV)
  obtain ⟨d, hd, hdV⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds hV0)
  let A : ℝ →ᴬ[ℝ] V3 := ContinuousAffineMap.const ℝ ℝ (B x) -
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (d • v)).toContinuousAffineMap
  have hA (t : ℝ) : A t = B x - (d * t) • v := by
    change B x - t • (d • v) = B x - (d * t) • v
    rw [smul_smul, mul_comm]
  have hAV : MapsTo A (Icc (0 : ℝ) 1) V := by
    intro t ht
    rw [hA]
    exact hdV ⟨mul_nonneg hd.le ht.1, mul_le_of_le_one_right hd.le ht.2⟩
  have ju (t : ℝ) : ell (A t) = -(d * t) := by
    rw [hA]
    simpa only [neg_smul, ← sub_eq_add_neg, hzero, zero_sub]
      using hadd (B x) (-(d * t))
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have ano (i : ι) : B.symm.trans (e i) ∈ jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (lV i)
  have hPL := iOw e hL.cover B ano
    K hK ((K.wY A).afb hK)
  have c4s : e5 e (B.symm ∘ A) (Icc (0 : ℝ) 1) := by
    rw [← hKs]
    exact hPL (fun _ ht => (hAV (hKs.subset ht)).1)
  refine ⟨B.symm ∘ A, c4s, ?_, fun _ ht => (hAV ht).2, ?_⟩
  · change B.symm (A 0) = x
    rw [hA, mul_zero, zero_smul, sub_zero, B.left_inv hxB]
  · intro t ht
    change B.symm (A t) ∈ L ↔ t = 0
    rw [kF _ (B.map_target (hAV ht).1), B.right_inv (hAV ht).1, ju]
    constructor
    · intro h
      have hdt : d * t ≤ 0 := neg_nonneg.mp h
      exact le_antisymm (by nlinarith) ht.1
    · intro h
      rw [h, mul_zero, neg_zero]
end PoincareMT.aY
end
section
open Set PreAbstractSimplicialComplex.afK
namespace LinearMap
theorem q63
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (F : V →ₗ[k] W) (hF : Function.Surjective F)
    (B : Submodule k V) (D : Submodule k W) (hBD : B ≤ D.comap F) :
    Module.finrank k W + Module.finrank k B ≤
      Module.finrank k V + Module.finrank k D := by
  let q := B.mapQ D F hBD
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨w, rfl⟩ := D.mkQ_surjective y
    obtain ⟨v, rfl⟩ := hF w
    exact ⟨B.mkQ v, rfl⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hq
  have hB := B.finrank_quotient_add_finrank
  have hD := D.finrank_quotient_add_finrank
  omega
end LinearMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K A B : SimplicialComplex ℝ E)
  [Fintype K.vertices] [Fintype A.vertices] [Fintype B.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
local notation "BA" => B.lJ.toPreAbstractSimplicialComplex
open Classical in
theorem q6Q
    (hAK : A ≤ K)
    (hAc : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA)) +
        Module.finrank (ZMod 2) (LinearMap.range (apR KA)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) +
        Module.finrank (ZMod 2) (LinearMap.range (apR AA)) := by
  classical
  let ZK := LinearMap.ker (ak5 KA)
  let ZA := LinearMap.ker (ak5 AA)
  let iA := K.a9C A hAK 2
  let F : ZK →ₗ[ZMod 2] ZA := {
    toFun := fun z ↦ ⟨z.val ∘ iA, by
      rw [LinearMap.mem_ker, K.iRb A hAK]
      exact funext (fun t ↦ congrFun z.property (K.a9C A hAK 3 t))⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hF : Function.Surjective F := by
    intro a
    refine ⟨⟨Function.extend iA a.val 0,
      K.khC A hAK hAc _ a.property⟩, ?_⟩
    exact Subtype.ext (funext (fun e ↦ iA.injective.extend_apply _ _ e))
  let CK := (LinearMap.range (apR KA)).comap ZK.subtype
  let CA := (LinearMap.range (apR AA)).comap ZA.subtype
  have hCAK : CK ≤ CA.comap F := by
    rintro z ⟨v, hv⟩
    exact ⟨v ∘ K.cVR A hAK,
      (K.khE A hAK v).trans (congrArg (· ∘ iA) hv)⟩
  have hle := F.q63 hF CK CA hCAK
  have hCK := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (apR KA) ≤ ZK by
      rintro _ ⟨v, rfl⟩; exact dgW KA v)).finrank_eq
  have hCA := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (apR AA) ≤ ZA by
      rintro _ ⟨v, rfl⟩; exact dgW AA v)).finrank_eq
  change Module.finrank (ZMod 2) CK = _ at hCK
  change Module.finrank (ZMod 2) CA = _ at hCA
  rw [hCK, hCA] at hle
  exact hle
open Classical in
theorem q6P
    (hAK : A ≤ K) (hBK : B ≤ K) (hdis : Disjoint A.space B.space)
    (hAc : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces)
    (hBc : ∀ {s t : Finset E}, s ∈ B.faces → t ∈ K.faces → s ⊆ t → t ∈ B.faces) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA)) +
        Module.finrank (ZMod 2) (LinearMap.ker (ak5 BA)) +
        Module.finrank (ZMod 2) (LinearMap.range (apR KA)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) +
        Module.finrank (ZMod 2) (LinearMap.range (apR AA)) +
        Module.finrank (ZMod 2) (LinearMap.range (apR BA)) := by
  classical
  let ZK := LinearMap.ker (ak5 KA)
  let ZA := LinearMap.ker (ak5 AA)
  let ZB := LinearMap.ker (ak5 BA)
  let iA := K.a9C A hAK 2
  let iB := K.a9C B hBK 2
  have hi (a : Edge AA) (b : Edge BA) : iA a ≠ iB b := by
    intro hab
    have he := congrArg (fun e : Edge KA ↦ e.val.map (Function.Embedding.subtype _)) hab
    change (K.a9C A hAK 2 a).val.map _ =
      (K.a9C B hBK 2 b).val.map _ at he
    rw [K.e2m, K.e2m] at he
    obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces a.property.1
    exact Set.disjoint_left.mp hdis
      (A.convexHull_subset_space a.property.1 (subset_convexHull ℝ _ hv))
      (B.convexHull_subset_space b.property.1 (subset_convexHull ℝ _ (he ▸ hv)))
  let F : ZK →ₗ[ZMod 2] ZA × ZB := {
    toFun := fun z ↦
      (⟨z.val ∘ iA, by
        rw [LinearMap.mem_ker, K.iRb A hAK]
        exact funext (fun t ↦ congrFun z.property (K.a9C A hAK 3 t))⟩,
       ⟨z.val ∘ iB, by
        rw [LinearMap.mem_ker, K.iRb B hBK]
        exact funext (fun t ↦ congrFun z.property (K.a9C B hBK 3 t))⟩)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hF : Function.Surjective F := by
    rintro ⟨a, b⟩
    let za := Function.extend iA a.val 0
    let zb := Function.extend iB b.val 0
    have hza : za ∈ ZK := K.khC A hAK hAc _ a.property
    have hzb : zb ∈ ZK := K.khC B hBK hBc _ b.property
    refine ⟨⟨za + zb, ZK.add_mem hza hzb⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext e
    · change za (iA e) + zb (iA e) = a.val e
      rw [show za (iA e) = a.val e from iA.injective.extend_apply _ _ e]
      have hz : zb (iA e) = 0 := Function.extend_apply' (f := (iB : Edge BA → Edge KA))
        b.val (0 : Edge KA → ZMod 2) _
        (by rintro ⟨q, hq⟩; exact hi e q hq.symm)
      rw [hz, add_zero]
    · change za (iB e) + zb (iB e) = b.val e
      rw [show zb (iB e) = b.val e from iB.injective.extend_apply _ _ e]
      have hz : za (iB e) = 0 := Function.extend_apply' (f := (iA : Edge AA → Edge KA))
        a.val (0 : Edge KA → ZMod 2) _
        (by rintro ⟨q, hq⟩; exact hi q e hq)
      rw [hz, zero_add]
  let CK := (LinearMap.range (apR KA)).comap ZK.subtype
  let CA := (LinearMap.range (apR AA)).comap ZA.subtype
  let CB := (LinearMap.range (apR BA)).comap ZB.subtype
  have hBD : CK ≤ (CA.prod CB).comap F := by
    rintro z ⟨v, hv⟩
    constructor
    · exact ⟨v ∘ K.cVR A hAK,
        (K.khE A hAK v).trans (congrArg (· ∘ iA) hv)⟩
    · exact ⟨v ∘ K.cVR B hBK,
        (K.khE B hBK v).trans (congrArg (· ∘ iB) hv)⟩
  have hle := F.q63 hF CK (CA.prod CB) hBD
  have hCK := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (apR KA) ≤ ZK by
      rintro _ ⟨v, rfl⟩; exact dgW KA v)).finrank_eq
  have hCA := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (apR AA) ≤ ZA by
      rintro _ ⟨v, rfl⟩; exact dgW AA v)).finrank_eq
  have hCB := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (apR BA) ≤ ZB by
      rintro _ ⟨v, rfl⟩; exact dgW BA v)).finrank_eq
  let pe : (CA.prod CB) ≃ₗ[ZMod 2] CA × CB := {
    toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
    invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hprod := pe.finrank_eq
  simp only [Module.finrank_prod] at hprod hle
  change Module.finrank (ZMod 2) CK = _ at hCK
  change Module.finrank (ZMod 2) CA = _ at hCA
  change Module.finrank (ZMod 2) CB = _ at hCB
  rw [hprod, hCK, hCA, hCB] at hle
  dsimp only [ZK, ZA, ZB] at hle
  omega
end Geometry.SimplicialComplex
end
section
universe u v w
open Set
namespace PreAbstractSimplicialComplex.afK
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : Qi ι) (B : Qi κ)
  (f : κ ↪ ι) (hf : ∀ s ∈ B.faces, s.map f ∈ A.faces)
def mTx (e : Edge B) : Edge A :=
  ⟨e.val.map f, hf e.val e.property.1, (Finset.card_map _).trans e.property.2⟩
def mTy : (Edge A → ZMod 2) →ₗ[ZMod 2] (Edge B → ZMod 2) where
  toFun z e := z (mTx A B f hf e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [Fintype ι] [Fintype κ] in
theorem abaz (z : Edge A → ZMod 2)
    (a : κ → ZMod 2) (ha : apR B a = mTy A B f hf z)
    {s : Finset κ} (hs : s ∈ B.faces) {i j : κ} (hi : i ∈ s) (hj : j ∈ s) :
    b3u A z (f i) (f j) = a i + a j := by
  classical
  by_cases hij : i = j
  · subst j
    rw [iSB, CharTwo.add_self_eq_zero]
  have n8 := e2n B hs hi hj
  have cEy : {f i, f j} ∈ A.faces := by
    simpa only [Finset.map_insert, Finset.map_singleton] using hf _ n8
  have hval := congrFun ha (cEC B i j n8 hij)
  rw [gTP] at hval
  rw [fvx A z (f i) (f j) cEy (f.injective.ne hij)]
  have he : mTx A B f hf (cEC B i j n8 hij) =
      cEC A (f i) (f j) cEy (f.injective.ne hij) := by
    apply Subtype.ext
    simp only [mTx, cEC, Finset.map_insert, Finset.map_singleton]
  exact (hval.trans (congrArg z he)).symm
end PreAbstractSimplicialComplex.afK
namespace PreAbstractSimplicialComplex.aAa
open PreAbstractSimplicialComplex.afK
variable {X : Type u} [Qd X] [T2Space X] [ConnectedSpace X]
  {ι κ : Type v} [Fintype ι] [Fintype κ]
  {Z : Type w} [Qd Z]
omit [Fintype κ] in
theorem abaA
    (A : Qi ι) (B : Qi κ)
    (f : κ ↪ ι) (hf : ∀ s ∈ B.faces, s.map f ∈ A.faces)
    (agu : ∀ i : ι, {i} ∈ A.faces)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D) {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D) (J : A.asf ≃ₜ N)
    (γ : C(Z, X)) (hγ : ∀ z, γ z ∈ D)
    (hmark : ∀ z, ∃ t ∈ B.faces,
      (J.symm ⟨γ z, hDN (hγ z)⟩).val ∈ bnj.aSo (t.map f))
    (yP : ∀ (Y : Type (max u v)) [Qd Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ lift : C(Z, Y), (∀ z, p (lift z) = γ z) → False)
    (z : Edge A → ZMod 2) (hz : ak5 A z = 0)
    (hrest : mTy A B f hf z ∈ LinearMap.range (apR B)) :
    z ∈ LinearMap.range (apR A) := by
  classical
  obtain ⟨a, ha⟩ := hrest
  let a' : ι → ZMod 2 := Function.extend f a (fun _ => 0)
  have ha' (i : κ) : a' (f i) = a i := f.injective.extend_apply _ _ i
  apply f8z A z hz
  apply (ci9 A z hz).abaB
    agu hDN H hr K hs J γ hγ a' ?_ yP
  intro q i j hi hj
  obtain ⟨t, ht, hqt⟩ := hmark q
  obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp (A.fvy hqt hi)
  obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp (A.fvy hqt hj)
  change b3u A z (f i') (f j') = a' (f i') + a' (f j')
  rw [ha', ha']
  exact abaz A B f hf z a ha ht hi' hj'
theorem abaC
    [Qf κ]
    (A : Qn ι) (B : Qn κ)
    (f : κ ↪ ι) (hf : ∀ s ∈ B.faces, s.map f ∈ A.faces)
    (hconn : B.pZ.Connected) (hdegree : ∀ v, (B.pZ.neighborSet v).ncard = 2)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D) {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D) (J : A.toPreAbstractSimplicialComplex.asf ≃ₜ N)
    (γ : C(Z, X)) (hγ : ∀ z, γ z ∈ D)
    (hmark : ∀ z, ∃ t ∈ B.faces,
      (J.symm ⟨γ z, hDN (hγ z)⟩).val ∈ bnj.aSo (t.map f))
    (yP : ∀ (Y : Type (max u v)) [Qd Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ lift : C(Z, Y), (∀ z, p (lift z) = γ z) → False) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex)) ≤
      Module.finrank (ZMod 2) (LinearMap.range
        (apR A.toPreAbstractSimplicialComplex)) + 1 := by
  classical
  have h := (mTy A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex
    f hf).abaD
    (LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex))
    (LinearMap.range (apR A.toPreAbstractSimplicialComplex))
    (LinearMap.range (apR B.toPreAbstractSimplicialComplex))
    (fun z hz hrest => abaA
      A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex f hf
      A.singleton_mem hDN H hr K hs J γ hγ hmark yP z hz hrest)
  rwa [B.abaE hconn hdegree] at h
end PreAbstractSimplicialComplex.aAa
end
section
open Set
namespace PoincareMT.aY.dO
theorem gUY
    {X : Type*} [Qd X] {L R J : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R)
    (hJ : IsPreconnected J) (hsub : J ⊆ L ∪ R) (hJL : (J ∩ L).Nonempty) : J ⊆ L := by
  intro x hx
  rcases hsub hx with hxL | hxR
  · exact hxL
  · obtain ⟨z, _, hzL, hzR⟩ :=
      isPreconnected_closed_iff.mp hJ L R hL hR hsub hJL ⟨x, hx, hxR⟩
    exact (Set.disjoint_left.mp hLR hzL hzR).elim
theorem q6p
    {X : Type*} [Qd X] {L R J K : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R)
    (hJ : IsPreconnected J) (hK : IsPreconnected K) (hcover : J ∪ K = L ∪ R)
    (hJL : (J ∩ L).Nonempty) (hKR : (K ∩ R).Nonempty) : J = L ∧ K = R := by
  have q8E := gUY hL hR hLR hJ
    (subset_union_left.trans hcover.subset) hJL
  have q8F := gUY hR hL hLR.symm hK
    (by simpa only [union_comm R L] using subset_union_right.trans hcover.subset) hKR
  constructor
  · apply Subset.antisymm q8E
    intro x hxL
    rcases hcover.symm.subset (Or.inl hxL) with hxJ | hxK
    · exact hxJ
    · exact (Set.disjoint_left.mp hLR hxL (q8F hxK)).elim
  · apply Subset.antisymm q8F
    intro x hxR
    rcases hcover.symm.subset (Or.inr hxR) with hxJ | hxK
    · exact (Set.disjoint_left.mp hLR (q8E hxJ) hxR).elim
    · exact hxK
theorem q8G
    {X : Type*} [Qd X] {J : Set X}
    (q : Icc (0 : ℝ) 1 ≃ₜ J) : IsPreconnected J := by
  have h := isPreconnected_range (continuous_subtype_val.comp q.continuous)
  have hrange : range (fun t : Icc (0 : ℝ) 1 ↦ (q t : X)) = J := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (q t).property
    · intro hx
      obtain ⟨t, ht⟩ := q.surjective ⟨x, hx⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  simpa only [Function.comp_def, hrange] using h
theorem q4r
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {L R J K PL PR : Set E} {a b : E}
    (hL : c8 ℝ L PL) (hR : c8 ℝ R PR)
    (hLR : Disjoint L R) (hcover : J ∪ K = L ∪ R)
    (qJ : Icc (0 : ℝ) 1 ≃ₜ J) (qK : Icc (0 : ℝ) 1 ≃ₜ K)
    (hqJ : (qJ (0 : unitInterval) : E) = a)
    (hqK : (qK (1 : unitInterval) : E) = b)
    (ha : a ∈ L) (hb : b ∈ R) : J = L ∧ K = R := by
  apply q6p hL.isCompact.isClosed hR.isCompact.isClosed hLR
    (q8G qJ) (q8G qK) hcover
  · exact ⟨a, hqJ ▸ (qJ 0).property, ha⟩
  · exact ⟨b, hqK ▸ (qK 1).property, hb⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
local notation "I" => Icc (0 : ℝ) 1
theorem keT
    (K : SimplicialComplex ℝ F) (L : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (c : E × ℝ → F) (hc : fF c (L.space ×ˢ I))
    (hinj : InjOn c (L.space ×ˢ I)) (lU : MapsTo c (L.space ×ˢ I) K.space)
    (hopen : IsOpen ((Subtype.val : K.space → F) ⁻¹'
      (c '' (L.space ×ˢ Ico (0 : ℝ) 1)))) :
    ∃ (D : Set F) (H : K.space ≃ₜ D), H.f8 ∧ D ⊆ K.space ∧
      (∀ z (hz : z ∈ L.space ×ˢ I),
        (H ⟨c z, lU hz⟩ : F) = c (z.1, (z.2 + 1) / 2)) ∧
      (∀ x : K.space, (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1) → (H x : F) = x) ∧
      ∀ z ∈ L.space ×ˢ I, c z ∈ D ↔ (1 / 2 : ℝ) ≤ z.2 := by
  obtain ⟨J, hJ, hJs, hcover, aZf⟩ :=
    qTK K L hK hL c hc hinj lU hopen
  let a : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (E × ℝ) 1))
  have axv (z : E × ℝ) : a z = (z.1, (z.2 + 1) / 2) := by
    apply Prod.ext
    · rfl
    change (1 / 2 : ℝ) * (z.2 + 1) = (z.2 + 1) / 2
    ring
  have aFg : MapsTo a (L.space ×ˢ I) (L.space ×ˢ I) := by
    intro z hz
    rw [axv]
    exact ⟨hz.1, by dsimp; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hainj : Function.Injective a := by
    intro z w heq
    rw [axv, axv] at heq
    apply Prod.ext
    · have h := congrArg Prod.fst heq
      exact h
    have h := congrArg Prod.snd heq
    dsimp at h
    linarith
  have hcopy := hc
  obtain ⟨T, hT, hTs, _⟩ := hcopy
  have ha : fF a (L.space ×ˢ I) :=
    hTs ▸ (T.wY a).afb hT
  have hk : fF (c ∘ a) (L.space ×ˢ I) := hc.comp ha aFg
  have hki : InjOn (c ∘ a) (L.space ×ˢ I) :=
    fun _ hx _ hy hxy ↦ hainj (hinj (aFg hx) (aFg hy) hxy)
  obtain ⟨C, hC, aMK⟩ := hc.akI hinj
  obtain ⟨B, hB, a2K⟩ := hk.akI hki
  let G := C.symm.trans B
  have hG : G.f8 := hC.symm.trans hB
  have axV (z : L.space ×ˢ I) : (G (C z) : F) = c (a z) := by
    change (B (C.symm (C z)) : F) = _
    rw [C.symm_apply_apply]
    exact a2K z
  have aa8T (x : c '' (L.space ×ˢ I)) :
      (x : F) ∈ J.space ↔ (G x : F) ∈ J.space := by
    obtain ⟨z, rfl⟩ := C.surjective x
    rw [aMK, axV, aZf _ z.property, aZf _ (aFg z.property), axv]
    change z.val.2 = 1 ↔ (z.val.2 + 1) / 2 = 1
    constructor <;> intro h <;> linarith
  have hagree (x : F) (hxC : x ∈ c '' (L.space ×ˢ I)) (hxJ : x ∈ J.space) :
      (G ⟨x, hxC⟩ : F) = (Homeomorph.refl J.space ⟨x, hxJ⟩ : F) := by
    change (G ⟨x, hxC⟩ : F) = x
    obtain ⟨z, hz⟩ := C.surjective ⟨x, hxC⟩
    have aB0 : c z = x := (aMK z).symm.trans (congrArg Subtype.val hz)
    have hz1 : (z : E × ℝ).2 = 1 := (aZf _ z.property).mp (aB0.symm ▸ hxJ)
    rw [← hz, axV, axv, hz1]
    have efo : ((z : E × ℝ).1, 1) = (z : E × ℝ) := by
      apply Prod.ext
      · rfl
      · exact hz1.symm
    norm_num
    exact (congrArg c efo).trans aB0
  have hid : (Homeomorph.refl J.space).f8 :=
    ⟨id, (J.wY (ContinuousAffineMap.id ℝ F)).afb hJ,
      fun _ ↦ rfl⟩
  obtain ⟨U, hU, hUC, hUJ⟩ :=
    Homeomorph.a8h G (Homeomorph.refl J.space) hG hid aa8T hagree
  let D := (c ∘ a) '' (L.space ×ˢ I) ∪ J.space
  let H : K.space ≃ₜ D := (Homeomorph.setCongr hcover.symm).trans U
  have hH : H.f8 := hU.setCongr hcover rfl
  have hD : D ⊆ K.space := by
    apply union_subset
    · rintro _ ⟨z, hz, rfl⟩
      exact lU (aFg hz)
    · rw [hJs]
      exact sdiff_subset
  refine ⟨D, H, hH, hD, ?_, ?_, ?_⟩
  · intro z hz
    have heq : (⟨c z, mem_image_of_mem c hz⟩ : c '' (L.space ×ˢ I)) = C ⟨z, hz⟩ :=
      Subtype.ext (aMK ⟨z, hz⟩).symm
    exact (hUC ⟨c z, mem_image_of_mem c hz⟩).trans (by rw [heq, axV, axv])
  · intro x hx
    have hxJ : (x : F) ∈ J.space := hJs.symm ▸ ⟨x.property, hx⟩
    exact hUJ ⟨x, hxJ⟩
  · intro z hz
    constructor
    · intro hzD
      rcases hzD with ⟨w, hw, heq⟩ | hzJ
      · have he := hinj (aFg hw) hz heq
        rw [axv] at he
        have ht := congrArg Prod.snd he
        dsimp at ht
        linarith [hw.2.1]
      · rw [(aZf _ hz).mp hzJ]
        norm_num
    · intro c4X
      let w : E × ℝ := (z.1, 2 * z.2 - 1)
      have hw : w ∈ L.space ×ˢ I := ⟨hz.1, by
        dsimp [w]; constructor <;> linarith [hz.2.2]⟩
      apply Or.inl
      refine ⟨w, hw, ?_⟩
      change c (a w) = c z
      congr 1
      rw [axv]
      apply Prod.ext
      · rfl
      dsimp [w]
      ring
end PoincareMT.aY.dO
end
section
open Set Metric Filter
open scoped Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
def cpI (signs : Fin 2 → Bool) : Set V3 :=
  {x | ∀ i : Fin 2, if signs i then 0 < x i.castSucc else x i.castSucc < 0}
theorem abmX (signs : Fin 2 → Bool) :
    Convex ℝ (cpI signs) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  change if signs i then 0 < a * x i.castSucc + b * y i.castSucc
    else a * x i.castSucc + b * y i.castSucc < 0
  cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hxi hyi ⊢
  · have hax := mul_nonpos_of_nonneg_of_nonpos ha hxi.le
    have hby := mul_nonpos_of_nonneg_of_nonpos hb hyi.le
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      have : b = 1 := by linarith
      simpa only [this, zero_mul, one_mul, zero_add] using hyi
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hxi) hby
  · have hax := mul_nonneg ha hxi.le
    have hby := mul_nonneg hb hyi.le
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      have : b = 1 := by linarith
      simpa only [this, zero_mul, one_mul, zero_add] using hyi
    · exact add_pos_of_pos_of_nonneg (mul_pos h hxi) hby
theorem abmY (signs : Fin 2 → Bool) :
    (cpI signs).Nonempty := by
  refine ⟨![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 0], ?_⟩
  intro i
  fin_cases i
  · change if signs 0 then 0 < (if signs 0 then (1 : ℝ) else -1)
      else (if signs 0 then (1 : ℝ) else -1) < 0
    cases signs 0 <;> norm_num
  · change if signs 1 then 0 < (if signs 1 then (1 : ℝ) else -1)
      else (if signs 1 then (1 : ℝ) else -1) < 0
    cases signs 1 <;> norm_num
theorem abmZ {signs : Fin 2 → Bool}
    {x : V3} (hx : x ∈ cpI signs) : x ≠ 0 := by
  intro h
  have hx0 := hx 0
  subst x
  cases signs 0 <;> simp at hx0
theorem abm0 {signs : Fin 2 → Bool}
    {x : V3} (hx : x ∈ cpI signs) {r : ℝ} (hr : 0 < r) :
    r • x ∈ cpI signs := by
  intro i
  have hxi := hx i
  change if signs i then 0 < r * x i.castSucc else r * x i.castSucc < 0
  cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
  · exact mul_neg_of_pos_of_neg hr hxi
  · exact mul_pos hr hxi
theorem abm1 {C : Set V3}
    (hC : Qe C) (hcv : Convex ℝ C) (hzero : (0 : V3) ∈ interior C)
    (signs : Fin 2 → Bool) :
    IsConnected (frontier C ∩ cpI signs) := by
  let r : V3 → V3 := fun x => (gauge C x)⁻¹ • x
  have hrad (x : V3) (hx : x ∈ cpI signs) :
      0 < (gauge C x)⁻¹ ∧ r x ∈ frontier C :=
    hC.c5G hcv hzero (abmZ hx)
  have hr : Qj r (cpI signs) := by
    have hginv : Qj (fun x => (gauge C x)⁻¹) (cpI signs) := by
      apply (continuous_gauge hcv (mem_interior_iff_mem_nhds.mp hzero)).continuousOn.inv₀
      intro x hx h
      exact (hrad x hx).1.ne' (by simp only [h, inv_zero])
    exact hginv.smul continuous_id.continuousOn
  have himage : r '' cpI signs =
      frontier C ∩ cpI signs := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hrad x hx).2, abm0 hx (hrad x hx).1⟩
    · rintro ⟨hy, hys⟩
      refine ⟨y, hys, ?_⟩
      have hg := (gauge_eq_one_iff_mem_frontier hcv
        (mem_interior_iff_mem_nhds.mp hzero)).mpr hy
      simp only [r, hg, inv_one, one_smul]
  rw [← himage]
  exact ((abmX signs).isConnected
    (abmY signs)).image r hr
theorem abm2
    {C J₀ J₁ : Set V3} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (signs : Fin 2 → Bool)
    (hJ₀ : IsClosed J₀) (hJ₁ : IsClosed J₁) (hdisj : Disjoint J₀ J₁)
    (hmeet₀ : (frontier C ∩ cpI signs ∩ J₀).Nonempty)
    (abm3 : (frontier C ∩ cpI signs ∩ J₁).Nonempty) :
    ∃ y ∈ frontier C, y ∈ cpI signs ∧ y ∉ J₀ ∧ y ∉ J₁ := by
  by_contra h
  have hcover : frontier C ∩ cpI signs ⊆ J₀ ∪ J₁ := by
    intro y hy
    by_contra hn
    exact h ⟨y, hy.1, hy.2, fun h₀ => hn (Or.inl h₀), fun h₁ => hn (Or.inr h₁)⟩
  obtain ⟨y, hy, hy₀, hy₁⟩ := isPreconnected_closed_iff.mp
    (abm1 hC hcv hzero signs).isPreconnected
    J₀ J₁ hJ₀ hJ₁ hcover hmeet₀ abm3
  exact Set.disjoint_left.mp hdisj hy₀ hy₁
theorem mUP
    {E : Type*} [Qa E] {V : Set E} {C : Set V3}
    (theta : V ≃ₜ C) (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (J : Bool → Set E)
    (hJ : ∀ j, Qe (J j)) (hJV : ∀ j, J j ⊆ V)
    (hdisj : Disjoint (J false) (J true)) (signs : Fin 2 → Bool)
    (nZ : ∀ j, ∃ z : V, (z : E) ∈ J j ∧
      (theta z : V3) ∈ frontier C ∧ (theta z : V3) ∈ cpI signs) :
    ∃ z : V, (theta z : V3) ∈ frontier C ∧
      (theta z : V3) ∈ cpI signs ∧ ∀ j, (z : E) ∉ J j := by
  let f (j : Bool) : J j → V3 := fun x => theta ⟨x, hJV j x.property⟩
  have hf (j : Bool) : Qg (f j) :=
    continuous_subtype_val.comp (theta.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hc (j : Bool) : Qe (range (f j)) := by
    letI : CompactSpace (J j) := isCompact_iff_compactSpace.mp (hJ j)
    exact isCompact_range (hf j)
  have hd : Disjoint (range (f false)) (range (f true)) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨a, ha⟩ ⟨b, hb⟩
    have he : (a : E) = b := congrArg Subtype.val
      (theta.injective (Subtype.ext (ha.trans hb.symm)))
    exact Set.disjoint_left.mp hdisj a.property (he ▸ b.property)
  have hm (j : Bool) : (frontier C ∩ cpI signs ∩ range (f j)).Nonempty := by
    obtain ⟨z, hz, cW, hstrict⟩ := nZ j
    exact ⟨theta z, ⟨cW, hstrict⟩, ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨y, hy, hs, hn₀, hn₁⟩ := abm2
    hC hcv hzero signs (hc false).isClosed (hc true).isClosed hd (hm false) (hm true)
  have hyC : y ∈ C := hC.isClosed.closure_eq ▸ frontier_subset_closure hy
  let z : V := theta.symm ⟨y, hyC⟩
  have lX : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
  refine ⟨z, lX.symm ▸ hy, lX.symm ▸ hs, ?_⟩
  intro j hz
  have hfmem : y ∈ range (f j) := ⟨⟨z, hz⟩, lX⟩
  cases j
  · exact hn₀ hfmem
  · exact hn₁ hfmem
end PoincareMT.aY.dO
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E)
theorem f8B
    (C : K.lJ.pZ.ConnectedComponent)
    [Fintype (K.abX C).vertices]
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    ∀ e : Edge (K.abX C).lJ.toPreAbstractSimplicialComplex,
      (azV
        (K.abX C).lJ.toPreAbstractSimplicialComplex e).card =
          2 := by
  intro e
  rw [(K.abX C).cwO e,
    K.cEA C e.property.1 3]
  apply k9 _ (K.aqj C e.property.1)
  simpa only [Finset.card_map] using e.property.2
theorem khA
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected) :
    (bNt
      (K.abX C).lJ.toPreAbstractSimplicialComplex).Connected :=
  by
    apply (K.abX C).eCE
    apply (K.abX C).q1a
      (K.ehs C hpure) (K.gTN C)
    intro p hp
    rw [K.cVQ C hp]
    exact abz p (K.aqj C hp)
theorem aa2o [Fintype K.vertices]
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected)
    (aJE : LinearMap.ker
      (ak5 K.lJ.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR K.lJ.toPreAbstractSimplicialComplex)) :
    let L := (K.abX C).lJ.toPreAbstractSimplicialComplex
    Nat.card (K.abX C).vertices + Nat.card (Triangle L) =
      Nat.card (Edge L) + 2 := by
  classical
  let J := K.abX C
  let i := K.cVR J (K.aqj C)
  let : Fintype J.vertices := Fintype.ofInjective i i.injective
  exact J.lJ.mOI
    (K.gTN C) (K.aa2p C aJE)
    (K.f8B C k9)
    (K.khA C hpure abz)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
noncomputable def dYL (t : ℝ) : V2 :=
  (acZ.extend t : V2)
theorem khF (t : unitInterval) :
    dYL t = (acZ t : V2) :=
  congrArg Subtype.val (Path.extend_extends' acZ t)
private theorem aa2C {E : Type*} [Qa E]
    [Qb ℝ E] (A : ℝ →ᴬ[ℝ] E) (l u : ℝ) :
    fF A (Icc l u) := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {AffineMap.const ℝ ℝ l - AffineMap.id ℝ ℝ,
      AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ u}
  have hrep : Icc l u = {t | ∀ B ∈ H, B t ≤ 0} := by
    ext t
    simp [H]
  obtain ⟨K, hK, oD⟩ := isCompact_Icc.b3f H hrep
  exact ⟨K, hK, oD, K.wY A⟩
theorem khG :
    fF dYL (Icc (0 : ℝ) 1) := by
  let S (i : Fin 4) := Icc ((i : ℝ) / 4) (((i : ℝ) + 1) / 4)
  let A (i : Fin 4) : ℝ →ᴬ[ℝ] V2 :=
    (ContinuousAffineMap.lineMap (bQS i : V2) (bQS (i + 1) : V2)).comp
      ((4 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (i : ℝ))
  have oA (i : Fin 4) : EqOn dYL (A i) (S i) := by
    intro t ht
    have hi : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hnonneg : (0 : ℝ) ≤ i := by positivity
    have biM : t ∈ Icc (0 : ℝ) 1 := by
      change (i : ℝ) / 4 ≤ t ∧ t ≤ ((i : ℝ) + 1) / 4 at ht
      constructor <;> linarith
    rw [khF ⟨t, biM⟩, Wall.dYM]
    change (if t ≤ 1 / 4 then ![-1 + 8 * t, -1]
      else if t ≤ 1 / 2 then ![1, -3 + 8 * t]
      else if t ≤ 3 / 4 then ![5 - 8 * t, 1]
      else ![-1, 7 - 8 * t]) =
        AffineMap.lineMap (bQS i : V2) (bQS (i + 1) : V2)
          (4 * t - (i : ℝ))
    fin_cases i <;> norm_num [S] at ht
    all_goals
      split_ifs <;> ext j <;> fin_cases j <;>
        norm_num [bQS, Fin.add_def, AffineMap.lineMap_apply_module] <;> linarith
  have hcover : (⋃ i : Fin 4, S i) = Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_iUnion, S, mem_Icc, Fin.exists_fin_succ, Fin.exists_fin_zero,
      Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    norm_num
    constructor
    · rintro (h | h | h | h) <;> constructor <;> linarith
    · intro h
      by_cases hq : t ≤ 1 / 4
      · exact Or.inl ⟨h.1, hq⟩
      · by_cases hh : t ≤ 1 / 2
        · exact Or.inr (Or.inl ⟨by linarith, hh⟩)
        · by_cases aGy : t ≤ 3 / 4
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, aGy⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h.2⟩))
  rw [← hcover]
  exact fF.iUnion fun i =>
    (aa2C (A i) _ _).congr (oA i).symm
theorem q1d {E : Type*} [Qa E]
    [Qb ℝ E] {f : V2 → E} (hf : fF f Q) :
    fF (f ∘ dYL) (Icc (0 : ℝ) 1) ∧
      ∀ t : unitInterval, (f ∘ dYL) t = f (acZ t) := by
  refine ⟨hf.comp khG (fun t _ => ?_), ?_⟩
  · exact (acZ.extend t).property
  · intro t
    exact congrArg f (khF t)
end PoincareMT.aY.dO
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qf ι] (A : Qn ι)
theorem mVP (hconn : A.pZ.Connected)
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 2)
    (htri : (bNt A.toPreAbstractSimplicialComplex).Connected)
    (hcount : Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 2) :
    ∃ T : SimpleGraph ι, T ≤ A.pZ ∧ T.IsTree ∧
      (ayq A.toPreAbstractSimplicialComplex T).IsTree := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  have ays := q95 A.toPreAbstractSimplicialComplex
    T hT.isAcyclic k9 htri
  have nOe := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have asY : Nat.card T.edgeSet +
      Nat.card (ayq A.toPreAbstractSimplicialComplex T).edgeSet =
        Nat.card (Edge A.toPreAbstractSimplicialComplex) := by
    rw [A.mTF T hle,
      q7O A.toPreAbstractSimplicialComplex T k9,
      ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl
      (bEb A.toPreAbstractSimplicialComplex T))
  refine ⟨T, hle, hT, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨ays, ?_⟩⟩
  omega
end AbstractSimplicialComplex
end
section
open Set unitInterval
namespace Geometry.aCl
variable {E : Type*} [Qa E] [Qb ℝ E]
  {C P : Set E} {ε : ℝ}
theorem abhn
    (H : aCl C P ε) (t : I) :
    fF (H.map t : E → E) C := by
  obtain ⟨d, hd, hval⟩ := H.bno t
  obtain ⟨f, hf, aeh⟩ := hd
  apply hf.congr
  intro x hx
  exact (aeh ⟨x, hx⟩).symm.trans (hval ⟨x, hx⟩)
theorem q8B [FiniteDimensional ℝ E]
    (H : aCl C P ε) (t : I)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    fF (H.map t : E → E) K.space ∧
      fF ((H.map t).symm : E → E) K.space := by
  have ahv (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
      fF (H.map t : E → E) L.space :=
    (H.abhn t).mXl
      (fun x hx => H.outside t x (fun hi => hx (interior_subset hi))) L hL
  exact ⟨ahv K hK,
    (H.map t).mMC ahv K hK⟩
theorem mHl (H : aCl C P ε)
    {U : Set E} (hCU : C ⊆ U) (t : I) (x : E) :
    H.map t x ∈ U ↔ x ∈ U := by
  have nT (y : E) (hy : y ∉ U) : H.map t y = y :=
    H.outside t y (fun hi => hy (hCU (interior_subset hi)))
  constructor
  · intro hx
    by_contra hn
    exact hn ((nT x hn) ▸ hx)
  · intro hx
    by_contra hn
    have heq : H.map t (H.map t x) = H.map t x := nT _ hn
    have hpoint : H.map t x = x := (H.map t).injective heq
    exact hn (hpoint.symm ▸ hx)
end Geometry.aCl
end
section
open Set
namespace Geometry
theorem e5.cL6
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qc X F} {f : E → X}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hfK : e5 e f K.space)
    (hfL : e5 e f L.space) :
    e5 e f (K.space ∪ L.space) := by
  obtain ⟨U, hU, hUs⟩ := K.a8k L hK hL
  suffices e5 e f U.space by simpa only [hUs] using this
  have hfc : Qj f U.space := by
    rw [hUs]
    exact hfK.continuousOn.union_of_isClosed hfL.continuousOn
      (K.adC hK).isClosed (L.adC hL).isClosed
  refine ⟨hfc, ?_⟩
  intro x
  have lC : ∃ i, f x ∈ (e i).source := by
    rcases hUs.subset x.property with hxK | hxL
    · obtain ⟨i, J, V, _, _, _, hxV, hVJ, hfJ, _⟩ :=
        hfK.coordinates ⟨x, hxK⟩
      exact ⟨i, hfJ (hVJ ⟨⟨x, hxK⟩, hxV, rfl⟩)⟩
    · obtain ⟨i, J, V, _, _, _, hxV, hVJ, hfJ, _⟩ :=
        hfL.coordinates ⟨x, hxL⟩
      exact ⟨i, hfJ (hVJ ⟨⟨x, hxL⟩, hxV, rfl⟩)⟩
  obtain ⟨i, hxi⟩ := lC
  let O : Set U.space := (fun y : U.space => f y) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hfc.domRestrict
  obtain ⟨J, V, hJ, hJU, hV, hxV, hVJ, hJO⟩ :=
    U.a7f hU x hO hxi
  have himage : MapsTo f J.space (e i).source := by
    intro y hy
    exact hJO (show (⟨y, hJU hy⟩ : U.space) ∈ Subtype.val ⁻¹' J.space from hy)
  obtain ⟨P, hP, hPs⟩ := J.a2f K hJ hK
  obtain ⟨Q, hQ, hQs⟩ := J.a2f L hJ hL
  have hPK : P.space ⊆ K.space := fun _ hx => (hPs.subset hx).2
  have hQL : Q.space ⊆ L.space := fun _ hx => (hQs.subset hx).2
  have hPJ : P.space ⊆ J.space := fun _ hx => (hPs.subset hx).1
  have hQJ : Q.space ⊆ J.space := fun _ hx => (hQs.subset hx).1
  have abgr := hfK.gVk (e i)
    (fun j => lV j i) P hP hPK (himage.mono_left hPJ)
  have abgs := hfL.gVk (e i)
    (fun j => lV j i) Q hQ hQL (himage.mono_left hQJ)
  have hcover : P.space ∪ Q.space = J.space := by
    rw [hPs, hQs, ← inter_union_distrib_left, ← hUs]
    exact inter_eq_left.mpr hJU
  refine ⟨i, J, V, hJ, hJU, hV, hxV, hVJ, himage, ?_⟩
  rw [← hcover]
  exact bJZ abgr abgs
end Geometry
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
noncomputable def klB (hAK : A ≤ K) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) (Triangle KA → ZMod 2)) :=
  Submodule.map
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (K.a9C A hAK 3)).dualMap
    (LinearMap.ker (ak5 AA).dualMap)
theorem abqx (hAK : A ≤ K) :
    K.klB A hAK ≤ LinearMap.ker (ak5 KA).dualMap := by
  rintro z ⟨c, hc, rfl⟩
  change (ak5 KA).dualMap
    ((LinearMap.funLeft (ZMod 2) (ZMod 2)
      (K.a9C A hAK 3)).dualMap c) = 0
  rw [K.aa2M A hAK]
  have hz : (ak5 AA).dualMap c = 0 := hc
  rw [hz, map_zero]
open Classical in
theorem abqy (hAK : A ≤ K)
    (k9 : ∀ t : Triangle KA, (cED KA t).card =
      if t.val.map (Function.Embedding.subtype _) ∈ A.faces then 1 else 2)
    (hconn : (dt4 KA).Connected)
    (f9Y : ∀ e : Edge AA, (azV AA e).card = 2) :
    K.klB A hAK ⊓ LinearMap.range (cMk KA).dualMap =
      Submodule.span (ZMod 2) {eCQ KA
        (fun t => t.val.map (Function.Embedding.subtype _) ∈ A.faces)} := by
  classical
  let B : Triangle KA → Prop := fun t =>
    t.val.map (Function.Embedding.subtype _) ∈ A.faces
  apply le_antisymm
  · rintro z ⟨⟨d, _hd, hdz⟩, ⟨c, hcz⟩⟩
    have hsupport : ∀ t : Triangle KA, ¬ B t →
        (cMk KA).dualMap c (Pi.single t 1) = 0 := by
      apply (K.abgk A hAK _).mp
      exact ⟨d, hdz.trans hcz.symm⟩
    obtain ⟨r, _hr, hb⟩ := q1q KA B
      k9 hconn c (by
        intro t ht
        apply Eq.trans _ (hsupport t ht)
        congr 1
        funext q
        by_cases hq : q = t <;> simp [hq])
    rw [← hcz, hb]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    constructor
    · exact ⟨cWf AA, q7T AA f9Y,
        K.abgj A hAK⟩
    · exact ⟨eCP KA, q1r KA B k9⟩
end Geometry.SimplicialComplex
end
section
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : Qi V)
  (T : SimpleGraph V)
  (k9 : ∀ e : Edge A, (azV A e).card = 2)
theorem q8a
    (s : (ayq A T).edgeSet) (q : Triangle A) (hq : q ∈ s.val) :
    (br2 A T k9 s).val.val ⊆ q.val := by
  classical
  change (Classical.choose (mW0 A T s).exists).val ⊆ q.val
  exact (Classical.choose_spec (mW0 A T s).exists).2 q hq
open Classical in
theorem mW8
    (s : (ayq A T).edgeSet) :
    azV A (br2 A T k9 s).val =
      s.val.toFinset :=
  mW1 A T k9 s _
    (q8a A T k9 s)
noncomputable def cWg :
    Triangle A ⊕ (ayq A T).edgeSet → A.faces
  | Sum.inl q => ⟨q.val, q.property.1⟩
  | Sum.inr s => ⟨(br2 A T k9 s).val.val,
      (br2 A T k9 s).val.property.1⟩
theorem iUv (q : Triangle A) :
    (cWg A T k9 (Sum.inl q)).val.card = 3 := q.property.2
theorem f93 (s : (ayq A T).edgeSet) :
    (cWg A T k9 (Sum.inr s)).val.card = 2 :=
  (br2 A T k9 s).val.property.2
theorem q8b : Function.Injective (cWg A T k9) := by
  intro x y h
  rcases x with q | s <;> rcases y with r | t
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun f : A.faces => f.val) h))
  · have hc := congrArg (fun f : A.faces => f.val.card) h
    rw [iUv, f93] at hc
    omega
  · have hc := congrArg (fun f : A.faces => f.val.card) h
    rw [f93, iUv] at hc
    omega
  · apply congrArg Sum.inr
    apply (br2 A T k9).injective
    exact Subtype.ext (Subtype.ext (congrArg (fun f : A.faces => f.val) h))
private theorem q8c
    (q : Triangle A) (s : (ayq A T).edgeSet) :
    A.dZj.Adj (cWg A T k9 (Sum.inr s))
      (cWg A T k9 (Sum.inl q)) ↔ q ∈ s.val := by
  classical
  rw [A.kkn _ _ (by
    rw [f93, iUv]
    omega)]
  change (br2 A T k9 s).val.val ⊆ q.val ↔ q ∈ s.val
  have h := mW8 A T k9 s
  calc
    _ ↔ q ∈ azV A (br2 A T k9 s).val := by
      simp only [azV, Finset.mem_filter, Finset.mem_univ, true_and]
    _ ↔ q ∈ s.val := by rw [h, Sym2.mem_toFinset]
noncomputable def q8d :
    (ayq A T).bHc ↪g A.dZj where
  toFun := cWg A T k9
  inj' := q8b A T k9
  map_rel_iff' := by
    intro x y
    rcases x with q | s <;> rcases y with r | t
    · exact iff_false_intro (A.iUw _ _ (by
        change (cWg A T k9 (Sum.inl q)).val.card =
          (cWg A T k9 (Sum.inl r)).val.card
        rw [iUv, iUv]))
    · exact (A.dZj.adj_comm _ _).trans
        (q8c A T k9 q t)
    · exact q8c A T k9 r s
    · exact iff_false_intro (A.iUw _ _ (by
        change (cWg A T k9 (Sum.inr s)).val.card =
          (cWg A T k9 (Sum.inr t)).val.card
        rw [f93, f93]))
end PreAbstractSimplicialComplex.afK
end
section
open Set Metric Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem IsOpen.bYC {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
      x ∈ interior K.space ∧ K.space ⊆ U := by
  obtain ⟨K, hK, hcv, hxK⟩ :=
    (isCompact_singleton : Qe ({x} : Set E)).bYC
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hcompact := (K.adC hK).image
    (continuous_id.sub continuous_const : Qg (fun y : E => y - x))
  obtain ⟨R, hR, hbound⟩ := hcompact.isBounded.exists_pos_norm_lt
  let t := ε / (R + 1)
  have ht : 0 < t := div_pos hε (by linarith)
  let H :=
    (AffineEquiv.homothetyUnitsMulHom x (Units.mk0 t ht.ne')).toContinuousAffineEquiv
  have anh (y : E) : H y = t • (y - x) + x := rfl
  have hHx : H x = x := by rw [anh]; simp
  have hf := K.wY H.toContinuousAffineMap
  let L := hf.afc H.injective.injOn
  have oD : L.space = H '' K.space := hf.akX H.injective.injOn
  refine ⟨L, hf.apx H.injective.injOn hK, ?_, ?_, ?_⟩
  · rw [oD]
    exact hcv.affine_image H.toAffineEquiv.toAffineMap
  · rw [oD]
    exact H.toHomeomorph.isOpenMap.image_interior_subset K.space
      ⟨x, hxK (mem_singleton x), hHx⟩
  · rw [oD]
    rintro _ ⟨y, hy, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, anh, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hyR := hbound (y - x) (mem_image_of_mem (fun z : E => z - x) hy)
    have hmul : t * (R + 1) = ε := div_mul_cancel₀ _ (by linarith : R + 1 ≠ 0)
    nlinarith
end Set
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem fF.rGO
    {f : E → F} {s : Set E} (hf : fF f s)
    {ι : Type*} [Finite ι] (a : ι → ℝ →ᴬ[ℝ] E)
    (ha : ∀ i, MapsTo (a i) (Icc (0 : ℝ) 1) s) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      t (Fin.last (n + 1)) = 1 ∧
      ∀ (i : ι) (j : Fin (n + 1)), ∃ A : ℝ →ᴬ[ℝ] F,
        EqOn (f ∘ a i) A (Icc (t j.castSucc) (t j.succ)) := by
  classical
  let := Fintype.ofFinite ι
  choose B hB hB0 hB1 oA using fun i => hf.acZA (a i) (ha i)
  let T := Finset.univ.biUnion B ∪ {0, 1}
  have hBT (i : ι) : (B i : Set ℝ) ⊆ T := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hB i hxi
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨n, t, ht, ht0, ht1, hrange, o8⟩ := T.iUL zero_lt_one hT
    (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨n, t, ht, ht0, ht1, fun i j => ?_⟩
  have hmem (k : Fin (n + 2)) : t k ∈ Icc (0 : ℝ) 1 :=
    hT (hrange ▸ mem_range_self k)
  exact oA i _ _ (hmem j.castSucc).1 (hmem j.succ).2
    (ht Fin.castSucc_lt_succ) ((o8 j).mono_right (hBT i))
end Geometry
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem rM3 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s t : Set E} (hs : Qe s) (ht : Qe t)
    (hscv : Convex ℝ s) (diB : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : E) ∈ interior t)
    (oD : K.space = frontier s)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : t = {x | ∀ i, L i x ≤ 1})
    (P : Finset E) (hP : (P : Set E) ⊆ frontier s) :
    ∃ e : frontier s ≃ₜ frontier t, e.f8 ∧
      ∀ p : frontier s, (p : E) ∈ P → (e p : E) = (gauge t p)⁻¹ • (p : E) := by
  classical
  obtain ⟨J, hJ, hJK, ac2d⟩ := K.g0E hK
    (fun i => -(L i).toAffineMap)
  obtain ⟨D, hD, hDJ, hPv⟩ := J.e1E hJ P
    (by simpa only [hJK.aaN, oD] using hP)
  have hDK := hDJ.trans hJK
  have hmin (u : Finset E) (hu : u ∈ D.faces) :
      ∃ i, ∀ x ∈ convexHull ℝ (u : Set E), ∀ j, -L i x ≤ -L j x := by
    obtain ⟨v, hv, huv⟩ := hDJ.bDU u hu
    obtain ⟨i, hi⟩ := ac2d v hv
    exact ⟨i, fun x hx j => hi x (huv hx) j⟩
  have hDs : D.space = frontier s := hDK.aaN.trans oD
  have hlin := D.cLu hscv hs0 hDs.subset
  have hinj : InjOn (normalize : E → E) D.space :=
    hscv.bNb hs0 |>.mono hDs.subset
  let r : E → ℝ := fun x => (gauge t x)⁻¹
  have hrad (x : E) (hx : x ∈ D.space) : 0 < r x ∧ r x • x ∈ frontier t := by
    apply ht.c5G diB ht0
    intro he
    have hxf : x ∈ frontier s := hDs ▸ hx
    exact hxf.2 (he ▸ hs0)
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hrad x (D.vertices_subset_space hx)).1
  let R := D.cxv hlin hinj r hr
  have aJ4 : R.space ⊆ frontier t := by
    intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hyu
    obtain ⟨i, hi⟩ := hmin u hu
    have aeu (v : E) (hv : v ∈ u) : L i (r v • v) = 1 := by
      apply i4Y L hL
        (hr v (D.ala hu hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hrad v (D.subset_space hu hv)).2
    have hyT : y ∈ t := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact ht.isClosed.frontier_subset (hrad v (D.subset_space hu hv)).2) diB hyu
    have hyi : L i y = 1 := (L i).g0v (by
      rintro _ ⟨v, hv, rfl⟩
      exact aeu v hv) y hyu
    rw [hrep, eEE L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyT, i, hyi⟩
  have hRs : R.space = frontier t := by
    apply Subset.antisymm aJ4
    intro y hy
    have hy0 : y ≠ 0 := fun he => hy.2 (he ▸ ht0)
    obtain ⟨x, hx, hxy⟩ := hs.nmc hscv hs0 hy0
    have hxD : x ∈ D.space := hDs.symm ▸ hx
    have hnorm : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space := by
      rw [D.ge1 hlin hinj r hr]
      exact ⟨x, hxD, hxy⟩
    obtain ⟨z, hz, hzy⟩ := hnorm
    exact (diB.bNb ht0 (aJ4 hz) hy hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.geW hD hlin hinj r hr
  have he : e.f8 := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDs.symm).trans (e.trans (Homeomorph.setCongr hRs)),
    he.setCongr hDs hRs, ?_⟩
  intro p hp
  change (e ⟨p, hDs.symm ▸ p.property⟩ : E) = (gauge t p)⁻¹ • (p : E)
  rw [hef]
  exact hfv (hPv hp)
theorem ac2e (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s t : Set E} (hs : Qe s) (ht : Qe t)
    (hscv : Convex ℝ s) (diB : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : E) ∈ interior t)
    (oD : K.space = frontier s)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : t = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : frontier s ≃ₜ frontier t, e.f8 := by
  obtain ⟨e, he, _⟩ := K.rM3 hK hs ht
    hscv diB hs0 ht0 oD L hL hrep ∅ (by simp)
  exact ⟨e, he⟩
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem ac03 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s t : Set E} (hs : Qe s) (ht : Qe t)
    (hscv : Convex ℝ s) (diB : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : E) ∈ interior t)
    (oD : K.space = frontier s)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : t = {x | ∀ i, L i x ≤ 1}) :
    ∃ D : SimplicialComplex ℝ E, D.faces.Finite ∧ D.aqi K ∧
      ∃ f : E → E, D.n9 f ∧
        EqOn f (fun x => (gauge t x)⁻¹ • x) D.vertices ∧
        ∃ e : frontier s ≃ₜ frontier t, e.f8 ∧
          ∀ x : frontier s, (e x : E) = f x := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.g0E hK
    (fun i => -(L i).toAffineMap)
  have hDs : D.space = frontier s := hDK.aaN.trans oD
  have hlin := D.cLu hscv hs0 hDs.subset
  have hinj : InjOn (normalize : E → E) D.space :=
    hscv.bNb hs0 |>.mono hDs.subset
  let r : E → ℝ := fun x => (gauge t x)⁻¹
  have hrad (x : E) (hx : x ∈ D.space) : 0 < r x ∧ r x • x ∈ frontier t := by
    apply ht.c5G diB ht0
    intro he
    have hxf : x ∈ frontier s := hDs ▸ hx
    exact hxf.2 (he ▸ hs0)
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hrad x (D.vertices_subset_space hx)).1
  let R := D.cxv hlin hinj r hr
  have aJ4 : R.space ⊆ frontier t := by
    intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hyu
    obtain ⟨i, hi⟩ := hmin u hu
    have aeu (v : E) (hv : v ∈ u) : L i (r v • v) = 1 := by
      apply i4Y L hL
        (hr v (D.ala hu hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hrad v (D.subset_space hu hv)).2
    have hyT : y ∈ t := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact ht.isClosed.frontier_subset (hrad v (D.subset_space hu hv)).2) diB hyu
    have hyi : L i y = 1 := (L i).g0v (by
      rintro _ ⟨v, hv, rfl⟩
      exact aeu v hv) y hyu
    rw [hrep, eEE L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyT, i, hyi⟩
  have hRs : R.space = frontier t := by
    apply Subset.antisymm aJ4
    intro y hy
    have hy0 : y ≠ 0 := fun he => hy.2 (he ▸ ht0)
    obtain ⟨x, hx, hxy⟩ := hs.nmc hscv hs0 hy0
    have hxD : x ∈ D.space := hDs.symm ▸ hx
    have hnorm : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space := by
      rw [D.ge1 hlin hinj r hr]
      exact ⟨x, hxD, hxy⟩
    obtain ⟨z, hz, hzy⟩ := hnorm
    exact (diB.bNb ht0 (aJ4 hz) hy hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.geW hD hlin hinj r hr
  have he : e.f8 := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨D, hD, hDK, f, hf, hfv,
    (Homeomorph.setCongr hDs.symm).trans (e.trans (Homeomorph.setCongr hRs)),
    he.setCongr hDs hRs, ?_⟩
  intro x
  exact hef ⟨x, hDs.symm ▸ x.property⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem IsCompact.rmv {s : Set E}
    (hs : Qe s) (hcv : Convex ℝ s) (L : E →ₗ[ℝ] ℝ)
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F) (hleft : Function.LeftInverse r a)
    (hright : LeftInvOn a r {x | L x = 1}) (ha : ∀ y, L (a y) = 1)
    (hne : (interior s ∩ {x | L x = 1}).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (oD : K.space = s ∩ {x | L x = 1}) :
    c8 F (s ∩ {x | L x = 1}) (frontier s ∩ {x | L x = 1}) := by
  let T := s ∩ {x | L x = 1}
  let C := a ⁻¹' s
  have hrC : r '' T = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ s
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, ha y⟩, hleft y⟩
  have hT : Qe T := hs.inter_right
    (isClosed_eq L.continuous_of_finiteDimensional continuous_const)
  have hC : Qe C := hrC ▸ hT.image r.continuous
  have a3t : Convex ℝ C := hcv.affine_preimage a.toAffineMap
  obtain ⟨w, hwS, hwL⟩ := hne
  have hrange : ∃ y, a y ∈ interior s :=
    ⟨r w, by rw [hright hwL]; exact hwS⟩
  have aYC : (interior C).Nonempty := by
    obtain ⟨y, hy⟩ := hrange
    exact ⟨y, preimage_interior_subset_interior_preimage a.continuous hy⟩
  have hf : fF r T :=
    ⟨K, hK, oD, K.wY r⟩
  have hinj : InjOn r T := fun x hx y hy hxy => by
    have h := congrArg a hxy
    rwa [hright hx.2, hright hy.2] at h
  obtain ⟨e, he, hval⟩ := hf.akI hinj
  let G := (Homeomorph.setCongr (rfl : T = T)).trans (e.trans (Homeomorph.setCongr hrC))
  have axV (x : T) : (G x : F) = r x := hval x
  refine ⟨fun x hx => ⟨hs.isClosed.frontier_subset hx.1, hx.2⟩,
    C, hC, a3t, aYC, G, he.setCongr rfl hrC, fun x => ?_⟩
  rw [axV, a.gRQ hs.isClosed hcv hrange]
  change ((x : E) ∈ frontier s ∧ L (x : E) = 1) ↔ a (r x) ∈ frontier s
  rw [hright x.property.2]
  exact and_iff_left x.property.2
end Set
end
section
open Set NormedSpace
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem IsCompact.gXx
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (A B : E →ₗ[ℝ] ℝ)
    {v : E} (hAv : A v = 0) (hBv : 0 < B v) :
    ∃ p q : E, p ∈ frontier C ∧ q ∈ interior C ∧
      A p = 0 ∧ 0 < B p ∧ A q = 0 ∧ 0 < B q := by
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, map_zero] at hBv
    exact lt_irrefl 0 hBv
  obtain ⟨hr, hp⟩ := hC.c5G hcv hzero hv
  let p : E := (gauge C v)⁻¹ • v
  have hAp : A p = 0 := by
    dsimp [p]
    rw [map_smul, hAv, smul_zero]
  have hBp : 0 < B p := by
    dsimp [p]
    rw [map_smul, smul_eq_mul]
    exact mul_pos hr hBv
  have hq : midpoint ℝ (0 : E) p ∈ interior C :=
    hcv.openSegment_interior_self_subset_interior hzero
      (hC.isClosed.frontier_subset hp) (midpoint_mem_openSegment 0 p)
  have hmid (L : E →ₗ[ℝ] ℝ) : L (midpoint ℝ (0 : E) p) = L p / 2 := by
    rw [midpoint_eq_smul_add]
    simp only [map_smul, map_add, map_zero, zero_add, invOf_eq_inv, smul_eq_mul]
    ring
  refine ⟨p, midpoint ℝ (0 : E) p, hp, hq, hAp, hBp, ?_, ?_⟩
  · rw [hmid, hAp, zero_div]
  · rw [hmid]
    exact half_pos hBp
theorem Convex.klq
    {C : Set ((ℝ × ℝ) × ℝ)} (hcv : Convex ℝ C)
    (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (haC : ((0, a), 0) ∈ frontier C) (hbC : ((0, b), 0) ∈ frontier C) :
    frontier C ∩ {x | x.1.1 = 0 ∧ x.2 = 0} =
      {((0, a), 0), ((0, b), 0)} := by
  apply Subset.antisymm
  · intro x hx
    have hx0 : x ≠ 0 := fun heq => hx.1.2 (heq ▸ hzero)
    have hy0 : x.1.2 ≠ 0 := by
      intro hy
      exact hx0 (Prod.ext (Prod.ext hx.2.1 hy) hx.2.2)
    have hdecomp (r : ℝ) (hr : r ≠ 0) :
        x = (x.1.2 / r) • (((0, r), 0) : (ℝ × ℝ) × ℝ) := by
      apply Prod.ext
      · apply Prod.ext
        · simpa only [Prod.smul_fst, smul_eq_mul, mul_zero] using hx.2.1
        · simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
            (div_mul_cancel₀ x.1.2 hr).symm
      · simpa only [Prod.smul_snd, smul_eq_mul, mul_zero] using hx.2.2
    rcases lt_or_gt_of_ne hy0 with bTc | hypos
    · have heq : x = ((0, a), 0) := by
        apply hcv.bNb hzero hx.1 haC
        rw [hdecomp a ha.ne, normalize_smul_of_pos (div_pos_of_neg_of_neg bTc ha)]
      exact Or.inl heq
    · have heq : x = ((0, b), 0) := by
        apply hcv.bNb hzero hx.1 hbC
        rw [hdecomp b hb.ne', normalize_smul_of_pos (div_pos hypos hb)]
      exact Or.inr heq
  · rintro x (rfl | rfl)
    · exact ⟨haC, rfl, rfl⟩
    · exact ⟨hbC, rfl, rfl⟩
end
section
open Set Geometry
namespace Set
theorem rbn (i j : ℕ) :
    segment ℝ (i : ℝ) (i + 1) ∩ segment ℝ (j : ℝ) (j + 1) ⊆
      convexHull ℝ (({(i : ℝ), (i : ℝ) + 1} : Set ℝ) ∩ {(j : ℝ), (j : ℝ) + 1}) := by
  intro x hx
  have hi : x ∈ Icc (i : ℝ) (i + 1) :=
    (segment_eq_Icc (by linarith : (i : ℝ) ≤ i + 1)) ▸ hx.1
  have hj : x ∈ Icc (j : ℝ) (j + 1) :=
    (segment_eq_Icc (by linarith : (j : ℝ) ≤ j + 1)) ▸ hx.2
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    apply subset_convexHull ℝ _
    exact ⟨Or.inr (by change x = (i : ℝ) + 1; linarith [hi.2, hj.1]),
      Or.inl (by linarith [hi.2, hj.1])⟩
  · simpa only [inter_self, convexHull_pair] using hx.1
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hji)
    apply subset_convexHull ℝ _
    exact ⟨Or.inl (by linarith [hj.2, hi.1]),
      Or.inr (by change x = (j : ℝ) + 1; linarith [hj.2, hi.1])⟩
theorem mYV (n : ℕ) :
    (⋃ i : Fin (n + 1), segment ℝ (i.val : ℝ) (i.val + 1)) = Icc 0 (n + 1 : ℝ) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [segment_eq_Icc (by linarith : (i.val : ℝ) ≤ i.val + 1)] at hi
    have hin : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact ⟨(Nat.cast_nonneg i.val).trans hi.1, by linarith [hi.2]⟩
  · intro hx
    by_cases htop : x = (n : ℝ) + 1
    · refine ⟨Fin.last n, ?_⟩
      rw [segment_eq_Icc (by simp : ((Fin.last n).val : ℝ) ≤ (Fin.last n).val + 1)]
      simp [htop]
    · have hxn : x < (n + 1 : ℕ) := by push_cast; exact lt_of_le_of_ne hx.2 htop
      let i : Fin (n + 1) := ⟨Nat.floor x, (Nat.floor_lt hx.1).mpr hxn⟩
      refine ⟨i, ?_⟩
      rw [segment_eq_Icc (by linarith : (i.val : ℝ) ≤ i.val + 1)]
      exact ⟨Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem ftg (p : Fin (n + 2) → E)
    (hp : Function.Injective p)
    (hinter : ∀ i j : Fin (n + 1),
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) :
    c8 ℝ (⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
      {p 0, p (Fin.last (n + 1))} := by
  have hne (i : Fin (n + 1)) : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have hcover (v : Fin (n + 2)) :
      ∃ i : Fin (n + 1), v = i.castSucc ∨ v = i.succ := by
    by_cases hv : v.val = 0
    · exact ⟨0, Or.inl (Fin.ext hv)⟩
    · exact ⟨⟨v.val - 1, by omega⟩, Or.inr (Fin.ext (by simp; omega))⟩
  have ac1D : Function.Injective (fun i : Fin (n + 2) => (i.val : ℝ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  have ac1E (i j : Fin (n + 1)) :
      segment ℝ (i.castSucc.val : ℝ) i.succ.val ∩
        segment ℝ (j.castSucc.val : ℝ) j.succ.val ⊆
          convexHull ℝ (({(i.castSucc.val : ℝ), (i.succ.val : ℝ)} : Set ℝ) ∩
            {(j.castSucc.val : ℝ), (j.succ.val : ℝ)}) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      rbn i.val j.val
  have hsource : (⋃ i : Fin (n + 1), segment ℝ (i.castSucc.val : ℝ) (i.succ.val : ℝ)) =
      Icc 0 (n + 1 : ℝ) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      mYV n
  have hex := SimplicialComplex.rbo
    (fun i : Fin (n + 1) => i.castSucc) (fun i => i.succ) hne hcover
    (fun i : Fin (n + 2) => (i.val : ℝ)) p ac1D hp ac1E hinter
  rw [hsource] at hex
  obtain ⟨f, e, he, hfv, hef⟩ := hex
  obtain ⟨g, hg, heg⟩ := he
  have hf : fF f (Icc 0 (n + 1 : ℝ)) :=
    hg.congr (fun x hx => (heg ⟨x, hx⟩).symm.trans (hef ⟨x, hx⟩))
  have hfi : InjOn f (Icc 0 (n + 1 : ℝ)) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  have himage : f '' Icc 0 (n + 1 : ℝ) =
      ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property,
        (hef _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  have hf0 : f 0 = p 0 := by simpa using hfv 0
  have bRR : f (n + 1 : ℝ) = p (Fin.last (n + 1)) := by
    simpa only [Fin.val_last, Nat.cast_add, Nat.cast_one] using hfv (Fin.last (n + 1))
  have hn : (0 : ℝ) < n + 1 := by positivity
  simpa only [himage, image_pair, hf0, bRR] using
    (aa2 hn).image hf hfi
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aDH
    {s : Set E} {a b : E} (hs : c8 ℝ s {a, b}) (hab : a ≠ b) :
    ∃ e : Icc (0 : ℝ) 1 ≃ₜ s, e.f8 ∧
      (e ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) = a ∧
      (e ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) = b := by
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  let J := K.aVZ (Icc (0 : ℝ) 1)
  have hJ : J.faces.Finite := K.a8i _ hK
  have hJs : J.space = ({0, 1} : Set ℝ) := by
    rw [K.a8j isClosed_Icc (convex_Icc _ _)
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one) hKI,
      frontier_Icc zero_le_one]
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap a b
  have hf : fF f ({0, 1} : Set ℝ) :=
    ⟨J, hJ, hJs, J.wY f⟩
  have hfinj : InjOn f ({0, 1} : Set ℝ) := (AffineMap.lineMap_injective ℝ hab).injOn
  have himage : f '' ({0, 1} : Set ℝ) = {a, b} := by
    have hzero : f (0 : ℝ) = a := by
      dsimp only [f]
      change AffineMap.lineMap (k := ℝ) a b (0 : ℝ) = a
      exact AffineMap.lineMap_apply_zero a b
    have hone : f (1 : ℝ) = b := by
      dsimp only [f]
      change AffineMap.lineMap (k := ℝ) a b (1 : ℝ) = b
      exact AffineMap.lineMap_apply_one a b
    simp only [image_pair, hzero, hone]
  obtain ⟨F, hF, aos⟩ := hf.akI hfinj
  let d := F.trans (Homeomorph.setCongr himage)
  have hd : d.f8 := ⟨f, hf, fun x => aos x⟩
  obtain ⟨e, he, fq, _⟩ := hI.exists_extension hs d hd
  refine ⟨e, he, ?_, ?_⟩
  · have h := congrArg Subtype.val (fq ⟨0, by simp⟩)
    change (e ⟨0, _⟩ : E) = (F ⟨0, _⟩ : E) at h
    exact h.trans ((aos ⟨0, by simp⟩).trans (AffineMap.lineMap_apply_zero a b))
  · have h := congrArg Subtype.val (fq ⟨1, by simp⟩)
    change (e ⟨1, _⟩ : E) = (F ⟨1, _⟩ : E) at h
    exact h.trans ((aos ⟨1, by simp⟩).trans (AffineMap.lineMap_apply_one a b))
end Set
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X]
theorem c8.qWk
    {C b q : Set X} (hC : c8 E C b) (hqb : q ⊆ b) :
    IsConnected (C \ q) := by
  apply hC.bnp.subset_closure
    (sdiff_subset_sdiff_right hqb)
  rw [hC.closure_sdiff]
  exact sdiff_subset
theorem c8.kfP
    {C b q : Set X} (hC : c8 E C b) (hqb : q ⊆ b) :
    closure (C \ q) = C := by
  apply Subset.antisymm (closure_minimal sdiff_subset hC.isCompact.isClosed)
  calc
    C = closure (C \ b) := hC.closure_sdiff.symm
    _ ⊆ closure (C \ q) := closure_mono (sdiff_subset_sdiff_right hqb)
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem f8.nkP
    {B : Set E} {T : Set F} {upper : E → ℝ}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : F → ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2) {c : ℝ} (hc : 0 ≤ c) :
    ∃ L : {x : E | x ∈ B ∧ c ≤ upper x} ≃ₜ (T ∩ {y | A y = c} : Set F),
      L.f8 ∧ ∀ x,
        (L x : F) = C ⟨((x : E), c), x.property.1, hc, x.property.2⟩ := by
  have hcopy := hC
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hcopy
  obtain ⟨G, hG, axV⟩ :=
    K.rJP (lower := fun _ => 0) (upper := upper) hK hKs c
  have hdom : {x : E | x ∈ B ∧ c ∈ Icc 0 (upper x)} =
      {x : E | x ∈ B ∧ c ≤ upper x} := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, hc, true_and]
  have adi : K.space ∩ {p : E × ℝ | p.2 = c} =
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ∩ {p | p.2 = c} := by
    rw [hKs]
  let G' := (Homeomorph.setCongr hdom.symm).trans (G.trans (Homeomorph.setCongr adi))
  have hG' : G'.f8 := hG.setCongr hdom adi
  have acTq (x : {x : E | x ∈ B ∧ c ≤ upper x}) :
      (G' x : E × ℝ) = ((x : E), c) := axV ⟨x, hdom.symm ▸ x.property⟩
  obtain ⟨L, hL, daM⟩ := hC.rJ1 ju G' hG'
  refine ⟨L, hL, fun x => (daM x).trans ?_⟩
  apply congrArg (fun p => (C p : F))
  exact Subtype.ext (acTq x)
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acTh
    {B T : Set E} {upper : E → ℝ} (du3 : fF upper B)
    (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    {q : E} (hq : q ∈ B) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x) :
    ∃ (f : E → E) (Q : SimplicialComplex ℝ E), fF f B ∧
      InjOn f B ∧
      (∀ x (hx : x ∈ B),
        f x = (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩ : E)) ∧
      Q.faces.Finite ∧ Q.space = f '' B ∧ Q.space ⊆ T ∧
      (∀ x ∈ B, A (f x) = upper x) ∧ Q.space ∩ {x | A x = 0} = {q} := by
  obtain ⟨g, hg, ag6⟩ := hC
  let f : E → E := fun x => g (x, upper x)
  have aeh (x : E) (hx : x ∈ B) :
      f x = (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩ : E) :=
    (ag6 ⟨(x, upper x), hx, j4 x hx, le_rfl⟩).symm
  have hf : fF f B :=
    hg.comp du3.graph (fun x hx => ⟨hx, j4 x hx, le_rfl⟩)
  have hfinj : InjOn f B := by
    intro x hx y hy hxy
    rw [aeh x hx, aeh y hy] at hxy
    exact congrArg Prod.fst (congrArg Subtype.val (C.injective (Subtype.ext hxy)))
  have bJQ (x : E) (hx : x ∈ B) : A (f x) = upper x := by
    rw [aeh x hx]
    exact ju _
  have hfq : f q = q := (aeh q hq).trans (acR _ ajO)
  obtain ⟨J, hJ, hJs, q7⟩ := hf
  have nkW : InjOn f J.space := hJs.symm ▸ hfinj
  let Q := q7.afc nkW
  have b0x : Q.space = f '' B := by
    rw [q7.akX nkW, hJs]
  refine ⟨f, Q, ⟨J, hJ, hJs, q7⟩, hfinj, aeh,
    q7.apx nkW hJ, b0x, ?_, bJQ, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := b0x ▸ hy
    rw [aeh x hx]
    exact (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩).property
  · ext y
    constructor
    · rintro ⟨hy, hyzero⟩
      obtain ⟨x, hx, rfl⟩ := b0x ▸ hy
      have hux : upper x = 0 := (bJQ x hx).symm.trans hyzero
      have hxq : x = q := by
        by_contra hxq
        exact (hpos x hx hxq).ne' hux
      exact mem_singleton_iff.mpr (hxq ▸ hfq)
    · intro hy
      have hyq : y = q := mem_singleton_iff.mp hy
      subst y
      refine ⟨b0x.symm ▸ (show q ∈ f '' B from ⟨q, hq, hfq⟩), ?_⟩
      exact hfq ▸ (bJQ q hq).trans ajO
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acTw (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    (s : ι → Finset E) (hs : ∀ i, s i ∈ K.faces) (hcard : ∀ i, (s i).card = 3)
    (hinj : Function.Injective s) (S : ι → Set (E × ℝ)) (T : ι → Set E)
    (H : ∀ i, S i ≃ₜ T i) (hH : ∀ i, (H i).f8)
    (hsource : ∀ i (p : S i), (p : E × ℝ).1 ∈ convexHull ℝ (s i : Set E))
    (hzero : ∀ i (p : S i), A (p : E × ℝ).1 = 0)
    (hbound : ∀ i (p : S i), (p : E × ℝ).2 ∈ Icc 0 β)
    (htarget : ∀ i, T i ⊆ convexHull ℝ (s i : Set E))
    (ju : ∀ i (p : S i), A (H i p) = (p : E × ℝ).2)
    (acR : ∀ i (p : S i), (p : E × ℝ).2 = 0 → (H i p : E) = (p : E × ℝ).1)
    (bJg : ∀ i (p : S i), (p : E × ℝ).1 = q → (p : E × ℝ).2 = 0)
    (u6 : ∀ i (e : Finset E), e.card = 2 → e ⊆ s i → ∀ p : S i,
      (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) ↔ (H i p : E) ∈ convexHull ℝ (e : Set E)) :
    ∃ G : (⋃ i, S i) ≃ₜ (⋃ i, T i), G.f8 ∧
      (∀ p, A (G p) = (p : E × ℝ).2) ∧
      (∀ p : (⋃ i, S i), (p : E × ℝ).2 = 0 → (G p : E) = (p : E × ℝ).1) ∧
      ∀ i (p : S i), (G ⟨p, mem_iUnion.mpr ⟨i, p.property⟩⟩ : E) = H i p := by
  have hagree : ∀ i j (p : E × ℝ) (hi : p ∈ S i) (hj : p ∈ S j),
      (H i ⟨p, hi⟩ : E) = H j ⟨p, hj⟩ := by
    intro i j p hi hj
    by_cases hij : i = j
    · subst j
      rfl
    by_cases hpq : p.1 = q
    · have ht0 := bJg i ⟨p, hi⟩ hpq
      exact (acR i ⟨p, hi⟩ ht0).trans (acR j ⟨p, hj⟩ ht0).symm
    have hA : A p.1 ∈ Icc 0 β := by
      rw [hzero i ⟨p, hi⟩]
      exact ⟨le_rfl, hβ⟩
    obtain ⟨e, he, _, hei, hej, hpe, hAe⟩ :=
      K.i3K A hreg (hs i) (hs j)
        (hcard i) (hcard j) (fun h => hij (hinj h))
        (hsource i ⟨p, hi⟩) (hsource j ⟨p, hj⟩) hA hpq
    exact hAe ((u6 i e he hei ⟨p, hi⟩).mp hpe) ((u6 j e he hej ⟨p, hj⟩).mp hpe)
      ((ju i ⟨p, hi⟩).trans (ju j ⟨p, hj⟩).symm)
  have adq : ∀ i j (p : S i), (p : E × ℝ) ∈ S j ↔ (H i p : E) ∈ T j := by
    intro i j p
    by_cases hij : i = j
    · subst j
      exact iff_of_true p.property (H i p).property
    constructor
    · intro hpj
      rw [hagree i j p p.property hpj]
      exact (H j ⟨p, hpj⟩).property
    · intro hxj
      let z : S j := (H j).symm ⟨H i p, hxj⟩
      have hz : (H j z : E) = H i p := congrArg Subtype.val ((H j).apply_symm_apply _)
      have ht : (z : E × ℝ).2 = (p : E × ℝ).2 :=
        (ju j z).symm.trans ((congrArg A hz).trans (ju i p))
      have hbase : (z : E × ℝ).1 = (p : E × ℝ).1 := by
        by_cases hxq : (H i p : E) = q
        · have ht0 : (p : E × ℝ).2 = 0 :=
            (ju i p).symm.trans ((congrArg A hxq).trans hAq)
          exact (acR j z (ht.trans ht0)).symm.trans (hz.trans (acR i p ht0))
        have hxA : A (H i p) ∈ Icc 0 β := by
          rw [ju]
          exact hbound i p
        obtain ⟨e, he, _, hei, hej, hxe, hAe⟩ :=
          K.i3K A hreg (hs i) (hs j)
            (hcard i) (hcard j) (fun h => hij (hinj h))
            (htarget i (H i p).property) (htarget j hxj) hxA hxq
        have hze : (z : E × ℝ).1 ∈ convexHull ℝ (e : Set E) :=
          (u6 j e he hej z).mpr (by rw [hz]; exact hxe)
        have hpe : (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) :=
          (u6 i e he hei p).mpr hxe
        exact hAe hze hpe ((hzero j z).trans (hzero i p).symm)
      have hzp : (z : E × ℝ) = (p : E × ℝ) := Prod.ext hbase ht
      exact hzp ▸ z.property
  obtain ⟨G, hG, hres⟩ := Homeomorph.cwF S T H hH adq hagree
  refine ⟨G, hG, ?_, ?_, hres⟩
  · intro p
    obtain ⟨i, hi⟩ := mem_iUnion.mp p.property
    have hp : (G p : E) = H i ⟨p, hi⟩ := hres i ⟨p, hi⟩
    rw [hp]
    exact ju i ⟨p, hi⟩
  · intro p ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp p.property
    have hp : (G p : E) = H i ⟨p, hi⟩ := hres i ⟨p, hi⟩
    rw [hp]
    exact acR i ⟨p, hi⟩ ht
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def bZf (A : E →ᵃ[ℝ] ℝ) (q w v : E) :
    (ℝ × ℝ) →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w - q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (A.bBC w v)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) q
theorem fzq (A : E →ᵃ[ℝ] ℝ) (q w v : E) (p : ℝ × ℝ) :
    A.bZf q w v p = p.1 • (w - q) + p.2 • A.bBC w v + q := rfl
theorem fy5 (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hq : A q = 0) (hw : A w = 0) (hv : A v ≠ 0) (p : ℝ × ℝ) :
    A (A.bZf q w v p) = p.2 := by
  have hvw : A v ≠ A w := by rwa [hw]
  have hbase : A.linear (w - q) = 0 := by
    have h := A.linearMap_vsub w q
    change A.linear (w - q) = A w - A q at h
    simpa only [hw, hq, sub_self] using h
  rw [fzq]
  change A ((p.1 • (w - q) + p.2 • A.bBC w v) +ᵥ q) = p.2
  rw [map_vadd, map_add, map_smul, map_smul, hbase, kve A hvw, hq]
  change p.1 * 0 + p.2 * 1 + 0 = p.2
  ring
theorem e5M (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0) (hv : A v ≠ 0) :
    Function.Injective (A.bZf q w v) := by
  intro p z hpz
  have ht : p.2 = z.2 := by
    simpa only [fy5 A hq hw hv] using congrArg A hpz
  rw [fzq, fzq, ht] at hpz
  have hs := add_right_cancel (add_right_cancel hpz)
  exact Prod.ext (smul_left_injective ℝ (sub_ne_zero.mpr hqw.symm) hs) ht
theorem ekv (A : E →ᵃ[ℝ] ℝ) (q w v : E) (s : ℝ) :
    A.bZf q w v (s, 0) = lineMap q w s := by
  rw [fzq, lineMap_apply_module']
  simp
theorem ekm (A : E →ᵃ[ℝ] ℝ) (q w v : E)
    (hw : A w = 0) (t : ℝ) :
    A.bZf q w v (1, t) = A.as1 w v t := by
  rw [fzq, as1, hw]
  module
theorem i4E (A : E →ᵃ[ℝ] ℝ) (q w v : E)
    (hw : A w = 0) {β : ℝ} (hβ : 0 < β) :
    A.bZf q w v '' aKz.domain β =
      convexHull ℝ (insert q ({w, A.as1 w v β} : Set E)) := by
  let F := A.bZf q w v
  have h0 : F (0, 0) = q := by
    rw [ekv, lineMap_apply_zero]
  have h1 : F (1, 0) = w := by
    rw [ekv, lineMap_apply_one]
  have h2 : F (1, β) = A.as1 w v β := A.ekm q w v hw β
  change F.toAffineMap '' aKz.domain β = _
  rw [aKz.njZ hβ, F.toAffineMap.image_convexHull]
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    image_insert_eq, image_singleton]
  change convexHull ℝ {F (0, 0), F (1, 0), F (1, β)} = _
  rw [h0, h1, h2]
theorem acS2 (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0) (hv : A v ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    ∃ H : aKz.domain β ≃ₜ
        convexHull ℝ (insert q ({w, A.as1 w v β} : Set E)),
      H.f8 ∧ (∀ p, (H p : E) = A.bZf q w v p) ∧
        ∀ p, A (H p) = (p : ℝ × ℝ).2 := by
  obtain ⟨K, hK, oD⟩ := aKz.nj0 hβ
  have hf : fF (A.bZf q w v) (aKz.domain β) :=
    ⟨K, hK, oD, K.wY _⟩
  obtain ⟨G, hG, axV⟩ := hf.akI
    (A.e5M hqw hq hw hv).injOn
  let H := (Homeomorph.setCongr (rfl : aKz.domain β = aKz.domain β)).trans
    (G.trans (Homeomorph.setCongr (A.i4E q w v hw hβ)))
  refine ⟨H, hG.setCongr rfl (A.i4E q w v hw hβ), axV, fun p => ?_⟩
  change A (G p) = (p : ℝ × ℝ).2
  rw [axV]
  exact A.fy5 hq hw hv p
theorem acS3 (A : E →ᵃ[ℝ] ℝ) (q : E) {w v : E}
    (hw : A w = 0) (hv : 0 < A v) {β : ℝ} (hβ : 0 < β) (hβv : β ≤ A v) :
    convexHull ℝ (insert q ({w, A.as1 w v β} : Set E)) ⊆
      convexHull ℝ (insert q ({w, v} : Set E)) := by
  have he : A.as1 w v β ∈ segment ℝ w v := by
    rw [d0W]
    apply lineMap_mem_segment
    rw [hw, sub_zero, sub_zero]
    exact ⟨div_nonneg hβ.le hv.le, (div_le_one hv).mpr hβv⟩
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) he
end AffineMap
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rMv
    (A : E →ᵃ[ℝ] ℝ) {x y : E} {α β : ℝ}
    (hαβ : α < β) (hx : A x = α) (hy : A y = β) :
    ∃ d : Icc α β ≃ₜ segment ℝ x y, d.f8 ∧
      (∀ t, A (d t) = (t : ℝ)) ∧
      (d ⟨α, ⟨le_rfl, hαβ.le⟩⟩ : E) = x ∧
      (d ⟨β, ⟨hαβ.le, le_rfl⟩⟩ : E) = y := by
  have hxy : x ≠ y := by
    intro heq
    have h := congrArg A heq
    rw [hx, hy] at h
    exact hαβ.ne h
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x y
  let g : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap α β
  have hf : fF f (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY f⟩
  have hg : fF g (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY g⟩
  have aNM : f '' Icc (0 : ℝ) 1 = segment ℝ x y := by
    change AffineMap.lineMap (k := ℝ) x y '' Icc (0 : ℝ) 1 = segment ℝ x y
    exact (segment_eq_image_lineMap ℝ x y).symm
  have ax9 : g '' Icc (0 : ℝ) 1 = Icc α β := by
    change AffineMap.lineMap (k := ℝ) α β '' Icc (0 : ℝ) 1 = Icc α β
    rw [← segment_eq_image_lineMap, segment_eq_Icc hαβ.le]
  have rMw := hf.akI (lineMap_injective ℝ hxy).injOn
  rw [aNM] at rMw
  obtain ⟨F, hF, aos⟩ := rMw
  have rMx := hg.akI (lineMap_injective ℝ hαβ.ne).injOn
  rw [ax9] at rMx
  obtain ⟨G, hG, axV⟩ := rMx
  have hG0 : G ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = ⟨α, ⟨le_rfl, hαβ.le⟩⟩ := by
    apply Subtype.ext
    rw [axV]
    exact lineMap_apply_zero α β
  have hG1 : G ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = ⟨β, ⟨hαβ.le, le_rfl⟩⟩ := by
    apply Subtype.ext
    rw [axV]
    exact lineMap_apply_one α β
  refine ⟨G.symm.trans F, hG.symm.trans hF, ?_, ?_, ?_⟩
  · intro t
    change A (F (G.symm t)) = (t : ℝ)
    rw [aos]
    change A (AffineMap.lineMap x y (G.symm t : ℝ)) = (t : ℝ)
    rw [A.apply_lineMap, hx, hy]
    simpa only [g, ContinuousAffineMap.coe_lineMap_eq, G.apply_symm_apply]
      using (axV (G.symm t)).symm
  · change (F (G.symm ⟨α, ⟨le_rfl, hαβ.le⟩⟩) : E) = x
    rw [← hG0, G.symm_apply_apply, aos]
    exact lineMap_apply_zero x y
  · change (F (G.symm ⟨β, ⟨hαβ.le, le_rfl⟩⟩) : E) = y
    rw [← hG1, G.symm_apply_apply, aos]
    exact lineMap_apply_one x y
end AffineMap
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acZ0
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E), e.f8 := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.g0E hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.i4s aS4
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    bc9.mono hDK.aaN.subset
  have asP : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).b8f hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have cW (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.c5G hcv hzero (fun he => asP (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (cW x (D.vertices_subset_space hx)).1
  let R := D.cxv hlin hrad r hr
  have aJ4 : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have aeu (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply i4Y L hL
        (hr v (D.ala hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (cW v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (cW v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).g0v (by
      rintro _ ⟨v, hv, rfl⟩
      exact aeu v hv) y hys
    rw [hrep, eEE L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have fzu : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.ge1 hlin hrad r hr, hDK.aaN]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨aJ4 hy, fzu ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, i4Z⟩
      have hym : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space :=
        fzu.symm ▸ i4Z
      obtain ⟨z, hz, hzy⟩ := hym
      exact (hcv.bNb hzero (aJ4 hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, _, hef, _⟩ :=
    D.geW hD hlin hrad r hr
  have he : e.f8 := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  exact ⟨(Homeomorph.setCongr hDK.aaN.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.aaN hRs⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry bD2
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def fzr (A : E →ᵃ[ℝ] ℝ)
    (v u w : E) (α β : ℝ) : (ℝ × ℝ) →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A.bBC v w - A.bBC v u) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((β - α) • A.bBC v u)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) ((α - A v) • A.bBC v u + v)
theorem gfu (A : E →ᵃ[ℝ] ℝ) (v u w : E) (α β : ℝ) (q : ℝ × ℝ) :
    A.fzr v u w α β q =
      q.1 • (A.bBC v w - A.bBC v u) +
        (α - A v + (β - α) * q.2) • A.bBC v u + v := by
  change q.1 • (A.bBC v w - A.bBC v u) +
    q.2 • ((β - α) • A.bBC v u) + ((α - A v) • A.bBC v u + v) = _
  module
theorem nlu (A : E →ᵃ[ℝ] ℝ) {v u w : E}
    (hu : A u ≠ A v) (hw : A w ≠ A v) (α β : ℝ) (q : ℝ × ℝ) :
    A (A.fzr v u w α β q) = α + (β - α) * q.2 := by
  rw [gfu]
  change A ((q.1 • (A.bBC v w - A.bBC v u) +
    (α - A v + (β - α) * q.2) • A.bBC v u) +ᵥ v) = _
  rw [map_vadd, map_add, map_smul, map_sub, map_smul,
    kve A hu, kve A hw]
  change q.1 * (1 - 1) + (α - A v + (β - α) * q.2) * 1 + A v = _
  ring
theorem acVt (A : E →ᵃ[ℝ] ℝ) {v u w : E}
    (hi : AffineIndependent ℝ ![v, u, w])
    (hu : A u ≠ A v) (hw : A w ≠ A v) {α β : ℝ} (hαβ : α ≠ β) :
    Function.Injective (A.fzr v u w α β) := by
  intro p q hpq
  have ht := congrArg A hpq
  rw [nlu A hu hw, nlu A hu hw] at ht
  have hts : p.2 = q.2 :=
    (mul_left_cancel₀ (sub_ne_zero.mpr hαβ.symm)) (add_left_cancel ht)
  rw [gfu, gfu, hts] at hpq
  have hd : A.bBC v w - A.bBC v u ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (A.rJU hi hu))
  exact Prod.ext (smul_left_injective ℝ hd (add_right_cancel (add_right_cancel hpq))) hts
theorem nlr (A : E →ᵃ[ℝ] ℝ) (v u w : E) (α β t : ℝ) :
    A.fzr v u w α β (0, t) =
      A.as1 v u (α + (β - α) * t) := by
  rw [gfu, as1]
  simp only [zero_smul, zero_add]
  congr 2
  ring
theorem nls (A : E →ᵃ[ℝ] ℝ) (v u w : E) (α β t : ℝ) :
    A.fzr v u w α β
        ((β - A v) * t + (α - A v) * (1 - t), t) =
      A.as1 v w (α + (β - α) * t) := by
  rw [gfu, as1]
  module
end AffineMap
end
section
open Set aDv
namespace Polygon
theorem acPy {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (hd : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside)
    (hQ : c8 (ℝ × ℝ) (closure (mk (Fin.snoc u (v 0))).inside)
      ((mk (Fin.snoc u (v 0))).boundary ℝ))
    (hR : c8 (ℝ × ℝ) (closure (mk (Fin.snoc v (u 0))).inside)
      ((mk (Fin.snoc v (u 0))).boundary ℝ)) :
    c8 (ℝ × ℝ) (closure (mk (Fin.append u v)).inside)
      ((mk (Fin.append u v)).boundary ℝ) := by
  let P := mk (Fin.append u v)
  let Q := mk (Fin.snoc u (v 0))
  let R := mk (Fin.snoc v (u 0))
  have ahd : segment ℝ (u 0) (v 0) ∩ P.boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hd hx).1 hxb).elim
  obtain ⟨hsQ, hsR⟩ := i4p u v hP hinj ahd
  obtain ⟨hiQ, hiR⟩ := g0j u v hinj
  obtain ⟨_, hcover, hinter⟩ := nkz u v hP hinj hd
  obtain ⟨e, cdb, heb, hep⟩ := Q.nkA hsQ hiQ hQ
    atV ciL
  obtain ⟨f, asx, hfb, hfp⟩ := R.nkA hsR hiR hR
    aON gTW
  have iJr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap (v 0) (u 0) t ∈ closure Q.inside) :
      (e ⟨AffineMap.lineMap (v 0) (u 0) t, hx⟩ : ℝ × ℝ) =
        AffineMap.lineMap (0, 1) (0, 0) t := by
    simpa [Q, atV] using
      hep t ht (by simpa only [Q, Fin.snoc_last, Fin.snoc_apply_zero] using hx)
  have eAD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap (v 0) (u 0) t ∈ closure R.inside) :
      (f ⟨AffineMap.lineMap (v 0) (u 0) t, hx⟩ : ℝ × ℝ) =
        AffineMap.lineMap (0, 1) (0, 0) t := by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [R, aON, AffineMap.lineMap_apply_one_sub] using
      hfp (1 - t) ht' (by
        simpa only [R, Fin.snoc_last, Fin.snoc_apply_zero,
          AffineMap.lineMap_apply_one_sub] using hx)
  have rJf : segment ℝ (v 0) (u 0) ⊆ closure Q.inside := by
    rw [segment_symm, ← hinter]
    exact inter_subset_left
  have acQb : segment ℝ (v 0) (u 0) ⊆ closure R.inside := by
    rw [segment_symm, ← hinter]
    exact inter_subset_right
  have hei : Function.Injective (fun x => (e x : ℝ × ℝ)) := Subtype.val_injective.comp e.injective
  have hfi : Function.Injective (fun x => (f x : ℝ × ℝ)) := Subtype.val_injective.comp f.injective
  have adq (x : closure Q.inside) :
      (x : ℝ × ℝ) ∈ closure R.inside ↔ (e x : ℝ × ℝ) ∈ convexHull ℝ (range aON) := by
    have hs : (x : ℝ × ℝ) ∈ closure R.inside ↔ (x : ℝ × ℝ) ∈ segment ℝ (v 0) (u 0) := by
      rw [segment_symm, ← hinter]
      exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
    have ht : (e x : ℝ × ℝ) ∈ convexHull ℝ (range aON) ↔
        (e x : ℝ × ℝ) ∈ segment ℝ (0, 1) (0, 0) := by
      rw [← f8L]
      simp only [mem_inter_iff, (e x).property, true_and]
    exact hs.trans ((hei.acL9 rJf iJr x).trans ht.symm)
  have hagree (x : ℝ × ℝ) (hxQ : x ∈ closure Q.inside) (hxR : x ∈ closure R.inside) :
      (e ⟨x, hxQ⟩ : ℝ × ℝ) = f ⟨x, hxR⟩ := by
    have hx : x ∈ segment ℝ (v 0) (u 0) := by
      rw [segment_symm, ← hinter]
      exact ⟨hxQ, hxR⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (iJr t ht hxQ).trans (eAD t ht hxR).symm
  have htri : ∃ K, P.e5U K := by
    cases n <;> exact P.d7h hP hinj
  obtain ⟨K, hK⟩ := htri
  obtain ⟨H, apQ, hHe, hHf⟩ := Homeomorph.kgI e f cdb asx
    K hK.e0D (hK.aaN.trans hcover) adq hagree
  let G := (Homeomorph.setCongr hcover).trans (H.trans (Homeomorph.setCongr f8N))
  have anu : G.f8 := apQ.setCongr hcover.symm f8N
  have hGe (x : closure P.inside) (hx : (x : ℝ × ℝ) ∈ closure Q.inside) :
      (G x : ℝ × ℝ) = e ⟨x, hx⟩ := hHe ⟨x, hx⟩
  have hGf (x : closure P.inside) (hx : (x : ℝ × ℝ) ∈ closure R.inside) :
      (G x : ℝ × ℝ) = f ⟨x, hx⟩ := hHf ⟨x, hx⟩
  have fq (x : closure P.inside) : (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
      (G x : ℝ × ℝ) ∈ frontier (convexHull ℝ (range bQ3)) := by
    have hx : (x : ℝ × ℝ) ∈ closure Q.inside ∪ closure R.inside := hcover ▸ x.property
    rcases hx with hxQ | hxR
    · have ho : (x : ℝ × ℝ) ∈ openSegment ℝ (u 0) (v 0) ↔
          (e ⟨x, hxQ⟩ : ℝ × ℝ) ∈ openSegment ℝ (0, 1) (0, 0) := by
        simpa only [openSegment_symm ℝ (v 0) (u 0)] using
          hei.rHy rJf iJr ⟨x, hxQ⟩
      rw [hGe x hxQ]
      exact ((rJg u v hP hinj hd).1 x hxQ).trans
        ((and_congr (heb ⟨x, hxQ⟩) (not_congr ho)).trans
          ((gTX.1 (e ⟨x, hxQ⟩) (e ⟨x, hxQ⟩).property).symm))
    · have ho : (x : ℝ × ℝ) ∈ openSegment ℝ (u 0) (v 0) ↔
          (f ⟨x, hxR⟩ : ℝ × ℝ) ∈ openSegment ℝ (0, 1) (0, 0) := by
        simpa only [openSegment_symm ℝ (v 0) (u 0)] using
          hfi.rHy acQb eAD ⟨x, hxR⟩
      rw [hGf x hxR]
      exact ((rJg u v hP hinj hd).2 x hxR).trans
        ((and_congr (hfb ⟨x, hxR⟩) (not_congr ho)).trans
          ((gTX.2 (f ⟨x, hxR⟩) (f ⟨x, hxR⟩).property).symm))
  have hbP : P.boundary ℝ ⊆ closure P.inside := by
    have hfP : frontier P.inside = P.boundary ℝ := by
      cases n <;> exact aDc _ hP hinj
    rw [← hfP]
    exact frontier_subset_closure
  have htarget := bQ3.dgr khU
  exact htarget.bnm hbP G anu fq
end Polygon
end
section
open Set Geometry
namespace aoI
def disk : Set ((ℝ × ℝ) × ℝ) := (fun x : ℝ × ℝ => (x, (0 : ℝ))) '' base
def rim : Set ((ℝ × ℝ) × ℝ) := (fun x : ℝ × ℝ => (x, (0 : ℝ))) '' frontier base
def cap (h : ℝ) : Set ((ℝ × ℝ) × ℝ) := (fun x => (x, h * avx x)) '' base
theorem gXu (p : (ℝ × ℝ) × ℝ) : p ∈ disk ↔ p.1 ∈ base ∧ p.2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, hp, Prod.ext rfl hz.symm⟩
theorem kuN (p : (ℝ × ℝ) × ℝ) : p ∈ rim ↔ avx p.1 = 0 ∧ p.2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa only [cVA, mem_ofPred_eq] using hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, by rwa [cVA], Prod.ext rfl hz.symm⟩
theorem i4m (h : ℝ) (p : (ℝ × ℝ) × ℝ) :
    p ∈ cap h ↔ p.1 ∈ base ∧ p.2 = h * avx p.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, hp, Prod.ext rfl hz.symm⟩
theorem gbT : c8 (ℝ × ℝ) disk rim := by
  let a := (ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) (0 : ℝ))
  exact bNf.affine_image a (fun _ _ _ _ h => congrArg Prod.fst h)
theorem dtJ (h : ℝ) : c8 (ℝ × ℝ) (cap h) rim := by
  let a : ℝ →ᴬ[ℝ] ℝ := (h • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hf : fF (fun x => h * avx x) base :=
    i35.postcomp a
  have hb : (fun x => (x, h * avx x)) '' frontier base = rim := by
    apply image_congr
    intro x hx
    have hx0 : avx x = 0 := by simpa only [cVA, mem_ofPred_eq] using hx
    exact Prod.ext rfl (by rw [hx0, mul_zero])
  have hpair := bNf.graph hf
  rwa [hb] at hpair
theorem e4i {h : ℝ} (hh : h ≠ 0) : cap h ∩ disk = rim := by
  ext p
  rw [mem_inter_iff, i4m, gXu, kuN]
  constructor
  · rintro ⟨⟨_, hp⟩, ⟨_, hz⟩⟩
    exact ⟨(mul_eq_zero.mp (hp.symm.trans hz)).resolve_left hh, hz⟩
  · rintro ⟨hp, hz⟩
    have hb := (b76 p.1).mp hp.ge
    exact ⟨⟨hb, by rw [hz, hp, mul_zero]⟩, hb, hz⟩
end aoI
end
section
open Set Geometry
namespace cjD
def lift : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod (ContinuousAffineMap.const ℝ (ℝ × ℝ) 1)
def top : Set ((ℝ × ℝ) × ℝ) := lift '' aoI.base
def rim : Set ((ℝ × ℝ) × ℝ) := lift '' frontier aoI.base
def solid : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.1.1 + p.1.2 ≤ p.2 ∧ p.2 ≤ 1}
theorem fza : c8 (ℝ × ℝ) top rim :=
  aoI.bNf.affine_image lift
    (fun _ _ _ _ h => congrArg Prod.fst h)
theorem height_top (p : ((ℝ × ℝ) × ℝ)) (hp : p ∈ top) : p.2 = 1 := by
  obtain ⟨x, _, rfl⟩ := hp
  rfl
theorem i36 : rim.Nonempty := by
  refine ⟨lift (0, 0), mem_image_of_mem lift ?_⟩
  rw [aoI.cVA]
  norm_num [aoI.avx]
theorem njM : solid = convexJoin ℝ {0} top := by
  ext p
  rw [aTU]
  constructor
  · rintro ⟨hx, hy, hsum, hz⟩
    have hz0 : 0 ≤ p.2 := by linarith
    by_cases hpz : p.2 = 0
    · have hpx : p.1.1 = 0 := by linarith
      have hpy : p.1.2 = 0 := by linarith
      have hbase : ((0, 0) : ℝ × ℝ) ∈ aoI.base := by
        rw [aoI.bD3, aDv.b7C]
        norm_num
      refine ⟨lift (0, 0), mem_image_of_mem lift hbase, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext <;> simp [hpx, hpy, hpz]
    · let x : ℝ × ℝ := p.2⁻¹ • p.1
      have hbase : x ∈ aoI.base := by
        rw [aoI.bD3, aDv.b7C]
        refine ⟨mul_nonneg (inv_nonneg.mpr hz0) hx,
          mul_nonneg (inv_nonneg.mpr hz0) hy, ?_⟩
        have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hz0)
        change p.2⁻¹ * p.1.1 + p.2⁻¹ * p.1.2 ≤ 1
        simpa only [mul_add, inv_mul_cancel₀ hpz] using h
      refine ⟨lift x, mem_image_of_mem lift hbase, p.2, ⟨hz0, hz⟩, ?_⟩
      apply Prod.ext
      · change p.1 = p.2 • (p.2⁻¹ • p.1)
        rw [smul_inv_smul₀ hpz]
      · change p.2 = p.2 * 1
        ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩
    rw [aoI.bD3, aDv.b7C] at hx
    change 0 ≤ r * x.1 ∧ 0 ≤ r * x.2 ∧ r * x.1 + r * x.2 ≤ r * 1 ∧ r * 1 ≤ 1
    exact ⟨mul_nonneg hr.1 hx.1, mul_nonneg hr.1 hx.2.1,
      by nlinarith [mul_le_mul_of_nonneg_left hx.2.2 hr.1], by simpa using hr.2⟩
def forms : Fin 4 → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  let x := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let y := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let z := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  ![-x, -y, x + y - z, z - AffineMap.const ℝ ((ℝ × ℝ) × ℝ) 1]
theorem njN : solid = {p | ∀ i, forms i p ≤ 0} := by
  ext p
  simp only [solid, forms, mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.1.1 + p.1.2 ≤ p.2 ∧ p.2 ≤ 1) ↔
    (-p.1.1 ≤ 0 ∧ -p.1.2 ≤ 0 ∧ p.1.1 + p.1.2 - p.2 ≤ 0 ∧ p.2 - 1 ≤ 0)
  constructor <;> rintro ⟨hx, hy, hsum, hz⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩
theorem acMq (i : Fin 4) : (forms i).linear ≠ 0 := by
  intro hzero
  have h := LinearMap.congr_fun hzero (((1, 1), 1) : (ℝ × ℝ) × ℝ)
  fin_cases i <;> norm_num [forms] at h
theorem rHG : IsClosed solid := by
  rw [njN]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (forms i).continuous_of_finiteDimensional
    continuous_const
theorem rHH : interior solid =
    {p | 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.1 + p.1.2 < p.2 ∧ p.2 < 1} := by
  rw [njN, eCy _ acMq]
  ext p
  simp only [forms, mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (-p.1.1 < 0 ∧ -p.1.2 < 0 ∧ p.1.1 + p.1.2 - p.2 < 0 ∧ p.2 - 1 < 0) ↔
    (0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.1 + p.1.2 < p.2 ∧ p.2 < 1)
  constructor <;> rintro ⟨hx, hy, hsum, hz⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩
theorem acMr : Qe solid := by
  have hc : Qe (Icc (((0, 0), 0) : (ℝ × ℝ) × ℝ) ((1, 1), 1)) := isCompact_Icc
  apply hc.of_isClosed_subset rHG
  rintro p ⟨hx, hy, hsum, hz⟩
  exact ⟨⟨⟨hx, hy⟩, by linarith⟩, ⟨⟨by linarith, by linarith⟩, hz⟩⟩
theorem acMs : (interior solid).Nonempty := by
  refine ⟨((1 / 8, 1 / 8), 1 / 2), ?_⟩
  rw [rHH]
  norm_num
theorem acMt : frontier solid = top ∪ convexJoin ℝ {0} rim := by
  rw [frontier, rHG.closure_eq, rHH]
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    rw [njM, aTU] at hp
    obtain ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩ := hp
    by_cases hr0 : r = 0
    · right
      obtain ⟨z, hz⟩ := i36
      exact (aTU _ _).mpr ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩,
        by simp [hr0]⟩
    · by_cases hr1 : r = 1
      · left
        change r • lift x ∈ lift '' aoI.base
        simpa only [hr1, one_smul] using mem_image_of_mem lift hx
      · right
        have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        have hrlt : r < 1 := lt_of_le_of_ne hr.2 hr1
        have aZf : aoI.avx x = 0 := by
          apply le_antisymm _ ((aoI.b76 x).mpr hx)
          by_contra h
          have hpos : 0 < aoI.avx x := lt_of_not_ge h
          simp only [aoI.avx, lt_min_iff] at hpos
          apply hn
          change 0 < r * x.1 ∧ 0 < r * x.2 ∧ r * x.1 + r * x.2 < r * 1 ∧ r * 1 < 1
          exact ⟨mul_pos hrpos hpos.1, mul_pos hrpos hpos.2.1,
            by nlinarith [mul_pos hrpos hpos.2.2], by simpa using hrlt⟩
        have aLw : lift x ∈ rim := mem_image_of_mem lift (by
          rw [aoI.cVA]
          exact aZf)
        exact (aTU _ _).mpr ⟨lift x, aLw, r, hr, rfl⟩
  · intro hp
    have hrt : rim ⊆ top := fza.1
    have hpS : p ∈ solid := by
      rw [njM]
      rcases hp with hp | hp
      · exact (aTU _ _).mpr ⟨p, hp, 1, ⟨zero_le_one, le_rfl⟩,
          by simp⟩
      · obtain ⟨y, hy, r, hr, hpr⟩ := (aTU _ _).mp hp
        exact (aTU _ _).mpr ⟨y, hrt hy, r, hr, hpr⟩
    refine ⟨hpS, ?_⟩
    intro hi
    rcases hp with hp | hp
    · exact (ne_of_lt hi.2.2.2) (height_top p hp)
    · obtain ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩ := (aTU _ _).mp hp
      have acMu : aoI.avx x = 0 := by
        rwa [aoI.cVA] at hx
      change 0 < r * x.1 ∧ 0 < r * x.2 ∧ r * x.1 + r * x.2 < r * 1 ∧ r * 1 < 1 at hi
      have hrpos : 0 < r := by
        by_contra hn
        have hr0 : r = 0 := le_antisymm (not_lt.mp hn) hr.1
        simp [hr0] at hi
      have hxpos : 0 < aoI.avx x := by
        simp only [aoI.avx, lt_min_iff]
        exact ⟨by nlinarith [hi.1], by nlinarith [hi.2.1],
          by nlinarith [hi.2.2.1]⟩
      exact hxpos.ne' acMu
theorem kcj : c8 ((ℝ × ℝ) × ℝ)
    (convexJoin ℝ {0} top) (top ∪ convexJoin ℝ {0} rim) := by
  classical
  let H := Finset.univ.image forms
  have hrep : solid = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [njN]
    ext p
    simp [H]
  have h := e11 acMr H hrep
    acMs
  rwa [acMt, njM] at h
end cjD
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem f8.gZ0
    {B X : Set E} {T : Set F} {upper : E → ℝ} {β : ℝ} (hβ : 0 < β)
    (j4 : ∀ x ∈ B, upper x ≤ β)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (hX : X ⊆ B)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKX : K.space = X) :
    ∃ TX : Set F, TX ⊆ T ∧
      ∃ CX : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ TX,
        CX.f8 ∧
        (∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (upper p.1)},
          (CX p : F) = C ⟨p, hX p.property.1, p.property.2⟩) ∧
        ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
          (C p : F) ∈ TX ↔ (p : E × ℝ).1 ∈ X := by
  let D : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)}
  let DX : Set (E × ℝ) := {p | p.1 ∈ X ∧ p.2 ∈ Icc 0 (upper p.1)}
  have hDX : DX ⊆ D := fun _ hp => ⟨hX hp.1, hp.2⟩
  obtain ⟨f, hf, hval⟩ := hC
  have hcopy := hf
  obtain ⟨L, hL, hLD, _⟩ := hcopy
  have hI := aa2 hβ
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ := hI
  obtain ⟨P, hP, hPs, _⟩ := K.bwJ J hK hJ
  obtain ⟨W, hW, hWs⟩ := L.a2f P hL hP
  have hWX : W.space = DX := by
    rw [hWs, hLD, hPs, hKX, hJI]
    ext p
    constructor
    · exact fun hp => ⟨hp.2.1, hp.1.2⟩
    · intro hp
      exact ⟨hDX hp, hp.1, hp.2.1, hp.2.2.trans (j4 p.1 (hX hp.1))⟩
  have hfX : fF f DX :=
    hWX ▸ hf.restrict W hW (hWX.subset.trans hDX)
  have hinj : InjOn f D := by
    intro x hx y hy hxy
    have hCxy : C ⟨x, hx⟩ = C ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm)
    exact congrArg (fun z : D => (z : E × ℝ)) (C.injective hCxy)
  obtain ⟨CX, hCX, acJu⟩ := hfX.akI (hinj.mono hDX)
  have hTX : f '' DX ⊆ T := by
    rintro y ⟨p, hp, rfl⟩
    rw [← hval ⟨p, hDX hp⟩]
    exact (C ⟨p, hDX hp⟩).property
  refine ⟨f '' DX, hTX, CX, hCX, ?_, ?_⟩
  · exact fun p => (acJu p).trans (hval ⟨p, hDX p.property⟩).symm
  · intro p
    constructor
    · rintro ⟨x, hx, hxp⟩
      have heq : x = (p : E × ℝ) := hinj (hDX hx) p.property (hxp.trans (hval p))
      exact heq ▸ hx.1
    · exact fun hp => ⟨p, ⟨hp, p.property.2⟩, (hval p).symm⟩
end Homeomorph
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem rHn
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (L : E →ₗ[ℝ] ℝ)
    (hconn : (K.link 0).lJ.pZ.Connected)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} → x = 0) :
    ∃ η : ℝ, 0 < η ∧
      (((∀ y ∈ (K.link 0).space, η ≤ L y) ∧
        ∀ x ∈ (K.jZ 0).space, x ≠ 0 → 0 < L x) ∨
       ((∀ y ∈ (K.link 0).space, L y ≤ -η) ∧
        ∀ x ∈ (K.jZ 0).space, x ≠ 0 → L x < 0)) := by
  have hempty := K.acK4 L hlocal
  have hnonzero (y : E) (hy : y ∈ (K.link 0).space) : L y ≠ 0 :=
    fun hyL => (hempty.subset ⟨hy, hyL⟩).elim
  have hcompact := (K.link 0).adC (bGT hK 0)
  have hconnected := ((K.link 0).f8K hconn).isConnected
  obtain ⟨η, hη, mo | abH⟩ := hcompact.acMe hconnected
    L.continuous_of_finiteDimensional.continuousOn hnonzero
  · refine ⟨η, hη, Or.inl ⟨mo, ?_⟩⟩
    intro x hx hx0
    obtain ⟨y, hy, r, hr, hxy⟩ := dts hx hx0
    rw [hxy, map_smul, smul_eq_mul]
    exact mul_pos hr.1 (hη.trans_le (mo y hy))
  · refine ⟨η, hη, Or.inr ⟨abH, ?_⟩⟩
    intro x hx hx0
    obtain ⟨y, hy, r, hr, hxy⟩ := dts hx hx0
    rw [hxy, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hr.1 ((abH y hy).trans_lt (neg_neg_of_pos hη))
theorem acMf
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hconn : (K.link 0).lJ.pZ.Connected)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} → x = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∀ x ∈ K.space ∩ Metric.ball 0 ε, x ≠ 0 → 0 < L x) ∨
       (∀ x ∈ K.space ∩ Metric.ball 0 ε, x ≠ 0 → L x < 0)) := by
  obtain ⟨ε, hε, iJ⟩ := K.b3e hK hzero
  obtain ⟨_, _, ⟨_, hpos⟩ | ⟨_, hneg⟩⟩ :=
    K.rHn hK L hconn hlocal
  · exact ⟨ε, hε, Or.inl (fun x hx hx0 => hpos x (iJ hx) hx0)⟩
  · exact ⟨ε, hε, Or.inr (fun x hx hx0 => hneg x (iJ hx) hx0)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
theorem rGw {E F ι : Type*}
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    (S : ι → Set E) (e : ∀ i, S i → F)
    (he : ∀ i, ∃ g : E → F, fF g (S i) ∧
      ∀ x : S i, e i x = g x)
    (hagree : ∀ i j (x : E) (hi : x ∈ S i) (hj : x ∈ S j),
      e i ⟨x, hi⟩ = e j ⟨x, hj⟩) :
    ∃ f : E → F, (∀ i (x : S i), f x = e i x) ∧
      ∀ i, fF f (S i) := by
  classical
  let f : E → F := fun x => if hx : x ∈ ⋃ i, S i then
    Set.iUnionLift S e hagree (⋃ i, S i) Subset.rfl ⟨x, hx⟩ else 0
  have aeh (i : ι) (x : S i) : f x = e i x := by
    dsimp only [f]
    rw [dif_pos (mem_iUnion.mpr ⟨i, x.property⟩)]
    exact Set.iUnionLift_mk x _
  refine ⟨f, aeh, ?_⟩
  intro i
  obtain ⟨g, hg, ag6⟩ := he i
  exact hg.congr fun x hx => (ag6 ⟨x, hx⟩).symm.trans (aeh i ⟨x, hx⟩).symm
theorem rGx {E F ι : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (S : ι → Set E)
    (hf : ∀ i, fF f (S i))
    (hlocal : ∀ x ∈ U, ∃ J : Finset ι, x ∈ interior (⋃ i ∈ J, S i)) :
    k7 f U := by
  classical
  apply k7.locality
  intro x hx
  obtain ⟨J, hxJ⟩ := hlocal x hx
  have hPL := fF.iUnion (fun i : {i // i ∈ J} => hf i.val)
  have hset : (⋃ i : {i // i ∈ J}, S i.val) = ⋃ i ∈ J, S i := by
    ext y
    simp
  rw [hset] at hPL
  exact ⟨interior (⋃ i ∈ J, S i), hxJ,
    hPL.c4Q (hU.inter isOpen_interior)
      inter_subset_right⟩
end Geometry
namespace Homeomorph
theorem acJT {E F ι : Type*}
    [Qd E] [Qd F]
    (S : ι → Set E) (T : ι → Set F) (e : ∀ i, S i ≃ₜ T i)
    (adq : ∀ i j (x : S i), (x : E) ∈ S j ↔ (e i x : F) ∈ T j)
    (hagree : ∀ i j (x : E) (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩)
    (i j : ι) (y : F) (hi : y ∈ T i) (hj : y ∈ T j) :
    ((e i).symm ⟨y, hi⟩ : E) = (e j).symm ⟨y, hj⟩ := by
  let x := (e i).symm ⟨y, hi⟩
  have hxy : (e i x : F) = y := congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hi⟩)
  have hxj : (x : E) ∈ S j := (adq i j x).mpr (hxy.symm ▸ hj)
  have hEj : e j ⟨x, hxj⟩ = ⟨y, hj⟩ :=
    Subtype.ext ((hagree i j x x.property hxj).symm.trans hxy)
  have hinv := congrArg (e j).symm hEj
  rw [(e j).symm_apply_apply] at hinv
  exact congrArg Subtype.val hinv
theorem rFK {E F ι : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    (S : ι → Set E) (T : ι → Set F) (e : ∀ i, S i ≃ₜ T i)
    (he : ∀ i, (e i).f8)
    (adq : ∀ i j (x : S i), (x : E) ∈ S j ↔ (e i x : F) ∈ T j)
    (hagree : ∀ i j (x : E) (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩)
    (U : Set E) (V : Set F) (hU : IsOpen U) (hV : IsOpen V)
    (hUS : U ⊆ ⋃ i, S i) (hVT : V ⊆ ⋃ i, T i)
    (hUV : ∀ i (x : S i), (x : E) ∈ U ↔ (e i x : F) ∈ V)
    (acJU : ∀ x ∈ U, ∃ J : Finset ι, x ∈ interior (⋃ i ∈ J, S i))
    (acJV : ∀ y ∈ V, ∃ J : Finset ι, y ∈ interior (⋃ i ∈ J, T i)) :
    ∃ H : Qc E F,
      H.source = U ∧ H.target = V ∧
      k7 H U ∧ k7 H.symm V ∧
      (∀ i (x : S i), H x = (e i x : F)) ∧
      (∀ i (y : T i), H.symm y = ((e i).symm y : E)) := by
  obtain ⟨f, aeh, hf⟩ := rGw S
    (fun i x => (e i x : F)) he hagree
  obtain ⟨g, ag6, hg⟩ := rGw T
    (fun i y => ((e i).symm y : E)) (fun i => (he i).symm)
    (acJT S T e adq hagree)
  have asx := rGx hU S hf acJU
  have abw := rGx hV T hg acJV
  have hmap : MapsTo f U V := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUS hx)
    rw [aeh i ⟨x, hxi⟩]
    exact (hUV i ⟨x, hxi⟩).mp hx
  have geZ : MapsTo g V U := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hVT hy)
    rw [ag6 i ⟨y, hyi⟩]
    apply (hUV i ((e i).symm ⟨y, hyi⟩)).mpr
    simpa only [(e i).apply_symm_apply] using hy
  have hleft : LeftInvOn g f U := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUS hx)
    rw [aeh i ⟨x, hxi⟩, ag6, (e i).symm_apply_apply]
  have hright : LeftInvOn f g V := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hVT hy)
    rw [ag6 i ⟨y, hyi⟩, aeh, (e i).apply_symm_apply]
  let H : Qc E F :=
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := hmap
      map_target' := geZ
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := asx.continuousOn
      continuousOn_invFun := abw.continuousOn
      open_source := hU
      open_target := hV }
  exact ⟨H, rfl, rfl, asx, abw, aeh, ag6⟩
end Homeomorph
end
section
open Set Geometry
namespace bD2
def dvL : square ≃ₜ square where
  toFun p := ⟨((p : ℝ × ℝ).1, 1 - (p : ℝ × ℝ).2), p.property.1,
    by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩
  invFun p := ⟨((p : ℝ × ℝ).1, 1 - (p : ℝ × ℝ).2), p.property.1,
    by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩
  left_inv p := by
    apply Subtype.ext
    change ((p : ℝ × ℝ).1, 1 - (1 - (p : ℝ × ℝ).2)) = p
    simp
  right_inv p := by
    apply Subtype.ext
    change ((p : ℝ × ℝ).1, 1 - (1 - (p : ℝ × ℝ).2)) = p
    simp
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.sub (continuous_snd.comp continuous_subtype_val))).subtype_mk _
theorem acLk : dvL.f8 := by
  let X : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let Y : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let C := ContinuousAffineMap.const ℝ (ℝ × ℝ) (1 : ℝ)
  obtain ⟨K, hK, oD⟩ := njo
  exact ⟨X.prod (C - Y), ⟨K, hK, oD, K.wY _⟩, fun _ => rfl⟩
end bD2
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem rhC {Q U : Set E}
    (hQ : Qe Q) (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ (g : E → ℝ × E) (K : SimplicialComplex ℝ E),
      K.faces.Finite ∧ K.space ⊆ U ∧ fF g K.space ∧
      EqOn g (fun x => (1, x)) Q ∧ (∀ x, x ∉ K.space → g x = 0) ∧
      Qg g ∧ k7 g univ ∧
      (∀ x, 0 ≤ (g x).1 ∧ (g x).1 ≤ 1) ∧
      (∀ x, (g x).1 = 1 → (g x).2 = x) := by
  classical
  obtain ⟨J, hJ, hQJ, hJU⟩ := a3s hQ hU hQU
  obtain ⟨K, hK, hJK, hKU⟩ := a3s
    (J.adC hJ) hU hJU
  obtain ⟨g, hg, heq, hzero, hoff, hbound, aMW⟩ :=
    ac3Y J K hJ hK
      (hJK.trans interior_subset) isOpen_interior hJK
  have hclosed : IsClosed K.space := (K.adC hK).isClosed
  have hcont : Qg g := by
    have hind : Qg (K.space.indicator g) := continuous_indicator
      (fun x hx => hzero x hx.2) (by
        rw [hclosed.closure_eq]
        exact hg.continuousOn)
    apply hind.congr
    intro x
    by_cases hx : x ∈ K.space
    · exact indicator_of_mem hx g
    · exact (indicator_of_notMem hx g).trans (hoff x hx).symm
  refine ⟨g, K, hK, hKU, hg, heq.mono (hQJ.trans interior_subset),
    hoff, hcont, ?_, hbound, aMW⟩
  intro x _
  obtain ⟨L, hL, hxL, _⟩ := a3s
    (isCompact_singleton (x := x)) isOpen_univ (subset_univ _)
  obtain ⟨R, hR, hRL, hgR⟩ := hg.m3k hcont
    (ContinuousAffineMap.const ℝ E (0 : ℝ × E)) hoff L hL
  refine ⟨R, hR, ?_, subset_univ _, hgR⟩
  rw [hRL]
  exact hxL (mem_singleton x)
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F]
theorem ac39 {ι : Type*} [Finite ι]
    (S : ι → Set E) (T : ι → Set F) {a b : E} {c d : F}
    (haS : ∀ i, a ∈ S i) (hbS : ∀ i, b ∈ S i)
    (hSi : Pairwise (fun i j => S i ∩ S j = {a, b}))
    (hTi : Pairwise (fun i j => T i ∩ T j = {c, d}))
    (e : ∀ i, S i ≃ₜ T i) (he : ∀ i, (e i).f8)
    (hea : ∀ i, (e i ⟨a, haS i⟩ : F) = c)
    (heb : ∀ i, (e i ⟨b, hbS i⟩ : F) = d) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i (x : S i), (H ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : F) = e i x) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      (∀ x : ⋃ i, S i, (H x : F) = c ↔ (x : E) = a) ∧
      (∀ x : ⋃ i, S i, (H x : F) = d ↔ (x : E) = b) := by
  have hae (i : ι) (x : S i) : (e i x : F) = c ↔ (x : E) = a := by
    constructor
    · intro hx
      exact congrArg Subtype.val ((e i).injective (Subtype.ext (hx.trans (hea i).symm)))
    · intro hx
      have heq : x = ⟨a, haS i⟩ := Subtype.ext hx
      simpa only [heq] using hea i
  have hbe (i : ι) (x : S i) : (e i x : F) = d ↔ (x : E) = b := by
    constructor
    · intro hx
      exact congrArg Subtype.val ((e i).injective (Subtype.ext (hx.trans (heb i).symm)))
    · intro hx
      have heq : x = ⟨b, hbS i⟩ := Subtype.ext hx
      simpa only [heq] using heb i
  have adq (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (e i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (e i x).property
    have hx : (x : E) ∈ S j ↔ (x : E) ∈ ({a, b} : Set E) := by
      rw [← hSi hij]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (e i x : F) ∈ ({c, d} : Set F) ↔ (e i x : F) ∈ T j := by
      rw [← hTi hij]
      simp only [mem_inter_iff, (e i x).property, true_and]
    have hmarks : (x : E) ∈ ({a, b} : Set E) ↔ (e i x : F) ∈ ({c, d} : Set F) := by
      simp only [mem_insert_iff, mem_singleton_iff, hae, hbe]
    exact hx.trans (hmarks.trans hy)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    rcases (hSi hij).subset ⟨hi, hj⟩ with hx | hx
    · exact ((hae i ⟨x, hi⟩).mpr hx).trans ((hae j ⟨x, hj⟩).mpr hx).symm
    · exact ((hbe i ⟨x, hi⟩).mpr hx).trans ((hbe j ⟨x, hj⟩).mpr hx).symm
  obtain ⟨H, hH, aas⟩ := Homeomorph.cwF S T e he adq hagree
  refine ⟨H, hH, aas, ?_, ?_, ?_⟩
  · intro i
    exact H.aH0 (e i) (subset_iUnion S i) (subset_iUnion T i)
      (fun x => Subtype.ext (aas i x))
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    rw [aas i ⟨x, hi⟩]
    exact hae i ⟨x, hi⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    rw [aas i ⟨x, hi⟩]
    exact hbe i ⟨x, hi⟩
theorem ac4k {ι : Type*} [Finite ι]
    (S B : ι → Set E) (T C : ι → Set F) {g : Set E} {h : Set F}
    (b3V : ∀ i, S i ∩ g = B i) (cKQ : ∀ i, T i ∩ h = C i)
    (e50 : Pairwise (fun i j => S i ∩ S j ⊆ g))
    (bTd : Pairwise (fun i j => T i ∩ T j ⊆ h))
    (ekz : g ⊆ ⋃ i, S i) (e51 : h ⊆ ⋃ i, T i)
    (G : g ≃ₜ h)
    (a7G : ∀ i (x : g), (x : E) ∈ B i ↔ (G x : F) ∈ C i)
    (e : ∀ i, S i ≃ₜ T i) (he : ∀ i, (e i).f8)
    (fq : ∀ i (x : S i), (x : E) ∈ B i ↔ (e i x : F) ∈ C i)
    (i46 : ∀ i (x : B i),
      (e i ⟨x, ((b3V i).symm.subset x.property).1⟩ : F) =
        G ⟨x, ((b3V i).symm.subset x.property).2⟩) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i (x : S i), (H ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : F) = e i x) ∧
      (∀ x : g, H ⟨x, ekz x.property⟩ = ⟨G x, e51 (G x).property⟩) ∧
      ∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i := by
  have hbS (i : ι) : B i ⊆ S i := fun x hx => ((b3V i).symm.subset hx).1
  have hbG (i : ι) : B i ⊆ g := fun x hx => ((b3V i).symm.subset hx).2
  have hcT (i : ι) : C i ⊆ T i := fun x hx => ((cKQ i).symm.subset hx).1
  have adq (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (e i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (e i x).property
    constructor
    · intro hxj
      have hxg : (x : E) ∈ g := e50 hij ⟨x.property, hxj⟩
      have cXk : (x : E) ∈ B i := (b3V i).subset ⟨x.property, hxg⟩
      have gfH : (x : E) ∈ B j := (b3V j).subset ⟨hxj, hxg⟩
      have hye : (e i x : F) = G ⟨x, hxg⟩ := i46 i ⟨x, cXk⟩
      rw [hye]
      exact hcT j ((a7G j ⟨x, hxg⟩).mp gfH)
    · intro hyj
      have hyh : (e i x : F) ∈ h := bTd hij ⟨(e i x).property, hyj⟩
      have nmD : (e i x : F) ∈ C i := (cKQ i).subset ⟨(e i x).property, hyh⟩
      have i44 : (e i x : F) ∈ C j := (cKQ j).subset ⟨hyj, hyh⟩
      have cXk : (x : E) ∈ B i := (fq i x).mpr nmD
      have hxg : (x : E) ∈ g := hbG i cXk
      have hye : (e i x : F) = G ⟨x, hxg⟩ := i46 i ⟨x, cXk⟩
      rw [hye] at i44
      exact hbS j ((a7G j ⟨x, hxg⟩).mpr i44)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hxg : x ∈ g := e50 hij ⟨hi, hj⟩
    have cXk : x ∈ B i := (b3V i).subset ⟨hi, hxg⟩
    have gfH : x ∈ B j := (b3V j).subset ⟨hj, hxg⟩
    exact (i46 i ⟨x, cXk⟩).trans (i46 j ⟨x, gfH⟩).symm
  obtain ⟨H, hH, bNs⟩ := Homeomorph.cwF S T e he adq hagree
  refine ⟨H, hH, bNs, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ekz x.property)
    have cXk : (x : E) ∈ B i := (b3V i).subset ⟨hi, x.property⟩
    exact Subtype.ext ((bNs i ⟨x, hi⟩).trans (i46 i ⟨x, cXk⟩))
  · intro i
    exact H.aH0 (e i) (subset_iUnion S i) (subset_iUnion T i)
      (fun x => Subtype.ext (bNs i x))
end Set
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E κ : Type*} [Qd M] [T2Space M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem acTR
    (hlocal : fxM (M := M) (E := E))
    (d : κ → Qc M E) (Q : κ → Set M)
    (hQ : ∀ i, Qe (Q i)) (hQd : ∀ i, Q i ⊆ (d i).source)
    (t : Finset κ) :
    ∃ s : Finset (Qc M E),
      (∀ i j : s, (i : Qc M E).symm.trans
        (j : Qc M E) ∈ jz E) ∧
      (⋃ i ∈ t, Q i) ⊆ ⋃ i : s, (i : Qc M E).source := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, ?_⟩
    · intro i
      exact (Finset.notMem_empty _ i.property).elim
    · simp
  | @insert j t _ ih =>
    obtain ⟨s, lV, hcover⟩ := ih
    let A : Set M := ⋃ i ∈ t, Q i
    have hA : Qe A := t.isCompact_biUnion (fun i _ => hQ i)
    have lP : A ∩ Q j ⊆
        (⋃ i : s, (i : Qc M E).source) ∩ (d j).source :=
      fun _ hx => ⟨hcover hx.1, hQd j hx.2⟩
    obtain ⟨r⟩ := hlocal s lV (d j) (A ∩ Q j)
      (hA.inter_right (hQ j).isClosed) lP
    obtain ⟨_, U, V, C, _, _, _, _, _, _, hU, hV, hAC, hBC, _, _, _,
        _, _, hCC, hsource⟩ :=
      acTS
        (fun i : s => (i : Qc M E)) (d j) lV
        hA (hQ j) r.a5x r.f3e.isClosed
        hcover (hQd j) r.bem r.support_subset r.correction r.fixed
        r.coordinates r.bLe r.m6n
    let s' : Finset (Qc M E) := Finset.univ.image C
    have d77 (i : Option s) : C i ∈ s' :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have dgM : U ∪ V ⊆ ⋃ i : s', (i : Qc M E).source := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsource.symm.subset hx)
      exact mem_iUnion.mpr ⟨⟨C i, d77 i⟩, hi⟩
    refine ⟨s', ?_, ?_⟩
    · intro e f
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp e.property
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp f.property
      simpa only [hi, hk] using hCC i k
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
      rcases Finset.mem_insert.mp hit with rfl | hit
      · exact dgM (Or.inr (hBC hxi))
      · exact dgM (Or.inl (hAC (mem_iUnion.mpr
          ⟨i, mem_iUnion.mpr ⟨hit, hxi⟩⟩)))
end OpenPartialHomeomorph
namespace ChartedSpace
variable {M E : Type*} [Qd M] [T2Space M] [CompactSpace M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]
theorem acTT
    (hlocal : OpenPartialHomeomorph.fxM (M := M) (E := E)) :
    ∃ s : Finset (Qc M E),
      (∀ i j : s, (i : Qc M E).symm.trans
        (j : Qc M E) ∈ jz E) ∧
      ∀ x : M, ∃ i : s, x ∈ (i : Qc M E).source := by
  obtain ⟨t, V, _, _, hVs, hVc, kL⟩ := acTU E (M := M)
  obtain ⟨s, lV, hcover⟩ :=
    OpenPartialHomeomorph.acTR
      hlocal (chartAt E) (fun x => closure (V x)) hVc hVs t
  refine ⟨s, lV, ?_⟩
  intro x
  have hx : x ∈ ⋃ y ∈ t, V y := kL.symm ▸ mem_univ x
  obtain ⟨y, hy⟩ := mem_iUnion.mp hx
  obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mp (hcover (mem_iUnion.mpr
    ⟨y, mem_iUnion.mpr ⟨hyt, subset_closure hxy⟩⟩))
end ChartedSpace
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.qXA
    {f : E → ℝ} {S U T : Set E} (hf : fF f S)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (v : E)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (bPz : ∀ x ∈ S ∩ Q.space, f x = 0)
    (hU : IsOpen U) (hSU : S ⊆ U) (hT : Qe T) :
    ∃ g : E → ℝ, (∀ x, 0 ≤ g x) ∧ EqOn g f S ∧
      (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        Qg (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qg (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
          S ∪ Q.space ∪ T ⊆ interior K.space ∧
          fF g K.space ∧
          (∀ x, x ∉ K.space → g x = 0) ∧
          (∀ t : Icc (-ε) ε, fF (H t : E → E) K.space) ∧
          ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space := by
  classical
  have hcompact := (hf.isCompact.union (Q.adC hQ)).union hT
  obtain ⟨K, hK, hcv, hRK⟩ :=
    hcompact.bYC
  obtain ⟨g, hg, hgf, hgn, hgQ, hgU, hgK⟩ :=
    hf.acI6 hnonneg Q hQ bPz K hK
      ((subset_union_left.trans hRK).trans interior_subset)
      (hU.inter isOpen_interior) (subset_inter hSU
        (subset_union_left.trans (subset_union_left.trans hRK)))
  let a : ℝ →ᴬ[ℝ] E := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).toContinuousAffineMap
  have hgv : fF (fun x => g x • v) K.space := hg.postcomp a
  have cW : ∀ x ∈ frontier K.space, g x • v = 0 := by
    intro x hx
    rw [hgU x (fun hi => hx.2 hi.2), zero_smul]
  obtain ⟨ε, hε, H, hc, hci, oA, hrest⟩ := hgv.kcg hcv cW
  have rMh (t : Icc (-ε) ε) (x : E) :
      H t x = x + ((t : ℝ) * g x) • v := by
    rw [oA]
    by_cases hx : x ∈ K.space
    · rw [indicator_of_mem hx, smul_smul]
    · rw [indicator_of_notMem hx, hgK x hx, mul_zero, zero_smul, smul_zero]
  have hPL (t : Icc (-ε) ε) : fF (H t : E → E) K.space := by
    obtain ⟨_, _, e, he, heval⟩ := hrest t
    obtain ⟨F, hF, hFe⟩ := he
    exact hF.congr (fun x hx => (hFe ⟨x, hx⟩).symm.trans (heval ⟨x, hx⟩))
  refine ⟨g, hgn, hgf, hgQ, fun x hx => hgU x (fun hi => hx hi.1),
    ε, hε, H, hc, hci, rMh, K, hK, hcv, hRK, hg, hgK, hPL, ?_⟩
  intro t L hL
  apply (hPL t).mXl (L := L) (hL := hL)
  intro x hx
  rw [rMh, hgK x hx, mul_zero, zero_smul, add_zero]
end Geometry
end
section
open Set Geometry
namespace AddCircle
theorem acM9 (p : ℝ) [Fact (0 < p)] {r R : ℝ}
    (_hr : 0 < r) (hrR : r < R) (hRp : R < p / 2) :
    ∃ w : Qk p → ℝ,
      Qg w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ s : ℝ, |s| ≤ r → w (s : Qk p) = 1) ∧
      (∀ z, z ∉ ((↑) : ℝ → Qk p) '' Ioo (-R) R → w z = 0) ∧
      ∀ a : ℝ, k7 (w ∘ openPartialHomeomorphCoe p a)
        (openPartialHomeomorphCoe p a).source := by
  classical
  let S := (R + p / 2) / 2
  have hRS : R < S := by dsimp only [S]; linarith
  have hSp : S < p / 2 := by dsimp only [S]; linarith
  let Q := br6 p S
  let K : Set ℝ := Icc (-R) R
  let O := (Q '' K)ᶜ
  have hQS : Q.source = Ioo (-S) S := d0n p hSp
  have hKS : K ⊆ Q.source := by
    rw [hQS]
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hO : IsOpen O :=
    (isCompact_Icc.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  let w : Qk p → ℝ := fun z =>
    if z ∈ Q.target then e5J.value r R (Q.symm z) else 0
  have hwQ : EqOn w (e5J.value r R ∘ Q.symm) Q.target := by
    intro z hz
    simp only [w, if_pos hz, Function.comp_apply]
  have hwO : EqOn w (fun _ => 0) O := by
    intro z hz
    by_cases hzQ : z ∈ Q.target
    · rw [hwQ hzQ]
      apply e5J.rGB hrR
      by_contra hn
      have hs : |Q.symm z| < R := lt_of_not_ge hn
      exact hz ⟨Q.symm z, ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2.le⟩, Q.right_inv hzQ⟩
    · simp only [w, if_neg hzQ]
  have hcover : Q.target ∪ O = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hzQ : z ∈ Q.target
    · exact Or.inl hzQ
    · refine Or.inr ?_
      rintro ⟨s, hs, rfl⟩
      exact hzQ (Q.map_source (hKS hs))
  have acRG : Qj w Q.target := by
    have h := (e5J.fsI r R).continuousOn.comp
      Q.continuousOn_invFun (fun _ _ => mem_univ _)
    exact h.congr hwQ
  have acRH : Qj w O := continuousOn_const.congr hwO
  have b4L : Qg w := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact acRG.union_of_isOpen acRH Q.open_target hO
  refine ⟨w, b4L, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ Q.target
    · rw [hwQ hz]
      exact e5J.acJ6 r R (Q.symm z)
    · simp only [w, if_neg hz, mem_Icc]
      norm_num
  · intro s hs
    have hsQ : s ∈ Q.source := by
      rw [hQS]
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
    change w (Q s) = 1
    rw [hwQ (Q.map_source hsQ), Function.comp_apply, Q.left_inv hsQ]
    exact e5J.acJ7 hrR hs
  · intro z hz
    by_cases hzQ : z ∈ Q.target
    · rw [hwQ hzQ]
      apply e5J.rGB hrR
      by_contra hn
      have hs : |Q.symm z| < R := lt_of_not_ge hn
      exact hz ⟨Q.symm z, abs_lt.mp hs, Q.right_inv hzQ⟩
    · simp only [w, if_neg hzQ]
  · intro a
    let A := openPartialHomeomorphCoe p a
    let D := A.trans Q.symm
    have hD := (aTW ℝ D).mp
      (i3I p S a) |>.1
    have lU := ((e5J.gZ4 r R).comp hD).mono
      D.open_source (fun _ hx => ⟨hx, mem_univ _⟩)
    apply k7.locality
    intro x hx
    by_cases hxQ : A x ∈ Q.target
    · refine ⟨D.source, ⟨hx, hxQ⟩, ?_⟩
      apply (lU.mono (A.open_source.inter D.open_source) inter_subset_right).congr
      intro y hy
      exact (hwQ hy.2.2).symm
    · have xQ : A x ∈ O := by
        rintro ⟨s, hs, he⟩
        exact hxQ (he ▸ Q.map_source (hKS hs))
      let V := A.source ∩ A ⁻¹' O
      have hV : IsOpen V := A.continuousOn_toFun.isOpen_inter_preimage A.open_source hO
      refine ⟨V, ⟨hx, xQ⟩, ?_⟩
      apply (adV
        (ContinuousAffineMap.const ℝ ℝ (0 : ℝ)) (A.open_source.inter hV)).congr
      intro y hy
      exact (hwO hy.2.2).symm
end AddCircle
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem fF.acQS
    {d b : Set E} {f : E → F} (hf : fF f d)
    (hinj : InjOn f d) {r : E → ℝ} {A : F → ℝ} {t : ℝ} (ht : 0 < t)
    (ju : ∀ x ∈ d, A (f x) = t * r x)
    (hr : ∀ x ∈ d, r x ∈ Icc (2 / 3) 1 ∧ (r x = 1 ↔ x ∈ b))
    {p : E} (hp : p ∈ d) (hpmin : r p = 2 / 3)
    (hunique : ∀ x ∈ d, r x = 2 / 3 ↔ x = p)
    (ao2 : ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
      c8 (ℝ × ℝ) (d ∩ {x | r x ≤ a}) (d ∩ {x | r x = a}))
    (hb : b ⊆ d) :
    (∀ c : ℝ, c < t * (2 / 3) ∨ t < c → (f '' d) ∩ {x | A x = c} = ∅) ∧
      (f '' d) ∩ {x | A x = t * (2 / 3)} = {f p} ∧
      (f '' d) ∩ {x | A x = t} = f '' b ∧
      ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
        c8 (ℝ × ℝ) ((f '' d) ∩ {x | A x ≤ t * a})
          ((f '' d) ∩ {x | A x = t * a}) := by
  refine ⟨?_, ?_, ?_, fun a ha =>
    hf.acQT hinj Subset.rfl ht ju (ao2 a ha)⟩
  · intro c hc
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨y, hy, rfl⟩, hyc⟩
    have hh : t * r y = c := (ju y hy).symm.trans hyc
    have hlo := (hr y hy).1.1
    have hhi := (hr y hy).1.2
    rcases hc with hc | hc <;> nlinarith
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hym⟩
      have bhb : r y = 2 / 3 :=
        mul_left_cancel₀ ht.ne' ((ju y hy).symm.trans hym)
      rw [(hunique y hy).mp bhb]
      exact mem_singleton _
    · intro hx
      rw [show x = f p from hx]
      exact ⟨mem_image_of_mem f hp, (ju p hp).trans (congrArg (t * ·) hpmin)⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyr⟩
      have enj : r y = 1 := mul_left_cancel₀ ht.ne'
        ((ju y hy).symm.trans (hyr.trans (mul_one t).symm))
      exact mem_image_of_mem f ((hr y hy).2.mp enj)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_image_of_mem f (hb hy), ?_⟩
      change A (f y) = t
      rw [ju y (hb hy), (hr y (hb hy)).2.mpr hy, mul_one]
end Geometry
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acQH {S : Set (E × ℝ)} {B : Set E}
    {lower upper : E → ℝ} {r : E × ℝ → ℝ}
    {H : S ≃ₜ {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}}
    (hH : H.f8) (hval : ∀ p, (H p : E × ℝ) = ((p : E × ℝ).1, r p)) (c : ℝ) :
    ∃ F : {x : E | x ∈ B ∧ c ∈ Icc (lower x) (upper x)} ≃ₜ
        (S ∩ {p | r p = c} : Set (E × ℝ)),
      F.f8 ∧ ∀ x, (F x : E × ℝ).1 = (x : E) := by
  have hcopy := hH.symm
  obtain ⟨_, ⟨K, hK, oD, _⟩, _⟩ := hcopy
  obtain ⟨G, hG, fiZ⟩ := K.rJP hK oD c
  let A : (E × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ E ℝ).toAffineMap
  obtain ⟨J, hJ, hJs⟩ := K.co9 hK A c
  have ha : K.space ∩ {p : E × ℝ | p.2 = c} ⊆
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} :=
    fun _ hp => oD ▸ hp.1
  have hb : S ∩ {p | r p = c} ⊆ S := inter_subset_left
  have hmem (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
      (p : E × ℝ) ∈ K.space ∩ {p : E × ℝ | p.2 = c} ↔
        (H.symm p : E × ℝ) ∈ S ∩ {p | r p = c} := by
    have hc : r (H.symm p) = (p : E × ℝ).2 := by
      have h := congrArg Prod.snd (hval (H.symm p))
      rw [H.apply_symm_apply] at h
      exact h.symm
    have hpK : (p : E × ℝ) ∈ K.space := oD.symm ▸ p.property
    change ((p : E × ℝ) ∈ K.space ∧ (p : E × ℝ).2 = c) ↔
      (H.symm p : E × ℝ) ∈ S ∧ r (H.symm p) = c
    simp only [hpK, (H.symm p).property, hc, true_and]
  let Q := H.symm.aqz ha hb hmem
  have hQ : Q.f8 := hH.symm.aqz ha hb hmem J hJ hJs
  refine ⟨G.trans Q, hG.trans hQ, fun x => ?_⟩
  have h := congrArg Prod.fst (hval (H.symm ⟨G x, ha (G x).property⟩))
  rw [H.apply_symm_apply] at h
  exact h.symm.trans (congrArg Prod.fst (fiZ x))
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
theorem kgE
    {X : Type*} [Qd X] {C : Set X} (e : C ≃ₜ C)
    (hC : IsClosed C) (hfix : ∀ x : C, (x : X) ∈ frontier C → e x = x)
    {x : X} (hx : x ∉ interior C) : e.aY7 hC hfix x = x := by
  by_cases hxC : x ∈ C
  · exact e.ga1 hC hfix ⟨subset_closure hxC, hx⟩
  · exact e.b7E hC hfix hxC
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem rqe
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h3 : Module.finrank ℝ E = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.aaQ s).space := by
  classical
  let L := K.aaQ s
  have hL : L.faces.Finite := cwM hK s
  have rK9 {t : Finset E} (hst : s ⊆ t) :
      (convexHull ℝ (t : Set E) ∩ interior K.space).Nonempty := by
    obtain ⟨x, hxs, aga⟩ := nZ
    exact ⟨x, convexHull_mono hst hxs, aga⟩
  have hpure : ∀ t ∈ L.faces, ∃ u ∈ L.faces, u.card = 2 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := K.iYw
      hK ht.2.2 (rK9 Finset.subset_union_left)
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have hcard : (u \ s).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsu, hucard, h3, hscard]
    have hne : (u \ s).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨u \ s, ⟨K.down_closed hu Finset.sdiff_subset hne, ?_, ?_⟩, hcard, ?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · simpa only [Finset.union_sdiff_of_subset hsu] using hu
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hstu (Finset.mem_union_right s hx),
        fun hxs => Finset.disjoint_left.mp ht.2.1 hxs hx⟩
  have hconn : IsConnected L.space := by
    apply K.kkr hK hs _ nZ
    rw [K.bzb hs (show s.card = 1 + 1 from hscard), h3]
    norm_num
  have hdegree (v : L.vertices) :
      (L.lJ.pZ.neighborSet v).ncard = 2 := by
    rw [K.mNv s v]
    apply K.coY hK v.property.2.2 _
      (rK9 Finset.subset_union_left)
    have hv : v.val ∉ s := (K.cwm s v.property).2
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hv, hscard, h3]
  exact L.iNZ hL hpure
    (L.bns hL hconn) hdegree
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem abBP
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (A : Finset E → E →ᵃ[ℝ] ℝ)
    (f : E → X) (F : Set X)
    (hzero : ∀ t ∈ K.faces, t.card = 3 →
      ∀ x ∈ convexHull ℝ (t : Set E), A t x = 0 ↔ f x ∈ F)
    (fq : ∀ x ∈ frontier K.space, f x ∉ F)
    (e : K.bVp A) :
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}.ncard = 2 := by
  let q := K.dvO A e
  have hq := K.kvB A e
  have ht := K.e5X A e
  have hqF : f q ∈ F := (hzero _ ht.1 ht.2.1 q (convexHull_mono ht.2.2.1 hq.1)).mp hq.2
  have hqS : q ∈ K.space := K.convexHull_subset_space e.property.1 hq.1
  have aEo : q ∈ interior K.space := by
    by_contra hn
    exact fq q (show q ∈ closure K.space \ interior K.space from
      ⟨subset_closure hqS, hn⟩) hqF
  have hcard := K.i4N A e
  have ace := K.coY hK e.property.1
    (hcard.trans hdim.symm) ⟨q, hq.1, aEo⟩
  rw [K.a7d, hcard] at ace
  exact ace
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {E ι : Type*} [Qa E] [Qb ℝ E] [Finite ι]
theorem acU1
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {S r : Set E} {q p : E} (hr : r ⊆ {q})
    (hcover : S = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (hp : p ∈ S) (hpq : p ≠ q) :
    ∃ a b : E, a ≠ p ∧ b ≠ p ∧
      segment ℝ p a ∩ segment ℝ p b = {p} ∧
      segment ℝ p a ∪ segment ℝ p b ⊆ S ∧
      ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ segment ℝ p a ∪ segment ℝ p b := by
  classical
  have hpr : p ∉ r := fun h => hpq (hr h)
  obtain ⟨i, hpi⟩ := mem_iUnion.mp ((hcover.subset hp).resolve_left hpr)
  have abZ (j : ι) : ∀ᶠ x in 𝓝 p,
      x ∈ (P j).boundary ℝ → x ∈ (P i).boundary ℝ := by
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall fun _ hx => hx
    · have hpj : p ∉ (P j).boundary ℝ := fun hpj => hpq (hpair hji ⟨hpj, hpi⟩)
      filter_upwards [(P j).isClosed_boundary.isOpen_compl.mem_nhds hpj] with x hx
      exact fun hxj => (hx hxj).elim
  have c87 : IsClosed r := ((finite_singleton q).subset hr).isClosed
  have rKL : (P i).boundary ℝ ⊆ S :=
    fun x hx => hcover.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
  have hlocal : ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ (P i).boundary ℝ := by
    filter_upwards [Filter.eventually_all.mpr abZ,
      c87.isOpen_compl.mem_nhds hpr] with x hx hxr
    constructor
    · intro hxS
      obtain ⟨j, hxj⟩ := mem_iUnion.mp ((hcover.subset hxS).resolve_left hxr)
      exact hx j hxj
    · exact fun hx => rKL hx
  obtain ⟨a, b, ha, hb, hab, aDQ, iJ⟩ :=
    (P i).fwl (hP i).2 (hP i).1 hpi
  refine ⟨a, b, ha, hb, hab, aDQ.trans rKL, ?_⟩
  filter_upwards [hlocal, iJ] with x hx hy
  exact hx.trans hy
theorem acU2
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {S r : Set E} {q p : E} (hr : r ⊆ {q})
    (hcover : S = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    {k l : ℕ} (Q : Polygon E (k + 3)) (R : Polygon E (l + 3))
    (hQ : Function.Injective Q ∧ Q.vH)
    (hR : Function.Injective R ∧ R.vH)
    (hQS : Q.boundary ℝ ⊆ S) (hRS : R.boundary ℝ ⊆ S)
    (hpQ : p ∈ Q.boundary ℝ) (hpR : p ∈ R.boundary ℝ)
    (hQR : Q.boundary ℝ ∩ R.boundary ℝ ⊆ {p}) : p = q := by
  by_contra hpq
  obtain ⟨a, b, _, _, _, _, hlocal⟩ :=
    acU1 n P hP hr hcover hpair (hQS hpQ) hpq
  obtain ⟨u, v, hu, hv, huv, kvo, _⟩ := Q.fwl hQ.2 hQ.1 hpQ
  obtain ⟨w, _, hw, _, _, hwR, _⟩ := R.fwl hR.2 hR.1 hpR
  have huw : segment ℝ p u ∩ segment ℝ p w ⊆ {p} :=
    fun x hx => hQR ⟨kvo (Or.inl hx.1), hwR (Or.inl hx.2)⟩
  have hvw : segment ℝ p v ∩ segment ℝ p w ⊆ {p} :=
    fun x hx => hQR ⟨kvo (Or.inr hx.1), hwR (Or.inl hx.2)⟩
  exact NormedSpace.acLu hu hv hw huv.subset huw hvw
    ((subset_union_left.trans kvo).trans hQS)
    ((subset_union_right.trans kvo).trans hQS)
    ((subset_union_left.trans hwR).trans hRS)
    (hlocal.mono (fun _ hx => hx.mp))
theorem acNj
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {S r : Set E} {q p : E} (hr : r ⊆ {q})
    (hcover : S = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    {κ : Type*} (m : κ → ℕ) (Q : ∀ i, Polygon E (m i + 3))
    (hQ : ∀ i, Function.Injective (Q i) ∧ (Q i).vH)
    (hQS : ∀ i, (Q i).boundary ℝ ⊆ S)
    (b1I : Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ {p}))
    (ajQ : ¬ Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ))) :
    p = q := by
  classical
  have nZ := ajQ
  change ¬ ∀ i j, i ≠ j → Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ) at nZ
  push Not at nZ
  obtain ⟨i, j, hij, nZ⟩ := nZ
  obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp nZ
  have hxp : x = p := b1I hij ⟨hxi, hxj⟩
  exact acU2 n P hP hr hcover hpair
    (Q i) (Q j) (hQ i) (hQ j) (hQS i) (hQS j) (hxp ▸ hxi) (hxp ▸ hxj) (b1I hij)
end Polygon
end
section
open Set Geometry
namespace aKz
def cXh (β γ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc (β * p.1) β ∧ p.2 ≤ γ * p.1}
theorem acVv (β γ : ℝ) : Convex ℝ (cXh β γ) := by
  let X := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  have h := ((convex_Icc (0 : ℝ) 1).linear_preimage X).inter
    (((convex_Ici (0 : ℝ)).linear_preimage (Y - β • X)).inter
      (((convex_Iic β).linear_preimage Y).inter
        ((convex_Iic (0 : ℝ)).linear_preimage (Y - γ • X))))
  have hset : cXh β γ = X ⁻¹' Icc 0 1 ∩
      ((Y - β • X) ⁻¹' Ici 0 ∩ (Y ⁻¹' Iic β ∩ (Y - γ • X) ⁻¹' Iic 0)) := by
    ext p
    change ((p.1 ∈ Icc 0 1) ∧ (β * p.1 ≤ p.2 ∧ p.2 ≤ β) ∧ p.2 ≤ γ * p.1) ↔
      (p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 - β * p.1 ∧ p.2 ≤ β ∧ p.2 - γ * p.1 ≤ 0)
    simp only [sub_nonneg, sub_nonpos]
    tauto
  rw [hset]
  exact h
theorem acU5 {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    domain γ ∩ {p : ℝ × ℝ | p.2 ≤ β} = domain β ∪ cXh β γ := by
  ext p
  constructor
  · rintro ⟨hp, ht⟩
    by_cases hc : p.2 ≤ β * p.1
    · exact Or.inl ⟨hp.1, hp.2.1, hc⟩
    · exact Or.inr ⟨hp.1, ⟨le_of_not_ge hc, ht⟩, hp.2.2⟩
  · rintro (hp | hp)
    · refine ⟨⟨hp.1, hp.2.1, hp.2.2.trans
        (mul_le_mul_of_nonneg_right hβγ hp.1.1)⟩, ?_⟩
      exact hp.2.2.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hp.1.2 hβ)
    · exact ⟨⟨hp.1, (mul_nonneg hβ hp.1.1).trans hp.2.1.1, hp.2.2⟩, hp.2.1.2⟩
theorem acU6 {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    domain β ∩ cXh β γ = segment ℝ ((0, 0) : ℝ × ℝ) (1, β) := by
  have w8 (s : ℝ) : AffineMap.lineMap ((0, 0) : ℝ × ℝ) (1, β) s = (s, β * s) := by
    apply Prod.ext <;> simp [AffineMap.lineMap_apply_module', mul_comm]
  ext p
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨hp, hr⟩
    have ht : p.2 = β * p.1 := le_antisymm hp.2.2 hr.2.1.1
    exact ⟨p.1, hp.1, (w8 p.1).trans (Prod.ext rfl ht.symm)⟩
  · rintro ⟨s, hs, rfl⟩
    rw [w8]
    refine ⟨⟨hs, mul_nonneg hβ hs.1, le_rfl⟩, hs, ⟨le_rfl, ?_⟩, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 hβ
    · exact mul_le_mul_of_nonneg_right hβγ hs.1
theorem acU4 {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) :
    cXh β γ =
      convexHull ℝ (range ![((0, 0) : ℝ × ℝ), (1, β), (β / γ, β)]) := by
  have hγ : 0 < γ := hβ.trans hβγ
  have o8 : 0 < γ - β := sub_pos.mpr hβγ
  apply Subset.antisymm
  · intro p hp
    apply mem_convexHull_of_exists_fintype
      ![1 - p.2 / β, (γ * p.1 - p.2) / (γ - β),
        γ * (p.2 - β * p.1) / (β * (γ - β))]
      ![((0, 0) : ℝ × ℝ), (1, β), (β / γ, β)]
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr ((div_le_one hβ).mpr hp.2.1.2)
      · exact div_nonneg (sub_nonneg.mpr hp.2.2) o8.le
      · exact div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hp.2.1.1))
          (mul_nonneg hβ.le o8.le)
    · simp [Fin.sum_univ_succ]
      field_simp [hβ.ne', hγ.ne', o8.ne']
      ring
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ] <;>
        field_simp [hβ.ne', hγ.ne', o8.ne'] <;> ring
  · apply convexHull_min ?_ (acVv β γ)
    rintro p ⟨i, rfl⟩
    fin_cases i
    · simp [cXh, hβ.le]
    · simp [cXh, hβγ.le]
    · have hfrac : β / γ ≤ 1 := (div_le_one hγ).mpr hβγ.le
      change (β / γ, β) ∈ cXh β γ
      refine ⟨⟨div_nonneg hβ.le hγ.le, hfrac⟩, ⟨?_, le_rfl⟩, ?_⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac hβ.le
      · have heq : γ * (β / γ) = β := by field_simp
        rw [heq]
end aKz
end
section
open Set Geometry
namespace Set
theorem nlG
    {X : Type*} [Qd X] {s t U : Set X}
    (hU : IsOpen U) (heq : s ∩ U = t ∩ U) :
    frontier s ∩ U = frontier t ∩ U := by
  have hclosure : closure s ∩ U = closure t ∩ U := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxU⟩
      have h := hU.closure_inter ⟨hx, hxU⟩
      rw [heq] at h
      exact ⟨closure_mono inter_subset_left h, hxU⟩
    · rintro x ⟨hx, hxU⟩
      have h := hU.closure_inter ⟨hx, hxU⟩
      rw [← heq] at h
      exact ⟨closure_mono inter_subset_left h, hxU⟩
  have hinterior : interior s ∩ U = interior t ∩ U := by
    calc
      interior s ∩ U = interior (s ∩ U) := by rw [interior_inter, hU.interior_eq]
      _ = interior (t ∩ U) := congrArg interior heq
      _ = interior t ∩ U := by rw [interior_inter, hU.interior_eq]
  apply Subset.antisymm
  · rintro x ⟨⟨hx, hxi⟩, hxU⟩
    exact ⟨⟨(hclosure.subset ⟨hx, hxU⟩).1,
      fun hi => hxi ((hinterior.symm.subset ⟨hi, hxU⟩).1)⟩, hxU⟩
  · rintro x ⟨⟨hx, hxi⟩, hxU⟩
    exact ⟨⟨(hclosure.symm.subset ⟨hx, hxU⟩).1,
      fun hi => hxi ((hinterior.subset ⟨hi, hxU⟩).1)⟩, hxU⟩
end Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
private theorem nlH (H : Finset (E →ₗ[ℝ] ℝ)) :
    IsOpen {x : E | ∀ A ∈ H, A x < 1} := by
  simp only [ofPred_forall]
  exact isOpen_biInter_finset fun A _ =>
    isOpen_lt A.continuous_of_finiteDimensional continuous_const
private theorem rLz
    (H : Finset (E →ₗ[ℝ] ℝ)) {p : E}
    (hp : ∀ A ∈ H, A p ≤ 1) (aaD : ∃ A ∈ H, A p = 1) :
    p ∈ frontier {x : E | ∀ A ∈ H, A x ≤ 1} := by
  have hclosed : IsClosed {x : E | ∀ A ∈ H, A x ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun A _ =>
      isClosed_le A.continuous_of_finiteDimensional continuous_const
  refine ⟨hclosed.closure_eq.symm ▸ hp, ?_⟩
  intro hint
  obtain ⟨A, hAH, hAp⟩ := aaD
  have bz7 : A ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at hAp
    exact zero_ne_one hAp
  let B : E →ᵃ[ℝ] ℝ := A.toAffineMap - AffineMap.const ℝ E 1
  have hB : B.linear ≠ 0 := by simpa [B] using bz7
  have hsub : {x : E | ∀ L ∈ H, L x ≤ 1} ⊆ {x | B x ≤ 0} := by
    intro x hx
    change A x - 1 ≤ 0
    exact sub_nonpos.mpr (hx A hAH)
  have hi := interior_mono hsub hint
  rw [B.gTm hB] at hi
  change A p - 1 < 0 at hi
  rw [hAp] at hi
  linarith
open scoped Classical in
private theorem rLA
    (H G : Finset (E →ₗ[ℝ] ℝ)) {p : E} {B D : Set E}
    (hpB : p ∈ interior B) (hpH : ∀ A ∈ H, A p ≤ 1)
    (hpG : ∀ A ∈ G, A p < 1)
    (hD : D = B ∩ {x | ∀ A ∈ H.filter (fun A => A p = 1) ∪ G, A x ≤ 1}) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      D ∩ U = {x | ∀ A ∈ H, A x ≤ 1} ∩ U := by
  classical
  let I := H.filter fun A => A p ≠ 1
  let U := (interior B ∩ {x | ∀ A ∈ I, A x < 1}) ∩ {x | ∀ A ∈ G, A x < 1}
  have hU : IsOpen U :=
    (isOpen_interior.inter (nlH I)).inter
      (nlH G)
  have hpU : p ∈ U := by
    refine ⟨⟨hpB, ?_⟩, hpG⟩
    intro A hA
    have h := Finset.mem_filter.mp hA
    exact lt_of_le_of_ne (hpH A h.1) h.2
  refine ⟨U, hU, hpU, ?_⟩
  rw [hD]
  apply Subset.antisymm
  · rintro x ⟨⟨_, hx⟩, hxU⟩
    refine ⟨?_, hxU⟩
    intro A hAH
    by_cases hAp : A p = 1
    · exact hx A (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAH, hAp⟩))
    · exact (hxU.1.2 A (Finset.mem_filter.mpr ⟨hAH, hAp⟩)).le
  · rintro x ⟨hxH, hxU⟩
    refine ⟨⟨interior_subset hxU.1.1, ?_⟩, hxU⟩
    intro A hA
    rcases Finset.mem_union.mp hA with hAH | hAG
    · exact hxH A (Finset.mem_filter.mp hAH).1
    · exact (hxU.2 A hAG).le
theorem acWC
    (H J : Finset (E →ₗ[ℝ] ℝ)) (a b : E)
    (ha : ∀ A ∈ H, A a ≤ 1) (hb : ∀ A ∈ J, A b ≤ 1)
    (kvF : ∃ A ∈ H, A a = 1) (nlI : ∃ A ∈ J, A b = 1)
    (rLB : ∀ A ∈ H, A a = 1 → A b < 1)
    (acWD : ∀ A ∈ J, A b = 1 → A a < 1) :
    ∃ (K : SimplicialComplex ℝ E) (U V : Set E),
      K.faces.Finite ∧ Qe K.space ∧ Convex ℝ K.space ∧
      (0 : E) ∈ interior K.space ∧ IsOpen U ∧ a ∈ U ∧
      IsOpen V ∧ b ∈ V ∧ Disjoint U V ∧
      K.space ∩ U = {x | ∀ A ∈ H, A x ≤ 1} ∩ U ∧
      K.space ∩ V = {x | ∀ A ∈ J, A x ≤ 1} ∩ V ∧
      frontier K.space ∩ U = frontier {x | ∀ A ∈ H, A x ≤ 1} ∩ U ∧
      frontier K.space ∩ V = frontier {x | ∀ A ∈ J, A x ≤ 1} ∩ V ∧
      a ∈ frontier K.space ∧ b ∈ frontier K.space := by
  classical
  let HA := H.filter fun A => A a = 1
  let JB := J.filter fun A => A b = 1
  let G := HA ∪ JB
  obtain ⟨B, hB, f6Y, aAW⟩ :=
    ((Set.toFinite ({0, a, b} : Set E)).isCompact).bYC
  let F : Finset (E →ᵃ[ℝ] ℝ) :=
    G.image fun A => A.toAffineMap - AffineMap.const ℝ E 1
  obtain ⟨K, hK, hKD⟩ := B.bKa hB F
  have cmr : {x | ∀ A ∈ F, A x ≤ 0} = {x : E | ∀ A ∈ G, A x ≤ 1} := by
    ext x
    simp only [F, mem_setOf_eq, Finset.forall_mem_image]
    change (∀ A ∈ G, A x - 1 ≤ 0) ↔ ∀ A ∈ G, A x ≤ 1
    simp only [sub_nonpos]
  rw [cmr] at hKD
  have dXD : Convex ℝ K.space := by
    rw [hKD]
    apply f6Y.inter
    simp only [ofPred_forall]
    exact convex_iInter fun A => convex_iInter fun _ =>
      (convex_Iic (1 : ℝ)).linear_preimage A
  have h0K : (0 : E) ∈ interior K.space := by
    have hsub : interior B.space ∩ {x : E | ∀ A ∈ G, A x < 1} ⊆ K.space := by
      rw [hKD]
      exact fun x hx => ⟨interior_subset hx.1, fun A hA => (hx.2 A hA).le⟩
    apply interior_maximal hsub
      (isOpen_interior.inter (nlH G))
    exact ⟨aAW (by simp), fun A _ => by rw [map_zero]; exact zero_lt_one⟩
  have hJa : ∀ A ∈ JB, A a < 1 := by
    intro A hA
    exact acWD A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
  have hHb : ∀ A ∈ HA, A b < 1 := by
    intro A hA
    exact rLB A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
  obtain ⟨U₀, hU₀, haU₀, acWF⟩ := rLA H JB
    (aAW (by simp)) ha hJa hKD
  have koz : K.space = B.space ∩
      {x | ∀ A ∈ J.filter (fun A => A b = 1) ∪ HA, A x ≤ 1} := by
    simpa only [G, JB, Finset.union_comm] using hKD
  obtain ⟨V₀, hV₀, hbV₀, acWH⟩ := rLA J HA
    (aAW (by simp)) hb hHb koz
  have hane : a ≠ b := by
    intro heq
    obtain ⟨A, hAH, hAa⟩ := kvF
    have h := rLB A hAH hAa
    rw [← heq, hAa] at h
    exact lt_irrefl _ h
  obtain ⟨U₁, V₁, hU₁, hV₁, haU₁, d6P, hdis⟩ := t2_separation hane
  let U := U₀ ∩ U₁
  let V := V₀ ∩ V₁
  have hU : IsOpen U := hU₀.inter hU₁
  have hV : IsOpen V := hV₀.inter hV₁
  have haU : a ∈ U := ⟨haU₀, haU₁⟩
  have hbV : b ∈ V := ⟨hbV₀, d6P⟩
  have fb7 : K.space ∩ U = {x | ∀ A ∈ H, A x ≤ 1} ∩ U := by
    change K.space ∩ (U₀ ∩ U₁) = _
    rw [← inter_assoc, acWF, inter_assoc]
  have dkm : K.space ∩ V = {x | ∀ A ∈ J, A x ≤ 1} ∩ V := by
    change K.space ∩ (V₀ ∩ V₁) = _
    rw [← inter_assoc, acWH, inter_assoc]
  have a6F := nlG hU fb7
  have a80 := nlG hV dkm
  refine ⟨K, U, V, hK, K.adC hK, dXD, h0K,
    hU, haU, hV, hbV, hdis.mono inter_subset_right inter_subset_right,
    fb7, dkm, a6F, a80, ?_, ?_⟩
  · exact (a6F.symm.subset ⟨rLz H ha kvF,
      haU⟩).1
  · exact (a80.symm.subset ⟨rLz J hb nlI,
      hbV⟩).1
theorem acWJ
    (H J : Finset (E →ₗ[ℝ] ℝ)) (a b : E) {r : ℝ}
    (hr : 0 < r) (hab : b = -(r • a))
    (ha : ∀ A ∈ H, A a ≤ 1) (hb : ∀ A ∈ J, A b ≤ 1)
    (kvF : ∃ A ∈ H, A a = 1) (nlI : ∃ A ∈ J, A b = 1) :
    ∃ (K : SimplicialComplex ℝ E) (U V : Set E),
      K.faces.Finite ∧ Qe K.space ∧ Convex ℝ K.space ∧
      (0 : E) ∈ interior K.space ∧ IsOpen U ∧ a ∈ U ∧
      IsOpen V ∧ b ∈ V ∧ Disjoint U V ∧
      K.space ∩ U = {x | ∀ A ∈ H, A x ≤ 1} ∩ U ∧
      K.space ∩ V = {x | ∀ A ∈ J, A x ≤ 1} ∩ V ∧
      frontier K.space ∩ U = frontier {x | ∀ A ∈ H, A x ≤ 1} ∩ U ∧
      frontier K.space ∩ V = frontier {x | ∀ A ∈ J, A x ≤ 1} ∩ V ∧
      a ∈ frontier K.space ∧ b ∈ frontier K.space := by
  apply acWC H J a b ha hb kvF nlI
  · intro A _ hAa
    rw [hab, map_neg, map_smul, smul_eq_mul, hAa, mul_one]
    linarith
  · intro A _ hAb
    rw [hab, map_neg, map_smul, smul_eq_mul] at hAb
    by_contra h
    have hnonneg : 0 ≤ A a := zero_le_one.trans (not_lt.mp h)
    have hmul := mul_nonneg hr.le hnonneg
    linarith
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F G H : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
  [Qa H] [Qb ℝ H]
theorem fF.prodMap {f : E → G} {g : F → H} {s : Set E} {t : Set F}
    (hf : fF f s) (hg : fF g t) :
    fF (Prod.map f g) (s ×ˢ t) := by
  obtain ⟨K, hK, rfl, hfa⟩ := hf
  obtain ⟨J, hJ, rfl, hga⟩ := hg
  obtain ⟨L, hL, oD, dOq⟩ := K.bwJ J hK hJ
  refine ⟨L, hL, oD, ?_⟩
  intro q hq
  obtain ⟨s, hs, t, ht, hqt⟩ := dOq q hq
  obtain ⟨a, ha⟩ := hfa s hs
  obtain ⟨b, hb⟩ := hga t ht
  refine ⟨a.prodMap b, fun x hx => ?_⟩
  exact Prod.ext (ha (hqt hx).1) (hb (hqt hx).2)
end Geometry
namespace Homeomorph
variable {E F G H : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
  [Qa H] [Qb ℝ H]
theorem f8.prod {s : Set E} {t : Set F} {u : Set G} {v : Set H}
    {e : s ≃ₜ u} {d : t ≃ₜ v} (he : e.f8) (hd : d.f8) :
    ((Homeomorph.Set.prod s t).trans
      ((e.prodCongr d).trans (Homeomorph.Set.prod u v).symm)).f8 := by
  obtain ⟨f, hf, heval⟩ := he
  obtain ⟨g, hg, aSG⟩ := hd
  refine ⟨Prod.map f g, hf.prodMap hg, fun p => ?_⟩
  exact Prod.ext (heval ⟨(p : E × F).1, p.property.1⟩)
    (aSG ⟨(p : E × F).2, p.property.2⟩)
end Homeomorph
namespace Set
variable {E F X Y : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X] [Qa Y] [Qb ℝ Y]
  [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem c8.prod {s b : Set X} {t c : Set Y}
    (hs : c8 E s b) (ht : c8 F t c) :
    c8 (E × F) (s ×ˢ t) ((b ×ˢ t) ∪ (s ×ˢ c)) := by
  obtain ⟨hbs, C, hC, a3t, aYC, e, he, heb⟩ := hs
  obtain ⟨hct, D, hD, brQ, a90, d, hd, hdc⟩ := ht
  let H := (Homeomorph.Set.prod s t).trans
    ((e.prodCongr d).trans (Homeomorph.Set.prod C D).symm)
  have hne : (interior (C ×ˢ D)).Nonempty := by
    rw [interior_prod_eq]
    exact aYC.prod a90
  refine ⟨union_subset (prod_mono hbs Subset.rfl) (prod_mono Subset.rfl hct),
    C ×ˢ D, hC.prod hD, a3t.prod brQ, hne, H, he.prod hd, ?_⟩
  intro p
  let x : s := ⟨(p : X × Y).1, p.property.1⟩
  let y : t := ⟨(p : X × Y).2, p.property.2⟩
  change (((p : X × Y).1 ∈ b ∧ (p : X × Y).2 ∈ t) ∨
    ((p : X × Y).1 ∈ s ∧ (p : X × Y).2 ∈ c)) ↔
      ((e x : E), (d y : F)) ∈ frontier (C ×ˢ D)
  rw [frontier_prod_eq, hC.isClosed.closure_eq, hD.isClosed.closure_eq]
  change (((x : X) ∈ b ∧ (y : Y) ∈ t) ∨ ((x : X) ∈ s ∧ (y : Y) ∈ c)) ↔
    (((e x : E) ∈ C ∧ (d y : F) ∈ frontier D) ∨
      ((e x : E) ∈ frontier C ∧ (d y : F) ∈ D))
  simp only [x.property, y.property, (e x).property, (d y).property,
    true_and, and_true, ← heb x, ← hdc y]
  exact or_comm
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qd E]
theorem ac2D {D : Set E} (hD : IsClosed D) :
    frontier (D ×ˢ Icc (-1 : ℝ) 1) \ interior D ×ˢ {1} =
      (D ×ˢ {-1}) ∪ (frontier D ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_prod_eq, hD.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  ext p
  constructor
  · rintro ⟨hp, aSL⟩
    rcases hp with ⟨hpD, hpt⟩ | c5S
    · have eB2 : p.2 = -1 ∨ p.2 = 1 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hpt
      rcases eB2 with ht | ht
      · exact Or.inl ⟨hpD, ht⟩
      · exact Or.inr ⟨⟨subset_closure hpD, fun hi => aSL ⟨hi, ht⟩⟩,
          by rw [ht]; constructor <;> norm_num⟩
    · exact Or.inr c5S
  · intro hp
    rcases hp with ⟨hpD, hpt⟩ | c5S
    · have ht : p.2 = -1 := hpt
      refine ⟨Or.inl ⟨hpD, ?_⟩, ?_⟩
      · simp only [ht, mem_insert_iff, mem_singleton_iff, true_or]
      · intro hi
        have htop : p.2 = 1 := hi.2
        linarith
    · exact ⟨Or.inr c5S, fun hi => c5S.1.2 hi.1⟩
end Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem ac2E
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {D : Set E} (hD : Qe D) (hcv : Convex ℝ D)
    (hne : (interior D).Nonempty) (hKD : K.space = D) :
    ∃ L : SimplicialComplex ℝ (E × ℝ), L.faces.Finite ∧
      L.space = frontier (D ×ˢ Icc (-1 : ℝ) 1) \ interior D ×ˢ {1} := by
  let a : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (-1))
  have ha : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have hKa := K.wY a
  let B := hKa.afc ha.injOn
  have hB : B.faces.Finite := hKa.apx ha.injOn hK
  have hBD : B.space = D ×ˢ {(-1 : ℝ)} := by
    rw [hKa.akX, hKD]
    exact (prod_singleton (s := D) (b := (-1 : ℝ))).symm
  let J := K.aVZ D
  have hJ : J.faces.Finite := K.a8i D hK
  have hJD : J.space = frontier D := K.a8j hD.isClosed hcv hne hKD
  have ahM := aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨R, hR, hRI, _⟩, _⟩, _⟩ := ahM
  obtain ⟨C, hC, hCs, _⟩ := J.bwJ R hJ hR
  rw [hJD, hRI] at hCs
  obtain ⟨L, hL, hLs⟩ := B.a8k C hB hC
  refine ⟨L, hL, ?_⟩
  rw [hLs, hBD, hCs, ac2D hD.isClosed]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem qYd
    (T : ι → Set E) (A : E → ℝ) {α β : ℝ} (hαβ : α ≤ β)
    (C : ∀ i, ((T i ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ T i)
    (hC : ∀ i, (C i).f8)
    (ju : ∀ i p, A (C i p) = (p : E × ℝ).2)
    (acR : ∀ i (x : E) (hx : x ∈ T i ∩ {x | A x = α}),
      (C i ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ⟩⟩⟩ : E) = x)
    (adq : ∀ i j p, (C i p : E) ∈ T j ↔ (p : E × ℝ).1 ∈ T j)
    (hinj : ∀ i j, i ≠ j → InjOn A (T i ∩ T j)) :
    ∃ H : (((⋃ i, T i) ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ
        (⋃ i, T i),
      H.f8 ∧ (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ (⋃ i, T i) ∩ {x | A x = α}),
        (H ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ⟩⟩⟩ : E) = x) ∧
      ∀ i (p : ((T i ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ))),
        (H ⟨p, ⟨⟨mem_iUnion.mpr ⟨i, p.property.1.1⟩,
        p.property.1.2⟩, p.property.2⟩⟩ : E) = C i p := by
  classical
  let S : ι → Set (E × ℝ) := fun i => (T i ∩ {x | A x = α}) ×ˢ Icc α β
  have hmem : ∀ i j (p : S i), (p : E × ℝ) ∈ S j ↔ (C i p : E) ∈ T j := by
    intro i j p
    constructor
    · exact fun hp => (adq i j p).mpr hp.1.1
    · exact fun hp => ⟨⟨(adq i j p).mp hp, p.property.1.2⟩, p.property.2⟩
  have hagree : ∀ i j (p : E × ℝ) (hi : p ∈ S i) (hj : p ∈ S j),
      (C i ⟨p, hi⟩ : E) = C j ⟨p, hj⟩ := by
    intro i j p hi hj
    by_cases hij : i = j
    · subst j
      rfl
    apply hinj i j hij
      ⟨(C i ⟨p, hi⟩).property, (hmem i j ⟨p, hi⟩).mp hj⟩
      ⟨(hmem j i ⟨p, hj⟩).mp hi, (C j ⟨p, hj⟩).property⟩
    exact (ju i ⟨p, hi⟩).trans (ju j ⟨p, hj⟩).symm
  have hsource : (⋃ i, S i) = ((⋃ i, T i) ∩ {x | A x = α}) ×ˢ Icc α β := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact ⟨⟨mem_iUnion.mpr ⟨i, hi.1.1⟩, hi.1.2⟩, hi.2⟩
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1.1
      exact mem_iUnion.mpr ⟨i, ⟨⟨hi, hp.1.2⟩, hp.2⟩⟩
  obtain ⟨G, hG, ac22⟩ := cwF S T C hC hmem hagree
  let H := (Homeomorph.setCongr hsource.symm).trans G
  have hres (i : ι) (p : S i) :
      (H ⟨p, ⟨⟨mem_iUnion.mpr ⟨i, p.property.1.1⟩,
        p.property.1.2⟩, p.property.2⟩⟩ : E) = C i p := ac22 i p
  refine ⟨H, hG.setCongr hsource rfl, ?_, ?_, hres⟩
  · intro p
    obtain ⟨i, hi⟩ := mem_iUnion.mp p.property.1.1
    have hp : (p : E × ℝ) ∈ S i := ⟨⟨hi, p.property.1.2⟩, p.property.2⟩
    exact (congrArg A (hres i ⟨p, hp⟩)).trans (ju i ⟨p, hp⟩)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact (hres i ⟨(x, α), ⟨⟨hi, hx.2⟩, ⟨le_rfl, hαβ⟩⟩⟩).trans
      (acR i x ⟨hi, hx.2⟩)
end Homeomorph
end
section
open Set Geometry AffineMap
namespace bD2
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def gfh (l r : E) (α β : ℝ) :
    (ℝ × ℝ) →ᴬ[ℝ] (E × ℝ) :=
  (ContinuousAffineMap.lineMap l r).prodMap (ContinuousAffineMap.lineMap α β)
theorem i4c (l r : E) (α β : ℝ) (p : ℝ × ℝ) :
    gfh l r α β p =
      (lineMap l r p.1, α + (β - α) * p.2) := by
  refine Prod.ext rfl ?_
  change lineMap α β p.2 = α + (β - α) * p.2
  rw [lineMap_apply_ring']
  ring
theorem rHX {l r : E} (hlr : l ≠ r)
    {α β : ℝ} (hαβ : α ≠ β) :
    Function.Injective (gfh l r α β) := by
  intro p q hpq
  exact Prod.ext ((lineMap_injective ℝ hlr) (congrArg Prod.fst hpq))
    ((lineMap_injective ℝ hαβ) (congrArg Prod.snd hpq))
theorem i4b {l r : E} {α β : ℝ} (hαβ : α ≤ β) :
    gfh l r α β '' square = segment ℝ l r ×ˢ Icc α β := by
  change Prod.map (lineMap l r) (lineMap α β) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
  rw [prodMap_image_prod, ← segment_eq_image_lineMap, ← segment_eq_image_lineMap,
    segment_eq_Icc hαβ]
theorem kut {l r : E} (hlr : l ≠ r)
    {α β : ℝ} (hαβ : α < β) :
    ∃ e : square ≃ₜ (segment ℝ l r ×ˢ Icc α β : Set (E × ℝ)),
      e.f8 ∧ ∀ p : square,
        (e p : E × ℝ) = (lineMap l r (p : ℝ × ℝ).1,
          α + (β - α) * (p : ℝ × ℝ).2) := by
  obtain ⟨K, hK, oD⟩ := njo
  have hPL : fF (gfh l r α β) square :=
    ⟨K, hK, oD, K.wY _⟩
  have hex := hPL.akI (rHX hlr hαβ.ne).injOn
  rw [i4b hαβ.le] at hex
  obtain ⟨e, he, heval⟩ := hex
  exact ⟨e, he, fun p => (heval p).trans (i4c l r α β p)⟩
end bD2
end
section
open Set
namespace IsLocalHomeomorphOn
theorem prodMap {X Y Z W : Type*} [Qd X] [Qd Y]
    [Qd Z] [Qd W] {f : X → Y} {g : Z → W}
    {U : Set X} {V : Set Z} (hf : Qh f U)
    (hg : Qh g V) :
    Qh (Prod.map f g) (U ×ˢ V) := by
  intro z hz
  obtain ⟨e, hze, he⟩ := hf z.1 hz.1
  obtain ⟨d, hzd, hd⟩ := hg z.2 hz.2
  refine ⟨e.prod d, ⟨hze, hzd⟩, ?_⟩
  funext p
  exact Prod.ext (congrFun he p.1) (congrFun hd p.2)
end IsLocalHomeomorphOn
namespace dKA
variable {X Y C : Type*} [Qd X] [Qd Y] [Qd C]
def nmn (X C : Type*) [Qd X] [Qd C] :
    ((X × C) × ℝ) ≃ₜ ((X × ℝ) × C) where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def gfF (X : Type*) [Qd X] (L : (C × ℝ) ≃ₜ (C × ℝ)) :
    ((X × C) × ℝ) ≃ₜ ((X × C) × ℝ) :=
  (Homeomorph.prodAssoc X C ℝ).trans
    (((Homeomorph.refl X).prodCongr L).trans (Homeomorph.prodAssoc X C ℝ).symm)
def kv0 (f : X × ℝ → Y × ℝ) (z : (X × C) × ℝ) : (Y × C) × ℝ :=
  (( (f (z.1.1, z.2)).1, z.1.2), (f (z.1.1, z.2)).2)
theorem ac2Y (f : X × ℝ → Y × ℝ)
    (hf : Qh f (univ ×ˢ Ioo (-1) 1)) :
    Qh (kv0 (C := C) f) (univ ×ˢ Ioo (-1) 1) := by
  have hprod := hf.prodMap (V := (univ : Set C))
    (Homeomorph.refl C).isLocalHomeomorph.isLocalHomeomorphOn
  have fO : Qh
      (Prod.map f id ∘ nmn X C) (univ ×ˢ Ioo (-1) 1) :=
    hprod.comp (nmn X C).isLocalHomeomorph.isLocalHomeomorphOn
      (fun _ hz => ⟨⟨mem_univ _, hz.2⟩, mem_univ _⟩)
  exact (nmn Y C).symm.isLocalHomeomorph.isLocalHomeomorphOn.comp fO
    (fun _ _ => mem_univ _)
def conjugation (L : (C × ℝ) ≃ₜ (C × ℝ)) (f : X × ℝ → Y × ℝ) :
    (X × C) × ℝ → (Y × C) × ℝ :=
  gfF Y L.symm ∘ kv0 f ∘ gfF X L
theorem acZk (L : (C × ℝ) ≃ₜ (C × ℝ))
    (hL : MapsTo L (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (hLi : MapsTo L.symm (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (f : X × ℝ → Y × ℝ)
    (hf : Qh f (univ ×ˢ Ioo (-1) 1))
    (aNM : MapsTo f (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1)) :
    Qh (conjugation L f) (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo (conjugation L f) (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      ∀ z ∈ univ ×ˢ Ioo (-1) 1,
        ∃ t ∈ Ioo (-1) 1, (conjugation L f z).1.1 = (f (z.1.1, t)).1 := by
  have hpre : MapsTo (gfF X L) (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) :=
    fun _ hz => ⟨mem_univ _, (hL ⟨mem_univ _, hz.2⟩).2⟩
  have hmid : MapsTo (kv0 (C := C) f)
      (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) :=
    fun _ hz => ⟨mem_univ _, (aNM ⟨mem_univ _, hz.2⟩).2⟩
  have hpost : MapsTo (gfF Y L.symm)
      (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) :=
    fun _ hz => ⟨mem_univ _, (hLi ⟨mem_univ _, hz.2⟩).2⟩
  refine ⟨(gfF Y L.symm).isLocalHomeomorph.isLocalHomeomorphOn.comp
    ((ac2Y f hf).comp
      (gfF X L).isLocalHomeomorph.isLocalHomeomorphOn hpre)
        (fun _ _ => mem_univ _), ?_, ?_⟩
  · exact fun _ hz => hpost (hmid (hpre hz))
  · intro z hz
    exact ⟨(L (z.1.2, z.2)).2, (hL ⟨mem_univ _, hz.2⟩).2, rfl⟩
theorem ac2P (L : (C × ℝ) ≃ₜ (C × ℝ))
    (hL : MapsTo L (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (f : X × ℝ → Y × ℝ) (g : X → Y) (U : Set X)
    (hprod : EqOn f (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-1) 1))
    {x : X} (hx : x ∈ U) (c : C) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    conjugation L f ((x, c), t) = ((g x, c), t) := by
  have hv : f (x, (L (c, t)).2) = (g x, (L (c, t)).2) :=
    hprod ⟨hx, (hL ⟨mem_univ _, ht⟩).2⟩
  change (( (f (x, (L (c, t)).2)).1,
    (L.symm ((L (c, t)).1, (f (x, (L (c, t)).2)).2)).1),
      (L.symm ((L (c, t)).1, (f (x, (L (c, t)).2)).2)).2) = _
  rw [hv]
  change ((g x, (L.symm (L (c, t))).1), (L.symm (L (c, t))).2) = _
  rw [L.symm_apply_apply]
theorem ac2Q (L : (C × ℝ) ≃ₜ (C × ℝ))
    (q : ℝ → C) (f : X × ℝ → Y × ℝ) {a delta : ℝ} (hda : delta ≤ a)
    (alH : ∀ s : ℝ, |s| ≤ a → ∀ t : ℝ, |t| ≤ a → L (q s, t) = (q (-t), s))
    (hinv : ∀ s : ℝ, |s| ≤ a → ∀ t : ℝ, |t| ≤ a → L.symm (q s, t) = (q t, -s))
    (ju : ∀ x : X, ∀ s : ℝ, |s| ≤ delta → |(f (x, s)).2| ≤ a)
    (x : X) {s t : ℝ} (hs : |s| ≤ delta) (ht : |t| ≤ delta) :
    conjugation L f ((x, q s), t) = (((f (x, s)).1, q (f (x, s)).2), t) := by
  have daM := alH s (hs.trans hda) t (ht.trans hda)
  have hLi := hinv (-t) (by simpa only [abs_neg] using ht.trans hda)
    (f (x, s)).2 (ju x s hs)
  change (( (f (x, (L (q s, t)).2)).1,
    (L.symm ((L (q s, t)).1, (f (x, (L (q s, t)).2)).2)).1),
      (L.symm ((L (q s, t)).1, (f (x, (L (q s, t)).2)).2)).2) = _
  rw [daM]
  simp only [hLi, neg_neg]
end dKA
end
section
open Set Geometry
namespace Homeomorph
variable {X : Type*} [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem acSu
    {P C R : Set X} (e : P ≃ₜ C) (he : e.f8)
    (hR : Qe R) (hCP : C ⊆ P)
    (hfix : ∀ x : P, (x : X) ∈ R → (e x : X) = x)
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite) (oD : K.space = P ∪ R) :
    ∃ H : (P ∪ R : Set X) ≃ₜ (C ∪ R : Set X), H.f8 ∧
      (∀ x : P, (H ⟨x, Or.inl x.property⟩ : X) = e x) ∧
      ∀ x : R, (H ⟨x, Or.inr x.property⟩ : X) = x := by
  classical
  obtain ⟨g, hg, hgv⟩ := he
  have adq (x : P) : (x : X) ∈ R ↔ (e x : X) ∈ R := by
    constructor
    · intro hx
      rwa [hfix x hx]
    · intro hx
      let y : P := ⟨e x, hCP (e x).property⟩
      have hey : e y = e x := Subtype.ext (hfix y hx)
      have hyx : y = x := e.injective hey
      exact congrArg Subtype.val hyx ▸ hx
  obtain ⟨H, hHP, hHR⟩ := ftN hg.isCompact hR e
    (Homeomorph.refl R) adq (fun x hxP hxR => hfix ⟨x, hxP⟩ hxR)
  let f : X → X := fun x => if hx : x ∈ P ∪ R then H ⟨x, hx⟩ else x
  have hfv (x : (P ∪ R : Set X)) : f x = (H x : X) := by
    dsimp only [f]
    rw [dif_pos x.property]
  have hgf : EqOn g f P := by
    intro x hx
    exact (hgv ⟨x, hx⟩).symm.trans
      ((hHP ⟨x, hx⟩).symm.trans (hfv ⟨x, Or.inl hx⟩).symm)
  have hfcont : Qj f (P ∪ R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp H.continuous using 1
    funext x
    exact hfv x
  have hoff (x : X) (hx : x ∈ K.space) (hxP : x ∉ P) : f x = x := by
    have hxR : x ∈ R := (oD.subset hx).resolve_left hxP
    exact (hfv ⟨x, Or.inr hxR⟩).trans (hHR ⟨x, hxR⟩)
  have hPL := (hg.congr hgf).rN8
    K hK (oD.symm ▸ hfcont) (ContinuousAffineMap.id ℝ X) hoff
  rw [oD] at hPL
  exact ⟨H, ⟨f, hPL, fun x => (hfv x).symm⟩, hHP, hHR⟩
end Homeomorph
end
section
open Set
namespace Set
theorem ac4C {X : Type*}
    [Qd X] {U V : Set X} (hV : IsOpen V)
    (hUV : U ⊆ V) : closure U ∩ Vᶜ = frontier U ∩ frontier V := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨⟨hx.1, fun hi => hx.2 (hUV (interior_subset hi))⟩,
      ⟨(closure_mono hUV) hx.1, fun hi => hx.2 (interior_subset hi)⟩⟩
  · intro x hx
    refine ⟨hx.1.1, ?_⟩
    intro hxV
    exact hx.2.2 (by rwa [hV.interior_eq])
theorem acT1 {X : Type*} [Qd X]
    {U V b c d q : Set X} (hV : IsOpen V)
    (hUV : U ⊆ V) (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hbc : b ∩ c = q) (hqd : q ⊆ d) : closure U ∩ Vᶜ = d := by
  rw [ac4C hV hUV, hUf, hVf]
  apply Subset.antisymm
  · intro x hx
    rcases hx.1 with hxb | hxd
    · rcases hx.2 with hxc | hxd
      · exact hqd (hbc ▸ And.intro hxb hxc)
      · exact hxd
    · exact hxd
  · intro x hx
    exact ⟨Or.inr hx, Or.inr hx⟩
end Set
end
section
open Set
namespace Set
variable {X : Type*} [Qd X]
theorem IsConnected.eh6
    {ι : Type*} [Finite ι] {s g : Set X} (hs : IsConnected s)
    (D : ι → Set X) (hD : ∀ i, IsClosed (D i))
    (hcover : s ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ g))
    (kO : Disjoint s g) : ∃ i, closure s ⊆ D i := by
  classical
  obtain ⟨x, hxs⟩ := hs.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hxs)
  let O : Set X := ⋃ j : {j : ι // j ≠ i}, D j
  have hO : IsClosed O := isClosed_iUnion_of_finite (fun j => hD j)
  have hsplit : s ⊆ D i ∪ O := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have hinter : s ∩ (D i ∩ O) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hys, hyi, hyO⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyO
    exact disjoint_left.mp kO hys (hpair (Ne.symm j.property) ⟨hyi, hyj⟩)
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    (D i) O (hD i) hO hsplit hinter
  have hsub : s ⊆ D i := kH.resolve_right fun hsO => by
    have hx : x ∈ s ∩ (D i ∩ O) := ⟨hxs, hxi, hsO hxs⟩
    rw [hinter] at hx
    exact hx
  exact ⟨i, closure_minimal hsub (hD i)⟩
theorem IsConnected.ac48
    {s : Set X} (hs : IsConnected s) (arc D : Bool × Bool → Set X)
    {a b : X} (aPM : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i))
    (hcover : s ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (kS : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (kO : Disjoint s (⋃ j, arc j)) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ closure s, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ closure s, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) :
    closure s ⊆ D k := by
  obtain ⟨i, hi⟩ := hs.eh6 D hD hcover hpair kO
  have hi₂ : i.2 = k.2 := by
    obtain ⟨x, hxs, hxa, hxm⟩ := hw₀
    have aLw := (kS i).subset ⟨hi hxs, mem_iUnion.mpr ⟨(false, k.2), hxa⟩⟩
    rcases aLw with hxf | hxt
    · by_contra hne
      have hidx : (false, k.2) ≠ (false, i.2) :=
        fun h => hne (congrArg Prod.snd h).symm
      exact hxm ((aPM hidx).subset ⟨hxa, hxf⟩)
    · have hidx : (false, k.2) ≠ (true, i.1) := by simp
      exact (hxm ((aPM hidx).subset ⟨hxa, hxt⟩)).elim
  have hi₁ : i.1 = k.1 := by
    obtain ⟨x, hxs, hxa, hxm⟩ := hw₁
    have aLw := (kS i).subset ⟨hi hxs, mem_iUnion.mpr ⟨(true, k.1), hxa⟩⟩
    rcases aLw with hxf | hxt
    · have hidx : (true, k.1) ≠ (false, i.2) := by simp
      exact (hxm ((aPM hidx).subset ⟨hxa, hxf⟩)).elim
    · by_contra hne
      have hidx : (true, k.1) ≠ (true, i.1) :=
        fun h => hne (congrArg Prod.snd h).symm
      exact hxm ((aPM hidx).subset ⟨hxa, hxt⟩)
  have hik : i = k := Prod.ext hi₁ hi₂
  exact hik ▸ hi
end Set
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X]
theorem c8.ac49
    {d q : Set X} (hd : c8 E d q)
    (arc D : Bool × Bool → Set X) {a b : X}
    (aPM : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i)) (hcover : d ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (kS : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (ejf : d ∩ (⋃ j, arc j) ⊆ q) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ d, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ d, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) : d ⊆ D k := by
  have kO : Disjoint (d \ q) (⋃ j, arc j) := by
    apply disjoint_left.mpr
    intro x hx hxg
    exact hx.2 (ejf ⟨hx.1, hxg⟩)
  have hw₀' : ∃ x ∈ closure (d \ q), x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X) := by
    rwa [hd.closure_sdiff]
  have hw₁' : ∃ x ∈ closure (d \ q), x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X) := by
    rwa [hd.closure_sdiff]
  have hsub := hd.bnp.ac48
    arc D aPM hD (sdiff_subset.trans hcover) hpair kS kO k hw₀' hw₁'
  rwa [hd.closure_sdiff] at hsub
theorem c8.ac45
    {d u w : Set X} (hd : c8 E d (u ∪ w))
    (arc D : Bool × Bool → Set X) {a b c e : X}
    (aPM : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i)) (hcover : d ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (kS : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (ejf : d ∩ (⋃ j, arc j) = u) (huw : u ∩ w = {c, e}) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ d, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ d, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) :
    d ⊆ D k ∧ u ⊆ arc (false, k.2) ∪ arc (true, k.1) ∧
      w \ {c, e} ⊆ D k \ (arc (false, k.2) ∪ arc (true, k.1)) := by
  have hsub := hd.ac49 arc D aPM hD hcover hpair
    kS (ejf.subset.trans subset_union_left) k hw₀ hw₁
  refine ⟨hsub, ?_, ?_⟩
  · intro x hx
    have bTk := ejf.symm.subset hx
    exact (kS k).subset ⟨hsub bTk.1, bTk.2⟩
  · intro x hx
    have hxd : x ∈ d := hd.1 (Or.inr hx.1)
    refine ⟨hsub hxd, ?_⟩
    intro aLw
    have hxg := ((kS k).symm.subset aLw).2
    exact hx.2 (huw.subset ⟨ejf.subset ⟨hxd, hxg⟩, hx.1⟩)
end Set
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X] {d b R : Set X}
theorem c8.acRy (hd : c8 E d b)
    (f : X → ℝ) (hf : Qj f d) (aDA : ∀ x ∈ b, f x = 0)
    (q : X) (cxe : IsPreconnected (b \ {q})) (hR : IsClosed R)
    (hbR : b ∩ R ⊆ {q}) (aUI : (d ∩ {x | f x = 0}) \ b ⊆ R) :
    b ∩ closure (d ∩ {x | f x < 0}) ⊆ {q} ∨
      b ∩ closure (d ∩ {x | 0 < f x}) ⊆ {q} := by
  let P := (closure (d ∩ {x | f x < 0}))ᶜ
  let N := (closure (d ∩ {x | 0 < f x}))ᶜ
  have hlocal (x : X) (hx : x ∈ b \ {q}) :
      (x ∈ P ∧ x ∈ closure (d ∩ {y | 0 < f y})) ∨
        (x ∈ N ∧ x ∈ closure (d ∩ {y | f y < 0})) := by
    have hxR : x ∉ R := fun hr => hx.2 (hbR ⟨hx.1, hr⟩)
    obtain ⟨V, hV, hxV, hVR, hconn⟩ :=
      hd.ac46 (hd.1 hx.1) hR.isOpen_compl hxR
    have hnonzero : ∀ y ∈ (d \ b) ∩ V, f y ≠ 0 := by
      rintro y ⟨hy, hyV⟩ hy0
      exact hVR hyV (aUI ⟨⟨hy.1, hy0⟩, hy.2⟩)
    have hxc : x ∈ closure ((d \ b) ∩ V) := by
      apply mem_closure_iff.mpr
      intro U hU hxU
      have hxd : x ∈ closure (d \ b) := hd.closure_sdiff.symm ▸ hd.1 hx.1
      obtain ⟨y, j9D, hyd⟩ := mem_closure_iff.mp hxd (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩
      exact ⟨y, j9D.1, hyd, j9D.2⟩
    rcases hconn.mapsTo_Ioi_or_Iio (hf.mono (inter_subset_left.trans sdiff_subset))
        hnonzero with hpos | hneg
    · have hdis : Disjoint V (d ∩ {y | f y < 0}) := by
        apply Set.disjoint_left.mpr
        rintro y hyV ⟨hyd, bTc⟩
        by_cases hyb : y ∈ b
        · have hz := aDA y hyb
          exact (not_lt_of_ge (le_of_eq hz.symm)) bTc
        · have hpy : 0 < f y := hpos ⟨⟨hyd, hyb⟩, hyV⟩
          exact (not_lt_of_ge hpy.le) bTc
      exact Or.inl ⟨fun hcl => Set.disjoint_left.mp (hdis.closure_right hV) hxV hcl,
        closure_mono (show (d \ b) ∩ V ⊆ d ∩ {y | 0 < f y} from
          fun y hy => ⟨hy.1.1, hpos hy⟩) hxc⟩
    · have hdis : Disjoint V (d ∩ {y | 0 < f y}) := by
        apply Set.disjoint_left.mpr
        rintro y hyV ⟨hyd, hypos⟩
        by_cases hyb : y ∈ b
        · have hz := aDA y hyb
          exact (not_lt_of_ge (le_of_eq hz)) hypos
        · have hny : f y < 0 := hneg ⟨⟨hyd, hyb⟩, hyV⟩
          exact (not_lt_of_ge hny.le) hypos
      exact Or.inr ⟨fun hcl => Set.disjoint_left.mp (hdis.closure_right hV) hxV hcl,
        closure_mono (show (d \ b) ∩ V ⊆ d ∩ {y | f y < 0} from
          fun y hy => ⟨hy.1.1, hneg hy⟩) hxc⟩
  have hcover : b \ {q} ⊆ P ∪ N := fun x hx =>
    (hlocal x hx).imp And.left And.left
  have atG : b \ {q} ⊆ P ∨ b \ {q} ⊆ N := by
    by_cases hp : b \ {q} ⊆ P
    · exact Or.inl hp
    right
    intro y hy
    by_contra hyN
    obtain ⟨x, hx, hxP⟩ := Set.not_subset.mp hp
    have hxN := (hcover hx).resolve_left hxP
    have hyP := (hcover hy).resolve_right hyN
    obtain ⟨z, hz, hzP, hzN⟩ := cxe P N isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl hcover ⟨y, hy, hyP⟩ ⟨x, hx, hxN⟩
    rcases hlocal z hz with hpos | hneg
    · exact hzN hpos.2
    · exact hzP hneg.2
  rcases atG with hp | hn
  · left
    rintro x ⟨hxb, hxc⟩
    by_contra hxq
    exact hp ⟨hxb, hxq⟩ hxc
  · right
    rintro x ⟨hxb, hxc⟩
    by_contra hxq
    exact hn ⟨hxb, hxq⟩ hxc
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
private theorem rOa {s u : Set E} {t v : Set F}
    (e : s ≃ₜ t) (d : u ≃ₜ v) (he : e.f8) (hd : d.f8)
    (hs : Disjoint s u) (ht : Disjoint t v) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set F), H.f8 ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : F) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : F) = d x) := by
  apply a8h e d he hd
  · intro x
    exact iff_of_false (disjoint_left.mp hs x.property)
      (disjoint_left.mp ht (e x).property)
  · intro x hx hu
    exact (disjoint_left.mp hs hx hu).elim
variable {X : Type*} [Qa X] [Qb ℝ X]
theorem iPC
    {α β : ℝ} (hαβ : α < β) {s₀ s₁ l r : Set X}
    (e₀ : Icc (0 : ℝ) 1 ≃ₜ s₀) (e₁ : Icc (0 : ℝ) 1 ≃ₜ s₁)
    (d₀ : Icc α β ≃ₜ l) (d₁ : Icc α β ≃ₜ r)
    (he₀ : e₀.f8) (he₁ : e₁.f8)
    (hd₀ : d₀.f8) (hd₁ : d₁.f8)
    (A : X → ℝ) (h₀ : ∀ x, A (e₀ x) = α) (h₁ : ∀ x, A (e₁ x) = β)
    (hleft : ∀ x, A (d₀ x) = (x : ℝ))
    (hright : ∀ x, A (d₁ x) = (x : ℝ)) (hdisj : Disjoint l r)
    (h₀₀ : (e₀ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : X) = d₀ ⟨α, ⟨le_rfl, hαβ.le⟩⟩)
    (h₀₁ : (e₀ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : X) = d₁ ⟨α, ⟨le_rfl, hαβ.le⟩⟩)
    (h₁₀ : (e₁ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : X) = d₀ ⟨β, ⟨hαβ.le, le_rfl⟩⟩)
    (h₁₁ : (e₁ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : X) = d₁ ⟨β, ⟨hαβ.le, le_rfl⟩⟩) :
    ∃ H : (((Icc (0 : ℝ) 1 ×ˢ {α}) ∪ (Icc (0 : ℝ) 1 ×ˢ {β})) ∪
        (({0} ×ˢ Icc α β) ∪ ({1} ×ˢ Icc α β)) : Set (ℝ × ℝ)) ≃ₜ
        ((s₀ ∪ s₁) ∪ (l ∪ r) : Set X),
      H.f8 ∧ (∀ x, A (H x) = (x : ℝ × ℝ).2) ∧
      (∀ x : Icc (0 : ℝ) 1,
        (H ⟨(x, α), Or.inl (Or.inl ⟨x.property, rfl⟩)⟩ : X) = e₀ x) ∧
      (∀ x : Icc (0 : ℝ) 1,
        (H ⟨(x, β), Or.inl (Or.inr ⟨x.property, rfl⟩)⟩ : X) = e₁ x) ∧
      (∀ y : Icc α β,
        (H ⟨(0, y), Or.inr (Or.inl ⟨rfl, y.property⟩)⟩ : X) = d₀ y) ∧
      (∀ y : Icc α β,
        (H ⟨(1, y), Or.inr (Or.inr ⟨rfl, y.property⟩)⟩ : X) = d₁ y) := by
  let B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {α}
  let T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {β}
  let L : Set (ℝ × ℝ) := {0} ×ˢ Icc α β
  let R : Set (ℝ × ℝ) := {1} ×ˢ Icc α β
  obtain ⟨b, hb, atC⟩ := he₀.mTi α
  obtain ⟨t, ht, a2E⟩ := he₁.mTi β
  obtain ⟨j, hj, aOM⟩ := hd₀.mTj 0
  obtain ⟨k, hk, aCY⟩ := hd₁.mTj 1
  have hBT : Disjoint B T := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hαβ.ne (hx.2.symm.trans hy.2)
  have hLR : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hx hy
    exact zero_ne_one (hx.1.symm.trans hy.1)
  have hs : Disjoint s₀ s₁ := by
    apply disjoint_left.mpr
    intro x hx hy
    have ha : A x = α := by
      simpa only [apply_symm_apply] using h₀ (e₀.symm ⟨x, hx⟩)
    have hb' : A x = β := by
      simpa only [apply_symm_apply] using h₁ (e₁.symm ⟨x, hy⟩)
    exact hαβ.ne (ha.symm.trans hb')
  obtain ⟨u, hu, hub, hut⟩ := rOa b t hb ht hBT hs
  obtain ⟨v, hv, hvj, hvk⟩ := rOa j k hj hk hLR hdisj
  have hbL (x : B) : (b x : X) ∈ l ↔ (x : ℝ × ℝ).1 = 0 := by
    rw [atC]
    exact (kuI e₀ d₀ A ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      ⟨α, ⟨le_rfl, hαβ.le⟩⟩ h₀ hleft h₀₀ _).trans Subtype.ext_iff
  have hbR (x : B) : (b x : X) ∈ r ↔ (x : ℝ × ℝ).1 = 1 := by
    rw [atC]
    exact (kuI e₀ d₁ A ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      ⟨α, ⟨le_rfl, hαβ.le⟩⟩ h₀ hright h₀₁ _).trans Subtype.ext_iff
  have htL (x : T) : (t x : X) ∈ l ↔ (x : ℝ × ℝ).1 = 0 := by
    rw [a2E]
    exact (kuI e₁ d₀ A ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      ⟨β, ⟨hαβ.le, le_rfl⟩⟩ h₁ hleft h₁₀ _).trans Subtype.ext_iff
  have htR (x : T) : (t x : X) ∈ r ↔ (x : ℝ × ℝ).1 = 1 := by
    rw [a2E]
    exact (kuI e₁ d₁ A ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      ⟨β, ⟨hαβ.le, le_rfl⟩⟩ h₁ hright h₁₁ _).trans Subtype.ext_iff
  have kH (x : (B ∪ T : Set (ℝ × ℝ))) : (x : ℝ × ℝ) ∈ L ∪ R ↔
      (x : ℝ × ℝ).1 = 0 ∨ (x : ℝ × ℝ).1 = 1 := by
    have ju : (x : ℝ × ℝ).2 ∈ Icc α β := by
      rcases x.property with h | h
      · rw [h.2]
        exact ⟨le_rfl, hαβ.le⟩
      · rw [h.2]
        exact ⟨hαβ.le, le_rfl⟩
    simp only [L, R, mem_union, mem_prod, mem_singleton_iff, ju, and_true]
  have adq (x : (B ∪ T : Set (ℝ × ℝ))) :
      (x : ℝ × ℝ) ∈ L ∪ R ↔ (u x : X) ∈ l ∪ r := by
    rw [kH]
    rcases x.property with hx | hx
    · rw [hub ⟨x, hx⟩, mem_union, hbL, hbR]
    · rw [hut ⟨x, hx⟩, mem_union, htL, htR]
  have hagree (x : ℝ × ℝ) (hx : x ∈ B ∪ T) (hy : x ∈ L ∪ R) :
      (u ⟨x, hx⟩ : X) = v ⟨x, hy⟩ := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hub ⟨x, hx⟩, hvj ⟨x, hy⟩, atC, aOM]
      have hx0 : (⟨x.1, hx.1⟩ : Icc (0 : ℝ) 1) = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext hy.1
      have hya : (⟨x.2, hy.2⟩ : Icc α β) = ⟨α, ⟨le_rfl, hαβ.le⟩⟩ :=
        Subtype.ext hx.2
      rw [hx0, hya]
      exact h₀₀
    · rw [hub ⟨x, hx⟩, hvk ⟨x, hy⟩, atC, aCY]
      have hx1 : (⟨x.1, hx.1⟩ : Icc (0 : ℝ) 1) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ :=
        Subtype.ext hy.1
      have hya : (⟨x.2, hy.2⟩ : Icc α β) = ⟨α, ⟨le_rfl, hαβ.le⟩⟩ :=
        Subtype.ext hx.2
      rw [hx1, hya]
      exact h₀₁
    · rw [hut ⟨x, hx⟩, hvj ⟨x, hy⟩, a2E, aOM]
      have hx0 : (⟨x.1, hx.1⟩ : Icc (0 : ℝ) 1) = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext hy.1
      have hyb : (⟨x.2, hy.2⟩ : Icc α β) = ⟨β, ⟨hαβ.le, le_rfl⟩⟩ :=
        Subtype.ext hx.2
      rw [hx0, hyb]
      exact h₁₀
    · rw [hut ⟨x, hx⟩, hvk ⟨x, hy⟩, a2E, aCY]
      have hx1 : (⟨x.1, hx.1⟩ : Icc (0 : ℝ) 1) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ :=
        Subtype.ext hy.1
      have hyb : (⟨x.2, hy.2⟩ : Icc α β) = ⟨β, ⟨hαβ.le, le_rfl⟩⟩ :=
        Subtype.ext hx.2
      rw [hx1, hyb]
      exact h₁₁
  obtain ⟨H, hH, hHu, hHv⟩ := a8h u v hu hv adq hagree
  refine ⟨H, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x.property with (hx | hx) | (hx | hx)
    · rw [hHu ⟨x, Or.inl hx⟩, hub ⟨x, hx⟩, atC, h₀]
      exact hx.2.symm
    · rw [hHu ⟨x, Or.inr hx⟩, hut ⟨x, hx⟩, a2E, h₁]
      exact hx.2.symm
    · rw [hHv ⟨x, Or.inl hx⟩, hvj ⟨x, hx⟩, aOM, hleft]
    · rw [hHv ⟨x, Or.inr hx⟩, hvk ⟨x, hx⟩, aCY, hright]
  · intro x
    exact (hHu ⟨(x, α), Or.inl ⟨x.property, rfl⟩⟩).trans
      ((hub ⟨(x, α), ⟨x.property, rfl⟩⟩).trans (atC _))
  · intro x
    exact (hHu ⟨(x, β), Or.inr ⟨x.property, rfl⟩⟩).trans
      ((hut ⟨(x, β), ⟨x.property, rfl⟩⟩).trans (a2E _))
  · intro y
    exact (hHv ⟨(0, y), Or.inl ⟨rfl, y.property⟩⟩).trans
      ((hvj ⟨(0, y), ⟨rfl, y.property⟩⟩).trans (aOM _))
  · intro y
    exact (hHv ⟨(1, y), Or.inr ⟨rfl, y.property⟩⟩).trans
      ((hvk ⟨(1, y), ⟨rfl, y.property⟩⟩).trans (aCY _))
end Homeomorph
end
section
open Set NormedSpace
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem LinearMap.normalize_eq_zero_iff (A : E →ₗ[ℝ] ℝ) (x : E) :
    A (NormedSpace.normalize x) = 0 ↔ A x = 0 := by
  constructor
  · intro h
    have he := congrArg A (norm_smul_normalize x)
    rw [map_smul, h, smul_zero] at he
    exact he.symm
  · intro h
    simp only [NormedSpace.normalize, map_smul, h, smul_zero]
theorem LinearMap.kv5 (A : E →ₗ[ℝ] ℝ) (x : E) :
    0 < A (NormedSpace.normalize x) ↔ 0 < A x := by
  by_cases hx : x = 0
  · simp only [hx, normalize_zero_eq_zero, map_zero]
  · rw [NormedSpace.normalize, map_smul, smul_eq_mul]
    exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hx))
theorem LinearMap.nmM (A : E →ₗ[ℝ] ℝ)
    {x y : E} (hxy : NormedSpace.normalize x = NormedSpace.normalize y) :
    (A x = 0 ↔ A y = 0) ∧ (0 < A x ↔ 0 < A y) ∧ (A x < 0 ↔ A y < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← A.normalize_eq_zero_iff x, ← A.normalize_eq_zero_iff y, hxy]
  · rw [← A.kv5 x, ← A.kv5 y, hxy]
  · have h : 0 < (-A) x ↔ 0 < (-A) y := by
      rw [← (-A).kv5 x, ← (-A).kv5 y, hxy]
    simpa only [LinearMap.neg_apply, neg_pos] using h
theorem IsCompact.rOm
    {C S R : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (bSS : (0 : E) ∉ S)
    (hR : R = frontier C ∩ NormedSpace.normalize ⁻¹' (NormedSpace.normalize '' S))
    (P : E → Prop)
    (hP : ∀ {x y : E},
      NormedSpace.normalize x = NormedSpace.normalize y → (P x ↔ P y)) :
    NormedSpace.normalize '' (R ∩ {x | P x}) =
      NormedSpace.normalize '' (S ∩ {x | P x}) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (hR.subset hx.1).2
    exact ⟨y, ⟨hy, (hP hyx).mpr hx.2⟩, hyx⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxC, hxy⟩ := hC.nmc hcv hzero
      (fun he => bSS (he ▸ hy.1))
    exact ⟨x, ⟨hR.symm.subset ⟨hxC, y, hy.1, hxy.symm⟩,
      (hP hxy).mpr hy.2⟩, hxy⟩
theorem IsCompact.abHc
    {C S R : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (bSS : (0 : E) ∉ S)
    (hrad : InjOn (NormedSpace.normalize : E → E) S)
    (hR : R = frontier C ∩ NormedSpace.normalize ⁻¹' (NormedSpace.normalize '' S))
    (A : E →ₗ[ℝ] ℝ) :
    (R ∩ {x | A x = 0}).ncard = (S ∩ {x | A x = 0}).ncard ∧
      ((∃ x ∈ R, A x < 0) ↔ ∃ x ∈ S, A x < 0) ∧
      ((∃ x ∈ R, 0 < A x) ↔ ∃ x ∈ S, 0 < A x) := by
  have af3 (P : E → Prop)
      (hP : ∀ {x y : E},
        NormedSpace.normalize x = NormedSpace.normalize y → (P x ↔ P y)) :
      (∃ x ∈ R, P x) ↔ ∃ x ∈ S, P x := by
    have him := hC.rOm hcv hzero bSS hR P hP
    constructor
    · rintro ⟨x, hx, hPx⟩
      obtain ⟨y, hy, _⟩ := him.subset ⟨x, ⟨hx, hPx⟩, rfl⟩
      exact ⟨y, hy.1, hy.2⟩
    · rintro ⟨y, hy, hPy⟩
      obtain ⟨x, hx, _⟩ := him.symm.subset ⟨y, ⟨hy, hPy⟩, rfl⟩
      exact ⟨x, hx.1, hx.2⟩
  refine ⟨?_, af3 (fun x => A x < 0) (fun h => (A.nmM h).2.2),
    af3 (fun x => 0 < A x) (fun h => (A.nmM h).2.1)⟩
  have bGQ : InjOn (NormedSpace.normalize : E → E) (R ∩ {x | A x = 0}) :=
    (hcv.bNb hzero).mono
      (inter_subset_left.trans (hR.subset.trans inter_subset_left))
  have ac5h : InjOn (NormedSpace.normalize : E → E) (S ∩ {x | A x = 0}) :=
    hrad.mono inter_subset_left
  rw [← bGQ.ncard_image, ← ac5h.ncard_image,
    hC.rOm hcv hzero bSS hR
      (fun x => A x = 0) (fun h => (A.nmM h).1)]
end
section
open Set Geometry
namespace Set
variable {V W X : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa W] [Qb ℝ W]
  [Qa X] [Qb ℝ X] [FiniteDimensional ℝ X]
theorem c8.acQf
    {s b d q : Set X} (hs : c8 V s (b ∪ d))
    (hb : c8 W b q) (hinter : b ∩ d = q)
    (e : d ≃ₜ d) (he : e.f8)
    (hfix : ∀ x : d, (x : X) ∈ q → e x = x) :
    ∃ H : s ≃ₜ s, H.f8 ∧
      (∀ x : b, H ⟨x, hs.1 (Or.inl x.property)⟩ = ⟨x, hs.1 (Or.inl x.property)⟩) ∧
      (∀ x : d, H ⟨x, hs.1 (Or.inr x.property)⟩ =
        ⟨e x, hs.1 (Or.inr (e x).property)⟩) ∧
      ∀ x : s, (x : X) ∈ d ↔ (H x : X) ∈ d := by
  have eiV := hb
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := eiV
  have hid : (Homeomorph.refl b).f8 :=
    ⟨id, ⟨K, hK, hKb, K.wY (ContinuousAffineMap.id ℝ X)⟩, fun _ => rfl⟩
  have hagree (x : X) (hxb : x ∈ b) (hxd : x ∈ d) :
      ((Homeomorph.refl b) ⟨x, hxb⟩ : X) = e ⟨x, hxd⟩ :=
    (congrArg Subtype.val (hfix ⟨x, hxd⟩ (hinter ▸ And.intro hxb hxd))).symm
  obtain ⟨B, hB, hBb, hBd⟩ := Homeomorph.a8h
    (Homeomorph.refl b) e hid he (fun _ => Iff.rfl) hagree
  obtain ⟨H, hH, hHB, _⟩ := hs.exists_extension hs B hB
  have hHd (x : d) : H ⟨x, hs.1 (Or.inr x.property)⟩ =
      ⟨e x, hs.1 (Or.inr (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : s => (y : X)) (hHB ⟨x, Or.inr x.property⟩)).trans (hBd x)
  refine ⟨H, hH, ?_, hHd,
    H.aH0 e (fun _ hx => hs.1 (Or.inr hx))
      (fun _ hx => hs.1 (Or.inr hx)) hHd⟩
  intro x
  apply Subtype.ext
  exact (congrArg (fun y : s => (y : X)) (hHB ⟨x, Or.inl x.property⟩)).trans (hBb x)
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
section Incidence
variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [Qf V]
theorem coZ (K : SimplicialComplex 𝕜 V)
    {r s : Finset V} (hrs : r ⊆ s) :
    (K.ags r).aaQ s = K.aaQ s := by
  ext t
  constructor
  · intro ht
    exact ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    refine ⟨⟨ht.1, ?_⟩, ht.2.1, ht.2.2, ?_⟩
    · exact K.down_closed ht.2.2
        (Finset.union_subset_union hrs (Finset.Subset.refl t))
        (Finset.union_nonempty.mpr (Or.inr (K.nonempty_of_mem_faces ht.1)))
    · simpa only [← Finset.union_assoc, Finset.union_eq_right.mpr hrs] using ht.2.2
end Incidence
variable {V E : Type*} [Qa V] [Qb ℝ V]
  [FiniteDimensional ℝ V] [Qf V]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem gRF
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.ags {p}).n9 a ∧
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, s.card = Module.finrank ℝ E → (K.aaQ s).vertices.ncard = 2 := by
  classical
  intro s hs hscard
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := ac6 p hp
  let S := K.ags {p}
  have hS : S.faces.Finite := gZf hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.aNm hinj (S.subset_space hsS)).mpr hsS
  have cEc : a p ∈ interior J.space := by
    rw [hf.akX hinj]
    exact hint
  have dtr : (s.image a).card = Module.finrank ℝ E :=
    (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))).trans hscard
  have ace := J.coY hJ hsJ dtr
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [hf.bYK hinj hsS] at ace
  exact (K.coZ
    (Finset.singleton_subset_iff.mpr hps)) ▸ ace
theorem abTm
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, s.card = Module.finrank ℝ E → (K.aaQ s).vertices.ncard = 2 := by
  apply K.gRF hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := ac6 p hp
  exact ⟨a, (K.ags {p}).wY a, hinj, hint⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acX8 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {e : Finset E} (he : e ∈ K.faces) (bgi : e.card = 2)
    {q : E} (hqe : q ∈ convexHull ℝ (e : Set E)) (hqv : q ∉ K.vertices) :
    q ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set E)) := by
  obtain ⟨s, hs, hqs⟩ := K.aYl hK
    (K.convexHull_subset_space he hqe)
  have hse := K.aIr hs he hqs hqe
  have hcpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have rfC : s.card ≤ 2 := (Finset.card_le_card hse).trans_eq bgi
  have hcne : s.card ≠ 1 := by
    intro h
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    have ekh : q = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        (intrinsicInterior_subset hqs)
    exact hqv (ekh.symm ▸ hs)
  have heq : s = e := Finset.eq_of_subset_of_card_le hse (by omega)
  exact heq ▸ hqs
variable [FiniteDimensional ℝ E] [Qf E]
theorem acX9 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2) {q : E}
    (i4T : q ∈ ⋃ e : {s : K.faces // s.val.card = 2},
      convexHull ℝ (e.val.val : Set E))
    (hqv : q ∉ K.vertices) (aEo : q ∈ interior K.space) :
    ∃ e : {s : K.faces // s.val.card = 2},
      q ∈ intrinsicInterior ℝ (convexHull ℝ (e.val.val : Set E)) ∧
      (∀ f : {s : K.faces // s.val.card = 2},
        q ∈ convexHull ℝ (f.val.val : Set E) → f = e) ∧
      ∃ s t : {s : K.faces // s.val.card = 3}, s ≠ t ∧
        e.val.val ⊆ s.val.val ∧ e.val.val ⊆ t.val.val ∧
        ∀ u : {s : K.faces // s.val.card = 3},
          e.val.val ⊆ u.val.val ↔ u = s ∨ u = t := by
  obtain ⟨e, hqe⟩ := mem_iUnion.mp i4T
  have rL1 := K.acX8 hK
    e.val.property e.property hqe hqv
  have hcount := K.coY hK e.val.property
    (e.property.trans hdim.symm) ⟨q, hqe, aEo⟩
  rw [K.a7d, e.property] at hcount
  obtain ⟨s, t, hst, hset⟩ := Set.ncard_eq_two.mp hcount
  have hs : s ∈ K.faces ∧ s.card = 3 ∧ e.val.val ⊆ s := by
    have h : s ∈ {u : Finset E | u ∈ K.faces ∧ u.card = 2 + 1 ∧ e.val.val ⊆ u} := by
      rw [hset]
      simp
    exact h
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ e.val.val ⊆ t := by
    have h : t ∈ {u : Finset E | u ∈ K.faces ∧ u.card = 2 + 1 ∧ e.val.val ⊆ u} := by
      rw [hset]
      simp
    exact h
  refine ⟨e, rL1, ?_, ⟨⟨s, hs.1⟩, hs.2.1⟩, ⟨⟨t, ht.1⟩, ht.2.1⟩,
    ?_, hs.2.2, ht.2.2, ?_⟩
  · intro f hqf
    have hef := K.aIr e.val.property f.val.property rL1 hqf
    have heq : e.val.val = f.val.val := Finset.eq_of_subset_of_card_le hef
      (by rw [e.property, f.property])
    exact Subtype.ext (Subtype.ext heq.symm)
  · intro h
    exact hst (congrArg (fun z => z.val.val) h)
  · intro u
    constructor
    · intro heu
      have hu : u.val.val ∈ {v : Finset E | v ∈ K.faces ∧ v.card = 2 + 1 ∧ e.val.val ⊆ v} :=
        ⟨u.val.property, u.property, heu⟩
      rw [hset] at hu
      rcases hu with hu | hu
      · exact Or.inl (Subtype.ext (Subtype.ext hu))
      · exact Or.inr (Subtype.ext (Subtype.ext hu))
    · rintro (rfl | rfl)
      · exact hs.2.2
      · exact ht.2.2
theorem acYa (K R L Q : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) {e t : Finset E}
    (he : e ∈ K.faces) (bgi : e.card = 2)
    (ht : t ∈ K.faces) (htcard : t.card = 3) (het : e ⊆ t)
    (hLR : L ≤ R) (hQR : Q ≤ R)
    (hL : L.space = frontier (convexHull ℝ (t : Set E)))
    (hQ : Q.space = convexHull ℝ (e : Set E))
    {q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set E))) :
    {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ q ∈ s} =
      {s : Finset E | s ∈ Q.faces ∧ s.card = 2 ∧ q ∈ s} := by
  obtain ⟨J, hJ, _, hJS, kmV, e1N, _⟩ :=
    K.m2H hdim ht htcard
  have kZ : e ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨het, by
    intro h
    have hh := congrArg Finset.card h
    omega⟩
  obtain ⟨p, hpt, hpe⟩ := Finset.exists_of_ssubset kZ
  have heJ : e ∈ J.faces := (kmV e).mpr
    ⟨K.nonempty_of_mem_faces he, ⟨p, hpt⟩, fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hpe (by simpa only [h] using hx), het hx⟩⟩
  exact J.acYb R L Q hJ e1N hLR hQR
    (hL.trans hJS.symm) heJ bgi hQ hq
theorem acXg
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (R : SimplicialComplex ℝ E)
    (L : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (hLR : ∀ s, L s ≤ R)
    (hL : ∀ s, (L s).space = frontier (convexHull ℝ (s.val.val : Set E)))
    (Q : {s : K.faces // s.val.card = 2} → SimplicialComplex ℝ E)
    (hQR : ∀ s, Q s ≤ R)
    (hQ : ∀ s, (Q s).space = convexHull ℝ (s.val.val : Set E))
    {q : E} (i4T : q ∈ ⋃ e : {s : K.faces // s.val.card = 2},
      convexHull ℝ (e.val.val : Set E))
    (hqv : q ∉ K.vertices) (aEo : q ∈ interior K.space) :
    ∃ e : {s : K.faces // s.val.card = 2},
      q ∈ intrinsicInterior ℝ (convexHull ℝ (e.val.val : Set E)) ∧
      (∀ f : {s : K.faces // s.val.card = 2},
        q ∈ convexHull ℝ (f.val.val : Set E) → f = e) ∧
      ∃ s t : {s : K.faces // s.val.card = 3}, s ≠ t ∧
        e.val.val ⊆ s.val.val ∧ e.val.val ⊆ t.val.val ∧
        (∀ u : {s : K.faces // s.val.card = 3},
          e.val.val ⊆ u.val.val ↔ u = s ∨ u = t) ∧
        ∀ u : {s : K.faces // s.val.card = 3}, e.val.val ⊆ u.val.val →
          {r : Finset E | r ∈ (L u).faces ∧ r.card = 2 ∧ q ∈ r} =
            {r : Finset E | r ∈ (Q e).faces ∧ r.card = 2 ∧ q ∈ r} := by
  obtain ⟨e, hqe, kvE, s, t, hst, hes, het, k9⟩ :=
    K.acX9 hK hdim i4T hqv aEo
  refine ⟨e, hqe, kvE, s, t, hst, hes, het, k9, ?_⟩
  intro u heu
  exact K.acYa R (L u) (Q e) hdim
    e.val.property e.property u.val.property u.property heu
    (hLR u) (hQR e) (hL u) (hQ e) hqe
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E} {f : E → F}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem rLO (hf : K.n9 f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    letI := Classical.decEq F
    (s.image f).centroid ℝ id = f (s.centroid ℝ id) := by
  classical
  have am4 : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y :=
    fun x hx y hy hxy => hi (K.subset_space hs hx) (K.subset_space hs hy) hxy
  have himage : s.centroid ℝ f = (s.image f).centroid ℝ id :=
    s.centroid_eq_of_inj_on_of_image_eq ℝ (s.image f) am4
      (fun _ _ _ _ h => h) (by simp)
  obtain ⟨A, hA⟩ := hf s hs
  have hsum := s.sum_centroidWeights_eq_one_of_nonempty ℝ (K.nonempty_of_mem_faces hs)
  rw [← himage, hA (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))]
  rw [Finset.centroid_def, Finset.centroid_def]
  change s.affineCombination ℝ f (s.centroidWeights ℝ) =
    A.toAffineMap (s.affineCombination ℝ id (s.centroidWeights ℝ))
  rw [s.map_affineCombination id (s.centroidWeights ℝ) hsum A.toAffineMap]
  apply Finset.affineCombination_congr _ (fun _ _ => rfl)
  intro x hx
  exact hA (subset_convexHull ℝ _ hx)
theorem n9.cWc
    (hf : K.n9 f) (hi : InjOn f K.space)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ F)
    (htc : t.card = Module.finrank ℝ F + 1)
    (huc : u.card = Module.finrank ℝ F + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A (f x) = 0) :
    (A (f (t.centroid ℝ id)) < 0 ∧ 0 < A (f (u.centroid ℝ id))) ∨
      (0 < A (f (t.centroid ℝ id)) ∧ A (f (u.centroid ℝ id)) < 0) := by
  classical
  let L := hf.afc hi
  have n8 {v : Finset E} (hv : v ∈ K.faces) : v.image f ∈ L.faces := by
    rw [hf.aq0]
    exact ⟨v, hv, rfl⟩
  have hcard {v : Finset E} (hv : v ∈ K.faces) : (v.image f).card = v.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hv))
  have cL4 : t.image f ≠ u.image f := by
    intro he
    have aKF : f '' (t : Set E) = f '' (u : Set E) := by
      simpa only [Finset.coe_image] using congrArg (fun a : Finset F => (a : Set F)) he
    exact htu (Finset.coe_injective
      ((hi.image_eq_image_iff (K.subset_space ht) (K.subset_space hu)).mp aKF))
  have ajv := L.m1U (n8 hs) (n8 ht) (n8 hu)
    ((hcard hs).trans hsc) ((hcard ht).trans htc) ((hcard hu).trans huc)
    (Finset.image_subset_image hst) (Finset.image_subset_image hsu) cL4 A hA
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hzero x hx)
  simpa only [rLO hf hi ht, rLO hf hi hu] using ajv
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem nlO (K L : SimplicialComplex ℝ E)
    (apm : Module.finrank ℝ E = 2) {c : E} (hc : c ∉ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces)) :
    ∀ s ∈ K.faces, s.card ≤ 2 := by
  intro s hs
  have hcs := K.kvH hc hs
  have hins : insert c s ∈ L.faces := (q7 _).mpr
    ⟨Finset.insert_nonempty _ _, Or.inr (by simpa only [Finset.erase_insert hcs] using hs)⟩
  have hcard := (L.indep hins).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hle : (insert c s).card ≤ Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_coe] using hcard
  rw [Finset.card_insert_of_notMem hcs, apm] at hle
  omega
theorem acXP (K L : SimplicialComplex ℝ E)
    (apm : Module.finrank ℝ E = 2) (hL : L.faces.Finite)
    {c : E} (hc : c ∈ interior L.space) (fq : K.space ⊆ frontier L.space)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    {q : E} (hq : q ∈ K.vertices) :
    {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e}.ncard = 2 := by
  have hcK : c ∉ K.vertices := fun h => (fq (K.vertices_subset_space h)).2 hc
  have hcq : c ≠ q := fun h => hcK (h.symm ▸ hq)
  have u6 : ({c, q} : Finset E) ∈ L.faces := by
    apply (q7 _).mpr
    refine ⟨by simp, Or.inr ?_⟩
    simpa [hcq, Ne.symm hcq] using (show ({q} : Finset E) ∈ K.faces from hq)
  have bgi : ({c, q} : Finset E).card = Module.finrank ℝ E := by
    rw [Finset.card_pair hcq, apm]
  have hcount := L.coY hL u6 bgi
    ⟨c, subset_convexHull ℝ (↑({c, q} : Finset E) : Set E) (by simp), hc⟩
  rw [L.a7d, Finset.card_pair hcq] at hcount
  exact (K.rLV L hcK hq q7
    (K.nlO L apm hcK q7)).symm.trans hcount
theorem acXj (K L : SimplicialComplex ℝ E)
    (apm : Module.finrank ℝ E = 2) (hL : L.faces.Finite)
    {c : E} (hc : c ∈ interior L.space) (fq : K.space ⊆ frontier L.space)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    {q : E} (hq : q ∈ K.vertices) :
    ∃ u v : E, q ≠ u ∧ q ≠ v ∧ u ≠ v ∧
      {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e} =
        {({q, u} : Finset E), {q, v}} ∧
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ q ∈ t} =
        {({q, c, u} : Finset E), {q, c, v}} ∧
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ ({c, q} : Finset E) ⊆ t}.ncard = 2 := by
  have hcK : c ∉ K.vertices := fun h => (fq (K.vertices_subset_space h)).2 hc
  exact K.acXQ L hcK hq q7
    (K.nlO L apm hcK q7)
    (K.acXP L apm hL hc fq q7 hq)
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.aLx
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem a9G.acHA
    {P : E → aLx E} {U B : Set E} (hP : a9G P U)
    (hU : IsOpen U) (hB : IsClosed B) (hBU : B ⊆ U)
    (K : SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (hst : s ⊆ t) (m : ℕ) (hcard : t.card = m + 1)
    (fq : intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ⊆ U)
    (hBS : B ∩ convexHull ℝ (s : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdim : ∀ x ∈ U, Module.finrank ℝ (P x).subspace + m = Module.finrank ℝ E)
    [Ql (c5T m (K.ags s).space)]
    (adx : ∀ x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)),
      (P x).subspace.aHD (K.ags s).space) :
    ∃ W : Set E, IsOpen W ∧ B ∪ convexHull ℝ (s : Set E) ⊆ W ∧
      ∃ R : E → aLx E, a9G R W ∧
        (∀ y ∈ W, Module.finrank ℝ (R y).subspace + m = Module.finrank ℝ E) ∧
        R =ᶠ[𝓝ˢ B] P ∧ ∀ x ∈ convexHull ℝ (s : Set E),
          (R x).subspace.aHD (K.ags s).space := by
  let T := (affineSpan ℝ (t : Set E)).direction
  have iUy : Module.finrank ℝ T = m := K.bzb ht hcard
  have bcP : t ∈ (K.ags s).faces :=
    ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩
  have hdisjoint : ∀ L : Submodule ℝ E,
      L.aHD (K.ags s).space → Disjoint T L :=
    fun _ hL => (K.ags s).nix bcP hL
  let : Ql
      (c5T (Module.finrank ℝ T) (K.ags s).space) :=
    iUy.symm ▸ inferInstance
  let := T.subtypeL.acHP Subtype.val_injective
    (K.ags s).space (by
      change ∀ L : Submodule ℝ E,
        L.aHD (K.ags s).space → Disjoint T.subtype.range L
      simpa only [Submodule.range_subtype] using hdisjoint)
  have hT : (affineSpan ℝ (convexHull ℝ (s : Set E))).direction ≤ T := by
    rw [affineSpan_convexHull]
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hst)
  have h := hP.acHB hU hB hBU (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
    fq hBS T hT (by simpa only [iUy] using hdim)
    (K.ags s).space hdisjoint adx
  simpa only [iUy] using h
end Geometry.aLx
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ F] in
theorem acT2 (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space)
    (L : SimplicialComplex ℝ (E × F)) (hL : L.faces.Finite) :
    fF (H.prodCongr (Homeomorph.refl F) : E × F → E × F)
      L.space := by
  let a : E × F →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have hcompact : Qe (a '' L.space) :=
    (L.adC hL).image a.continuous
  obtain ⟨K, hK, acT3, _⟩ :=
    SimplicialComplex.a3s hcompact
      isOpen_univ (subset_univ _)
  have fO : fF (H ∘ a) L.space :=
    (hH K hK).comp ((L.wY a).afb hL)
      (fun x hx => interior_subset (acT3 (mem_image_of_mem a hx)))
  obtain ⟨R, hR, hRL, q7⟩ := fO
  refine ⟨R, hR, hRL, fun s hs => ?_⟩
  obtain ⟨b, hb⟩ := q7 s hs
  refine ⟨b.prod (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap, ?_⟩
  intro x hx
  exact congrArg (fun y : E => (y, x.2)) (hb hx)
omit [Qb ℝ E] [FiniteDimensional ℝ E] in
theorem fxp (H : E ≃ₜ E) {C : Set E}
    (hfix : EqOn H id Cᶜ) : H '' C = C := by
  have hcompl : (H '' C)ᶜ = Cᶜ :=
    (H.image_compl C).symm.trans hfix.image_eq_self
  simpa only [compl_compl] using congrArg (fun s : Set E => sᶜ) hcompl
omit [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qb ℝ F] [FiniteDimensional ℝ F] in
theorem acT4 (H : E ≃ₜ E) {C : Set E}
    (hC : H '' C = C) (D : Set F) :
    H.prodCongr (Homeomorph.refl F) '' frontier (C ×ˢ D) = frontier (C ×ˢ D) := by
  have hprod : H.prodCongr (Homeomorph.refl F) '' (C ×ˢ D) = C ×ˢ D := by
    change Prod.map H id '' (C ×ˢ D) = C ×ˢ D
    rw [prodMap_image_prod, hC, image_id]
  exact ((H.prodCongr (Homeomorph.refl F)).image_frontier (C ×ˢ D)).trans
    (congrArg frontier hprod)
omit [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qb ℝ F] [FiniteDimensional ℝ F] in
theorem rKg (H : E ≃ₜ E) (z : F) (s : Set E) :
    H.prodCongr (Homeomorph.refl F) '' ((fun x : E => (x, z)) '' s) =
      (fun x : E => (x, z)) '' (H '' s) := by
  rw [image_image, image_image]
  rfl
theorem rhE
    {V : Type*} [Qa V] [Qb ℝ V]
    (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space)
    {C : Set E} (hC : H '' C = C) (D : Set F) (z : F) (U S : Set E) :
    c8 V
        (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' (H '' U))
        ((fun x : E => (x, z)) '' (H '' S)) ↔
      c8 V (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' U)
        ((fun x : E => (x, z)) '' S) := by
  let P := H.prodCongr (Homeomorph.refl F)
  have hP : ∀ (L : SimplicialComplex ℝ (E × F)), L.faces.Finite →
      fF (P : E × F → E × F) L.space :=
    H.acT2 hH
  have o7 : P '' (frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' U) =
      frontier (C ×ˢ D) \ (fun x : E => (x, z)) '' (H '' U) := by
    rw [image_sdiff P.injective, H.acT4 hC D,
      H.rKg]
  have fq : P '' ((fun x : E => (x, z)) '' S) =
      (fun x : E => (x, z)) '' (H '' S) := H.rKg z S
  rw [← o7, ← fq]
  constructor
  · intro hball
    have hpre := hball.rKh P hP
    simpa only [P.preimage_image] using hpre
  · intro hball
    exact hball.m3o P hP
end Homeomorph
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E] [Qd X]
theorem gQW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 := by
  classical
  intro s hs
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    kdA K hK H g hg hp B hsource wD
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := n8.afc hinj
  have hJ : J.faces.Finite := n8.apx hinj hS
  have hJs : J.space = a '' S.space := n8.akX hinj
  have hsJ : s.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space hsS)).mpr hsS
  obtain ⟨z, hzs, hzV⟩ :=
    (convex_convexHull ℝ (s.image a : Set V3)).cwx
      hV ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), hpV⟩
  have hzJ : z ∈ J.space := J.convexHull_subset_space hsJ (intrinsicInterior_subset hzs)
  have bxJ : z ∈ closure (interior J.space) := by
    rw [hJs]
    rcases hcase with lU | ⟨ell, v, hv, amm, kF, _⟩
    · exact subset_closure (interior_maximal lU hV hzV)
    · exact qMw hV ell v hv amm hzV
        (kF (hJs.subset hzJ))
  obtain ⟨t, ht, htcard, hzt⟩ := J.ftb hJ bxJ
  have hst := J.aIr hsJ ht hzs hzt
  rw [n8.aq0 hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu.1, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    have iN4 := hinj (S.subset_space hu hwu) (S.subset_space hsS hvs) hwv
    exact iN4 ▸ hwu
  · have hcard := (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hu))).symm.trans htcard
    simpa using hcard
end PoincareMT.aY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits HomologicalComplex
open scoped Topology
universe u
namespace PoincareMT.aY.bUN
def kdV {X Y : Type*} [Qd X] [Qd Y]
    (H : X ≃ₜ Y) (x : X) : connectedComponent x ≃ₜ connectedComponent (H x) :=
  H.subtype (fun y => by
    constructor
    · intro hy
      exact H.continuous.image_connectedComponent_subset x ⟨y,hy,rfl⟩
    · intro hy
      have hh := H.symm.continuous.image_connectedComponent_subset (H x) ⟨H y,hy,rfl⟩
      simpa only [H.symm_apply_apply] using hh)
variable {S U : Type u} [Qd S] [Qd U]
  [CompactSpace S] [T2Space S] [Qm S]
  (τ : S ≃ₜ S) (hτ : Function.Involutive τ)
  (W : Model τ hτ ≃ₜ U)
theorem aaAB
    (hfree : ∀ x, τ x ≠ x) (x : S) (hx : τ x ∈ connectedComponent x)
    (R : ModuleCat.{u} (ZMod 2)) :
    ∃ (i : R ⟶ (TopCat.toSSet.obj
        (TopCat.of (connectedComponent (W (aCm τ hτ x))))).homology R 1)
      (r : (TopCat.toSSet.obj
        (TopCat.of (connectedComponent (W (aCm τ hτ x))))).homology R 1 ⟶ R),
      i ≫ r = 𝟙 R := by
  let C := connectedComponent x
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : Qm C :=
    (isOpen_connectedComponent : IsOpen (connectedComponent x)).locallyPathConnectedSpace
  let : PathConnectedSpace C := PathConnectedSpace.of_locallyPathConnectedSpace
  let θ := kd2 τ hτ hx
  let hθ := mIg τ hτ hx
  have aaAC : ∀ y, θ y ≠ y := fun y he => hfree y (congrArg Subtype.val he)
  obtain ⟨V,_⟩ := aaAD τ hτ x hx
  let H := V.trans (kdV W (aCm τ hτ x))
  let iso := TopCat.toSSet.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (Model θ hθ))
      (Y := TopCat.of (connectedComponent (W (aCm τ hτ x)))) H)
  let e := (homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) 1).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj R).mapIso iso)
  obtain ⟨i,r,hir⟩ := mH5 θ hθ aaAC R
  refine ⟨i ≫ e.hom,e.inv ≫ r,?_⟩
  simp only [Category.assoc,Iso.hom_inv_id_assoc,hir]
theorem aaAE
    (x : S) (hx : τ x ∉ connectedComponent x) :
    ∃ V : (connectedComponent x × unitInterval) ≃ₜ
        connectedComponent (W (aCm τ hτ x)),
      ∀ z, (V z : U) = W (projection τ hτ (z.1.val,z.2)) := by
  obtain ⟨V,hV⟩ := aaAF τ hτ x hx
  exact ⟨V.trans (kdV W (aCm τ hτ x)),
    fun z => congrArg W (hV z)⟩
end PoincareMT.aY.bUN
end
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aalX
    {X V κ ι : Type*} [Qd X]
    {e : ι → Qc X V3}
    (D : V → Set X) (C : κ → Set X)
    (hD : ∀ v, j3 e (D v)) (hconn : ∀ v, IsConnected (D v))
    (Y : κ → Type*) [∀ i, Qd (Y i)] [∀ i, Nonempty (Y i)]
    (collar : ∀ i, (Y i × unitInterval) ≃ₜ C i)
    (endpoint : κ → Bool → V)
    (bza : ∀ i b y, (collar i (y, if b then 1 else 0) : X) ∈ D (endpoint i b)) :
    ∃ (p : ∀ v, D v) (y : ∀ i, Y i)
      (arm : ∀ i b, Path (p (endpoint i b) : X)
        (collar i (y i, if b then 1 else 0) : X))
      (core : ∀ i, Path (collar i (y i, 0) : X) (collar i (y i, 1) : X)),
      (∀ i b, range (arm i b) ⊆ D (endpoint i b)) ∧
      (∀ i t, core i t = (collar i (y i, t) : X)) ∧
      (∀ i, range (core i) ⊆ C i) ∧
      ∀ i, range (((arm i false).trans (core i)).trans (arm i true).symm) ⊆
        (D (endpoint i false) ∪ C i) ∪ D (endpoint i true) := by
  classical
  let p : ∀ v, D v := fun v => ⟨(hconn v).nonempty.choose, (hconn v).nonempty.choose_spec⟩
  let y : ∀ i, Y i := fun i => Classical.choice inferInstance
  have abf (v : V) : PathConnectedSpace (D v) := by
    let : Qm (D v) := (hD v).locallyPathConnectedSpace
    let : ConnectedSpace (D v) := isConnected_iff_connectedSpace.mp (hconn v)
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  let qLG (i : κ) (b : Bool) : Path (p (endpoint i b))
      (⟨collar i (y i, if b then 1 else 0), bza i b (y i)⟩ : D (endpoint i b)) :=
    @PathConnectedSpace.somePath _ _ (abf (endpoint i b)) _ _
  let arm (i : κ) (b : Bool) : Path (p (endpoint i b) : X)
      (collar i (y i, if b then 1 else 0) : X) :=
    (qLG i b).map continuous_subtype_val
  let core (i : κ) : Path (collar i (y i, 0) : X) (collar i (y i, 1) : X) := {
    toFun := fun t => collar i (y i, t)
    continuous_toFun := continuous_subtype_val.comp
      ((collar i).continuous.comp (continuous_const.prodMk continuous_id))
    source' := rfl
    target' := rfl }
  have amI (i : κ) (b : Bool) : range (arm i b) ⊆ D (endpoint i b) := by
    rintro _ ⟨t, rfl⟩
    exact (qLG i b t).property
  have bgX (i : κ) : range (core i) ⊆ C i := by
    rintro _ ⟨t, rfl⟩
    exact (collar i (y i, t)).property
  refine ⟨p, y, arm, core, amI, fun _ _ => rfl, bgX, ?_⟩
  intro i
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset_union (union_subset_union (amI i false) (bgX i)) (amI i true)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.qLr
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qc X V3} {R : Set X} {U : κ → Set X}
    (he : j3 e R) (hR : Qe R)
    (hU : ∀ i, IsOpen (U i)) (lU : ∀ i, closure (U i) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (closure (U i)) (closure (U j)))
    (j8 : ∀ i, j3 e (R \ U i)) :
    j3 e (R \ ⋃ i, U i) := by
  classical
  obtain ⟨hQ, _, bd0, _⟩ := cU4 hR hU lU hdis
  refine ⟨he.cover, he.compatible, hQ.isClosed, ?_⟩
  intro x hx
  rw [bd0] at hx
  rcases hx with hxR | aUm
  · let O := (⋃ i, closure (U i))ᶜ
    have hO : IsOpen O := (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl
    have xQ : x ∈ O := by
      intro hxC
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxC
      exact hxR.2 (lU i hxi)
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := he.halfspace x hxR
    let B := H.restrOpen O hO
    refine ⟨ell, v, B, hv, ⟨hxH, xQ⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG H (lV i) hO
    · intro y hy
      change y ∈ R \ ⋃ i, U i ↔ 0 ≤ ell (H y)
      constructor
      · exact fun h => (kF y hy.1).mp h.1
      · intro h
        refine ⟨(kF y hy.1).mpr h, ?_⟩
        intro hyU
        obtain ⟨i, hyi⟩ := mem_iUnion.mp hyU
        exact hy.2 (mem_iUnion.mpr ⟨i, subset_closure hyi⟩)
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp aUm
    have aalt : x ∈ frontier (R \ U i) := by
      rw [(eBq hR (hU i) (lU i)).2.2.1]
      exact Or.inr hxi
    let O := (⋃ j : {j : κ // j ≠ i}, closure (U j.val))ᶜ
    have hO : IsOpen O :=
      (isClosed_iUnion_of_finite fun j : {j : κ // j ≠ i} =>
        isClosed_closure (s := U j.val)).isOpen_compl
    have xQ : x ∈ O := by
      intro hxC
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxC
      exact disjoint_left.mp (hdis (Ne.symm j.property))
        (frontier_subset_closure hxi) hxj
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := (j8 i).halfspace x aalt
    let B := H.restrOpen O hO
    refine ⟨ell, v, B, hv, ⟨hxH, xQ⟩, hzero, ?_, ?_⟩
    · intro j
      exact (e j).blG H (lV j) hO
    · intro y hy
      change y ∈ R \ ⋃ j, U j ↔ 0 ≤ ell (H y)
      constructor
      · intro h
        apply (kF y hy.1).mp
        exact ⟨h.1, fun hyi => h.2 (mem_iUnion.mpr ⟨i, hyi⟩)⟩
      · intro h
        obtain ⟨hyR, hyi⟩ := (kF y hy.1).mpr h
        refine ⟨hyR, ?_⟩
        intro hyU
        obtain ⟨j, hyj⟩ := mem_iUnion.mp hyU
        by_cases hji : j = i
        · exact hyi (hji ▸ hyj)
        · exact hy.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, subset_closure hyj⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aamU {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 1/2) :
    ∃ (φ : ℝ → ℝ) (H : Icc (-1 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1),
      fF φ (Icc (-1 : ℝ) 1) ∧ H.f8 ∧
      (∀ t, (H t : ℝ) = φ t) ∧ StrictMono φ ∧
      φ (-1) = 0 ∧ φ 1 = 1 ∧ φ (-(1/2)) = δ ∧ φ (1/2) = 1-δ ∧
      φ '' Icc (-(1/2 : ℝ)) (1/2) = Icc δ (1-δ) ∧
      φ '' Ioo (-(1/2 : ℝ)) (1/2) = Ioo δ (1-δ) := by
  let a : ℝ := 1-2*δ
  have ha : 0 < a := by dsimp [a]; linarith
  let d : ℝ := 2*δ/a
  have hd : 0 < d := div_pos (by linarith) ha
  let φ : ℝ → ℝ := fun t => a * aPj.value d (1/2) t + 1/2
  have hc : Qg φ := by
    exact (continuous_const.mul ((aPj.fsI d).comp
      (continuous_const.prodMk continuous_id))).add continuous_const
  have hm : StrictMono φ := by
    intro x y hxy
    have hh := mul_lt_mul_of_pos_left
      (aPj.f5M (w := (1/2 : ℝ)) hd (by norm_num) hxy) ha
    dsimp [φ]
    linarith
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hw : fF (fun _ : ℝ => (1/2 : ℝ)) (Icc (-1 : ℝ) 1) :=
    ⟨K,hK,hKs,K.wY (ContinuousAffineMap.const ℝ ℝ (1/2 : ℝ))⟩
  have ht : fF (fun t : ℝ => t) (Icc (-1 : ℝ) 1) :=
    ⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have hφ : fF φ (Icc (-1 : ℝ) 1) :=
    ((aPj.kbY d hw ht).postcomp
      (a • ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (1/2))).congr
      (fun _ _ => rfl)
  have hleft : φ (-1) = 0 := by
    dsimp [φ]
    rw [aPj.ef2 (by norm_num) (by norm_num)]
    dsimp [d,a] at *
    field_simp
    ring
  have hright : φ 1 = 1 := by
    dsimp [φ]
    rw [aPj.df2 (by norm_num) (by norm_num)]
    dsimp [d,a] at *
    field_simp
    ring
  have hlo : φ (-(1/2)) = δ := by
    dsimp [φ]
    rw [aPj.c4r (by norm_num)]
    dsimp [a]
    ring
  have hhi : φ (1/2) = 1-δ := by
    dsimp [φ]
    rw [aPj.c4r (by norm_num)]
    dsimp [a]
    ring
  have himage : φ '' Icc (-1 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    rw [hc.image_Icc_of_strictMono hm,hleft,hright]
  obtain ⟨H,hH,anh⟩ := hφ.akI hm.injective.injOn
  let H' := H.trans (Homeomorph.setCongr himage)
  refine ⟨φ,H',hφ,hH.setCongr rfl himage,anh,hm,hleft,hright,hlo,hhi,?_,?_⟩
  · rw [hc.image_Icc_of_strictMono hm,hlo,hhi]
  · rw [hc.image_Ioo_of_strictMono hm,hlo,hhi]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aapn
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (T P : SimplicialComplex ℝ E) (hT : T.faces.Finite) (hP : P.faces.Finite)
    (hTP : T.space ⊆ P.space) {U : Set E} (hU : IsOpen U) (hTU : T.space ⊆ U)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) :
    ∃ (v : E) (ρ : E → ℝ) (K : SimplicialComplex ℝ E),
      A.linear v = 1 ∧ K.faces.Finite ∧ Convex ℝ K.space ∧ P.space ⊆ interior K.space ∧
      fF ρ K.space ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x ∈ T.space, ρ x = 1) ∧ (∀ x, x ∉ U → ρ x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        Qg (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qg (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) x, H t x = x + ((t : ℝ) * ρ x) • v) ∧
        (∀ (t : Icc (-ε) ε) x, A (H t x) = A x + (t : ℝ) * ρ x) ∧
        (∀ (t : Icc (-ε) ε) x, x ∉ U → H t x = x) ∧
        ∀ t : Icc (-ε) ε, (∀ x, x ∉ interior K.space → H t x = x) ∧
          H t '' K.space = K.space ∧
          ∃ e : K.space ≃ₜ K.space, e.f8 ∧ ∀ x : K.space, (e x : E) = H t x := by
  classical
  obtain ⟨v, hv⟩ := LinearMap.surjective hA (1 : ℝ)
  obtain ⟨K, hK, hcv, hPK⟩ := (P.adC hP).bYC
  have hone : fF (fun _ : E => (1 : ℝ)) T.space :=
    (T.wY (ContinuousAffineMap.const ℝ E 1)).afb hT
  obtain ⟨g, hg, hgT, aLD, gDW⟩ := hone.ds8 K hK
    (hTP.trans (hPK.trans interior_subset)) (hU.inter isOpen_interior)
    (subset_inter hTU (hTP.trans hPK))
  let ρ : E → ℝ := fun x => max (g x) 0
  have hzero : fF (fun _ : E => (0 : ℝ)) K.space :=
    (K.wY (ContinuousAffineMap.const ℝ E 0)).afb hK
  have hρ : fF ρ K.space := hg.max hzero
  have aapo (x : E) (hx : x ∉ K.space) : ρ x = 0 := by
    simp only [ρ, gDW x hx, max_self]
  have eAL (x : E) (hx : x ∉ U ∩ interior K.space) : ρ x = 0 := by
    simp only [ρ, aLD x hx, max_self]
  let f : E → E := fun x => ρ x • v
  let B : ℝ →ᴬ[ℝ] E := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).toContinuousAffineMap
  have hf : fF f K.space := hρ.postcomp B
  have cW (x : E) (hx : x ∈ frontier K.space) : f x = 0 := by
    change ρ x • v = 0
    rw [eAL x (fun h => hx.2 h.2), zero_smul]
  obtain ⟨ε, hε, H, hc, hci, oA, hrest⟩ :=
    hf.kcg hcv cW
  have gmm (t : Icc (-ε) ε) (x : E) : H t x = x + ((t : ℝ) * ρ x) • v := by
    rw [oA]
    by_cases hx : x ∈ K.space
    · rw [indicator_of_mem hx]
      exact congrArg (x + ·) (smul_smul (t : ℝ) (ρ x) v)
    · rw [indicator_of_notMem hx, aapo x hx, mul_zero, smul_zero, zero_smul]
  refine ⟨v, ρ, K, hv, hK, hcv, hPK, hρ, fun x => le_max_right _ _, ?_, ?_,
    ε, hε, H, hc, hci, gmm, ?_, ?_, hrest⟩
  · intro x hx
    simp only [ρ, hgT hx, max_eq_left zero_le_one]
  · intro x hx
    exact eAL x (fun h => hx h.1)
  · intro t x
    rw [gmm, add_comm x]
    change A (((t : ℝ) * ρ x) • v +ᵥ x) = _
    rw [A.map_vadd, map_smul, hv]
    change (t : ℝ) * ρ x * 1 + A x = A x + (t : ℝ) * ρ x
    ring
  · intro t x hx
    rw [gmm, eAL x (fun h => hx h.1), mul_zero, zero_smul, add_zero]
theorem aapp
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (T P : SimplicialComplex ℝ E) (hT : T.faces.Finite) (hP : P.faces.Finite)
    (hTP : T.space ⊆ P.space) {U : Set E} (hU : IsOpen U) (hTU : T.space ⊆ U)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (R r : Bool → Set E)
    (hR : ∀ b, c8 (ℝ × ℝ) (R b) (r b))
    (hRP : ∀ b, R b ⊆ P.space) (fq : ∀ b, Disjoint (r b) U)
    (mo : ∀ x ∈ R true, 0 ≤ A x) (abH : ∀ x ∈ R false, A x ≤ 0)
    (apm : ∀ b x, x ∈ R b → A x = 0 → x ∈ T.space) :
    ∃ F : Bool → E ≃ₜ E,
      (∀ b, (∀ x, x ∉ U → F b x = x) ∧
        EqOn (F b) id (r b) ∧ c8 (ℝ × ℝ) (F b '' R b) (r b) ∧
        ∀ x ∈ R b, if b then 0 < A (F b x) else A (F b x) < 0) ∧
      Disjoint (F true '' R true) (F false '' R false) := by
  classical
  obtain ⟨v, ρ, K, hv, hK, hcv, hPK, hρ, qMS, hρT, eAL,
    ε, hε, H, hc, hci, oA, ju, hfix, hrest⟩ :=
    aapn T P hT hP hTP hU hTU A hA
  let t : Bool → Icc (-ε) ε := fun b =>
    if b then ⟨ε, by constructor <;> linarith⟩ else ⟨-ε, by constructor <;> linarith⟩
  let F : Bool → E ≃ₜ E := fun b => H (t b)
  have hsign (b : Bool) (x : E) (hx : x ∈ R b) :
      if b then 0 < A (F b x) else A (F b x) < 0 := by
    change if b then 0 < A (H (t b) x) else A (H (t b) x) < 0
    rw [ju]
    cases b
    · change A x + -ε * ρ x < 0
      by_cases hz : A x = 0
      · rw [hz, hρT x (apm false x hx hz)]
        linarith
      · have hneg : A x < 0 := lt_of_le_of_ne (abH x hx) hz
        have hprod : 0 ≤ ε * ρ x := mul_nonneg hε.le (qMS x)
        nlinarith
    · change 0 < A x + ε * ρ x
      by_cases hz : A x = 0
      · rw [hz, hρT x (apm true x hx hz)]
        linarith
      · have hpos : 0 < A x := lt_of_le_of_ne (mo x hx) (Ne.symm hz)
        exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hε.le (qMS x))
  refine ⟨F, ?_, ?_⟩
  · intro b
    have qMT (x : E) (hx : x ∈ r b) : F b x = x :=
      hfix (t b) x (fun hxU => Set.disjoint_left.mp (fq b) hx hxU)
    refine ⟨hfix (t b), qMT, ?_, hsign b⟩
    obtain ⟨_, _, e, he, heval⟩ := hrest (t b)
    obtain ⟨g, hg, hge⟩ := he
    have akw : fF (F b : E → E) K.space :=
      hg.congr (fun x hx => (hge ⟨x, hx⟩).symm.trans (heval ⟨x, hx⟩))
    have hbb : F b '' r b = r b := by
      calc
        _ = id '' r b := image_congr qMT
        _ = r b := image_id _
    have hp := (hR b).aqT akw
      ((hRP b).trans (hPK.trans interior_subset)) (F b).injective.injOn
    rwa [hbb] at hp
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hp := hsign true x hx
    have hn := hsign false z hz
    simp only [if_true, Bool.false_eq_true, if_false] at hp hn
    rw [hxy] at hp
    rw [hzy] at hn
    exact (not_lt_of_gt hp) hn
end PoincareMT.aY
end
section
open Set Module unitInterval
namespace Geometry.SimplicialComplex
theorem aaoi
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (J P P₀ T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite)
    (hP₀ : P₀.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P₀.space T.vertices)
    (alO : ∀ t ∈ T.faces, t.card = 2 →
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : aCl J.space P₀.space ε) (A : SimplicialComplex ℝ E),
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ s ∈ A.faces, s.card ≤ 3) ∧
      (∀ s ∈ A.faces,
        convexHull ℝ (s : Set E) ⊆ P₀.space ∨
          ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
              (convexHull ℝ (t : Set E))) ∧
      Disjoint A.space T.vertices ∧
      (∀ t ∈ T.faces, t.card ≤ 2 →
        (A.space ∩ convexHull ℝ (t : Set E)).Finite) ∧
      {x | x ∈ A.space ∧ ∃ t ∈ T.faces, t.card ≤ 2 ∧
        x ∈ convexHull ℝ (t : Set E)}.Finite := by
  classical
  obtain ⟨R, K, K₀, hR, _, hKR, hKs, _, aw5, _, H, hH, _, hpos⟩ :=
    J.qMt P P₀ hJ hP hP₀ hcv aGq hPJ
      cW (fun _ : Unit => T) (fun _ => hT) hε
  have hK : K.faces.Finite := hR.subset hKR
  let B : Finset (AffineSubspace ℝ E) :=
    hP.toFinset.image (fun s : Finset E => affineSpan ℝ (s : Set E))
  have hB (V : AffineSubspace ℝ E) (hV : V ∈ B) : finrank ℝ V.direction ≤ 2 := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hV
    have hsP := hP.mem_toFinset.mp hs
    exact cUY (P.nonempty_of_mem_faces hsP) (hcard s hsP)
  have hcover (x : E) (hx : x ∈ K.space) : ∃ V ∈ B, x ∈ V := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hKs.subset hx)
    exact ⟨affineSpan ℝ (s : Set E), Finset.mem_image.mpr
      ⟨s, hP.mem_toFinset.mpr hs, rfl⟩, convexHull_subset_affineSpan (s := (s : Set E)) hxs⟩
  have ciH (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 :=
    K.cLB B hB hcover hs
  have hHK : K.n9 (H.map 1) := fun s hs => hH s (hKR hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hHK.afc hinj
  have hA : A.faces.Finite := hHK.apx hinj hK
  have hAs : A.space = H.map 1 '' P.space := by
    rw [hHK.akX, hKs]
  have c7n (s : Finset E) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    rw [hHK.aq0 hinj] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (ciH t ht)
  have agt (s : Finset E) (hs : s ∈ A.faces) :
      convexHull ℝ (s : Set E) ⊆ P₀.space ∨
        ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E)) := by
    rw [hHK.aq0 hinj] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    by_cases hu₀ : u ∈ K₀.faces
    · left
      have eRZ : u.image (H.map 1) = u := by
        calc
          u.image (H.map 1) = u.image id := by
            apply Finset.image_congr
            intro x hx
            exact H.a4Q 1 x (aw5.subset (K₀.subset_space hu₀ hx))
          _ = u := Finset.image_id
      change convexHull ℝ ((u.image (H.map 1)) : Set E) ⊆ P₀.space
      rw [eRZ]
      exact (K₀.convexHull_subset_space hu₀).trans aw5.subset
    · right
      intro t ht
      simpa only [Finset.coe_image] using hpos () u hu hu₀ t ht
  have auI (t : Finset E) (ht : t ∈ T.faces) (htc : t.card ≤ 2) :
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite := by
    by_cases he : t.card = 2
    · exact alO t ht he
    · have hone : t.card = 1 := by
        have := Finset.card_pos.mpr (T.nonempty_of_mem_faces ht)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      apply (Set.finite_singleton v).subset
      intro x hx
      simpa only [Finset.coe_singleton, convexHull_singleton] using hx.2
  obtain ⟨kO, hfinite⟩ :=
    A.qMu T hA hdim c7n aeu auI agt
  refine ⟨H, A, hA, hAs, c7n, agt, kO, hfinite, ?_⟩
  let S : Set (Finset E) := {t | t ∈ T.faces ∧ t.card ≤ 2}
  have hS : S.Finite := hT.subset (fun _ ht => ht.1)
  apply (hS.biUnion (fun t ht => hfinite t ht.1 ht.2)).subset
  rintro x ⟨hx, t, ht, htc, hxt⟩
  exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨⟨ht, htc⟩, ⟨hx, hxt⟩⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
theorem aaMd
    {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 2)
    (hzero : (0 : E) ∈ K.vertices) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0})
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    (K.lJ.pZ.neighborSet ⟨0, hzero⟩).ncard = 2 := by
  have bbJ : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | (0 : E →ₗ[ℝ] ℝ) y = 0} ↔
        x ∈ segment ℝ 0 u ∪ segment ℝ 0 v := by
    simpa using hlocal
  have hcard : (K.link 0).space.ncard = 2 := by
    simpa using K.ftd hK hzero
      (0 : E →ₗ[ℝ] ℝ) hu hv hinter bbJ
  have aeu : (K.link 0).space = (K.link 0).vertices := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      have hle := hbound (insert 0 a) ha.2.2
      rw [Finset.card_insert_of_notMem ha.2.1] at hle
      have hpos := Finset.card_pos.mpr ((K.link 0).nonempty_of_mem_faces ha)
      have cLP : a.card = 1 := by omega
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp cLP
      have hxw : x = w := by simpa using hxa
      exact hxw.symm ▸ ha
    · exact (K.link 0).vertices_subset_space
  rw [K.cpl, K.aYo, ← aeu]
  exact hcard
theorem f7q
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 2)
    {p u v : E} (hp : p ∈ K.vertices) (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ↔ x ∈ segment ℝ p u ∪ segment ℝ p v) :
    (K.lJ.pZ.neighborSet ⟨p, hp⟩).ncard = 2 := by
  let A : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E p
  have hAi : Function.Injective A := by
    intro x y h
    change x - p = y - p at h
    simpa only [sub_add_cancel] using congrArg (fun z => z + p) h
  have hf : K.n9 A := K.wY A
  let R := hf.afc hAi.injOn
  have hR : R.faces.Finite := hf.apx hAi.injOn hK
  have hAp : A p = 0 := by simp [A]
  have hzero : (0 : E) ∈ R.vertices := by
    have h := (hf.aNm hAi.injOn (K.subset_space hp)).mpr hp
    change ({0} : Finset E) ∈ R.faces
    simpa only [Finset.image_singleton, hAp] using h
  have b2d : ∀ a ∈ R.faces, a.card ≤ 2 := by
    intro a ha
    rw [hf.aq0 hAi.injOn] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Finset.card_image_le.trans (hbound b hb)
  have hRs : R.space = (fun x => x - p) '' K.space := hf.akX hAi.injOn
  have hmem (T : Set E) (x : E) : x ∈ (fun t => t - p) '' T ↔ x + p ∈ T := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa only [sub_add_cancel] using ht
    · intro hx
      exact ⟨x + p, hx, add_sub_cancel_right x p⟩
  have acW (w : E) : (fun x => x - p) '' segment ℝ p w = segment ℝ 0 (w - p) := by
    have h := image_segment ℝ A.toAffineMap p w
    change (fun x => x - p) '' segment ℝ p w = segment ℝ (p - p) (w - p) at h
    simpa only [sub_self] using h
  have bSM : segment ℝ 0 (u - p) ∩ segment ℝ 0 (v - p) ⊆ {0} := by
    intro x hx
    have hu' : x + p ∈ segment ℝ p u := (hmem _ x).mp ((acW u).symm.subset hx.1)
    have hv' : x + p ∈ segment ℝ p v := (hmem _ x).mp ((acW v).symm.subset hx.2)
    have he : x + p = p := hinter ⟨hu', hv'⟩
    exact add_right_cancel (he.trans (zero_add p).symm)
  have hc : Tendsto (fun x : E => x + p) (𝓝 0) (𝓝 p) := by
    have hc' : Qg (fun x : E => x + p) := continuous_id.add continuous_const
    simpa only [zero_add] using hc'.tendsto (0 : E)
  have egs : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ R.space ↔ x ∈ segment ℝ 0 (u - p) ∪ segment ℝ 0 (v - p) := by
    filter_upwards [hc.eventually hlocal] with x hx
    rw [hRs, ← acW u, ← acW v, mem_union, hmem, hmem, hmem]
    exact hx
  have hcount := R.aaMd hR b2d hzero
    (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv) bSM egs
  rw [R.cpl] at hcount
  have ace := hf.bYK hAi.injOn hp
  simp only [Finset.image_singleton] at ace
  rw [hAp] at ace
  rw [K.cpl]
  exact ace.symm.trans hcount
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY
theorem iKv
    {X : Type*} [Qd X] {Q P : Set X}
    (hQP : Q ⊆ P) (hdis : Disjoint (frontier Q) (frontier P)) : Q ⊆ interior P := by
  intro x hx
  apply (mem_interior_iff_notMem_frontier (hQP hx)).mpr
  intro hxP
  by_cases hxQ : x ∈ frontier Q
  · exact disjoint_left.mp hdis hxQ hxP
  · exact hxP.2 (interior_mono hQP ((mem_interior_iff_notMem_frontier hx).mpr hxQ))
theorem aaqR
    {X κ : Type*} [Qd X] [Finite κ]
    (Q : κ → Set X) (hne : ∀ i, (frontier (Q i)).Nonempty)
    (cW : Pairwise fun i j => Disjoint (frontier (Q i)) (frontier (Q j)))
    (aF5 : ∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) :
    ∃ t : Finset κ,
      Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
      (∀ i, ∃ j : t, Q i ⊆ Q j) ∧
      (⋃ j : t, Q j) = ⋃ i, Q i ∧
      (⋃ j : t, interior (Q j)) = ⋃ i, interior (Q i) ∧
      ∀ i, i ∉ t → ∃ j : t, Q i ⊆ interior (Q j) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have hinj : Function.Injective Q := by
    intro i j heq
    by_contra hn
    obtain ⟨x,hx⟩ := hne i
    exact disjoint_left.mp (cW hn) hx (heq ▸ hx)
  let t : Finset κ := Finset.univ.filter fun i => ∀ j, Q i ⊆ Q j → Q j ⊆ Q i
  have ht (i : κ) : i ∈ t ↔ ∀ j, Q i ⊆ Q j → Q j ⊆ Q i := by simp [t]
  have hcover (i : κ) : ∃ j : t, Q i ⊆ Q j := by
    obtain ⟨P,hiP,hmax⟩ := (finite_range Q).exists_le_maximal (mem_range_self i)
    obtain ⟨j,rfl⟩ := hmax.1
    have hj : j ∈ t := (ht j).mpr fun k hk => hmax.2 (mem_range_self k) hk
    exact ⟨⟨j,hj⟩,hiP⟩
  have hdis : Pairwise fun i j : t => Disjoint (Q i) (Q j) := by
    intro i j hij
    rcases aF5 i j with hd | hsub | hsub
    · exact hd
    · exact (hij (Subtype.ext (hinj (Subset.antisymm hsub
        ((ht i).mp i.property j hsub))))).elim
    · exact (hij (Subtype.ext (hinj (Subset.antisymm
        ((ht j).mp j.property i hsub) hsub)))).elim
  refine ⟨t,hdis,hcover,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,hj⟩
    · rintro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hij⟩ := hcover i
      exact mem_iUnion.mpr ⟨j,hij hi⟩
  · apply Subset.antisymm
    · rintro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,hj⟩
    · rintro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hij⟩ := hcover i
      exact mem_iUnion.mpr ⟨j,interior_mono hij hi⟩
  · intro i hi
    obtain ⟨j,hij⟩ := hcover i
    refine ⟨j,iKv hij ?_⟩
    exact cW (fun heq => hi (heq ▸ j.property))
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aari
    {X : Type*} [Qd X] [PreconnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : IsConnected (frontier U)) (hVf : IsConnected (frontier V))
    (hdis : Disjoint (frontier U) (frontier V)) (kZ : U ∪ V ≠ univ) :
    Disjoint (closure U) (closure V) ∨ closure U ⊆ closure V ∨ closure V ⊆ closure U := by
  have mEu := hUf.isPreconnected.e0n hV hdis.symm
  have fLF := hVf.isPreconnected.e0n hU hdis
  have kO {P Q : Set X} (h : frontier Q ⊆ (closure P)ᶜ) :
      Disjoint (frontier Q) P :=
    disjoint_left.mpr fun x hxQ hxP => h hxQ (subset_closure hxP)
  rcases mEu with f52 | dHR
  · rcases fLF with f53 | cGu
    · have cW : frontier (U ∪ V) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hnot : x ∉ U ∪ V := by
          simpa only [(hU.union hV).interior_eq] using hx.2
        have hcl : x ∈ closure U ∪ closure V := by
          rw [← closure_union]
          exact hx.1
        rcases hcl with hxU | hxV
        · exact hnot (Or.inr (f52 ⟨hxU,
            fun hi => hnot (Or.inl (interior_subset hi))⟩))
        · exact hnot (Or.inl (f53 ⟨hxV,
            fun hi => hnot (Or.inr (interior_subset hi))⟩))
      exact (kZ ((isClopen_iff_frontier_eq_empty.mpr cW).eq_univ
        (hUc.nonempty.mono subset_union_left))).elim
    · right
      left
      apply closure_mono
      apply hUc.isPreconnected.aTT hV (kO cGu)
      obtain ⟨x,hx⟩ := hUf.nonempty
      exact (closure_inter_open_nonempty_iff hV).mp
        ⟨x,frontier_subset_closure hx,f52 hx⟩
  · rcases fLF with f53 | cGu
    · right
      right
      apply closure_mono
      apply hVc.isPreconnected.aTT hU (kO dHR)
      obtain ⟨x,hx⟩ := hVf.nonempty
      exact (closure_inter_open_nonempty_iff hU).mp
        ⟨x,frontier_subset_closure hx,f53 hx⟩
    · left
      have hopen : Disjoint U V := by
        apply disjoint_left.mpr
        intro x hxU hxV
        have hsub := hUc.isPreconnected.aTT hV
          (kO cGu) ⟨x,hxU,hxV⟩
        obtain ⟨y,hy⟩ := hUf.nonempty
        exact dHR hy (closure_mono hsub (frontier_subset_closure hy))
      apply disjoint_iff_inter_eq_empty.mpr
      rw [Set.kcD hU hV hopen]
      exact disjoint_iff_inter_eq_empty.mp hdis
theorem aaqQ
    {E A : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [AddGroup A]
    (p : E →+ A) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : IsConnected (frontier U)) (hVf : IsConnected (frontier V))
    (hdis : Disjoint (p '' frontier U) (p '' frontier V)) :
    Disjoint (p '' closure U) (p '' closure V) ∨
      p '' closure U ⊆ p '' closure V ∨ p '' closure V ⊆ p '' closure U := by
  classical
  by_cases hd : Disjoint (p '' closure U) (p '' closure V)
  · exact Or.inl hd
  obtain ⟨z,⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩ := not_disjoint_iff.mp hd
  let v := x - y
  have hpv : p v = 0 := by simp only [v,map_sub,hxz,hyz,sub_self]
  let t : E ≃ₜ E := (ContinuousAffineEquiv.constVAdd ℝ E v).toHomeomorph
  have hpt (w : E) : p (t w) = p w := by
    change p (v + w) = p w
    rw [map_add,hpv,zero_add]
  have qNX (Z : Set E) : p '' (t '' Z) = p '' Z := by
    rw [image_image]
    exact image_congr fun w _ => hpt w
  have hVopen : IsOpen (t '' V) := t.isOpen_image.mpr hV
  have emJ : Bornology.IsBounded (t '' V) :=
    (hVb.isCompact_closure.image t.continuous).isBounded.subset (image_mono subset_closure)
  have aNL : IsConnected (t '' V) := hVc.image t t.continuous.continuousOn
  have ctW : IsConnected (frontier (t '' V)) := by
    rw [← t.image_frontier]
    exact hVf.image t t.continuous.continuousOn
  have iMc : Disjoint (frontier U) (frontier (t '' V)) := by
    rw [← t.image_frontier]
    apply disjoint_left.mpr
    rintro w hw ⟨w',hw',heq⟩
    apply disjoint_left.mp hdis (mem_image_of_mem p hw)
    exact ⟨w',hw',(hpt w').symm.trans (congrArg p heq)⟩
  have kZ : U ∪ t '' V ≠ univ := by
    intro heq
    exact NormedSpace.unbounded_univ ℝ E (heq ▸ hUb.union emJ)
  have hcl : closure (t '' V) = t '' closure V := (t.image_closure V).symm
  rcases aari
    hU hVopen hUc aNL hUf ctW iMc kZ with h | h | h
  · have hxt : x ∈ closure (t '' V) := by
      rw [hcl]
      exact ⟨y,hy,sub_add_cancel x y⟩
    exact (disjoint_left.mp h hx hxt).elim
  · right
    left
    have h' := image_mono (f := p) h
    rwa [hcl,qNX] at h'
  · right
    right
    have h' := image_mono (f := p) h
    rwa [hcl,qNX] at h'
end PoincareMT.aY
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
private theorem aaKw
    {N U : Set E} (C : (N ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) ≃ₜ U)
    (hC : C.f8) :
    ∃ D : (N ×ˢ Icc (-1 : ℝ) 0 : Set (E × ℝ)) ≃ₜ U,
      D.f8 ∧ ∀ z,
        (D z : E) = C ⟨((z : E × ℝ).1, -(z : E × ℝ).2),
          ⟨z.property.1, by constructor <;> linarith [z.property.2.1, z.property.2.2]⟩⟩ := by
  let a : (E × ℝ) ≃ᴬ[ℝ] (E × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)).toContinuousAffineEquiv
  let b : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.refl ℝ E
  have hsource : a '' (N ×ˢ Icc (0 : ℝ) 1) = N ×ˢ Icc (-1 : ℝ) 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x.1 ∈ N ∧ -1 ≤ -x.2 ∧ -x.2 ≤ 0
      exact ⟨hx.1, by linarith [hx.2.2], by linarith [hx.2.1]⟩
    · intro hz
      refine ⟨(z.1, -z.2), ⟨hz.1, ?_, ?_⟩, ?_⟩
      · linarith [hz.2.2]
      · linarith [hz.2.1]
      · change (z.1, - -z.2) = z
        simp only [neg_neg, Prod.eta]
  have htarget : b '' U = U := image_id U
  let G := (a.toHomeomorph.image (N ×ˢ Icc (0 : ℝ) 1)).symm.trans
    (C.trans (b.toHomeomorph.image U))
  let D := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr htarget))
  refine ⟨D, (hC.f7n a b).setCongr hsource htarget, ?_⟩
  intro z
  rfl
theorem qOa
    (N : Set E) (U : Bool → Set E)
    (C : ∀ b, (N ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) ≃ₜ U b)
    (hC : ∀ b, (C b).f8)
    (hbase : ∀ b (x : E) (hx : x ∈ N),
      (C b ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (hzero : ∀ b z, (C b z : E) ∈ N ↔ (z : E × ℝ).2 = 0)
    (hU : U true ∩ U false = N) :
    ∃ H : (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) ≃ₜ ↥(U true ∪ U false),
      H.f8 ∧
      (∀ z : (N ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
        (H ⟨z, ⟨z.property.1, by linarith [z.property.2.1], z.property.2.2⟩⟩ : E) = C true z) ∧
      (∀ z : (N ×ˢ Icc (-1 : ℝ) 0 : Set (E × ℝ)),
        (H ⟨z, ⟨z.property.1, z.property.2.1, by linarith [z.property.2.2]⟩⟩ : E) =
          C false ⟨((z : E × ℝ).1, -(z : E × ℝ).2),
            ⟨z.property.1, by constructor <;> linarith [z.property.2.1, z.property.2.2]⟩⟩) ∧
      (∀ (x : E) (hx : x ∈ N),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x) ∧
      ∀ z, (H z : E) ∈ N ↔ (z : E × ℝ).2 = 0 := by
  classical
  obtain ⟨D, hD, bvi⟩ := aaKw (C false) (hC false)
  let S : Bool → Set (E × ℝ) := fun b => if b then N ×ˢ Icc (0 : ℝ) 1 else N ×ˢ Icc (-1 : ℝ) 0
  let F : ∀ b, S b ≃ₜ U b := fun b => Bool.rec D (C true) b
  have hF : ∀ b, (F b).f8 := by
    intro b
    cases b
    · exact hD
    · exact hC true
  have avB (b : Bool) (z : S b) : (F b z : E) ∈ N ↔ (z : E × ℝ).2 = 0 := by
    cases b
    · change (D z : E) ∈ N ↔ (z : E × ℝ).2 = 0
      rw [bvi, hzero]
      exact neg_eq_zero
    · exact hzero true z
  have kfe (b : Bool) (x : E) (hx : x ∈ N) :
      (F b ⟨(x, 0), by cases b <;> simp [S, hx]⟩ : E) = x := by
    cases b
    · change (D ⟨(x, 0), _⟩ : E) = x
      rw [bvi]
      simpa only [neg_zero] using hbase false x hx
    · exact hbase true x hx
  have adq (b c : Bool) (z : S b) : (z : E × ℝ) ∈ S c ↔ (F b z : E) ∈ U c := by
    by_cases hbc : b = c
    · subst c
      exact iff_of_true z.property (F b z).property
    have mD : (F b z : E) ∈ U c ↔ (F b z : E) ∈ N := by
      rw [← hU]
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · exact (and_iff_left (F false z).property).symm
      · exact (and_iff_right (F true z).property).symm
      · exact False.elim (hbc rfl)
    rw [mD, avB]
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · change ((z : E × ℝ).1 ∈ N ∧ 0 ≤ (z : E × ℝ).2 ∧ (z : E × ℝ).2 ≤ 1) ↔ _
      have hz := z.property
      change (z : E × ℝ).1 ∈ N ∧ -1 ≤ (z : E × ℝ).2 ∧ (z : E × ℝ).2 ≤ 0 at hz
      constructor
      · intro h
        linarith [h.2.1, hz.2.2]
      · intro h
        exact ⟨hz.1, by linarith, by linarith⟩
    · change ((z : E × ℝ).1 ∈ N ∧ -1 ≤ (z : E × ℝ).2 ∧ (z : E × ℝ).2 ≤ 0) ↔ _
      have hz := z.property
      change (z : E × ℝ).1 ∈ N ∧ 0 ≤ (z : E × ℝ).2 ∧ (z : E × ℝ).2 ≤ 1 at hz
      constructor
      · intro h
        linarith [h.2.2, hz.2.1]
      · intro h
        exact ⟨hz.1, by linarith, by linarith⟩
    · exact False.elim (hbc rfl)
  have hagree (b c : Bool) (z : E × ℝ) (hb : z ∈ S b) (hc : z ∈ S c) :
      (F b ⟨z, hb⟩ : E) = F c ⟨z, hc⟩ := by
    by_cases hbc : b = c
    · subst c
      rfl
    have ht : z.2 = 0 := by
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · exact le_antisymm hb.2.2 hc.2.1
      · exact le_antisymm hc.2.2 hb.2.1
      · exact False.elim (hbc rfl)
    have hx : z.1 ∈ N := by cases b <;> exact hb.1
    rcases z with ⟨x, t⟩
    change t = 0 at ht
    subst t
    exact (kfe b _ hx).trans (kfe c _ hx).symm
  have hsource : (⋃ b, S b) = N ×ˢ Icc (-1 : ℝ) 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb⟩ := mem_iUnion.mp hz
      cases b
      · exact ⟨hb.1, hb.2.1, by linarith [hb.2.2]⟩
      · exact ⟨hb.1, by linarith [hb.2.1], hb.2.2⟩
    · intro hz
      rcases le_total 0 z.2 with h | h
      · exact mem_iUnion.mpr ⟨true, ⟨hz.1, h, hz.2.2⟩⟩
      · exact mem_iUnion.mpr ⟨false, ⟨hz.1, hz.2.1, h⟩⟩
  have htarget : (⋃ b, U b) = U true ∪ U false := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨true, hx⟩
      · exact mem_iUnion.mpr ⟨false, hx⟩
  obtain ⟨G, hG, axV⟩ := cwF S U F hF adq hagree
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr htarget))
  have hres (b : Bool) (z : S b) :
      (H ⟨z, hsource.subset (mem_iUnion.mpr ⟨b, z.property⟩)⟩ : E) = F b z := axV b z
  refine ⟨H, hG.setCongr hsource htarget, ?_, ?_, ?_, ?_⟩
  · intro z
    exact hres true z
  · intro z
    exact (hres false z).trans (bvi z)
  · intro x hx
    exact (hres true ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩).trans (hbase true x hx)
  · intro z
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hsource.symm.subset z.property)
    have hv := hres b ⟨z, hb⟩
    change (H z : E) = F b ⟨z, hb⟩ at hv
    rw [hv]
    exact avB b ⟨z, hb⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry
variable {E F X ι : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qd X]
  {a : ι → Qc X F} {f : E → X} {S : Set E}
theorem e5.range (h : e5 a f S) :
    e5 (Subtype.val : Set.range a → Qc X F) f S := by
  refine ⟨h.continuousOn,?_⟩
  intro x
  obtain ⟨i,K,V,hrest⟩ := h.coordinates x
  exact ⟨⟨a i,mem_range_self i⟩,K,V,hrest⟩
theorem e5.mIy
    (h : e5 (Subtype.val : Set.range a → Qc X F) f S) :
    e5 a f S := by
  refine ⟨h.continuousOn,?_⟩
  intro x
  obtain ⟨j,K,V,hrest⟩ := h.coordinates x
  obtain ⟨i,hi⟩ := j.property
  exact ⟨i,K,V,hi.symm ▸ hrest⟩
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X Y ι κ : Type*} [Qd X] [Qd Y]
  {a : ι → Qc X V3}
  {b : κ → Qc Y V3} {R S D : Set X} {T : Set Y}
theorem j3.range (h : j3 a R) :
    j3 (Subtype.val : Set.range a → Qc X V3) R := by
  refine ⟨?_,?_,h.closed,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := h.cover x
    exact ⟨⟨a i,mem_range_self i⟩,hi⟩
  · rintro ⟨c,i,rfl⟩ ⟨d,j,rfl⟩
    exact h.compatible i j
  · intro x hx
    obtain ⟨ell,v,B,hv,hxB,hzero,lV,kF⟩ := h.halfspace x hx
    refine ⟨ell,v,B,hv,hxB,hzero,?_,kF⟩
    rintro ⟨c,i,rfl⟩
    exact lV i
def oG.mIy
    (s : oG (Subtype.val : Set.range a → Qc X V3) S) :
    oG a S where
  parametrization := s.parametrization
  map := s.map
  map_eq := s.map_eq
  afd := s.afd.mIy
def adW.aaBU (s : adW a D S) :
    adW (Subtype.val : Set.range a → Qc X V3) D S where
  aoY := s.aoY
  parametrization := s.parametrization
  map := s.map
  map_eq := s.map_eq
  afd := s.afd.range
  aBy := s.aBy
theorem alo.range (h : alo a R) :
    alo (Subtype.val : Set.range a → Qc X V3) R := by
  refine ⟨h.1.range,?_⟩
  rintro S hSR ⟨s⟩
  obtain ⟨D,hDR,⟨d⟩⟩ := h.2 S hSR ⟨s.mIy⟩
  exact ⟨D,hDR,⟨d.aaBU⟩⟩
theorem aIT.eBG {f : C(R,T)} {N : Set R}
    (h : aIT a b f N) :
    aIT (Subtype.val : Set.range a → Qc X V3) b f N := by
  refine ⟨h.bh2.range,h.ciT,h.acq,?_⟩
  intro x hx
  obtain ⟨i,j,K,V,F,hrest⟩ := h.coordinates x hx
  exact ⟨⟨a i,mem_range_self i⟩,j,K,V,F,hrest⟩
theorem aIT.iML {f : C(R,T)} {N : Set R}
    (h : aIT a b f N) :
    aIT a (Subtype.val : Set.range b → Qc Y V3) f N := by
  refine ⟨h.bh2,h.ciT.range,h.acq,?_⟩
  intro x hx
  obtain ⟨i,j,K,V,F,hrest⟩ := h.coordinates x hx
  exact ⟨i,⟨b j,mem_range_self j⟩,K,V,F,hrest⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaXo {r : ℝ} (hr : 0 < r) :
    ∃ K : SimplicialComplex ℝ V3, K.faces.Finite ∧
      K.space = closedBall (0 : V3) r ∩ {z | z 2 ≤ 0} := by
  classical
  let A : Fin 3 ⊕ Fin 3 → V3 →ᵃ[ℝ] ℝ := fun i =>
    (bwR i).toAffineMap - AffineMap.const ℝ V3 r
  let ell : V3 →ᵃ[ℝ] ℝ := (LinearMap.proj (2 : Fin 3)).toAffineMap
  let H := insert ell (Finset.univ.image A)
  have hrep : closedBall (0 : V3) r ∩ {z | z 2 ≤ 0} =
      {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨hx, hx2⟩ a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        change bwR i x - r ≤ 0
        exact sub_nonpos.mpr ((eg8 i x).trans
          (by simpa only [mem_closedBall, dist_zero_right] using hx))
    · intro hx
      refine ⟨?_, hx ell (Finset.mem_insert_self _ _)⟩
      rw [mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      have hp : x i - r ≤ 0 := hx (A (.inl i))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨.inl i, by simp, rfl⟩))
      have hn : -(x i) - r ≤ 0 := hx (A (.inr i))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨.inr i, by simp, rfl⟩))
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ((isCompact_closedBall (0 : V3) r).inter_right
    (isClosed_le (continuous_apply 2) continuous_const)).b3f H hrep
private theorem aaXp
    (B : Qc V3 V3) (hB : B ∈ jz V3)
    {p : V3} (hp : p ∈ B.source) (hBp : B p = 0)
    {A U : Set V3} (hU : IsOpen U) (hpU : p ∈ U)
    (mJ : ∀ x ∈ B.source,
      x ∈ A ↔ B x 0 = 0 ∧ B x 1 = 0 ∧ 0 ≤ B x 2) :
    ∃ (r : ℝ) (K : SimplicialComplex ℝ V3) (N V : Set V3),
      0 < r ∧ K.faces.Finite ∧
      closedBall (0 : V3) r ⊆ B.target ∧
      K.space = B.symm '' (closedBall (0 : V3) r ∩ {z | z 2 ≤ 0}) ∧
      N = B.symm '' (ball (0 : V3) r ∩ {z | z 2 < 0}) ∧
      IsOpen N ∧ closure N ⊆ K.space ∧ K.space ⊆ B.source ∩ U ∧
      K.space ∩ A ⊆ {p} ∧ Disjoint N A ∧
      IsOpen V ∧ p ∈ V ∧ V ⊆ B.source ∩ U ∧
      (∀ x ∈ V, x ∈ N ↔ B x 2 < 0) := by
  classical
  have hzero : (0 : V3) ∈ B.target := hBp ▸ B.map_source hp
  obtain ⟨T, hT, h0T, hTB, hBT⟩ := ((aTW V3 B).mp hB).2 0 hzero
  have hB0 : B.symm (0 : V3) = p := by rw [← hBp, B.left_inv hp]
  have hO : IsOpen (interior T.space ∩ (B.target ∩ B.symm ⁻¹' U)) :=
    isOpen_interior.inter (B.symm.isOpen_inter_preimage hU)
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hO 0
    ⟨h0T, hzero, by simpa only [mem_preimage, hB0] using hpU⟩
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcO : closedBall (0 : V3) r ⊆ interior T.space ∩ (B.target ∩ B.symm ⁻¹' U) :=
    fun x hx => hδO ((closedBall_subset_ball (half_lt_self hδ)) hx)
  have hcB : closedBall (0 : V3) r ⊆ B.target := fun x hx => (hcO hx).2.1
  let C : Set V3 := closedBall 0 r ∩ {z | z 2 ≤ 0}
  let D : Set V3 := ball 0 r ∩ {z | z 2 < 0}
  obtain ⟨L, hL, hLs⟩ := aaXo hr
  have hPL : fF B.symm C := by
    change fF B.symm (closedBall 0 r ∩ {z | z 2 ≤ 0})
    rw [← hLs]
    exact (hBT.afb hT).restrict L hL
      (fun x hx => interior_subset (hcO (hLs.subset hx).1).1)
  obtain ⟨K, hK, hKs⟩ := hPL.a9z
  let N := B.symm '' D
  let V := B.source ∩ B ⁻¹' ball 0 r
  have bLP : IsOpen D := isOpen_ball.inter (isOpen_lt (continuous_apply 2) continuous_const)
  have hDB : D ⊆ B.target := fun _ hx => hcB (ball_subset_closedBall hx.1)
  have b7c : IsOpen N := B.isOpen_image_symm_of_subset_target bLP hDB
  have hKcompact : Qe K.space := K.adC hK
  have hNK : N ⊆ K.space := by
    rw [hKs]
    exact image_mono (fun x hx => ⟨ball_subset_closedBall hx.1, (show x 2 < 0 from hx.2).le⟩)
  have gzn : K.space ⊆ B.source ∩ U := by
    rw [hKs]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨B.map_target (hcB hz.1), (hcO hz.1).2.2⟩
  have hKA : K.space ∩ A ⊆ {p} := by
    rintro x ⟨hxK, hxA⟩
    obtain ⟨z, hz, rfl⟩ := hKs.subset hxK
    have hzB := hcB hz.1
    have hax := (mJ _ (B.map_target hzB)).mp hxA
    rw [B.right_inv hzB] at hax
    have hz0 : z = 0 := by
      funext i
      fin_cases i
      · exact hax.1
      · exact hax.2.1
      · exact le_antisymm hz.2 hax.2.2
    simp only [hz0, hB0, mem_singleton_iff]
  have hNA : Disjoint N A := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxA
    have hax := (mJ _ (B.map_target (hDB hz))).mp hxA
    rw [B.right_inv (hDB hz)] at hax
    exact hz.2.not_ge hax.2.2
  have hVopen : IsOpen V := B.isOpen_inter_preimage isOpen_ball
  have hpV : p ∈ V := ⟨hp, by change B p ∈ ball 0 r; rw [hBp]; exact mem_ball_self hr⟩
  have iQi : V ⊆ B.source ∩ U := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hh := (hcO (ball_subset_closedBall hx.2)).2.2
    simpa only [mem_preimage, B.left_inv hx.1] using hh
  refine ⟨r, K, N, V, hr, hK, hcB, hKs, rfl, b7c,
    closure_minimal hNK hKcompact.isClosed, gzn, hKA, hNA, hVopen, hpV, iQi, ?_⟩
  intro x hx
  constructor
  · rintro ⟨z, hz, hzx⟩
    rw [← hzx, B.right_inv (hDB hz)]
    exact hz.2
  · intro hx2
    exact ⟨B x, ⟨hx.2, hx2⟩, B.left_inv hx.1⟩
theorem aaXq
    (B : Fin 2 → Qc V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (p : Fin 2 → V3) (hp : ∀ i, p i ∈ (B i).source)
    (hBp : ∀ i, B i (p i) = 0)
    (hdis : Pairwise (fun i j => Disjoint (B i).source (B j).source))
    (A : Set V3)
    (mJ : ∀ i x, x ∈ (B i).source →
      (x ∈ A ↔ B i x 0 = 0 ∧ B i x 1 = 0 ∧ 0 ≤ B i x 2))
    (U : Fin 2 → Set V3) (hU : ∀ i, IsOpen (U i)) (hpU : ∀ i, p i ∈ U i) :
    ∃ (R : Set V3) (r : Fin 2 → ℝ)
      (K : Fin 2 → SimplicialComplex ℝ V3) (N V : Fin 2 → Set V3),
      R = (⋃ i, N i)ᶜ ∧ IsClosed R ∧
      (∀ i, 0 < r i ∧ (K i).faces.Finite ∧
        closedBall (0 : V3) (r i) ⊆ (B i).target ∧
        (K i).space = (B i).symm ''
          (closedBall (0 : V3) (r i) ∩ {z | z 2 ≤ 0}) ∧
        N i = (B i).symm '' (ball (0 : V3) (r i) ∩ {z | z 2 < 0}) ∧
        IsOpen (N i) ∧ closure (N i) ⊆ (K i).space ∧
        (K i).space ⊆ (B i).source ∩ U i ∧ (K i).space ∩ A = {p i} ∧
        IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (B i).source ∩ U i ∧
        (∀ x ∈ V i, x ∈ R ↔ 0 ≤ B i x 2) ∧
        (∀ x ∈ V i, x ∈ frontier R ↔ B i x 2 = 0)) ∧
      A ⊆ R ∧ A ∩ frontier R = {p 0, p 1} ∧
      A \ {p 0, p 1} ⊆ interior R ∧
      A ⊆ (⋃ i, V i) ∪ interior R := by
  classical
  choose r K N V hr hK hcB hKs hNs b7c hNK gzn hKA hNA hVopen hpV iQi hVN using
    fun i => aaXp (B i) (hB i) (hp i) (hBp i) (hU i) (hpU i) (mJ i)
  let R := (⋃ i, N i)ᶜ
  have bYx : IsClosed R := (isOpen_iUnion b7c).isClosed_compl
  have blh (i : Fin 2) : N i ⊆ (B i).source :=
    subset_closure.trans ((hNK i).trans ((gzn i).trans inter_subset_left))
  have kF (i : Fin 2) (x : V3) (hx : x ∈ V i) : x ∈ R ↔ 0 ≤ B i x 2 := by
    constructor
    · intro hxR
      apply le_of_not_gt
      intro hn
      exact hxR (mem_iUnion.mpr ⟨i, (hVN i x hx).mpr hn⟩)
    · intro hx2 hxN
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxN
      by_cases hji : j = i
      · subst j
        exact ((hVN i x hx).mp hxj).not_ge hx2
      · exact disjoint_left.mp (hdis (Ne.symm hji)) (iQi i hx).1 (blh j hxj)
  let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : V3 →ₗ[ℝ] ℝ => f (fun _ => 1)) hz
    change (1 : ℝ) = 0 at hh
    norm_num at hh
  have cW (i : Fin 2) (x : V3) (hx : x ∈ V i) :
      x ∈ frontier R ↔ B i x 2 = 0 := by
    let Q := (B i).restrOpen (V i) (hVopen i)
    have oKU : ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y) :=
      fun y hy => kF i y hy.2
    have hh := Q.aN7 ell hell oKU
    exact (hh.apply_mem_iff ⟨(iQi i hx).1, hx⟩).symm
  have hpA (i : Fin 2) : p i ∈ A :=
    (mJ i (p i) (hp i)).mpr (by simp only [hBp, Pi.zero_apply, le_refl, and_self])
  have ah0 (i : Fin 2) : p i ∈ frontier R :=
    (cW i (p i) (hpV i)).mpr (by rw [hBp]; rfl)
  have hAR : A ⊆ R := by
    intro x hx hxN
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxN
    exact disjoint_left.mp (hNA i) hi hx
  have bHW (i : Fin 2) : p i ∈ ({p 0, p 1} : Set V3) := by
    fin_cases i <;> simp
  have aHg : A \ {p 0, p 1} ⊆ interior R := by
    rintro x ⟨hxA, arW⟩
    have atQ : x ∈ (⋃ i, (K i).space)ᶜ := by
      intro hxK
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
      have hxp : x = p i := hKA i ⟨hi, hxA⟩
      exact arW (hxp.symm ▸ bHW i)
    have hopen : IsOpen (⋃ i, (K i).space)ᶜ :=
      (isClosed_iUnion_of_finite (fun i => ((K i).adC (hK i)).isClosed)).isOpen_compl
    apply interior_maximal (show (⋃ i, (K i).space)ᶜ ⊆ R from ?_) hopen atQ
    intro y hy hyn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyn
    exact hy (mem_iUnion.mpr ⟨i, hNK i (subset_closure hi)⟩)
  have bej : A ∩ frontier R = {p 0, p 1} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact disjoint_left.mp disjoint_interior_frontier (aHg ⟨hx.1, hn⟩) hx.2
    · intro x hx
      rcases hx with rfl | hx
      · exact ⟨hpA 0, ah0 0⟩
      · have hx' : x = p 1 := hx
        subst x
        exact ⟨hpA 1, ah0 1⟩
  refine ⟨R, r, K, N, V, rfl, bYx, ?_, hAR, bej, aHg, ?_⟩
  · intro i
    refine ⟨hr i, hK i, hcB i, hKs i, hNs i, b7c i, hNK i, gzn i,
      Subset.antisymm (hKA i) ?_, hVopen i, hpV i, iQi i, kF i, cW i⟩
    rintro x rfl
    refine ⟨?_, hpA i⟩
    rw [hKs i]
    refine ⟨0, ⟨mem_closedBall_self (hr i).le, by simp⟩, ?_⟩
    rw [← hBp i, (B i).left_inv (hp i)]
  · intro x hx
    by_cases he : x ∈ ({p 0, p 1} : Set V3)
    · apply Or.inl
      rcases he with rfl | he
      · exact mem_iUnion.mpr ⟨0, hpV 0⟩
      · have he' : x = p 1 := he
        subst x
        exact mem_iUnion.mpr ⟨1, hpV 1⟩
    · exact Or.inr (aHg ⟨hx, he⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem bUK
    {E X : Type*} [Qd E] [Qd X]
    {R S : Set X} {T : Set E} (H : R ≃ₜ T) (F : X → E) (g : E → R)
    (hHF : ∀ x : R, (H x : E) = F x)
    (hg : ∀ z : T, (g z : X) = (H.symm z : X)) (hSR : S ⊆ R)
    (z : T) : (g z : X) ∈ S ↔ (z : E) ∈ F '' S := by
  have hFg : F (g z) = (z : E) := by
    rw [hg z, ← hHF (H.symm z), H.apply_symm_apply]
  constructor
  · intro hz
    exact ⟨g z, hz, hFg⟩
  · rintro ⟨x, hx, hFx⟩
    have hHx : H ⟨x, hSR hx⟩ = z :=
      Subtype.ext ((hHF ⟨x, hSR hx⟩).trans hFx)
    have hvalue : (g z : X) = x := by
      rw [hg z, ← hHx, H.symm_apply_apply]
    exact hvalue.symm ▸ hx
end PoincareMT.aY
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem fux
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K) {p : E}
    (hp : p ∈ K.vertices) : p ∈ A.space ↔ p ∈ A.vertices := by
  classical
  constructor
  · intro hpA
    obtain ⟨s, hs, hps⟩ := mem_space_iff.mp hpA
    have bHA : p ∈ intrinsicInterior ℝ
        (convexHull ℝ (({p} : Finset E) : Set E)) := by
      simp [intrinsicInterior_singleton]
    have hsub : ({p} : Finset E) ⊆ s :=
      K.aIr hp (hAK hs) bHA hps
    exact A.down_closed hs hsub (Finset.singleton_nonempty p)
  · exact fun hpA => A.vertices_subset_space hpA
theorem gRA
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsA : s ∉ A.faces) :
    ∃ p ∈ s, p ∉ A.space := by
  classical
  by_contra h
  push Not at h
  apply hsA (kL s hs ?_)
  intro p hp
  have hpK : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
  exact (fux hAK hpK).mp (h p hp)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem kdy
    (K : SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hst : s ⊆ t)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (kF : K.space ⊆ {x | 0 ≤ ell x})
    (hzero : ∀ x ∈ convexHull ℝ (s : Set E), ell x = 0) :
    (K.aaQ s).vertices.ncard = 1 := by
  classical
  obtain ⟨x, hxs⟩ := (intrinsicInterior_nonempty
    (convex_convexHull ℝ (s : Set E))).mpr
      (show (s : Set E).Nonempty from K.nonempty_of_mem_faces hs).convexHull
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hunique (u : Finset E) (hu : u ∈ K.faces)
      (hucard : u.card = Module.finrank ℝ E + 1) (hsu : s ⊆ u) : u = t := by
    by_contra hut
    have aga := K.fte
      hscard ht hu htcard hucard hst hsu (Ne.symm hut) hxs
    have clC : x ∈ interior ((ell : E → ℝ) ⁻¹' Ici 0) :=
      interior_mono kF aga
    have hxpos := hopen.interior_preimage_subset_preimage_interior clC
    have amE := hzero x (intrinsicInterior_subset hxs)
    simp only [mem_preimage, interior_Ici, mem_Ioi, amE, lt_self_iff_false] at hxpos
  rw [K.a7d]
  apply ncard_eq_one.mpr
  refine ⟨t, ?_⟩
  ext u
  constructor
  · rintro ⟨hu, hucard, hsu⟩
    exact mem_singleton_iff.mpr (hunique u hu (by omega) hsu)
  · intro hu
    rcases mem_singleton_iff.mp hu with rfl
    exact ⟨ht, by omega, hst⟩
end Geometry.SimplicialComplex
end
section
open Set unitInterval Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private theorem aaxP
    (P P₀ : SimplicialComplex ℝ E) (hP : P.faces.Finite)
    {Z : Set E}
    (iJ : ∀ x : P.space, (x : E) ∈ Z →
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ 𝓝 x) :
    Z ⊆ (closure (P.space \ P₀.space))ᶜ := by
  intro x hxZ an3
  have hxP : x ∈ P.space :=
    (closure_minimal sdiff_subset (P.adC hP).isClosed) an3
  obtain ⟨N, hNP₀, hN, hxN⟩ := mem_nhds_iff.mp (iJ ⟨x, hxP⟩ hxZ)
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp hN
  have hxU : x ∈ U := (Set.ext_iff.mp hUN ⟨x, hxP⟩).mpr hxN
  obtain ⟨y, hyU, hyP, ftc⟩ := mem_closure_iff.mp an3 U hU hxU
  exact ftc (hNP₀ ((Set.ext_iff.mp hUN ⟨y, hyP⟩).mp hyU))
theorem aaxR
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    {Z : Set E} (hZ : IsClosed Z)
    (iJ : ∀ x : P.space, (x : E) ∈ Z →
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ 𝓝 x) :
    ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ Q.space ⊆ J.space ∧
      P₀.space ⊆ Q.space ∧ frontier J.space ⊆ Q.space ∧
      P.space ∩ Q.space ⊆ P₀.space ∧
      ∃ U : Set E, IsOpen U ∧ Z ⊆ U ∧ U ∩ J.space ⊆ Q.space := by
  have kO := aaxP P P₀ hP iJ
  obtain ⟨B, hB, dWg, de3⟩ := a3s
    ((J.adC hJ).inter_right hZ)
    (isClosed_closure.isOpen_compl) (fun _ hx => kO hx.2)
  obtain ⟨N, hN, hNs⟩ := B.a2f J hB hJ
  obtain ⟨F, hF, hFs⟩ := J.fsM hJ hcv
  obtain ⟨D, hD, hDs⟩ := P₀.a8k N hP₀ hN
  obtain ⟨Q, hQ, hQs⟩ := D.a8k F hD hF
  have b0x : Q.space = (P₀.space ∪ (B.space ∩ J.space)) ∪ frontier J.space := by
    rw [hQs, hDs, hNs, hFs]
  refine ⟨Q, hQ, ?_, ?_, ?_, ?_, interior B.space ∪ J.spaceᶜ,
    isOpen_interior.union (J.adC hJ).isClosed.isOpen_compl, ?_, ?_⟩
  · rw [b0x]
    exact union_subset (union_subset (aGq.trans hPJ) inter_subset_right)
      (J.adC hJ).isClosed.frontier_subset
  · rw [b0x]
    exact subset_union_left.trans subset_union_left
  · rw [b0x]
    exact subset_union_right
  · rintro x ⟨hxP, hxQ⟩
    rw [b0x] at hxQ
    rcases hxQ with (gRG | hxB) | hxf
    · exact gRG
    · by_contra gRG
      exact de3 hxB.1 (subset_closure ⟨hxP, gRG⟩)
    · exact cW ⟨hxP, hxf⟩
  · intro x hxZ
    by_cases hxJ : x ∈ J.space
    · exact Or.inl (dWg ⟨hxJ, hxZ⟩)
    · exact Or.inr hxJ
  · rintro x ⟨hxU, hxJ⟩
    rw [b0x]
    rcases hxU with hxB | mG3
    · exact Or.inl (Or.inr ⟨interior_subset hxB, hxJ⟩)
    · exact False.elim (mG3 hxJ)
theorem aaop
    {ι : Type*} [Finite ι]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    {Z : Set E} (hZ : IsClosed Z)
    (iJ : ∀ x : P.space, (x : E) ∈ Z →
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ 𝓝 x)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    (A : E →ᵃ[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R K K₀ : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      ∃ H : aCl J.space P₀.space ε,
        R.n9 (H.map 1) ∧
        (∃ A : SimplicialComplex ℝ E,
          A.faces.Finite ∧ A.space = H.map 1 '' P.space) ∧
        (∀ τ, EqOn (H.map τ) id Z) ∧
        (∃ U : Set E, IsOpen U ∧ Z ⊆ U ∧ ∀ τ, EqOn (H.map τ) id U) ∧
        (∀ τ v, v ∈ R.vertices →
          (A v < 0 → A (H.map τ v) < 0) ∧ (0 < A v → 0 < A (H.map τ v))) ∧
        ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
          affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
              (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨B, hB, hBJ, hP₀B, a6D, hPB, U, hU, hZU, hUJ⟩ :=
    J.aaxR P P₀ hJ hP hP₀
      hcv aGq hPJ cW hZ iJ
  let M : Option Bool → SimplicialComplex ℝ E
    | none => B
    | some false => P₀
    | some true => P
  have hM : ∀ i, (M i).faces.Finite := by
    intro i
    cases i with
    | none => exact hB
    | some b => cases b <;> assumption
  have hMJ : ∀ i, (M i).space ⊆ J.space := by
    intro i
    cases i with
    | none => exact hBJ
    | some b =>
      cases b
      · exact aGq.trans hPJ
      · exact hPJ
  obtain ⟨R, T, hR, hRJ, hT⟩ :=
    J.b27 hJ M hM hMJ
  let K := T (some true)
  let K₀ := T (some false)
  let Q := T none
  have hK : K ≤ R := (hT (some true)).1
  have hK₀ : K₀ ≤ R := (hT (some false)).1
  have hQ : Q ≤ R := (hT none).1
  have hKs : K.space = P.space := (hT (some true)).2.1
  have aw5 : K₀.space = P₀.space := (hT (some false)).2.1
  have hQs : Q.space = B.space := (hT none).2.1
  have brl : K₀ ≤ K := by
    intro s hs
    apply (hT (some true)).2.2 s (hK₀ hs)
    intro v hv
    apply f6E hK
    · exact R.down_closed (hK₀ hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · rw [hKs]
      exact aGq (aw5 ▸ K₀.subset_space hs hv)
  have kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces :=
    fun s hs => (hT (some false)).2.2 s (hK hs)
  have hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices := by
    intro v hv hv₀ hvQ
    apply hv₀
    apply f6E hK₀ (hK hv)
    rw [aw5]
    exact hPB ⟨hKs ▸ K.vertices_subset_space hv, hQs ▸ Q.vertices_subset_space hvQ⟩
  have hRs : R.space = J.space := hRJ.aaN
  have dH4 : Convex ℝ R.space := hRs.symm ▸ hcv
  have e0Z : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact a6D
  have e00 : K₀.space ⊆ Q.space := by
    rw [aw5, hQs]
    exact hP₀B
  obtain ⟨δ, hδ, hsign⟩ :=
    (R.asy hR).aao7
      A.continuous_of_finiteDimensional
  obtain ⟨H, a18, bYJ, bUM⟩ :=
    mG4 R Q K K₀ hR dH4 hQ e0Z hK
      kL e00 hfree L hL (lt_min hε hδ)
  let F : aCl J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      a4Q := fun τ x hx => bYJ τ x (aw5.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      bno := by
        rw [← hRs]
        exact H.bno
      small := fun τ x => (H.small τ x).trans_le (min_le_left _ _) }
  have hFU : ∀ τ, EqOn (F.map τ) id U := by
    intro τ x hxU
    by_cases hxJ : x ∈ J.space
    · exact H.a4Q τ x (hQs.symm ▸ hUJ ⟨hxU, hxJ⟩)
    · exact F.outside τ x (fun hx => hxJ (interior_subset hx))
  refine ⟨R, K, K₀, hR, hRJ, hK, hKs, brl, aw5, kL,
    F, a18, ?_, fun τ => (hFU τ).mono hZU, ⟨U, hU, hZU, hFU⟩, ?_, bUM⟩
  · have brP : K.n9 (H.map 1) := fun s hs => a18 s (hK hs)
    have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
    refine ⟨brP.afc hinj, brP.apx hinj (hR.subset hK), ?_⟩
    rw [brP.akX hinj, hKs]
  · intro τ v hv
    exact hsign v hv (H.map τ v) ((H.small τ v).trans_le (min_le_right _ _))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
theorem qOe
    (K T : SimplicialComplex ℝ E) (hTK : T ≤ K) (p : E)
    (ab8 : K.jZ p ≤ T) : T.jZ p = K.jZ p := by
  ext s
  constructor
  · exact fun hs => ⟨hTK hs.1, hTK hs.2⟩
  · intro hs
    refine ⟨ab8 hs, ab8 ⟨hs.2, ?_⟩⟩
    simpa only [Finset.insert_idem] using hs.2
theorem qOf
    (K T : SimplicialComplex ℝ E) (hTK : T ≤ K) (p : E)
    (ab8 : K.jZ p ≤ T) : T.link p = K.link p := by
  ext s
  constructor
  · exact fun hs => ⟨hTK hs.1, hs.2.1, hTK hs.2.2⟩
  · intro hs
    refine ⟨ab8 ⟨hs.1, hs.2.2⟩, hs.2.1, ab8 ⟨hs.2.2, ?_⟩⟩
    simpa only [Finset.insert_idem] using hs.2.2
theorem f6a
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ P.vertices) → s ∈ P.faces)
    {p : E} (hp : p ∈ P.vertices) :
    (P.jZ p).space = (K.jZ p).space ∩ P.space := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨zV (K := P.jZ p) (L := K.jZ p)
      (fun _ hs => ⟨hPK hs.1, hPK hs.2⟩) hx,
      zV (K := P.jZ p) (L := P) (fun _ hs => hs.1) hx⟩
  · rintro x ⟨ciO, hxP⟩
    have hxK : x ∈ K.space := zV hPK hxP
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
    have hsP := K.bNj P hPK hs hxs hxP
    have bb5 := K.bNj (K.jZ p)
      (fun _ ht => ht.1) hs hxs ciO
    have hins : insert p s ∈ P.faces := kL _ bb5.2 (by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hp
      · exact P.down_closed hsP (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v))
    exact (P.jZ p).convexHull_subset_space ⟨hsP, hins⟩
      (intrinsicInterior_subset hxs)
theorem aarR
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ P.vertices) → s ∈ P.faces)
    {p : E} (hp : p ∈ P.vertices) :
    (P.link p).space = (K.link p).space ∩ P.space := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨zV (K := P.link p) (L := K.link p)
      (fun _ hs => ⟨hPK hs.1, hs.2.1, hPK hs.2.2⟩) hx,
      zV (K := P.link p) (L := P) (fun _ hs => hs.1) hx⟩
  · rintro x ⟨dtq, hxP⟩
    have hxK : x ∈ K.space := zV hPK hxP
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
    have hsP := K.bNj P hPK hs hxs hxP
    have qP2 := K.bNj (K.link p)
      (fun _ ht => ht.1) hs hxs dtq
    have hins : insert p s ∈ P.faces := kL _ qP2.2.2 (by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hp
      · exact P.down_closed hsP (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v))
    exact (P.link p).convexHull_subset_space ⟨hsP, qP2.2.1, hins⟩
      (intrinsicInterior_subset hxs)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem gQ8
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {d q : Set E} (hd : c8 (Fin 2 → ℝ) d q)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ q)
    (hopen : IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q))) :
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
  classical
  obtain ⟨R, D, A, g, hR, hRK, hDR, hDs, hAR, hAs, hgR, hgi, hgint⟩ :=
    K.aaxs hK hd hdK hs
  obtain ⟨x, hxs, hxnot, hxd⟩ :=
    K.aaxF R hR hs hs2 hp hopen hpd
  have hxA : x ∈ A.space := hAs.symm.subset (intrinsicInterior_subset hxs)
  obtain ⟨r, hrA, hxr⟩ := A.aYl
    (hR.subset hAR) hxA
  have hr : r ∈ R.faces := hAR hrA
  have aQe : convexHull ℝ (r : Set E) ⊆ convexHull ℝ (s : Set E) :=
    (A.convexHull_subset_space hrA).trans hAs.subset
  have bxh : r.card ≤ 2 := by
    have h := (R.indep hr).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (r : Set E)).trans
        (aQe.trans (convexHull_subset_affineSpan (s := (s : Set E)))))
    omega
  have hrpos : 0 < r.card := Finset.card_pos.mpr (R.nonempty_of_mem_faces hr)
  have enj : r.card ≠ 1 := by
    intro hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    have hxv : x = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hxr
    exact hxnot (hxv.symm ▸ (show v ∈ R.vertices from hr))
  have hr2 : r.card = 2 := by omega
  have hxR : x ∈ R.space := R.convexHull_subset_space hr (intrinsicInterior_subset hxr)
  have aaxG : IsOpen ((Subtype.val : R.space → E) ⁻¹' (d \ q)) :=
    hopen.preimage (Homeomorph.setCongr hRK.aaN).continuous
  have iJ : (Subtype.val ⁻¹' D.space : Set R.space) ∈ 𝓝 (⟨x, hxR⟩ : R.space) :=
    Filter.mem_of_superset (aaxG.mem_nhds hxd)
      (fun y hy => hDs.symm.subset hy.1)
  have aEF (t : Finset E) (ht : t ∈ R.faces) (hrt : r ⊆ t) : t ∈ D.faces :=
    R.aaxD D hDR hr ⟨x, hxR⟩ hxr iJ ht hrt
  have hrD : r ∈ D.faces := aEF r hr Finset.Subset.rfl
  have hgD : D.n9 g := fun t ht => hgR t (hDR ht)
  let N := hgD.afc hgi
  have hN : N.faces.Finite := hgD.apx hgi (hR.subset hDR)
  have hrN : r.image g ∈ N.faces :=
    (hgD.aNm hgi (D.subset_space hrD)).mpr hrD
  have hcard : (r.image g).card = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Finset.card_image_iff.mpr (hgi.mono (D.subset_space hrD)), hr2]
    simp
  have hgxr : g x ∈ convexHull ℝ (r.image g : Set (Fin 2 → ℝ)) := by
    rw [Finset.coe_image, ← hgD.image_convexHull hrD]
    exact mem_image_of_mem g (intrinsicInterior_subset hxr)
  have aaxI : g x ∈ interior N.space := by
    rw [hgD.akX hgi]
    exact hgint x hxd
  have hcount := N.coY
    hN hrN hcard ⟨g x, hgxr, aaxI⟩
  rw [hgD.bYK hgi hrD,
    D.a7d, hr2] at hcount
  have aKF : {t : Finset E | t ∈ R.faces ∧ t.card = 3 ∧ r ⊆ t} =
      {t : Finset E | t ∈ D.faces ∧ t.card = 3 ∧ r ⊆ t} := by
    ext t
    exact ⟨fun ht => ⟨aEF t ht.1 ht.2.2, ht.2⟩,
      fun ht => ⟨hDR ht.1, ht.2⟩⟩
  rw [hRK.aaxJ hR hbound hs hs2 hr hr2
    hxs hxr, aKF]
  exact hcount
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaux {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Icc (-ε) ε ≃ₜ Icc (-ε) ε,
      H.f8 ∧
      (∀ t : Icc (-ε) ε, (H t : ℝ) =
        if (t : ℝ) ≤ 0 then (3 * (t : ℝ) + ε) / 2 else ((t : ℝ) + ε) / 2) ∧
      (H ⟨-ε,by constructor <;> linarith⟩ : ℝ) = -ε ∧
      (H ⟨ε,by constructor <;> linarith⟩ : ℝ) = ε ∧
      (H ⟨0,by constructor <;> linarith⟩ : ℝ) = ε / 2 ∧
      ∀ t : Icc (-ε) ε, (H t : ℝ) ≤ ε / 2 ↔ (t : ℝ) ≤ 0 := by
  classical
  let φ : ℝ → ℝ := fun t => if t ≤ 0 then (3*t+ε)/2 else (t+ε)/2
  let ψ : ℝ → ℝ := fun t => if t ≤ ε/2 then (2*t-ε)/3 else 2*t-ε
  let A : ℝ →ᴬ[ℝ] ℝ :=
    (3/2 : ℝ) • (ContinuousAffineMap.id ℝ ℝ) + ContinuousAffineMap.const ℝ ℝ (ε/2)
  let B : ℝ →ᴬ[ℝ] ℝ :=
    (1/2 : ℝ) • (ContinuousAffineMap.id ℝ ℝ) + ContinuousAffineMap.const ℝ ℝ (ε/2)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
    aa2 (show -ε < 0 by linarith)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := aa2 hε
  have hA : fF φ (Icc (-ε) 0) := by
    have ha : fF A (Icc (-ε) 0) :=
      ⟨K,hK,hKs,K.wY A⟩
    exact ha.congr (fun t ht => by dsimp [A,φ]; rw [if_pos ht.2]; ring)
  have hB : fF φ (Icc 0 ε) := by
    have hb : fF B (Icc 0 ε) :=
      ⟨L,hL,hLs,L.wY B⟩
    apply hb.congr
    intro t ht
    dsimp [B,φ]
    split_ifs with ht0
    · have : t = 0 := le_antisymm ht0 ht.1
      subst t
      ring
    · ring
  have hcover : Icc (-ε) 0 ∪ Icc 0 ε = Icc (-ε) ε := by
    ext t
    simp only [mem_union,mem_Icc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith [h.1,h.2]
    · intro ht
      rcases le_total t 0 with h | h
      · exact Or.inl ⟨ht.1,h⟩
      · exact Or.inr ⟨h,ht.2⟩
  have hφ : fF φ (Icc (-ε) ε) :=
    hcover ▸ bJZ hA hB
  have aauy : MapsTo φ (Icc (-ε) ε) (Icc (-ε) ε) := by
    intro t ht
    dsimp [φ]
    split_ifs with ht0 <;> constructor <;> linarith [ht.1,ht.2]
  have aauz : MapsTo ψ (Icc (-ε) ε) (Icc (-ε) ε) := by
    intro t ht
    dsimp [ψ]
    split_ifs with ht0 <;> constructor <;> linarith [ht.1,ht.2]
  have hleft (t : ℝ) : ψ (φ t) = t := by
    by_cases ht : t ≤ 0
    · have hval : φ t = (3*t+ε)/2 := if_pos ht
      have cQ : φ t ≤ ε/2 := by rw [hval]; linarith
      change (if φ t ≤ ε/2 then (2*φ t-ε)/3 else 2*φ t-ε) = t
      rw [if_pos cQ,hval]
      ring
    · have hval : φ t = (t+ε)/2 := if_neg ht
      have abo : ¬φ t ≤ ε/2 := by rw [hval]; linarith
      change (if φ t ≤ ε/2 then (2*φ t-ε)/3 else 2*φ t-ε) = t
      rw [if_neg abo,hval]
      ring
  have hright (t : ℝ) : φ (ψ t) = t := by
    by_cases ht : t ≤ ε/2
    · have hval : ψ t = (2*t-ε)/3 := if_pos ht
      have cQ : ψ t ≤ 0 := by rw [hval]; linarith
      change (if ψ t ≤ 0 then (3*ψ t+ε)/2 else (ψ t+ε)/2) = t
      rw [if_pos cQ,hval]
      ring
    · have hval : ψ t = 2*t-ε := if_neg ht
      have abo : ¬ψ t ≤ 0 := by rw [hval]; linarith
      change (if ψ t ≤ 0 then (3*ψ t+ε)/2 else (ψ t+ε)/2) = t
      rw [if_neg abo,hval]
      ring
  have eJN : InjOn φ (Icc (-ε) ε) := by
    intro x _ y _ hxy
    simpa only [hleft] using congrArg ψ hxy
  obtain ⟨H,hH,anh⟩ := hφ.akI eJN
  have himage : φ '' Icc (-ε) ε = Icc (-ε) ε := by
    apply Subset.antisymm (image_subset_iff.mpr aauy)
    intro t ht
    exact ⟨ψ t,aauz ht,hright t⟩
  let H' := H.trans (Homeomorph.setCongr himage)
  have hH' : H'.f8 := hH.setCongr rfl himage
  have hv (t : Icc (-ε) ε) : (H' t : ℝ) = φ t := anh t
  refine ⟨H',hH',hv,?_,?_,?_,?_⟩
  · rw [hv]
    dsimp [φ]
    rw [if_pos (by linarith)]
    ring
  · rw [hv]
    dsimp [φ]
    rw [if_neg (not_le.mpr hε)]
    ring
  · rw [hv]
    simp [φ]
  · intro t
    rw [hv]
    dsimp [φ]
    split_ifs with ht <;> constructor <;> intro h <;> linarith
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E F ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] [Finite ι]
theorem reA
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (L : ι → E →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hleft : Function.LeftInverse r a) (ha0 : a 0 = 0) :
    c8 F (C ∩ range a) (frontier C ∩ range a) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hright : LeftInvOn a r (range a) := by
    rintro x ⟨y, rfl⟩
    rw [hleft y]
  have hrange : range a = {x | a (r x) = x} := by
    ext x
    exact ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
  have hclosed : IsClosed (range a) := by
    rw [hrange]
    exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
  have himage : r '' (C ∩ range a) = a ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ C
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, mem_range_self y⟩, hleft y⟩
  have hCp : Qe (a ⁻¹' C) := himage ▸ (hC.inter_right hclosed).image r.continuous
  have gW6 : Convex ℝ (a ⁻¹' C) := hcv.affine_preimage a.toAffineMap
  have hz : (0 : F) ∈ interior (a ⁻¹' C) := by
    apply preimage_interior_subset_interior_preimage a.continuous
    change a 0 ∈ interior C
    rwa [ha0]
  let forms : Finset (F →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ F 1)
  have cmr : a ⁻¹' C = {x | ∀ A ∈ forms, A x ≤ 0} := by
    ext x
    simp only [mem_preimage, hrep, mem_ofPred_eq, forms, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, AffineMap.const_apply,
      LinearMap.coe_toAffineMap, sub_nonpos]
    rfl
  obtain ⟨K, hK, hKs⟩ := hCp.b3f forms cmr
  have hball := dtb hCp gW6 ⟨0, hz⟩ K hK hKs
  have h := hball.affine_image a hleft.injective.injOn
  rwa [a.gRQ hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩,
    image_preimage_eq_inter_range, image_preimage_eq_inter_range] at h
end Geometry
end
section
open Set
namespace aH4
noncomputable def move (r s t : ℝ) : ℝ := t - s * displacement r t
theorem etT (r t : ℝ) : move r 0 t = t := by
  simp only [move, zero_mul, sub_zero]
theorem nbE (r t : ℝ) : move r 1 t = height r t := by
  simp only [move, one_mul, displacement]
  ring
theorem acap (r s t : ℝ) :
    move r s t + s * displacement r t = t := by
  simp only [move, sub_add_cancel]
theorem acai {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (-r) r) (s : ℝ) :
    move r s t = (1 - s) * t := by
  rw [move, displacement, gdF hr ht]
  ring
theorem rtU {r t : ℝ} (hr : 0 ≤ r) (ht : 2 * r ≤ |t|) (s : ℝ) :
    move r s t = t := by
  rw [move, nbF hr ht, mul_zero, sub_zero]
theorem kqs {r s t : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 ≤ move r s t ∧ move r s t ≤ t ∧
      0 ≤ s * displacement r t ∧ s * displacement r t ≤ r := by
  obtain ⟨hh, _, hv, hvr⟩ := acan hr ht
  have hvt : displacement r t ≤ t := by
    dsimp only [displacement]
    linarith
  have hsv0 := mul_nonneg hs.1 hv
  have hsv := mul_le_mul_of_nonneg_right hs.2 hv
  dsimp only [move]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem kqt {r s t : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ 0) :
    move r s t ≤ 0 ∧ t ≤ move r s t ∧
      -r ≤ s * displacement r t ∧ s * displacement r t ≤ 0 := by
  obtain ⟨hh, _, hrv, hv⟩ := acao hr ht
  have htv : t ≤ displacement r t := by
    dsimp only [displacement]
    linarith
  have hsv0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hv
  have hsv := mul_le_mul_of_nonpos_right hs.2 hv
  dsimp only [move]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem rtY {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : |move r s t| ≤ |t| := by
  by_cases ht : 0 ≤ t
  · obtain ⟨hh, hht, _⟩ := kqs hr hs ht
    rwa [abs_of_nonneg hh, abs_of_nonneg ht]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    obtain ⟨hh, hth, _⟩ := kqt hr hs ht'
    rw [abs_of_nonpos hh, abs_of_nonpos ht']
    linarith
theorem rtR {r s : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : |s * displacement r t| ≤ r := by
  by_cases ht : 0 ≤ t
  · obtain ⟨_, _, hv, hvr⟩ := kqs hr hs ht
    rwa [abs_of_nonneg hv]
  · obtain ⟨_, _, hrv, hv⟩ := kqt hr hs (le_of_not_ge ht)
    rw [abs_of_nonpos hv]
    linarith
theorem gYr {r s t delta : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-delta) delta) :
    move r s t ∈ Icc (-delta) delta := by
  exact abs_le.mp ((rtY hr hs t).trans (abs_le.mpr ht))
theorem rtZ {r : ℝ} (hr : 0 ≤ r) (s t : ℝ) :
    (move r s t = 0 ∧ s * displacement r t = 0) ↔ t = 0 := by
  constructor
  · rintro ⟨hm, hv⟩
    have h := acap r s t
    rw [hm, hv, zero_add] at h
    exact h.symm
  · intro ht
    subst t
    have hh : height r 0 = 0 := gdF hr ⟨by linarith, hr⟩
    simp [move, displacement, hh]
theorem kqq (r : ℝ) :
    Qg (fun z : ℝ × ℝ => move r z.1 z.2) :=
  continuous_snd.sub
    (continuous_fst.mul ((rtO r).comp continuous_snd))
end aH4
end
section
open Set Geometry
namespace aH4
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem rtM {t : E → ℝ} {S : Set E}
    (ht : fF t S) (r : ℝ) :
    fF (fun x => clip r (t x)) S := by
  have hconst (a : ℝ) : fF (fun _ : E => a) S :=
    (ht.postcomp (ContinuousAffineMap.const ℝ ℝ a)).congr (fun _ _ => rfl)
  exact (hconst (-r)).max (ht.min (hconst r))
theorem rtN {t : E → ℝ} {S : Set E}
    (ht : fF t S) (r : ℝ) :
    fF (fun x => height r (t x)) S := by
  have hc := rtM ht r
  have hc2 := rtM ht (2 * r)
  have ckE : fF (fun x => 2 * clip r (t x)) S :=
    (hc.postcomp ((2 : ℝ) • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact (ht.sub ckE).add hc2
theorem i0e {t : E → ℝ} {S : Set E}
    (ht : fF t S) (r : ℝ) :
    fF (fun x => displacement r (t x)) S :=
  ht.sub (rtN ht r)
end aH4
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X Y ι κ : Type*} [Qd X] [Qd Y]
  {e : ι → Qc X V3}
  {d : κ → Qc Y V3} {R : Set X} {T : Set Y}
theorem aa8.m8F {h : R ≃ₜ T}
    (hh : aa8 e d ⟨h, h.continuous⟩) :
    aa8 d e ⟨h.symm, h.symm.continuous⟩ := by
  classical
  refine ⟨hh.ciT, hh.bh2, isOpen_univ, ?_⟩
  intro y _
  obtain ⟨i, j, J, V, F, hJ, hV, hxV, _, hVi, hVJ, hJt, hJR, hF, hvalue⟩ :=
    hh.coordinates (h.symm y) (mem_univ _)
  let a : V3 → R := fun z =>
    if hz : (e i).symm z ∈ R then ⟨(e i).symm z, hz⟩ else h.symm y
  have axv (z : V3) (hz : z ∈ J.space) : (a z : X) = (e i).symm z := by
    obtain ⟨x, _, hx⟩ := hJR hz
    have hzR : (e i).symm z ∈ R := hx ▸ x.property
    simp only [a, dif_pos hzR]
  have hai (z : V3) (hz : z ∈ J.space) : (a z : X) ∈ (e i).source := by
    rw [axv z hz]
    exact (e i).map_target (hJt hz)
  have hae (z : V3) (hz : z ∈ J.space) : e i (a z) = z := by
    rw [axv z hz, (e i).right_inv (hJt hz)]
  have aos (z : V3) (hz : z ∈ J.space) :
      (h (a z) : Y) ∈ (d j).source ∧ F z = d j (h (a z)) := by
    have haJ : e i (a z) ∈ J.space := (hae z hz).symm ▸ hz
    have hv := hvalue (a z) (hai z hz) haJ
    change (h (a z) : Y) ∈ (d j).source ∧ F (e i (a z)) = d j (h (a z)) at hv
    rwa [hae z hz] at hv
  have awv : InjOn F J.space := by
    intro z hz w hw heq
    have hhw : (h (a z) : Y) = h (a w) :=
      (d j).injOn (aos z hz).1 (aos w hw).1
        ((aos z hz).2.symm.trans (heq.trans (aos w hw).2))
    have haw : a z = a w := h.injective (Subtype.ext hhw)
    exact (hae z hz).symm.trans
      ((congrArg (fun x : R => e i x) haw).trans (hae w hw))
  obtain ⟨b, hb, atC⟩ := hF.akI awv
  obtain ⟨G, hG, axV⟩ := hb.symm
  have hGF (z : V3) (hz : z ∈ J.space) : G (F z) = z := by
    have hzG := axV (b ⟨z, hz⟩)
    rw [b.symm_apply_apply] at hzG
    simpa only [atC] using hzG.symm
  obtain ⟨K, hK, btX, hGK⟩ := hG
  let W : Set T := h '' V
  have hW : IsOpen W := h.isOpenMap V hV
  have hyW : y ∈ W := ⟨h.symm y, hxV, h.apply_symm_apply y⟩
  have hWV (v : R) (hv : v ∈ V) :
      (h v : Y) ∈ (d j).source ∧ F (e i v) = d j (h v) :=
    hvalue v (hVi hv) (hVJ ⟨v, hv, rfl⟩)
  refine ⟨j, i, K, W, G, hK, hW, hyW, subset_univ _, ?_, ?_, ?_, ?_,
    hGK.afb hK, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hWV v hv).1
  · rintro _ ⟨v, ⟨x, hx, rfl⟩, rfl⟩
    apply btX.symm.subset
    exact ⟨e i x, hVJ ⟨x, hx, rfl⟩, (hWV x hx).2⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := btX.subset hz
    rw [(aos w hw).2]
    exact (d j).map_source (aos w hw).1
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := btX.subset hz
    refine ⟨h (a w), mem_univ _, ?_⟩
    rw [(aos w hw).2, (d j).left_inv (aos w hw).1]
  · intro y' hyj hyK
    obtain ⟨z, hz, hze⟩ := btX.subset hyK
    have hhy : h (a z) = y' :=
      Subtype.ext ((d j).injOn (aos z hz).1 hyj
        ((aos z hz).2.symm.trans hze))
    have hay : a z = h.symm y' := by
      rw [← hhy, h.symm_apply_apply]
    refine ⟨hay ▸ hai z hz, ?_⟩
    change G (d j y') = e i (h.symm y')
    rw [← hze, hGF z hz, ← hay, hae z hz]
theorem aa8.m8G {h : R ≃ₜ T}
    (hh : aa8 e d ⟨h, h.continuous⟩) :
    bbz e d h :=
  ⟨hh, hh.m8F⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y : Type*} [Qd X] [Qd Y]
theorem rww (h : X ≃ₜ Y)
    (e d : Qc Y (Fin 3 → ℝ)) :
    (h.transOpenPartialHomeomorph e).symm.trans (h.transOpenPartialHomeomorph d) =
      e.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro z
    change d (h (h.symm (e.symm z))) = d (e.symm z)
    rw [h.apply_symm_apply]
  · intro z
    change e (h (h.symm (d.symm z))) = e (d.symm z)
    rw [h.apply_symm_apply]
  · ext z
    change (z ∈ e.target ∧ h (h.symm (e.symm z)) ∈ d.source) ↔
      (z ∈ e.target ∧ e.symm z ∈ d.source)
    rw [h.apply_symm_apply]
theorem rwx (h : X ≃ₜ Y)
    (e : Qc Y (Fin 3 → ℝ)) :
    h.symm.transOpenPartialHomeomorph (h.transOpenPartialHomeomorph e) = e := by
  apply OpenPartialHomeomorph.ext
  · intro z
    change e (h (h.symm z)) = e z
    rw [h.apply_symm_apply]
  · intro z
    change h (h.symm (e.symm z)) = e.symm z
    rw [h.apply_symm_apply]
  · ext z
    change h (h.symm z) ∈ e.source ↔ z ∈ e.source
    rw [h.apply_symm_apply]
theorem j3.df5 {α : Type*}
    {e : α → Qc Y (Fin 3 → ℝ)} {R : Set Y}
    (he : j3 e R) (h : X ≃ₜ Y) :
    j3 (fun i => h.transOpenPartialHomeomorph (e i)) (h ⁻¹' R) := by
  refine ⟨fun x => he.cover (h x), ?_, he.closed.preimage h.continuous, ?_⟩
  · intro i j
    rw [rww]
    exact he.compatible i j
  · intro x hx
    have cW : h x ∈ frontier R := by
      simpa only [← h.preimage_frontier, mem_preimage] using hx
    obtain ⟨ell, v, B, hv, hxB, e0g, lV, hBR⟩ := he.halfspace (h x) cW
    refine ⟨ell, v, h.transOpenPartialHomeomorph B, hv, hxB, e0g, ?_, ?_⟩
    · intro i
      rw [rww]
      exact lV i
    · intro y hy
      exact hBR (h y) hy
end PoincareMT.aY
namespace Geometry
variable {E X Y α : Type*} [Qa E] [Qb ℝ E]
  [Qd X] [Qd Y]
theorem e5.rwy
    {e : α → Qc Y (Fin 3 → ℝ)} {f : E → Y} {S : Set E}
    (hf : e5 e f S) (h : X ≃ₜ Y) :
    e5 (fun i => h.transOpenPartialHomeomorph (e i))
      (h.symm ∘ f) S := by
  refine ⟨h.symm.continuous.comp_continuousOn hf.continuousOn, ?_⟩
  intro x
  obtain ⟨i, K, V, hK, hKS, hV, hxV, hVK, hfK, hPL⟩ := hf.coordinates x
  refine ⟨i, K, V, hK, hKS, hV, hxV, hVK, ?_, ?_⟩
  · intro y hy
    change h (h.symm (f y)) ∈ (e i).source
    rw [h.apply_symm_apply]
    exact hfK hy
  · apply hPL.congr
    intro y _
    change e i (f y) = e i (h (h.symm (f y)))
    rw [h.apply_symm_apply]
end Geometry
namespace PoincareMT.aY
open Metric
variable {X Y α : Type*} [Qd X] [Qd Y]
  {e : α → Qc Y (Fin 3 → ℝ)}
theorem oG.nda {S : Set Y}
    (hS : Nonempty (oG e S)) (h : X ≃ₜ Y) :
    Nonempty (oG (fun i => h.transOpenPartialHomeomorph (e i))
      (h ⁻¹' S)) := by
  obtain ⟨s⟩ := hS
  let q : (h ⁻¹' S) ≃ₜ S := h.subtype (fun _ => Iff.rfl)
  refine ⟨{
    parametrization := s.parametrization.trans q.symm
    map := h.symm ∘ s.map
    map_eq := ?_
    afd := s.afd.rwy h }⟩
  intro z
  change h.symm (s.map z) = h.symm (s.parametrization z)
  rw [s.map_eq]
theorem adW.nda {D S : Set Y}
    (hD : Nonempty (adW e D S)) (h : X ≃ₜ Y) :
    Nonempty (adW (fun i => h.transOpenPartialHomeomorph (e i))
      (h ⁻¹' D) (h ⁻¹' S)) := by
  obtain ⟨b⟩ := hD
  let q : (h ⁻¹' D) ≃ₜ D := h.subtype (fun _ => Iff.rfl)
  refine ⟨{
    aoY := preimage_mono b.aoY
    parametrization := b.parametrization.trans q.symm
    map := h.symm ∘ b.map
    map_eq := ?_
    afd := b.afd.rwy h
    aBy := ?_ }⟩
  · intro z
    change h.symm (b.map z) = h.symm (b.parametrization z)
    rw [b.map_eq]
  · intro z
    change h (h.symm (b.parametrization z)) ∈ S ↔ _
    rw [h.apply_symm_apply]
    exact b.aBy z
theorem alo.df5 {R : Set Y}
    (hI : alo e R) (h : X ≃ₜ Y) :
    alo (fun i => h.transOpenPartialHomeomorph (e i)) (h ⁻¹' R) := by
  refine ⟨hI.1.df5 h, ?_⟩
  intro S hS a4l
  have achq : Nonempty (oG e (h.symm ⁻¹' S)) := by
    simpa only [rwx] using
      oG.nda a4l h.symm
  have hS' : h.symm ⁻¹' S ⊆ interior R := by
    intro y hy
    have hz := hS hy
    rw [← h.preimage_interior] at hz
    simpa only [mem_preimage, h.apply_symm_apply] using hz
  obtain ⟨D, hDR, hD⟩ := hI.2 _ hS' achq
  refine ⟨h ⁻¹' D, preimage_mono hDR, ?_⟩
  have hcancel : h ⁻¹' (h.symm ⁻¹' S) = S := by
    ext x
    simp only [mem_preimage, h.symm_apply_apply]
  simpa only [hcancel] using adW.nda hD h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem kp3
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {N B S S' U A : Set X}
    (hN : j3 e N) (hB : IsClosed B) (hU : IsClosed U)
    (cW : frontier N = (N ∩ B) ∪ (S' ∪ U))
    (hdis : Disjoint S' U) (hA : IsClosed A) (hAB : Disjoint A B)
    (nT : ∀ x ∉ A, x ∈ S' ↔ x ∈ S)
    (fq : ∀ x ∈ S ∩ B,
      ∃ (T : Qc X V3) (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
        x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
        (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
        ∀ y ∈ T.source, y ∈ B ↔ psi (T y) = 0) :
    ∀ x ∈ S', ∃ T : Qc X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S' ↔ ell (T y) = 0) ∧ Disjoint T.source B) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S' ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ B ↔ psi (T y) = 0) := by
  intro x hx
  by_cases hxB : x ∈ B
  · have hxA : x ∉ A := fun hxA => disjoint_left.mp hAB hxA hxB
    obtain ⟨T, ell, psi, u, v, hxT, lV, hu, hv, huv, hS, hmark⟩ :=
      fq x ⟨(nT x hxA).mp hx, hxB⟩
    refine ⟨T.restrOpen Aᶜ hA.isOpen_compl, ⟨hxT, hxA⟩,
      fun i => (e i).blG T (lV i) hA.isOpen_compl,
      Or.inr ⟨ell, psi, u, v, hu, hv, huv, ?_, ?_⟩⟩
    · intro y hy
      exact (nT y hy.2).trans (hS y hy.1)
    · exact fun y hy => hmark y hy.1
  · have ag8 : x ∈ frontier N := cW.symm.subset (Or.inr (Or.inl hx))
    obtain ⟨ell, v, T, hv, hxT, _, lV, kF⟩ := hN.halfspace x ag8
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro heq
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [heq, LinearMap.zero_apply] at hval
      exact zero_ne_one hval
    have adH := T.aN7 ell hell kF
    let V := Bᶜ ∩ Uᶜ
    have hV : IsOpen V := hB.isOpen_compl.inter hU.isOpen_compl
    have hxU : x ∉ U := fun hxU => disjoint_left.mp hdis hx hxU
    refine ⟨T.restrOpen V hV, ⟨hxT, hxB, hxU⟩,
      fun i => (e i).blG T (lV i) hV,
      Or.inl ⟨ell, v, hv, ?_, ?_⟩⟩
    · intro y hy
      have afW : y ∈ S' ↔ y ∈ frontier N := by
        rw [cW]
        have hyB : y ∉ B := hy.2.1
        have hyU : y ∉ U := hy.2.2
        simp only [mem_union, mem_inter_iff, hyB, hyU, and_false, false_or, or_false]
      exact afW.trans (adH.apply_mem_iff hy.1).symm
    · exact disjoint_left.mpr (fun y hy hyB => hy.2.1 hyB)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem kpo
    {X : Type*} [Qd X] {A B U : Set X}
    (hU : IsOpen U) (hAB : ∀ y ∈ U, y ∈ A ↔ y ∈ B)
    {x : X} (hx : x ∈ U) : x ∈ frontier A ↔ x ∈ frontier B := by
  have heq : A ∩ U = B ∩ U := by
    ext y
    exact ⟨fun h => ⟨(hAB y h.2).mp h.1, h.2⟩,
      fun h => ⟨(hAB y h.2).mpr h.1, h.2⟩⟩
  have hf : frontier A ∩ U = frontier B ∩ U := by
    rw [← frontier_inter_open_inter hU, heq, frontier_inter_open_inter hU]
  exact ⟨fun h => (hf.subset ⟨h, hx⟩).1, fun h => (hf.symm.subset ⟨h, hx⟩).1⟩
theorem m8P
    {X α : Type*} [Qd X]
    {e : α → Qc X V3} {A B U : Set X}
    (he : j3 e A) (hU : IsOpen U)
    (hAB : ∀ y ∈ U, y ∈ B ↔ y ∈ A)
    {x : X} (hx : x ∈ U) (hxB : x ∈ frontier B) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (G : Qc X V3),
      ell.contLinear v = 1 ∧ x ∈ G.source ∧ ell (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      ∀ y ∈ G.source, y ∈ B ↔ 0 ≤ ell (G y) := by
  have hxA := (kpo hU hAB hx).mp hxB
  obtain ⟨ell, v, T, hv, hxT, hz, hT, kF⟩ := he.halfspace x hxA
  refine ⟨ell, v, T.restrOpen U hU, hv, ⟨hxT, hx⟩, hz, ?_, ?_⟩
  · intro i
    exact (e i).blG T (hT i) hU
  · intro y hy
    exact (hAB y hy.2).trans (kF y hy.1)
theorem rpo
    {X α : Type*} [Qd X]
    {e : α → Qc X V3} {A B N U V : Set X}
    (heA : j3 e A) (heB : j3 e B) (hN : IsClosed N)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : frontier N ⊆ U ∪ V)
    (hNA : ∀ y ∈ U, y ∈ N ↔ y ∈ A)
    (hNB : ∀ y ∈ V, y ∈ N ↔ y ∈ B) : j3 e N := by
  refine ⟨heA.cover, heA.compatible, hN, ?_⟩
  intro x hx
  rcases hcover hx with hxU | hxV
  · exact m8P heA hU hNA hxU hx
  · exact m8P heB hV hNB hxV hx
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X E F ι : Type*} [Qd X]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem ab0c
    (e : ι → Qc X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {c : E → X} {S : Set E} {V : Set X}
    (hc : e5 e c S)
    (hi : Topology.IsEmbedding (fun z : S => c z))
    (hV : IsOpen V) (hVS : V ⊆ c '' S) :
    ∃ q : X → E, Set.LeftInvOn q c S ∧ Qj q V ∧
      MapsTo q V S ∧ (∀ x ∈ V, c (q x) = x) ∧
      (∀ i, k7 (q ∘ (e i).symm)
        ((e i).target ∩ (e i).symm ⁻¹' V)) := by
  classical
  let R := Set.range (fun z : S => c z)
  let q : X → E := fun x => if h : x ∈ R then
    (hi.toHomeomorph.symm ⟨x, h⟩ : E) else 0
  have abR (x : R) : q x = (hi.toHomeomorph.symm x : E) := by
    simp only [q, dif_pos x.property]
    rfl
  have cph : Set.LeftInvOn q c S := by
    intro z hz
    have hm : c z ∈ R := ⟨⟨z, hz⟩, rfl⟩
    rw [show q (c z) = (hi.toHomeomorph.symm ⟨c z, hm⟩ : E) from abR ⟨c z, hm⟩]
    exact congrArg Subtype.val (hi.toHomeomorph.symm_apply_apply ⟨z, hz⟩)
  have hVR : V ⊆ R := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hVS hx
    exact ⟨⟨z, hz⟩, rfl⟩
  have rpQ : Qj q R := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp hi.toHomeomorph.symm.continuous).congr
      (fun x => (abR x).symm)
  have hqS : MapsTo q V S := by
    intro x hx
    rw [abR ⟨x, hVR hx⟩]
    exact (hi.toHomeomorph.symm ⟨x, hVR hx⟩).property
  have hright (x : X) (hx : x ∈ V) : c (q x) = x := by
    obtain ⟨z, hz, rfl⟩ := hVS hx
    rw [cph hz]
  refine ⟨q, cph, rpQ.mono hVR, hqS, hright, ?_⟩
  intro i
  let T := (e i).target ∩ (e i).symm ⁻¹' V
  have hT : IsOpen T :=
    (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV
  apply hc.gRy
    (fun x hx y hy h => congrArg Subtype.val (hi.injective (show
      (fun z : S => c z) ⟨x, hx⟩ = (fun z : S => c z) ⟨y, hy⟩ from h)))
    (e i) (lV i) (g := id)
    (adV (ContinuousAffineMap.id ℝ F) hT)
  · exact (rpQ.mono hVR).comp ((e i).symm.continuousOn.mono inter_subset_left)
      (fun _ hy => hy.2)
  · exact fun _ hy => hqS hy.2
  · exact fun _ hy => hy.1
  · exact fun y hy => hright ((e i).symm y) hy.2
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E F G X ι : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
  [Qd X]
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem e5.restrict_finite
    {e : ι → Qc X F} {f : E → X} {S : Set E}
    (hf : e5 e f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKS : K.space ⊆ S) :
    e5 e f K.space := by
  refine ⟨hf.continuousOn.mono hKS, ?_⟩
  intro x
  obtain ⟨i, J, V, _, hJS, hV, hxV, hVJ, hfJ, aae⟩ :=
    hf.coordinates ⟨x, hKS x.property⟩
  let q : K.space → S := fun y => ⟨y, hKS y.property⟩
  have hq : Qg q := continuous_subtype_val.subtype_mk _
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNV⟩ :=
    K.a7f hK x (hV.preimage hq) hxV
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hVJ ⟨q ⟨y, hNK hy⟩,
      hNV (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy), rfl⟩
  exact ⟨i, N, W, hN, hNK, hW, hxW, hWN,
    fun y hy => hfJ (hNJ hy), aae.restrict N hN hNJ⟩
theorem e5.a4T
    {e : ι → Qc X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {f : E → X} {S : Set E} (hf : e5 e f S)
    (hinj : InjOn f S) (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    {q : G → E} (hq : Qj q K.space) (hqS : MapsTo q K.space S)
    (hfq : e5 e (f ∘ q) K.space) :
    fF q K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, J, V, _, hJS, hV, nbP, hVJ, hfJ, aae⟩ :=
    hf.coordinates ⟨q x, hqS x.property⟩
  obtain ⟨j, L, W, _, hLK, hW, hxW, hWL, gYw, cpG⟩ := hfq.coordinates x
  let qS : K.space → S := fun y => ⟨q y, hqS y.property⟩
  have nbQ : Qg qS := hq.domRestrict.subtype_mk _
  let O : Set K.space := W ∩ qS ⁻¹' V
  have hO : IsOpen O := hW.inter (hV.preimage nbQ)
  obtain ⟨N, W', hN, hNK, hW', hxW', iV8, hNO⟩ :=
    K.a7f hK x hO ⟨hxW, nbP⟩
  have hNL : N.space ⊆ L.space := by
    intro y hy
    exact hWL ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1, rfl⟩
  have hqJ : MapsTo q N.space J.space := by
    intro y hy
    exact hVJ ⟨qS ⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2, rfl⟩
  have hfi : InjOn ((e i) ∘ f) J.space := by
    intro y hy z hz heq
    exact hinj (hJS hy) (hJS hz) ((e i).injOn (hfJ hy) (hfJ hz) heq)
  obtain ⟨b, hb, atC⟩ := aae.akI hfi
  obtain ⟨r, hr, aDn⟩ := hb.symm
  have cAE (y : E) (hy : y ∈ J.space) : r (e i (f y)) = y := by
    have h := aDn (b ⟨y, hy⟩)
    rw [b.symm_apply_apply] at h
    simpa only [atC, Function.comp_apply] using h.symm
  have gXb (y : G) (hy : y ∈ N.space) :
      (e j).symm (e j (f (q y))) = f (q y) := by
    simpa only [Function.comp_apply] using (e j).left_inv (gYw (hNL hy))
  have apo := ((aTW F _).mp (lV j i)).1
  have nbR := apo.afH
    (cpG.restrict N hN hNL) (by
      intro y hy
      change e j (f (q y)) ∈ (e j).target ∧
        (e j).symm (e j (f (q y))) ∈ (e i).source
      refine ⟨(e j).map_source (gYw (hNL hy)), ?_⟩
      rw [gXb y hy]
      exact hfJ (hqJ hy))
  have adD : fF (fun y => e i (f (q y))) N.space :=
    nbR.congr (by
      intro y hy
      change e i ((e j).symm (e j (f (q y)))) = e i (f (q y))
      rw [gXb y hy])
  have hmap : MapsTo (fun y => e i (f (q y))) N.space (((e i) ∘ f) '' J.space) := by
    intro y hy
    exact ⟨q y, hqJ hy, rfl⟩
  have hqN : fF q N.space :=
    (hr.comp adD hmap).congr (fun y hy => cAE (q y) (hqJ hy))
  obtain ⟨R, hR, hRN, hqR⟩ := hqN
  exact ⟨R, W', hR, hW', hxW', fun y hy => hRN.symm.subset (iV8 hy), hqR⟩
end Geometry
end
section
open Set
namespace PoincareMT.aY
theorem ejM
    {X : Type*} [Qd X] (p : ℝ) [Fact (0 < p)]
    (q : C(X, Qk p)) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (cW : frontier (q ⁻¹' AddCircle.nV p a b) =
      q ⁻¹' {(a : Qk p), (b : Qk p)}) :
    (interior (q ⁻¹' AddCircle.nV p a b))ᶜ =
      q ⁻¹' AddCircle.nV p b (a + p) := by
  have h : frontier (q ⁻¹' AddCircle.nV p a b) =
      q ⁻¹' frontier (AddCircle.nV p a b) := by
    rw [AddCircle.dJZ p ha hab.le hb]
    exact cW
  rw [q.rue h, ← preimage_compl,
    AddCircle.iZz p ha hab hb]
theorem j3.rqQ
    {X ι : Type*} [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    (p : ℝ) [Fact (0 < p)] (q : C(X, Qk p))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (q ⁻¹' AddCircle.nV p b (a + p)))
    (cW : frontier (q ⁻¹' AddCircle.nV p b (a + p)) =
      q ⁻¹' {(a : Qk p), (b : Qk p)}) :
    j3 e (q ⁻¹' AddCircle.nV p a b) ∧
      frontier (q ⁻¹' AddCircle.nV p a b) =
        q ⁻¹' {(a : Qk p), (b : Qk p)} ∧
      (interior (q ⁻¹' AddCircle.nV p a b))ᶜ =
        q ⁻¹' AddCircle.nV p b (a + p) := by
  have htarget : frontier (AddCircle.nV p b (a + p)) =
      {(a : Qk p), (b : Qk p)} := by
    rw [AddCircle.d0i p
      (c := (a + b) / 2) (by linarith) (by linarith) (by linarith),
      AddCircle.coe_add_period]
    exact pair_comm _ _
  have hpre : frontier (q ⁻¹' AddCircle.nV p b (a + p)) =
      q ⁻¹' frontier (AddCircle.nV p b (a + p)) := by
    rw [htarget]
    exact cW
  have ano : (interior (AddCircle.nV p b (a + p)))ᶜ =
      AddCircle.nV p a b := by
    rw [← AddCircle.iZz p ha hab hb,
      interior_compl, compl_compl]
    exact AddCircle.acg9 p (c := 0) ha hab
      (by simpa only [zero_add] using hb)
  have hdomain : (interior (q ⁻¹' AddCircle.nV p b (a + p)))ᶜ =
      q ⁻¹' AddCircle.nV p a b := by
    rw [q.rue hpre, ← preimage_compl, ano]
  obtain ⟨he', arA⟩ := he.compl_interior
  rw [hdomain] at he' arA
  have bjJ := arA.trans cW
  exact ⟨he', bjJ, ejM p q ha hab hb bjJ⟩
end PoincareMT.aY
end
section
open Set Metric Geometry Topology Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem rz1
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite) (Q : Set E)
    (btA : ∀ x ∈ G.space, ∃ u v : E, u ≠ x ∧ v ≠ x ∧
      (x ∈ Q → u = v) ∧
      (x ∉ Q → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v) :
    (∀ a ∈ G.faces, a.card ≤ 2) ∧
    (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard =
      if (v : E) ∈ Q then 1 else 2) ∧
    G.space ∩ Q = Subtype.val '' {v : G.vertices |
      (G.lJ.pZ.neighborSet v).ncard = 1} := by
  classical
  have hlocal (x : G.space) : ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
      ∃ F : Finset (AffineSubspace ℝ E),
        (∀ A ∈ F, Module.finrank ℝ A.direction ≤ 1) ∧
        ∀ z ∈ G.space ∩ U, ∃ A ∈ F, z ∈ A := by
    obtain ⟨u, v, _hu, _hv, _hboundary, _hinter, iJ⟩ := btA x x.property
    obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.mp iJ
    refine ⟨U, hU, hxU, {affineSpan ℝ ({(x : E), u} : Set E),
      affineSpan ℝ ({(x : E), v} : Set E)}, ?_, ?_⟩
    · intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> rw [direction_affineSpan]
      · exact (collinear_pair ℝ (x : E) u).finrank_le_one
      · exact (collinear_pair ℝ (x : E) v).finrank_le_one
    · intro z hz
      rcases (hUsub hz.2).mp hz.1 with hzu | hzv
      · exact ⟨_, Finset.mem_insert_self _ _,
          convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzu)⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzv)⟩
  choose U hU hxU F iTx c14 using hlocal
  obtain ⟨I, hI⟩ := (G.adC hG).elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let cover := I.biUnion F
  have hdim : ∀ A ∈ cover, Module.finrank ℝ A.direction ≤ 1 := by
    intro A hA
    obtain ⟨x, _hx, hAF⟩ := Finset.mem_biUnion.mp hA
    exact iTx x A hAF
  have hcover : ∀ x ∈ G.space, ∃ A ∈ cover, x ∈ A := by
    intro x hx
    obtain ⟨z, hzI, hxU⟩ := mem_iUnion₂.mp (hI hx)
    obtain ⟨A, hA, hxA⟩ := c14 z x ⟨hx, hxU⟩
    exact ⟨A, Finset.mem_biUnion.mpr ⟨z, hzI, hA⟩, hxA⟩
  have hcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
    fun _ ha => G.cLB cover hdim hcover ha
  have f75 (v : G.vertices) : (G.link (v : E)).space =
      (G.aaQ {(v : E)}).vertices := by
    rw [← G.aYo]
    apply subset_antisymm
    · intro z hz
      obtain ⟨a, ha, hza⟩ := SimplicialComplex.mem_space_iff.mp hz
      have hbound := G.gU0 hcard {(v : E)} ha
      have hpos := Finset.card_pos.mpr ((G.aaQ {(v : E)}).nonempty_of_mem_faces ha)
      simp only [Finset.card_singleton] at hbound
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
      have hza' : z = a := by
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hza
      exact hza'.symm ▸ ha
    · exact (G.aaQ {(v : E)}).vertices_subset_space
  have hdegree (v : G.vertices) :
      (G.lJ.pZ.neighborSet v).ncard =
        if (v : E) ∈ Q then 1 else 2 := by
    obtain ⟨u, w, hu, hw, fq, hinter, iJ⟩ :=
      btA v (G.vertices_subset_space v.property)
    let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-(v : E))
    have he0 : e v = 0 := by change -(v : E) + v = 0; exact neg_add_cancel _
    have dAo : e.symm 0 = (v : E) := e.injective (by rw [e.apply_symm_apply, he0])
    let hf := G.wY e.toContinuousAffineMap
    let J := hf.afc e.injective.injOn
    have hJ := hf.apx e.injective.injOn hG
    have hJs : J.space = e '' G.space := hf.akX e.injective.injOn
    have hJv : (0 : E) ∈ J.vertices := by
      rw [hf.aTS e.injective.injOn]
      exact ⟨v, v.property, he0⟩
    have hJl : (J.link 0).space = e '' (G.link (v : E)).space := by
      have h := hf.blI e.injective.injOn v.property
      change (J.link (e v)).space = e '' (G.link (v : E)).space at h
      simpa only [he0] using h
    have hcount : (J.link 0).space.ncard =
        (G.lJ.pZ.neighborSet v).ncard := by
      rw [hJl, ncard_image_of_injective _ e.injective, f75,
        G.cpl]
    have acW (a : E) : e '' segment ℝ (v : E) a = segment ℝ 0 (e a) := by
      have h := image_segment ℝ e.toAffineEquiv.toAffineMap (v : E) a
      change e '' segment ℝ (v : E) a = segment ℝ (e v) (e a) at h
      simpa only [he0] using h
    have hpre (S : Set E) (z : E) : e.symm z ∈ S ↔ z ∈ e '' S := by
      constructor
      · intro hz
        exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      · rintro ⟨a, ha, rfl⟩
        simpa only [e.symm_apply_apply] using ha
    have d6o : ∀ᶠ z in 𝓝 (0 : E),
        z ∈ J.space ∩ {a | (0 : E →ₗ[ℝ] ℝ) a = 0} ↔
          z ∈ segment ℝ 0 (e u) ∪ segment ℝ 0 (e w) := by
      have htend : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (v : E)) := by
        simpa only [dAo] using e.symm.continuous.tendsto 0
      have h := htend.eventually iJ
      filter_upwards [h] with z hz
      simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ]
      rw [hJs, ← acW u, ← acW w, ← image_union, ← hpre, ← hpre]
      exact hz
    have heu : e u ≠ 0 := fun h => hu (e.injective (h.trans he0.symm))
    have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans he0.symm))
    by_cases hvR : (v : E) ∈ Q
    · rw [if_pos hvR, ← hcount]
      have hn := J.iPp hJ hJv
        (0 : E →ₗ[ℝ] ℝ) heu hew d6o
      simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ, fq hvR,
        Set.pair_eq_singleton] at hn
      rw [← J.ciF.ncard_image, hn, ncard_singleton]
    · rw [if_neg hvR, ← hcount]
      have iTy : segment ℝ 0 (e u) ∩ segment ℝ 0 (e w) ⊆ {0} := by
        rw [← acW u, ← acW w, ← image_inter e.injective]
        rintro z ⟨a, ha, rfl⟩
        exact (congrArg e (hinter hvR ha)).trans he0
      simpa only [LinearMap.zero_apply, Set.ofPred_true, inter_univ] using
        J.ftd hJ hJv (0 : E →ₗ[ℝ] ℝ)
          heu hew iTy d6o
  have mZn : G.space ∩ Q ⊆ G.vertices := by
    intro x hx
    by_contra hxv
    obtain ⟨a, ha, hxa⟩ := G.aYl hG hx.1
    have ha2 : a.card = 2 := by
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces ha)
      have hbound := hcard a ha
      by_contra hn
      have hone : a.card = 1 := by omega
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hone
      have hxq : x = q := by
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
          using intrinsicInterior_subset hxa
      exact hxv (hxq.symm ▸ ha)
    have hmax : ∀ b ∈ G.faces, a ⊆ b → b = a := by
      intro b hb hab
      exact (Finset.eq_of_subset_of_card_le hab (by rw [ha2]; exact hcard b hb)).symm
    obtain ⟨U, hU, hxU, hUg⟩ := G.eZ0 hG ha hmax hxa
    obtain ⟨u, v, hu, _hv, fq, _hinter, iJ⟩ := btA x hx.1
    rw [← fq hx.2, union_self] at iJ
    obtain ⟨q, hqa⟩ := G.nonempty_of_mem_faces ha
    have hqx : q ≠ x := fun h => hxv (h ▸ G.ala ha hqa)
    have cEa : x ∈ affineSpan ℝ (a : Set E) :=
      convexHull_subset_affineSpan _ (intrinsicInterior_subset hxa)
    have iVF : q ∈ affineSpan ℝ (a : Set E) := subset_affineSpan ℝ _ hqa
    let A : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x q
    have hA0 : A 0 = x := AffineMap.lineMap_apply_zero _ _
    have hn : {r : ℝ | A r ∈ U ∧ (A r ∈ G.space ↔ A r ∈ segment ℝ x u) ∧
        A (-r) ∈ U ∧ (A (-r) ∈ G.space ↔ A (-r) ∈ segment ℝ x u)} ∈ 𝓝 0 := by
      have b0m : ∀ᶠ z in 𝓝 x, z ∈ U ∧
          (z ∈ G.space ↔ z ∈ segment ℝ x u) := by
        filter_upwards [hU.mem_nhds hxU, iJ] with z hzU hz
        exact ⟨hzU, hz⟩
      have hp : Tendsto A (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa only [hA0] using A.continuous.tendsto 0
      have hm : Tendsto (fun r : ℝ => A (-r)) (𝓝 0) (𝓝 x) := by
        change Tendsto (A ∘ fun r : ℝ => -r) (𝓝 0) (𝓝 x)
        exact hp.comp (by simpa only [neg_zero] using
          (continuous_neg  : Qg (fun r : ℝ => -r)).tendsto 0)
      filter_upwards [hp.eventually b0m, hm.eventually b0m] with r hr hr'
      exact ⟨hr.1, hr.2, hr'.1, hr'.2⟩
    obtain ⟨r, hr, hn⟩ := Set.eBU hn (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at hn
    have b7h := hn.2.1.mp ((hUg _ hn.1).mpr (AffineMap.lineMap_mem r cEa iVF))
    have gV3 := hn.2.2.2.mp ((hUg _ hn.2.2.1).mpr
      (AffineMap.lineMap_mem (-r) cEa iVF))
    obtain ⟨α, β, _hα, hβ, hab, heq⟩ := b7h
    obtain ⟨γ, δ, _hγ, hδ, hgd, heq'⟩ := gV3
    have hp : β • (u - x) = r • (q - x) := by
      change α • x + β • u = AffineMap.lineMap x q r at heq
      rw [AffineMap.lineMap_apply_module'] at heq
      rw [show α = 1 - β by linarith] at heq
      calc
        β • (u - x) = ((1 - β) • x + β • u) - x := by module
        _ = r • (q - x) := by rw [heq]; module
    have hm : δ • (u - x) = (-r) • (q - x) := by
      change γ • x + δ • u = AffineMap.lineMap x q (-r) at heq'
      rw [AffineMap.lineMap_apply_module'] at heq'
      rw [show γ = 1 - δ by linarith] at heq'
      calc
        δ • (u - x) = ((1 - δ) • x + δ • u) - x := by module
        _ = (-r) • (q - x) := by rw [heq']; module
    have hsum : (β + δ) • (u - x) = 0 := by rw [add_smul, hp, hm]; module
    have hcoef := (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hu)
    have hβ0 : β = 0 := by linarith
    exact (smul_ne_zero hr.1.ne' (sub_ne_zero.mpr hqx))
      (by simpa only [hβ0, zero_smul] using hp.symm)
  refine ⟨hcard, hdegree, ?_⟩
  ext x
  constructor
  · intro hx
    let v : G.vertices := ⟨x, mZn hx⟩
    refine ⟨v, ?_, rfl⟩
    change (G.lJ.pZ.neighborSet v).ncard = 1
    rw [hdegree, if_pos hx.2]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨G.vertices_subset_space v.property, ?_⟩
    by_contra hn
    change (G.lJ.pZ.neighborSet v).ncard = 1 at hv
    rw [hdegree, if_neg hn] at hv
    omega
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem krZ
    {X κ : Type*} [Qd X] [Finite κ]
    {G : Set X} (pieces : κ → Set X)
    (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hcover : ⋃ i, pieces i = G) (hconn : ∀ i, IsConnected (pieces i)) :
    Nat.card (ConnectedComponents G) = Nat.card κ := by
  have h := fvD
    pieces hclosed hdis hcover hconn (∅ : Set X)
  simpa only [preimage_empty, image_empty, compl_empty, Set.ncard_univ,
    disjoint_empty, ofPred_true] using h.2
theorem acpW
    {X κ : Type*} [Qd X] [Finite κ]
    {G O : Set X} (pieces : κ → Set X)
    (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hcover : ⋃ i, pieces i = G) (hconn : ∀ i, IsConnected (pieces i))
    (hO : IsOpen O) (cW : Disjoint G (frontier O))
    (a3i : (G ∩ O).Nonempty) :
    Nat.card (ConnectedComponents (G \ O : Set X)) < Nat.card (ConnectedComponents G) := by
  let retained : Set κ := {i | pieces i ⊆ Oᶜ}
  have hsub (i : κ) : pieces i ⊆ G := by
    rw [← hcover]
    exact subset_iUnion pieces i
  have oL (i : κ) : pieces i ⊆ O ∨ pieces i ⊆ Oᶜ := by
    rcases (hconn i).isPreconnected.e0n hO
      (cW.symm.mono_right (hsub i)) with hi | ho
    · exact Or.inl hi
    · exact Or.inr (fun _ hx xQ => ho hx (subset_closure xQ))
  have e1P : ⋃ i : retained, pieces i.val = G \ O := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hsub i.val hi, i.property hi⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      rcases oL i with hin | hout
      · exact (hx.2 (hin hi)).elim
      · exact mem_iUnion.mpr ⟨⟨i, hout⟩, hi⟩
  have neL := krZ
    (fun i : retained => pieces i.val) (fun i => hclosed i.val)
    (fun i j hij => hdis (fun h => hij (Subtype.ext h))) e1P (fun i => hconn i.val)
  rw [neL, krZ
    pieces hclosed hdis hcover hconn]
  have hstrict : retained ⊂ univ := by
    refine ⟨subset_univ _, ?_⟩
    intro h
    obtain ⟨x, hxG, xQ⟩ := a3i
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hxG)
    exact h (mem_univ i) hi xQ
  rw [Nat.card_coe_set_eq]
  simpa only [Set.ncard_univ] using Set.ncard_lt_ncard hstrict (ht := Set.toFinite _)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
theorem acs5 {H : E ≃ₜ E} {r c : ℝ}
    (hval : ∀ p, H p = (p.1, p.2 + c * bnL r p)) :
    (H '' {p : E | p.2 = 0}) \ {p : E | p.2 = 0} ⊆
      {p : E | ‖p.1‖ < r} := by
  intro p hp
  rw [nfk hval] at hp
  change p.2 = c * bnL r (p.1, 0) ∧ p.2 ≠ 0 at hp
  change ‖p.1‖ < r
  by_contra hn
  have hle : r ≤ ‖p.1‖ := le_of_not_gt hn
  have hnorm : ‖(p.1, (0 : ℝ))‖ = ‖p.1‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg p.1)]
  have hz : bnL r (p.1, 0) = 0 := by
    rw [bnL, hnorm, max_eq_left (sub_nonpos.mpr hle)]
  apply hp.2
  rw [hp.1, hz, mul_zero]
end PoincareMT.aY.bh9
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
noncomputable def d0I (r c : ℝ) : E ≃ₜ E where
  toFun p := (p.1, p.2 - c * bnL r (p.1, 0))
  invFun p := (p.1, p.2 + c * bnL r (p.1, 0))
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp
  continuous_toFun := by
    exact continuous_fst.prodMk
      (continuous_snd.sub (continuous_const.mul
        ((nfl r).continuous.comp
          (continuous_fst.prodMk continuous_const))))
  continuous_invFun := by
    exact continuous_fst.prodMk
      (continuous_snd.add (continuous_const.mul
        ((nfl r).continuous.comp
          (continuous_fst.prodMk continuous_const))))
theorem acs7 (r c : ℝ) :
    (d0I r c).toOpenPartialHomeomorph ∈ jz E := by
  apply (amL _).mpr
  intro p _
  obtain ⟨K, hK, hpK, _⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ p))
  have hm := acs9 r K hK
  have apZ := hm.postcomp (c • ContinuousAffineMap.id ℝ ℝ)
  have hf := (K.wY
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).afb hK
  have hs := (K.wY
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).afb hK
  obtain ⟨J, hJ, hJK, hPL⟩ := hf.prod_mk (hs.sub apZ)
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hPL⟩
  rw [hJK]
  exact hpK (mem_singleton p)
theorem nfm {H : E ≃ₜ E} {r c : ℝ}
    (hval : ∀ p, H p = (p.1, p.2 + c * bnL r p)) (p : E) :
    p ∈ H '' {q : E | q.2 = 0} ↔ (d0I r c p).2 = 0 := by
  rw [nfk hval]
  change p.2 = c * bnL r (p.1, 0) ↔ p.2 - c * bnL r (p.1, 0) = 0
  exact sub_eq_zero.symm
end PoincareMT.aY.bh9
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
  {e : ι → Qc X V3} {R : Set X}
theorem j3.achk (he : j3 e R)
    {x : X} (hx : x ∈ frontier R) :
    ∃ (B : Qc X V3) (K : SimplicialComplex ℝ V3) (V : Set X),
      K.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ B.source ∧
      K.space ⊆ B.target ∧ MapsTo B.symm K.space (frontier R) ∧
      (∀ y ∈ V, y ∈ frontier R → B y ∈ K.space) ∧
      e5 e B.symm K.space ∧
      ∀ i, B.symm.trans (e i) ∈ jz V3 := by
  classical
  obtain ⟨ell, v, B, b5D, hxB, _, lV, kF⟩ := he.halfspace x hx
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hzero : ell.contLinear v = 0 := by
      change ell.toAffineMap.linear v = 0
      rw [h]
      rfl
    exact zero_ne_one (hzero.symm.trans b5D)
  have cW := B.aN7 ell hell kF
  have gKI (i : ι) : B.symm.trans (e i) ∈ jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (lV i)
  obtain ⟨P, hP, hxP, hPt⟩ :=
    SimplicialComplex.a3s
      (isCompact_singleton : Qe {B x}) B.open_target
      (singleton_subset_iff.mpr (B.map_source hxB))
  obtain ⟨K, hK, hKP⟩ :=
    P.bKa hP {ell.toAffineMap, -ell.toAffineMap}
  have adH : K.space = P.space ∩ {z | ell z = 0} := by
    rw [hKP]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, AffineMap.coe_neg, Pi.neg_apply]
    change (z ∈ P.space ∧ ell z ≤ 0 ∧ -ell z ≤ 0) ↔
      (z ∈ P.space ∧ ell z = 0)
    rw [neg_nonpos, and_congr_right_iff]
    intro _
    exact le_antisymm_iff.symm
  have hKt : K.space ⊆ B.target := fun z hz => hPt ((adH.subset hz).1)
  have aUt : MapsTo B.symm K.space (frontier R) := by
    intro z hz
    exact (cW.symm_apply_mem_iff (hKt hz)).mpr (adH.subset hz).2
  let V := B.source ∩ B ⁻¹' interior P.space
  have hV : IsOpen V := B.isOpen_inter_preimage isOpen_interior
  have aXD : e5 e B.symm K.space :=
    iOw e he.cover B gKI K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK)
      hKt
  refine ⟨B, K, V, hK, hV, ⟨hxB, hxP (mem_singleton _)⟩,
    inter_subset_left, hKt, aUt, ?_, aXD, gKI⟩
  intro y hy auv
  apply adH.symm.subset
  exact ⟨interior_subset hy.2, (cW.apply_mem_iff hy.1).mpr auv⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdv
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) {a b : V}
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (jG : ∀ x ∈ K.space, x.2 ≤ 0)
    (mJ : ∀ x ∈ K.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ x ∈ K.space,
      (a.1 - x.1 ≤ C * x.2 ∧ x.1 - b.1 ≤ C * x.2) → x = a ∨ x = b := by
  classical
  have hv : K.vertices.Finite := hK.preimage Finset.singleton_injective.injOn
  let ratio (x : V) := (|a.1 - x.1| + |x.1 - b.1|) / (-x.2)
  obtain ⟨R, hR⟩ := (hv.image ratio).bddAbove
  let C₀ := max R 0 + 2
  refine ⟨C₀, by dsimp [C₀]; linarith [le_max_right R 0], ?_⟩
  intro C hC x hx lU
  by_cases amE : x.2 = 0
  · exact mJ x hx amE
  have hxneg : x.2 < 0 := lt_of_le_of_ne (jG x hx) amE
  have agu (y : V) (hy : y ∈ K.vertices) (bTc : y.2 < 0) :
      0 < a.1 - y.1 - (C - 1) * y.2 ∧
        0 < y.1 - b.1 - (C - 1) * y.2 := by
    have hr := hR (mem_image_of_mem ratio hy)
    have hbound : |a.1 - y.1| + |y.1 - b.1| < (C - 1) * (-y.2) := by
      apply (div_lt_iff₀ (by linarith : 0 < -y.2)).mp
      change ratio y < C - 1
      apply hr.trans_lt
      dsimp [C₀] at hC
      linarith [le_max_left R 0]
    constructor <;> nlinarith [neg_abs_le (a.1 - y.1), neg_abs_le (y.1 - b.1),
      abs_nonneg (a.1 - y.1), abs_nonneg (y.1 - b.1)]
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  have b0i : ¬ (a ∈ s ∧ b ∈ s) := by
    rintro ⟨has, hbs⟩
    let m : V := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm : m ∈ convexHull ℝ (s : Set V) :=
      (convex_convexHull ℝ (s : Set V)) (subset_convexHull ℝ _ has)
        (subset_convexHull ℝ _ hbs) (by norm_num) (by norm_num) (by norm_num)
    have hmK : m ∈ K.space := SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hm⟩
    have hmzero : m.2 = 0 := by simp [m, ha, hb]
    rcases mJ m hmK hmzero with hma | hmb
    · have hh := congrArg Prod.fst hma
      change (1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 = a.1 at hh
      linarith
    · have hh := congrArg Prod.fst hmb
      change (1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 = b.1 at hh
      linarith
  by_cases hbs : b ∈ s
  · have has : a ∉ s := fun has => b0i ⟨has, hbs⟩
    let L : V →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
      AffineMap.const ℝ V b.1 - (C - 1) • (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have hL : 0 ≤ L x := convexHull_min (fun y hy => by
      have hyK := K.vertices_subset_space (K.ala hs hy)
      by_cases hyzero : y.2 = 0
      · rcases mJ y hyK hyzero with hya | hyb
        · exact (has (hya ▸ hy)).elim
        · change 0 ≤ y.1 - b.1 - (C - 1) * y.2
          simp [hyb, hb]
      · exact (agu y (K.ala hs hy)
          (lt_of_le_of_ne (jG y hyK) hyzero)).2.le)
      ((convex_Ici (0 : ℝ)).affine_preimage L) hxs
    change 0 ≤ x.1 - b.1 - (C - 1) * x.2 at hL
    nlinarith [lU.2]
  · let L : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V a.1 -
      (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
      (C - 1) • (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have hL : 0 ≤ L x := convexHull_min (fun y hy => by
      have hyK := K.vertices_subset_space (K.ala hs hy)
      by_cases hyzero : y.2 = 0
      · rcases mJ y hyK hyzero with hya | hyb
        · change 0 ≤ a.1 - y.1 - (C - 1) * y.2
          simp [hya, ha]
        · exact (hbs (hyb ▸ hy)).elim
      · exact (agu y (K.ala hs hy)
          (lt_of_le_of_ne (jG y hyK) hyzero)).1.le)
      ((convex_Ici (0 : ℝ)).affine_preimage L) hxs
    change 0 ≤ a.1 - x.1 - (C - 1) * x.2 at hL
    nlinarith [lU.1]
end PoincareMT.aY.dO
end
section
open Set
namespace AffineSubspace
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acbT (P : AffineSubspace ℝ E)
    (hP : Module.finrank ℝ P.direction ≤ 2) (hne : (P : Set E).Nonempty) :
    ∃ f : E →ᴬ[ℝ] (Fin 2 → ℝ), InjOn f P := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P.direction
  obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)
    (M := P.direction) (M' := Fin 2 → ℝ)).mp (by simpa using hP)
  let L := g.comp (P.direction.projectionOnto W hW)
  let f : E →ᵃ[ℝ] (Fin 2 → ℝ) := L.toAffineMap.comp (AffineEquiv.constVAdd ℝ E (-p)).toAffineMap
  refine ⟨⟨f, f.continuous_of_finiteDimensional⟩, ?_⟩
  intro x hx y hy hxy
  have hxP : x - p ∈ P.direction := P.vsub_mem_direction hx hp
  have hyP : y - p ∈ P.direction := P.vsub_mem_direction hy hp
  change g (P.direction.projectionOnto W hW (-p + x)) =
    g (P.direction.projectionOnto W hW (-p + y)) at hxy
  rw [add_comm (-p), ← sub_eq_add_neg, add_comm (-p), ← sub_eq_add_neg,
    Submodule.projectionOnto_apply_of_mem_left hW hxP,
    Submodule.projectionOnto_apply_of_mem_left hW hyP] at hxy
  exact sub_left_injective (congrArg Subtype.val (hg hxy))
end AffineSubspace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f7P
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hc : Convex ℝ K.space) (hne : K.space.Nonempty)
    (P : AffineSubspace ℝ E) (hKP : K.space ⊆ P)
    (hdim : Module.finrank ℝ P.direction ≤ 2) :
    K.aiu = 1 := by
  obtain ⟨f, hf⟩ := P.acbT hdim (hne.mono hKP)
  let q7 := K.wY f
  let hinj := hf.mono hKP
  let J := q7.afc hinj
  let : Nonempty K.space := hne.to_subtype
  let : Ql K.space := hc.contractibleSpace hne
  let : Ql J.space := (q7.gTk hinj hK).symm.contractibleSpace
  rw [← q7.f9E hinj]
  exact J.rf8 (by simp)
    (q7.apx hinj hK)
end Geometry.SimplicialComplex
end
section
open Set Geometry ContinuousLinearMap AbstractSimplicialComplex
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem abTb (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {n : ℕ}
    (e : Fin (n + 3) ≃ (K.aaQ s).vertices)
    (q7 : ∀ t : Finset (Fin (n + 3)),
      t ∈ (bbA n).faces ↔
        t.map e.toEmbedding ∈ (K.aaQ s).lJ.faces) :
    Ql (c5T
      (2 + Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction)
      (K.ags s).space) := by
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ affineSpan ℝ (s : Set E) := mem_affineSpan ℝ hps
  let L := (affineSpan ℝ (s : Set E)).direction
  let f := L.cWN p
  let v := K.koL hK hs hp
  have hw : LinearIndependent ℝ (fun i => f (e i)) :=
    (K.iZq hK hs hp).comp e e.injective
  let w : (bbA n).aKx ↥(Lᗮ) :=
    ⟨fun i => f (e i), (bbA n).m7u hw⟩
  let V := Submodule.span ℝ (range w.val)
  let b : Module.Basis (Fin (n + 3)) ℝ V := Module.Basis.span hw
  let J := V.subtypeL.comp (cWP b)
  have hJ : Function.Injective J :=
    fun x y h => abTv b (Subtype.val_injective h)
  have hnormal : f '' (K.ags s).space =
      V.subtype '' ((bbA n).dva b).cone.space := by
    rw [K.m7v hK hs hp]
    have hcone : w.cone = v.cone := v.abTw w e q7 (fun _ => rfl)
    rw [w.abTx hw, hcone]
  let : Ql (cjp J (f '' (K.ags s).space)) := by
    rw [hnormal]
    exact abTy n V b
  let t : Finset E := {(e 0 : E), (e 1 : E)}
  have rmY : t ∈ (K.aaQ s).faces := by
    have h := (q7 {0, 1}).mp
      (show ({0, 1} : Finset (Fin (n + 3))) ∈ (bbA n).faces from
        ⟨Finset.insert_nonempty _ _, 0, by simp⟩)
    change (({0, 1} : Finset (Fin (n + 3))).map e.toEmbedding).map
      (Function.Embedding.subtype _) ∈ (K.aaQ s).faces at h
    simpa only [Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding] using h
  have ht : s ∪ t ∈ (K.ags s).faces :=
    ⟨rmY.2.2, by simpa only [← Finset.union_assoc, Finset.union_self] using rmY.2.2⟩
  let U := affineSpan ℝ ((s ∪ t : Finset E) : Set E)
  have hsub : affineSpan ℝ (s : Set E) ≤ U :=
    affineSpan_mono ℝ (show (s : Set E) ⊆ ((s ∪ t : Finset E) : Set E) from
      Finset.subset_union_left)
  have aeu : ∀ i ∈ ({0, 1} : Finset (Fin (n + 3))), (f (e i) : E) ∈ U.direction := by
    intro i hi
    apply AffineSubspace.rmZ _ U hsub hp
    apply mem_affineSpan ℝ
    apply Finset.mem_union_right s
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton] at hi
      subst i
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb : ∀ i, (V.subtype (b i) : ↥(Lᗮ)) = f (e i) :=
    fun i => Module.Basis.coe_span_apply hw i
  have hframe : (L.cWO J).range ≤ U.direction := by
    apply L.m7t U.direction J (AffineSubspace.direction_le hsub)
    intro z
    change ((V.subtype (z.re • b 0 + z.im • b 1) : ↥(Lᗮ)) : E) ∈ U.direction
    rw [map_add, map_smul, map_smul, hb, hb]
    exact U.direction.add_mem (U.direction.smul_mem z.re (aeu 0 (by simp)))
      (U.direction.smul_mem z.im (aeu 1 (by simp)))
  have h := K.m7s hK hs hp J hJ ht hframe
  rwa [Complex.finrank_real_complex] at h
end PoincareMT.aY.Smoothing
end
section
open Set Geometry
namespace PoincareMT.aY.afP
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem rii
    (P : E →ᵃ[ℝ] (E × ℝ)) (A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)) (B : E ≃ᵃ[ℝ] E)
    (adH : ∀ x : E, A (P x) = (B x, 0)) (w : E × ℝ) :
    dhI P w * LinearMap.det (A.linear : (E × ℝ) →ₗ[ℝ] (E × ℝ)) =
      LinearMap.det (B.linear : E →ₗ[ℝ] E) * (A w).2 := by
  have yQ (x : E) : A.symm (x, 0) = P (B.symm x) := by
    apply A.injective
    rw [A.apply_symm_apply, adH, B.apply_symm_apply]
  have hnormal := abFS P A.symm B.symm yQ w
  have hsymm : A.symm.symm w = A w := by
    apply A.symm.injective
    rw [A.symm.apply_symm_apply, A.symm_apply_apply]
  have dL1 : dhI P w =
      LinearMap.det (A.linear.symm : (E × ℝ) →ₗ[ℝ] (E × ℝ)) *
        (LinearMap.det (B.linear : E →ₗ[ℝ] E) * (A w).2) := by
    simpa only [AffineEquiv.linear_symm, LinearEquiv.symm_symm, hsymm] using hnormal
  calc
    _ = (LinearMap.det (A.linear.symm : (E × ℝ) →ₗ[ℝ] (E × ℝ)) *
        LinearMap.det (A.linear : (E × ℝ) →ₗ[ℝ] (E × ℝ))) *
        (LinearMap.det (B.linear : E →ₗ[ℝ] E) * (A w).2) := by rw [dL1]; ring
    _ = _ := by rw [A.linear.det_symm_mul_det, one_mul]
end PoincareMT.aY.afP
end
