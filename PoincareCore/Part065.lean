/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PoincareCore.Part055
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
def aFW (r t : Real) : Real := Real.sqrt (r ^ 2 - t)
def a9v (t : Real) (i : Fin 2) (s : Real) : E2 :=
  WithLp.toLp 2 ![s, if i = 0 then Real.sqrt (t + s ^ 2) else -Real.sqrt (t + s ^ 2)]
def b2L (x : E2) : E2 := WithLp.toLp 2 ![x 1, x 0]
def aUW (t : Real) (i : Fin 2) (s : Real) : E2 :=
  b2L (a9v t i s)
def eAl (r t : Real) (i : Fin 2 × Fin 2) : E2 :=
  WithLp.toLp 2 ![if i.2 = 0 then -aFW r t else aFW r t,
    if i.1 = 0 then r else -r]
def f3R (r t : Real) (i : Fin 2 × Fin 2) : E2 :=
  b2L (eAl r t i)
theorem bUy {r t : Real} (htr : t < r ^ 2) : 0 < aFW r t :=
  Real.sqrt_pos.2 (sub_pos.mpr htr)
theorem f3l {r t : Real} (htr : t ≤ r ^ 2) :
    (aFW r t) ^ 2 = r ^ 2 - t := Real.sq_sqrt (sub_nonneg.mpr htr)
theorem gNW {r t : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) :
    aFW r t < r := by
  have hs := f3l htr.le
  have hp := bUy htr
  nlinarith
@[simp] theorem mux (t : Real) (i : Fin 2) (s : Real) :
    a9v t i s 0 = s := rfl
@[simp] theorem muy (t : Real) (i : Fin 2) (s : Real) :
    a9v t i s 1 =
      if i = 0 then Real.sqrt (t + s ^ 2) else -Real.sqrt (t + s ^ 2) := rfl
theorem muz {t : Real} (ht : 0 < t) (i : Fin 2) :
    ContDiff Real ∞ (a9v t i) := by
  apply (contDiff_piLp 2).mpr
  intro j
  fin_cases j
  · exact contDiff_id
  · change ContDiff Real ∞ (fun s : Real =>
      if i = 0 then Real.sqrt (t + s ^ 2) else -Real.sqrt (t + s ^ 2))
    have hroot : ContDiff Real ∞ (fun s : Real => Real.sqrt (t + s ^ 2)) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun s => ne_of_gt (by positivity))
    split_ifs
    · exact hroot
    · exact hroot.neg
theorem muA {t : Real} (ht : 0 < t) (i : Fin 2) (s : Real) :
    -(a9v t i s 0) ^ 2 + (a9v t i s 1) ^ 2 = t := by
  have hs := Real.sq_sqrt (show 0 ≤ t + s ^ 2 by positivity)
  simp only [mux, muy]
  split_ifs <;> nlinarith
theorem gON {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) (s : Real) :
    a9v t i s ∈ agC r ↔
      s ∈ Icc (-aFW r t) (aFW r t) := by
  have hrad := bUy htr
  have muB := f3l htr.le
  have muC := gNW hr ht htr
  have yT := Real.sq_sqrt (show 0 ≤ t + s ^ 2 by positivity)
  have feH := Real.sqrt_nonneg (t + s ^ 2)
  have habs : |a9v t i s 1| = Real.sqrt (t + s ^ 2) := by
    simp only [muy]
    split_ifs <;> simp [abs_of_nonneg feH]
  change (|a9v t i s 0| ≤ r ∧ |a9v t i s 1| ≤ r) ↔ _
  rw [mux, habs]
  constructor
  · rintro ⟨_, hs⟩
    have hs2 : s ^ 2 ≤ (aFW r t) ^ 2 := by nlinarith
    have habs := (sq_le_sq₀ (abs_nonneg s) hrad.le).mp (by simpa using hs2)
    exact abs_le.mp habs
  · intro hs
    have habs : |s| ≤ aFW r t := abs_le.mpr hs
    have hs2 : s ^ 2 ≤ (aFW r t) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg s) hrad.le).mpr habs
    refine ⟨habs.trans muC.le, ?_⟩
    nlinarith
theorem qvQ {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) (s : Real) :
    a9v t i s ∈ aiU r ↔
      s ∈ Ioo (-aFW r t) (aFW r t) := by
  have hrad := bUy htr
  have muB := f3l htr.le
  have muC := gNW hr ht htr
  have yT := Real.sq_sqrt (show 0 ≤ t + s ^ 2 by positivity)
  have feH := Real.sqrt_nonneg (t + s ^ 2)
  have habs : |a9v t i s 1| = Real.sqrt (t + s ^ 2) := by
    simp only [muy]
    split_ifs <;> simp [abs_of_nonneg feH]
  change (|a9v t i s 0| < r ∧ |a9v t i s 1| < r) ↔ _
  rw [mux, habs]
  constructor
  · rintro ⟨_, hs⟩
    have hs2 : s ^ 2 < (aFW r t) ^ 2 := by nlinarith
    have habs := (sq_lt_sq₀ (abs_nonneg s) hrad.le).mp (by simpa using hs2)
    exact abs_lt.mp habs
  · intro hs
    have habs : |s| < aFW r t := abs_lt.mpr hs
    have hs2 : s ^ 2 < (aFW r t) ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg s) hrad.le).mpr habs
    refine ⟨habs.trans muC, ?_⟩
    nlinarith
theorem j7z {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) (s : Real) :
    a9v t i s ∈ agC r \ aiU r ↔
      s = -aFW r t ∨ s = aFW r t := by
  rw [mem_sdiff, gON hr ht htr,
    qvQ hr ht htr]
  have hp := bUy htr
  simp only [mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨hl, hu⟩, hn⟩
    by_cases he : s = -aFW r t
    · exact Or.inl he
    · exact Or.inr (le_antisymm hu (le_of_not_gt
        (fun hh => hn ⟨lt_of_le_of_ne hl (fun h => he h.symm), hh⟩)))
  · rintro (rfl | rfl) <;> constructor <;> (first | constructor <;> linarith | simp)
theorem f3S {r t : Real}
    (hr : 0 < r) (htr : t < r ^ 2) (i j : Fin 2) :
    a9v t i (if j = 0 then -aFW r t else aFW r t) =
      eAl r t (i, j) := by
  have muB := f3l htr.le
  have yT : Real.sqrt (t + (aFW r t) ^ 2) = r := by
    rw [muB, add_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  ext k
  fin_cases k
  · rfl
  · fin_cases j <;> simp [a9v, eAl, yT]
theorem qvR {t : Real} (ht : 0 < t) :
    Pairwise (fun i j : Fin 2 => Disjoint (range (a9v t i))
      (range (a9v t j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨u, hu⟩
  have hsu : u = s := congrArg (fun x : E2 => x 0) hu
  subst u
  have hy := congrArg (fun x : E2 => x 1) hu
  have hp : 0 < Real.sqrt (t + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · norm_num [a9v] at hy
    linarith
  · norm_num [a9v] at hy
    linarith
  · exact hij rfl
theorem muD {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) :
    agC r ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = t} =
      ⋃ i : Fin 2, a9v t i ''
        Icc (-aFW r t) (aFW r t) := by
  ext x
  constructor
  · rintro ⟨hx, oW⟩
    have hy : Real.sqrt (t + (x 0) ^ 2) = |x 1| := by
      have he : t + (x 0) ^ 2 = (x 1) ^ 2 := by change -(x 0)^2 + (x 1)^2 = t at oW; linarith
      rw [he, Real.sqrt_sq_eq_abs]
    have afn : ∃ i : Fin 2, a9v t i (x 0) = x := by
      by_cases hsign : 0 ≤ x 1
      · refine ⟨0, ?_⟩
        ext k
        fin_cases k <;> simp [a9v, hy, abs_of_nonneg hsign]
      · refine ⟨1, ?_⟩
        ext k
        fin_cases k <;> simp [a9v, hy, abs_of_neg (lt_of_not_ge hsign)]
    obtain ⟨i, hi⟩ := afn
    exact mem_iUnion.mpr ⟨i, x 0,
      (gON hr ht htr i (x 0)).mp (hi ▸ hx), hi⟩
  · intro hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hx
    exact ⟨(gON hr ht htr i s).mpr hs,
      muA ht i s⟩
theorem zLv {t : Real} (ht : 0 < t) (i : Fin 2) (a b : Real) :
    IsCompact (a9v t i '' Icc a b) :=
  isCompact_Icc.image (muz ht i).continuous
theorem zLw {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) :
    (agC r \ aiU r) ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = t} =
      range (eAl r t) := by
  ext x
  constructor
  · rintro ⟨hx, oW⟩
    have hmem : x ∈ agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t} := ⟨hx.1, oW⟩
    rw [muD hr ht htr] at hmem
    obtain ⟨i, s, _, rfl⟩ := mem_iUnion.mp hmem
    rcases (j7z hr ht htr i s).mp hx with he | he
    · refine ⟨(i, 0), ?_⟩
      simpa [he] using (f3S hr htr i 0).symm
    · refine ⟨(i, 1), ?_⟩
      simpa [he] using (f3S hr htr i 1).symm
  · rintro ⟨⟨i, j⟩, rfl⟩
    rw [← f3S hr htr i j]
    exact ⟨(j7z hr ht htr i _).mpr (by split_ifs <;> simp),
      muA ht i _⟩
@[simp] theorem afvi (x : E2) : b2L x 0 = x 1 := rfl
@[simp] theorem afvj (x : E2) : b2L x 1 = x 0 := rfl
@[simp] theorem j7A (x : E2) :
    b2L (b2L x) = x := by
  ext i
  fin_cases i <;> rfl
theorem zLx : Function.Injective b2L :=
  Function.LeftInverse.injective j7A
theorem muE : ContDiff Real ∞ b2L := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
@[simp] theorem muF (r : Real) (x : E2) :
    b2L x ∈ agC r ↔ x ∈ agC r := by
  exact and_comm
@[simp] theorem qvS (r : Real) (x : E2) :
    b2L x ∈ aiU r ↔ x ∈ aiU r := by
  exact and_comm
theorem mqy {t : Real} (ht : 0 < t) (i : Fin 2) :
    ContDiff Real ∞ (aUW t i) :=
  muE.comp (muz ht i)
theorem iHu {t : Real} (ht : 0 < t) (i : Fin 2) (s : Real) :
    -(aUW t i s 0) ^ 2 + (aUW t i s 1) ^ 2 = -t := by
  have hh := muA ht i s
  change -(a9v t i s 1)^2 + (a9v t i s 0)^2 = -t
  linarith
theorem gNU {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) (s : Real) :
    aUW t i s ∈ agC r ↔
      s ∈ Icc (-aFW r t) (aFW r t) := by
  rw [aUW, muF]
  exact gON hr ht htr i s
theorem muG {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) (i : Fin 2) (s : Real) :
    aUW t i s ∈ agC r \ aiU r ↔
      s = -aFW r t ∨ s = aFW r t := by
  simpa only [aUW, mem_sdiff, muF,
    qvS] using j7z hr ht htr i s
theorem gOO {r t : Real}
    (hr : 0 < r) (htr : t < r ^ 2) (i j : Fin 2) :
    aUW t i (if j = 0 then -aFW r t else aFW r t) =
      f3R r t (i, j) :=
  congrArg b2L (f3S hr htr i j)
theorem zLy {t : Real} (ht : 0 < t) :
    Pairwise (fun i j : Fin 2 => Disjoint (range (aUW t i))
      (range (aUW t j))) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨u, hu⟩
  have he : a9v t j u = a9v t i s :=
    zLx hu
  exact disjoint_left.mp (qvR ht hij)
    (mem_range_self s) ⟨u, he⟩
theorem qvT {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) :
    agC r ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = -t} =
      ⋃ i : Fin 2, aUW t i ''
        Icc (-aFW r t) (aFW r t) := by
  ext x
  constructor
  · rintro ⟨hx, oW⟩
    have hswap : b2L x ∈ agC r ∩
        {x : E2 | -(x 0)^2 + (x 1)^2 = t} := by
      refine ⟨(muF r x).mpr hx, ?_⟩
      change -(x 1)^2 + (x 0)^2 = t
      change -(x 0)^2 + (x 1)^2 = -t at oW
      linarith
    rw [muD hr ht htr] at hswap
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.mp hswap
    refine mem_iUnion.mpr ⟨i, s, hs, ?_⟩
    simpa only [aUW, j7A] using congrArg b2L he
  · intro hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hx
    exact ⟨(gNU hr ht htr i s).mpr hs,
      iHu ht i s⟩
theorem zLz {t : Real} (ht : 0 < t) (i : Fin 2) (a b : Real) :
    IsCompact (aUW t i '' Icc a b) :=
  isCompact_Icc.image (mqy ht i).continuous
theorem zLA {r t : Real}
    (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2) :
    (agC r \ aiU r) ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = -t} =
      range (f3R r t) := by
  ext x
  constructor
  · rintro ⟨hx, oW⟩
    have hmem : x ∈ agC r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = -t} := ⟨hx.1, oW⟩
    rw [qvT hr ht htr] at hmem
    obtain ⟨i, s, _, rfl⟩ := mem_iUnion.mp hmem
    rcases (muG hr ht htr i s).mp hx with he | he
    · refine ⟨(i, 0), ?_⟩
      simpa [he] using (gOO hr htr i 0).symm
    · refine ⟨(i, 1), ?_⟩
      simpa [he] using (gOO hr htr i 1).symm
  · rintro ⟨⟨i, j⟩, rfl⟩
    rw [← gOO hr htr i j]
    exact ⟨(muG hr ht htr i _).mpr (by split_ifs <;> simp),
      iHu ht i _⟩
end Poincare.Manifold.kG.ahp
end
end
