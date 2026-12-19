/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import PoincareCore.Part075
import PoincareCore.Part076
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => ContMDiffAt
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => DecidableEq
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => TopologicalSpace
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ContMDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qg M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem kTV (k : ℕ) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ 0 < δ ∧ ξ + k * δ / 2 ≤ ε ∧
      2 * ξ + 2 * k * δ < a := by
  let ξ := min (ε / 2) (a / 8)
  have hξ : 0 < ξ := lt_min (half_pos hε) (by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_pos_mul_lt
    (lt_min (half_pos hε) (by positivity : 0 < a / 4)) (2 * ((k : ℝ) + 1))
  have hbε := hb.trans_le (min_le_left _ _)
  have hba := hb.trans_le (min_le_right _ _)
  have hξε : ξ ≤ ε / 2 := min_le_left _ _
  have hξa : ξ ≤ a / 8 := min_le_right _ _
  have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  refine ⟨ξ, δ, hξ, hδ, ?_, ?_⟩ <;> nlinarith
private theorem kTW (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (b ψ : Fin (k + 1) → ℝ) {d ξ a : ℝ}
    (nW : ∃ j, b j ≤ d + ξ)
    (tW : ∀ i, ψ i = 0 → d - ξ + a ≤ b i)
    (o8 : 2 * ξ + 2 * k * δ < a)
    (i : Fin (k + 1)) (hi : ψ i = 0) :
    Poincare.bSn δ hδ k b i = 0 := by
  obtain ⟨j, hj⟩ := nW
  apply Poincare.n9V
  have hmin := Poincare.jnh δ hδ k b j
  have abo := tW i hi
  linarith
theorem tp2 (D : aO g)
    {S : Set M} (hS : IsCompact S) {d : M → ℝ} (hd : Qh d S)
    {L H V : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V)
    {ι : Type*} (v : ι → (x : M) → Qf (𝓡 n) x)
    (lo hi : ι → M → ℝ)
    (hv : ∀ i x, x ∈ S → g.cV x (v i x) ≤ V)
    (hlocal : ∀ x ∈ S, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ e : ℝ, 0 < e → ∃ f : M → ℝ,
        Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
        (∀ y ∈ U, |f y - d y| ≤ e) ∧
        (∀ y ∈ U, g.cV y (D.gradient f y) ≤ L) ∧
        (∀ y ∈ U, ∀ w : Qf (𝓡 n) y,
          D.k8 f y w w ≤ H * g.inner y w w) ∧
        ∀ i y, y ∈ U → y ∈ S →
          lo i y ≤ mvfderiv (𝓡 n) f y (v i y) ∧
            mvfderiv (𝓡 n) f y (v i y) ≤ hi i y)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ S, |rho x - d x| ≤ ε) ∧
      (∀ x ∈ S, g.cV x (D.gradient rho x) ≤ L + η) ∧
      (∀ x ∈ S, ∀ w : Qf (𝓡 n) x,
        D.k8 rho x w w ≤ (H + η) * g.inner x w w) ∧
      ∀ i x, x ∈ S →
        lo i x - η ≤ mvfderiv (𝓡 n) rho x (v i x) ∧
          mvfderiv (𝓡 n) rho x (v i x) ≤ hi i x + η := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨fun _ => 0, contMDiff_const, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact False.elim (hSne ⟨x, hx⟩)
    · intro x hx; exact False.elim (hSne ⟨x, hx⟩)
    · intro x hx; exact False.elim (hSne ⟨x, hx⟩)
    · intro i x hx; exact False.elim (hSne ⟨x, hx⟩)
  choose U hU hxU akM using fun x : S => hlocal x x.property
  obtain ⟨N, c, ψ, θ, hψ, hθ, hψc, hθc, hψb, hθb, hθU, bBK, bbH⟩ :=
    nL0 (n := n) hS U hU
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hN : 0 < N := by
    obtain ⟨x, hx⟩ := hSne
    obtain ⟨i, -⟩ := bbH x hx
    exact (Nat.zero_le i.val).trans_lt i.isLt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  choose P hP c8f using fun i =>
    g.g87 (hψ i) (hψc i)
  choose B hB a34 using fun i =>
    D.n9i (hψ i) (hψc i)
  let C := ∑ i, (P i + B i)
  have hPC (i : Fin (k + 1)) : P i ≤ C :=
    (le_add_of_nonneg_right (hB i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hP j) (hB j)) (Finset.mem_univ i))
  have hBC (i : Fin (k + 1)) : B i ≤ C :=
    (le_add_of_nonneg_left (hP i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hP j) (hB j)) (Finset.mem_univ i))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => add_nonneg (hP i) (hB i))
  obtain ⟨a, ha, haCV⟩ := exists_pos_mul_lt hη (C * (V + 1))
  have haC : a * C < η := by
    have hh := mul_nonneg (mul_nonneg ha.le hC) hV
    nlinarith
  have tp3 (i : Fin (k + 1)) : a * P i * V ≤ η := by
    have hh := mul_le_mul_of_nonneg_right (hPC i) (mul_nonneg ha.le hV)
    have hAC := mul_nonneg ha.le hC
    nlinarith
  have haP (i : Fin (k + 1)) : a * P i ≤ η := by
    have h := mul_le_mul_of_nonneg_right (hPC i) ha.le
    nlinarith
  have haB (i : Fin (k + 1)) : a * B i ≤ η := by
    have h := mul_le_mul_of_nonneg_right (hBC i) ha.le
    nlinarith
  obtain ⟨ξ, δ, hξ, hδ, yJ, o8⟩ := kTV k hε ha
  choose f hf fb6 cqS hfH tp4 using fun i => akM (c i) ξ hξ
  obtain ⟨Q, hQ⟩ := hS.bddAbove_image hd
  let b : Fin (k + 1) → M → ℝ := fun i => dyR (θ i) (ψ i) (f i) Q a
  have hb (i : Fin (k + 1)) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b i) :=
    n9T (hU (c i)) (hθ i) (hψ i) (hf i) (hθU i) Q a
  have hbase (i : Fin (k + 1)) (x : M) (hx : x ∈ S) :
      d x - ξ ≤ θ i x * f i x + (1 - θ i x) * Q :=
    n9R (hθb i) (hθU i) hξ.le (fb6 i) (hQ ⟨x, hx, rfl⟩)
  have kTY (i : Fin (k + 1)) (x : M) (hx : x ∈ S) : d x - ξ ≤ b i x := by
    have gqf := mul_nonneg ha.le (sub_nonneg.mpr (hψb i x).2)
    dsimp only [b, dyR]
    linarith [hbase i x hx]
  have kTZ (i : Fin (k + 1)) (x : M) (hx : x ∈ S) (hi : ψ i x = 0) :
      d x - ξ + a ≤ b i x := by
    dsimp only [b, dyR]
    simp only [hi, sub_zero, mul_one]
    linarith [hbase i x hx]
  have aBT (x : M) (hx : x ∈ S) : ∃ i, b i x ≤ d x + ξ := by
    obtain ⟨i, hi⟩ := bbH x hx
    exact ⟨i, n9S (hθU i) (bBK i) (fb6 i)
      hi.self_of_nhds⟩
  let rho : M → ℝ := fun x => Poincare.bH7 δ hδ k (fun i => b i x)
  have jD : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho := fun x =>
    jnf δ hδ k b (fun i => (hb i).contMDiffAt)
  have aaD (x : M) (hx : x ∈ S) (i : Fin (k + 1))
      (hi : Poincare.bSn δ hδ k (fun i => b i x) i ≠ 0) :
      ψ i x ≠ 0 := by
    intro hzero
    exact hi (kTW δ hδ k (fun i => b i x) (fun i => ψ i x)
      (aBT x hx) (fun j hj => kTZ j x hx hj) o8 i hzero)
  have hbounds (x : M) (hx : x ∈ S) (i : Fin (k + 1))
      (hi : Poincare.bSn δ hδ k (fun i => b i x) i ≠ 0) :
      g.cV x (D.gradient (b i) x) ≤ L + η ∧
      ∀ v : Qf (𝓡 n) x,
        D.k8 (b i) x v v ≤ (H + η) * g.inner x v v := by
    have ajQ := D.tpT (Q := Q)
      (hU (c i)) (hθ i) (hψ i) (hf i) (hθU i) (bBK i)
      ha.le hL (hP i) (cqS i) (hfH i) (c8f i) (a34 i) (aaD x hx i hi)
    refine ⟨ajQ.1.trans (add_le_add_right (haP i) L), ?_⟩
    intro v
    apply (ajQ.2 v).trans
    apply mul_le_mul_of_nonneg_right (add_le_add_right (haB i) H)
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  refine ⟨rho, jD, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have jG := Poincare.n9W δ hδ k (fun i => b i x)
      (fun i => kTY i x hx)
    obtain ⟨i, hi⟩ := aBT x hx
    have j4 := (Poincare.jnh δ hδ k (fun i => b i x) i).trans hi
    have hkδ : 0 ≤ (k : ℝ) * δ / 2 := by positivity
    apply abs_le.mpr
    dsimp only [rho]
    constructor <;> linarith
  · intro x hx
    exact D.n9K δ hδ k b
      (fun i => (hb i).contMDiffAt) (add_nonneg hL hη.le)
      (fun i hi => (hbounds x hx i hi).1)
  · intro x hx v
    exact D.n9J δ hδ k b
      (fun i => (hb i).contMDiffAt) v (fun i hi => (hbounds x hx i hi).2 v)
  · intro j x hx
    have fGk (i : Fin (k + 1))
        (tp5 : Poincare.bSn δ hδ k (fun i => b i x) i ≠ 0) :
        lo j x - η ≤ mvfderiv (𝓡 n) (b i) x (v j x) ∧
          mvfderiv (𝓡 n) (b i) x (v j x) ≤ hi j x + η := by
      have hψx := aaD x hx i tp5
      have hxU := jng (hθU i) (bBK i) hψx
      have hfD := tp4 i j x hxU hx
      have tp6 : |a * mvfderiv (𝓡 n) (ψ i) x (v j x)| ≤ η := by
        rw [abs_mul, abs_of_pos ha]
        calc
          _ ≤ a * (P i * g.cV x (v j x)) :=
            mul_le_mul_of_nonneg_left (c8f i x (v j x)) ha.le
          _ ≤ a * (P i * V) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hv j x hx) (hP i)) ha.le
          _ ≤ η := by simpa only [mul_assoc] using tp3 i
      have hF : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun y => θ i y * f i y + (1 - θ i y) * Q) :=
        kF0 (hU (c i)) (hθ i) (hf i) (hθU i) Q
      have hFx := kTU
        (f := f i) (Q := Q) (bBK i) hψx
      have gqf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun y => a * (1 - ψ i y)) := contMDiff_const.mul (contMDiff_const.sub (hψ i))
      change lo j x - η ≤ mvfderiv (𝓡 n)
        (fun y => (θ i y * f i y + (1 - θ i y) * Q) + a * (1 - ψ i y)) x (v j x) ∧
          mvfderiv (𝓡 n)
        (fun y => (θ i y * f i y + (1 - θ i y) * Q) + a * (1 - ψ i y)) x (v j x) ≤ _
      rw [mvfderiv_fun_add ((hF x).mdifferentiableAt (by simp))
        ((gqf x).mdifferentiableAt (by simp)), add_apply,
        Poincare.aMc hFx, bsq,
        mvfderiv_fun_sub mdifferentiableAt_const ((hψ i x).mdifferentiableAt (by simp))]
      simp only [mvfderiv_const, zero_sub, neg_apply, mul_neg, ← sub_eq_add_neg]
      have he := abs_le.mp tp6
      constructor <;> linarith
    exact ⟨n9H δ hδ k b
      (fun i => (hb i).contMDiffAt) (v j x) (fun i hi => (fGk i hi).1),
      n9G δ hδ k b
        (fun i => (hb i).contMDiffAt) (v j x) (fun i hi => (fGk i hi).2)⟩
end PoincareMT.aO
end
end
section
open Set AffineMap
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem ku8 (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    {P.atc t i, P.atc t (finRotate n i)} ⊆ P.aT2 t i := by
  rintro x (rfl | rfl)
  · exact Or.inl ⟨t i, ⟨le_rfl, (ht i).2⟩, rfl⟩
  · exact Or.inr ⟨t (finRotate n i), ⟨(ht _).1, le_rfl⟩, rfl⟩
theorem nkB (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (k i : Fin (n + 3)) :
    P k ∈ P.aT2 t i ↔ k = finRotate (n + 3) i := by
  constructor
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · have hk := (P.aVV hP hinj k i).mp
        ⟨r, ⟨(ht i).1.le.trans hr.1, hr.2⟩, he⟩
      rcases hk with hk | hk
      · have he0 : lineMap (P i) (P (finRotate (n + 3) i)) r =
            lineMap (P i) (P (finRotate (n + 3) i)) (0 : ℝ) := by
          rw [lineMap_apply_zero]
          exact he.trans (congrArg P hk)
        have hr0 := lineMap_injective ℝ (P.c6i hinj i) he0
        exact False.elim ((not_le_of_gt (ht i).1) (hr0 ▸ hr.1))
      · exact hk
    · have hk := (P.aVV hP hinj k (finRotate (n + 3) i)).mp
        ⟨r, ⟨hr.1, hr.2.trans (ht _).2.le⟩, he⟩
      rcases hk with hk | hk
      · exact hk
      · have he1 : lineMap (P (finRotate (n + 3) i))
            (P (finRotate (n + 3) (finRotate (n + 3) i))) r =
              lineMap (P (finRotate (n + 3) i))
                (P (finRotate (n + 3) (finRotate (n + 3) i))) (1 : ℝ) := by
          rw [lineMap_apply_one]
          exact he.trans (congrArg P hk)
        have hr1 := lineMap_injective ℝ
          (P.c6i hinj (finRotate (n + 3) i)) he1
        exact False.elim ((not_le_of_gt (ht _).2) (hr1 ▸ hr.2))
  · rintro rfl
    exact Or.inl ⟨1, ⟨(ht i).2.le, le_rfl⟩, lineMap_apply_one _ _⟩
theorem acUQ (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    {i j : Fin (n + 3)} (hij : i ≠ j) :
    P.aT2 t i ∩ P.aT2 t j =
      ({P.atc t i, P.atc t (finRotate (n + 3) i)} ∩
        {P.atc t j, P.atc t (finRotate (n + 3) j)}) := by
  have htc (k) : t k ∈ Icc (0 : ℝ) 1 := ⟨(ht k).1.le, (ht k).2.le⟩
  apply Subset.antisymm
  · rintro x ⟨hxi, hxj⟩
    have hxv : x ∉ range P := by
      rintro ⟨k, rfl⟩
      have hi := (P.nkB hP hinj t ht k i).mp hxi
      have hj := (P.nkB hP hinj t ht k j).mp hxj
      exact hij ((finRotate (n + 3)).injective (hi.symm.trans hj))
    rcases hxi with ⟨u, hu, hux⟩ | ⟨u, hu, hux⟩ <;>
      rcases hxj with ⟨v, hv, hvx⟩ | ⟨v, hv, hvx⟩
    · exact False.elim (hij (P.dKD hP hinj hxv
        ⟨u, ⟨(ht i).1.le.trans hu.1, hu.2⟩, hux⟩
        ⟨v, ⟨(ht j).1.le.trans hv.1, hv.2⟩, hvx⟩))
    · have hi : i = finRotate (n + 3) j :=
        P.dKD hP hinj hxv
          ⟨u, ⟨(ht i).1.le.trans hu.1, hu.2⟩, hux⟩
          ⟨v, ⟨hv.1, hv.2.trans (ht _).2.le⟩, hvx⟩
      subst i
      have huv := lineMap_injective ℝ
        (P.c6i hinj (finRotate (n + 3) j))
        (hux.trans hvx.symm)
      have hut : u = t (finRotate (n + 3) j) :=
        le_antisymm (huv.symm ▸ hv.2) hu.1
      have bIB : x = P.atc t (finRotate (n + 3) j) :=
        hux.symm.trans (congrArg _ hut)
      exact ⟨Or.inl bIB, Or.inr bIB⟩
    · have hj : finRotate (n + 3) i = j :=
        P.dKD hP hinj hxv
          ⟨u, ⟨hu.1, hu.2.trans (ht _).2.le⟩, hux⟩
          ⟨v, ⟨(ht j).1.le.trans hv.1, hv.2⟩, hvx⟩
      subst j
      have huv := lineMap_injective ℝ
        (P.c6i hinj (finRotate (n + 3) i))
        (hux.trans hvx.symm)
      have hut : u = t (finRotate (n + 3) i) :=
        le_antisymm hu.2 (huv.symm ▸ hv.1)
      have bIB : x = P.atc t (finRotate (n + 3) i) :=
        hux.symm.trans (congrArg _ hut)
      exact ⟨Or.inr bIB, Or.inl bIB⟩
    · have heq := P.dKD hP hinj hxv
        ⟨u, ⟨hu.1, hu.2.trans (ht _).2.le⟩, hux⟩
        ⟨v, ⟨hv.1, hv.2.trans (ht _).2.le⟩, hvx⟩
      exact False.elim (hij ((finRotate (n + 3)).injective heq))
  · exact inter_subset_inter (P.ku8 t htc i)
      (P.ku8 t htc j)
end Polygon
end
section
open Set
namespace Polygon
theorem rKx {E : Type*}
    [Qa E] [Qb ℝ E] {n : ℕ} (P : Polygon E n)
    {S : Set E} (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (aFo : ¬ Bornology.IsBounded S) : S ⊆ P.outside := by
  intro q hq
  refine ⟨hsub hq, fun h => aFo ?_⟩
  exact h.subset (hS.subset_connectedComponentIn hq hsub)
theorem acUt {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) m)
    (hP : P.vH) (hinj : Function.Injective P)
    (fq : Q.boundary ℝ ⊆ closure P.inside) : P.outside ⊆ Q.outside := by
  apply Q.rKx
    (P.acUu hP hinj).isPreconnected _ (P.acUv hP hinj)
  intro q hq hqQ
  have bH5 := fq hqQ
  rw [P.dgE hP hinj] at bH5
  exact bH5 hq
theorem iN2 {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (fq : Q.boundary ℝ ⊆ closure P.inside) : Q.inside ⊆ P.inside := by
  have hout := P.acUt Q hP amM fq
  have hclosed : Q.inside ⊆ closure P.inside := by
    rw [P.dgE hP amM]
    intro q hq hqP
    exact Set.disjoint_left.mp Q.bjK hq (hout hqP)
  have h := interior_maximal hclosed (Q.aP6 hQ aOO)
  rwa [P.bF3 hP amM] at h
theorem mXH {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hdis : Disjoint P.inside Q.inside) :
    closure P.inside ∩ closure Q.inside = P.boundary ℝ ∩ Q.boundary ℝ := by
  rw [← P.aDc hP amM, ← Q.aDc hQ aOO]
  apply Subset.antisymm
  · intro q hq
    refine ⟨⟨hq.1, ?_⟩, ⟨hq.2, ?_⟩⟩
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_right (P.aP6 hP amM))
        (interior_subset hi) hq.2
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_left (Q.aP6 hQ aOO))
        hq.1 (interior_subset hi)
  · exact inter_subset_inter frontier_subset_closure frontier_subset_closure
end Polygon
end
section
open Set
theorem IsPreconnected.aTT {X : Type*} [Qg X]
    {S U : Set X} (hS : IsPreconnected S) (hU : IsOpen U)
    (hdis : Disjoint (frontier U) S) (nZ : (S ∩ U).Nonempty) : S ⊆ U := by
  exact hS.mbv hU hdis.symm nZ
namespace Polygon
theorem kku {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (cW : frontier U = P.boundary ℝ) : P.inside = U := by
  have hsub : U ⊆ P.inside := by
    intro x hx
    have hxb : x ∈ (P.boundary ℝ)ᶜ := by
      rw [← cW, frontier, hU.interior_eq]
      exact fun h => h.2 hx
    refine ⟨hxb, hb.subset ?_⟩
    apply isPreconnected_connectedComponentIn.aTT hU
    · rw [cW]
      apply Set.disjoint_left.mpr
      intro y hy hyC
      exact connectedComponentIn_subset _ _ hyC hy
    · exact ⟨x, mem_connectedComponentIn hxb, hx⟩
  apply Subset.antisymm ?_ hsub
  apply (P.q9c hP hinj).isPreconnected.aTT hU
  · rw [cW]
    exact Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hsub hx, hx⟩
theorem rKK {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {C : Set (ℝ × ℝ)} (bxj : IsCompact C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (cW : frontier C = P.boundary ℝ) :
    closure P.inside = C := by
  have hcl : closure (interior C) = C :=
    (hcv.closure_interior_eq_closure_of_nonempty_interior hne).trans bxj.isClosed.closure_eq
  have hf : frontier (interior C) = P.boundary ℝ := by
    calc
      frontier (interior C) = C \ interior C := by rw [frontier, interior_interior, hcl]
      _ = frontier C := by rw [frontier, bxj.isClosed.closure_eq]
      _ = P.boundary ℝ := cW
  rw [P.kku hP hinj isOpen_interior
    (bxj.isBounded.subset interior_subset) hne hf]
  exact hcl
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} {m n : ℕ}
def reindex (P : Polygon E n) (e : Fin m ≃ Fin n) : Polygon E m := ⟨P ∘ e⟩
variable [Qa E] [Qb ℝ E]
theorem kvm (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) (i : Fin m) :
    (P.reindex e).edgeSet ℝ i = P.edgeSet ℝ (e i) := by
  change affineSegment ℝ (P (e i)) (P (e (finRotate m i))) = _
  rw [he]
  rfl
omit [Qa E] [Qb ℝ E] in
theorem rK1 (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) (i : Fin m) :
    (P.reindex e).aq4 i = P.aq4 (e i) := by
  classical
  simp only [aq4, reindex, Function.comp_apply, he]
theorem nk7 (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).boundary ℝ = P.boundary ℝ := by
  simp only [boundary, P.kvm e he]
  exact e.surjective.iUnion_comp _
theorem nk6 (P : Polygon E n) (hP : P.vH)
    (e : Fin m ≃ Fin n) (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).vH := by
  intro i j
  simpa only [P.kvm e he, P.rK1 e he] using hP (e i) (e j)
theorem nk8 (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i)) :
    (P.reindex e).inside = P.inside := by
  simp only [inside, P.nk7 e he]
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
theorem iNZ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t)
    (hconn : K.lJ.pZ.Connected)
    (hdegree : ∀ v, (K.lJ.pZ.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = K.space := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  let G := K.lJ.pZ
  have u6 {v w : K.vertices} (hvw : G.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ K.faces := by
    have h := hvw.2
    change ({v, w} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : K.vertices} (hvw : G.Adj v w) (hab : G.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (u6 hvw) (u6 hab)
  have o7 : G.akK ((↑) : K.vertices → E) = K.space := by
    apply Subset.antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      apply K.convexHull_subset_space (u6 hvw)
      simpa only [Finset.coe_pair, convexHull_pair] using hx
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      obtain ⟨v, w, hvw, a2E⟩ := Finset.card_eq_two.mp htc
      subst t
      have hv : v ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty v)
      have hw : w ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.singleton_nonempty w)
      have hadj : G.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
        change ({(⟨v, hv⟩ : K.vertices), ⟨w, hw⟩} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
          using ht
      refine ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj, ?_⟩
      simpa only [Finset.coe_pair, convexHull_pair] using convexHull_mono hst hxs
  obtain ⟨n, P, hinj, hP, heq⟩ := G.f7p
    ((↑) : K.vertices → E) hconn hdegree Subtype.val_injective
    (fun {_ _ _ _} hvw hab => hinter hvw hab)
  exact ⟨n, P, hinj, hP, heq.trans o7⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem a2f (K J : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∩ J.space := by
  classical
  let : Finite J.faces := hJ.to_subtype
  choose H hH using fun t : J.faces =>
    t.val.cLO (J.indep t.property)
  choose R hR oD using fun t : J.faces =>
    K.bKa hK (H t)
  obtain ⟨L, hL, bQL, _⟩ := bcW R hR
  refine ⟨L, hL, bQL.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, hxt⟩ := mem_iUnion.mp hx
    rw [oD t, ← hH t] at hxt
    exact ⟨hxt.1, J.convexHull_subset_space t.property hxt.2⟩
  · rintro ⟨hxK, hxJ⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxJ
    apply mem_iUnion.mpr
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [oD, ← hH]
    exact ⟨hxK, hxt⟩
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem acWO (K : SimplicialComplex ℝ E)
    {x : E} (hx : x ∈ interior K.space)
    (hlocal : ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L ≤ K ∧ x ∈ interior L.space := by
  obtain ⟨U, hxU, hfinite⟩ := hlocal
  let A : Set (Finset E) :=
    Subtype.val '' {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}
  have hA : A.Finite := hfinite.image _
  have hAK : A ⊆ K.faces := by
    rintro _ ⟨s, _, rfl⟩
    exact s.property
  have hind (s : Finset E) (hs : s ∈ A) := K.indep (hAK hs)
  have hinter (s : Finset E) (hs : s ∈ A) (t : Finset E) (ht : t ∈ A) :=
    K.inter_subset_convexHull (hAK hs) (hAK ht)
  let L := dYo A hind hinter
  have hLK : L ≤ K := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K.down_closed (hAK ht) hst hs
  refine ⟨L, gcD hA hind hinter, hLK, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hx) hxU)
  rintro y ⟨hyK, hyU⟩
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hyK
  have hsA : s ∈ A := ⟨⟨s, hs⟩, ⟨y, hys, hyU⟩, rfl⟩
  exact L.convexHull_subset_space
    ⟨K.nonempty_of_mem_faces hs, s, hsA, Finset.Subset.refl s⟩ hys
variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.nlJ
    (hf : K.n9 f)
    (hlocal : ∀ x ∈ interior K.space, ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    k7 f (interior K.space) := by
  intro x hx
  obtain ⟨L, hL, hLK, hxL⟩ := K.acWO hx (hlocal x hx)
  have hfL : L.n9 f := fun s hs => hf s (hLK hs)
  obtain ⟨R, hR, hxR, hRK, hfR⟩ := hfL.e3k hL
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr ⟨hxL, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRK hy).2, hfR⟩
theorem n9.mJB
    (hf : K.n9 f)
    (hlocal : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    k7 f (interior K.space) :=
  hf.nlJ fun x _ => hlocal x
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWM (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = closure (K.space ∩ {x | A x < 0}) := by
  classical
  obtain ⟨J, hJ, hJK⟩ := K.bKa hK {A}
  have a1w : J.space = K.space ∩ {x | A x ≤ 0} := by simpa using hJK
  let : Fintype J.faces := hJ.fintype
  let I := {s : J.faces // (convexHull ℝ (s.val : Set E) ∩ {x | A x < 0}).Nonempty}
  have oL : K.space ∩ {x | A x < 0} =
      ⋃ i : I, convexHull ℝ (i.val.val : Set E) ∩ {x | A x < 0} := by
    ext x
    constructor
    · intro hx
      have hxJ : x ∈ J.space :=
        a1w.symm ▸ And.intro hx.1 (show A x ≤ 0 from le_of_lt hx.2)
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxJ
      let i : I := ⟨⟨s, hs⟩, x, hxs, hx.2⟩
      exact mem_iUnion.mpr ⟨i, hxs, hx.2⟩
    · intro hx
      obtain ⟨i, hxi, hxA⟩ := mem_iUnion.mp hx
      have hxJ := J.convexHull_subset_space i.val.property hxi
      rw [a1w] at hxJ
      exact ⟨hxJ.1, hxA⟩
  have hclosure (i : I) :
      closure (convexHull ℝ (i.val.val : Set E) ∩ {x | A x < 0}) =
        convexHull ℝ (i.val.val : Set E) := by
    apply (convex_convexHull ℝ _).acWQ
      (i.val.val.finite_toSet.isClosed_convexHull ℝ) A ?_ i.property
    intro x hx
    have hxJ := J.convexHull_subset_space i.val.property hx
    rw [a1w] at hxJ
    exact hxJ.2
  obtain ⟨L, hL, oD, _⟩ := dtt
    (fun i : I => i.val.val) (fun i => J.indep i.val.property)
  refine ⟨L, hL, ?_⟩
  rw [oL, closure_iUnion_of_finite]
  simpa only [hclosure] using oD
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.f6J
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, Qa (F i)] [∀ i, Qb ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : ∀ i, E → F i}
    (hf : ∀ i, fF (f i) K.space) :
    fF (fun x i => f i x) K.space := by
  classical
  have hstep : ∀ t : Finset ι, ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.space = K.space ∧
      ∀ i ∈ t, L.n9 (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨K, hK, rfl, by simp⟩
    | @insert i t hi ih =>
        obtain ⟨L, hL, hLK, aeH⟩ := ih
        obtain ⟨Ki, hKi, lKU, hfi⟩ := hf i
        obtain ⟨R, hR, hRL, hRi⟩ :=
          SimplicialComplex.dgp L Ki hL hKi
            (hLK.trans lKU.symm)
        refine ⟨R, hR, hRL.aaN.trans hLK, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hRi.a50 hfi
        · exact hRL.a50 (aeH j hj)
  obtain ⟨L, hL, hLK, hall⟩ := hstep Finset.univ
  refine ⟨L, hL, hLK, ?_⟩
  intro s hs
  choose a ha using fun i => hall i (Finset.mem_univ i) s hs
  let b : E →ᴬ[ℝ] (∀ i, F i) :=
    ⟨AffineMap.pi (fun i => (a i).toAffineMap), continuous_pi (fun i => (a i).continuous)⟩
  refine ⟨b, ?_⟩
  intro x hx
  funext i
  exact ha i hx
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Qe E]
theorem aYo (K : SimplicialComplex 𝕜 E) (q : E) :
    K.aaQ {q} = K.link q := by
  ext t
  change (t ∈ K.faces ∧ Disjoint ({q} : Finset E) t ∧ {q} ∪ t ∈ K.faces) ↔
    (t ∈ K.faces ∧ q ∉ t ∧ insert q t ∈ K.faces)
  simp only [Finset.disjoint_singleton_left, Finset.singleton_union]
theorem a7d (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    (K.aaQ s).vertices.ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = s.card + 1 ∧ s ⊆ t}.ncard := by
  apply ncard_congr (fun v _ => insert v s)
  · intro v hv
    have hvs : v ∉ s := (K.cwm s hv).2
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hvs], Finset.subset_insert v s⟩
    simpa only [Finset.union_singleton] using hv.2.2
  · intro v w hv _ h
    have hvs : v ∉ s := (K.cwm s hv).2
    have bE0 : v ∈ insert w s := h ▸ Finset.mem_insert_self v s
    exact (Finset.mem_insert.mp bE0).resolve_right hvs
  · rintro t ⟨ht, htc, hst⟩
    have hdiff : (t \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hst, htc]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
    have bE0 : v ∈ t \ s := hv.symm ▸ Finset.mem_singleton_self v
    have hvt := (Finset.mem_sdiff.mp bE0).1
    have hvs := (Finset.mem_sdiff.mp bE0).2
    have heq : insert v s = t := by
      rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset hst]
    refine ⟨v, ?_, heq⟩
    refine ⟨K.down_closed ht (Finset.singleton_subset_iff.mpr hvt)
      (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
    simpa only [Finset.union_singleton, heq] using ht
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E V : Type*} [Qg M] [CompactSpace M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
theorem acXd
    {ι : Type*} (e : ι → OpenPartialHomeomorph M E) (F : M → V)
    (awv : Function.Injective F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target) :
    ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ K.space = range F := by
  classical
  choose c hc using hcover
  choose L hL hxL hLt hFL using fun x =>
    akw (c x) (e (c x) x) ((e (c x)).mapsTo (hc x))
  have ejQ (x : M) : InjOn (F ∘ (e (c x)).symm) (L x).space := by
    intro y hy z hz hyz
    exact (e (c x)).symm.injOn (hLt x hy) (hLt x hz) (awv hyz)
  let J : M → SimplicialComplex ℝ V :=
    fun x => (hFL x).afc (ejQ x)
  have hJ (x : M) : (J x).faces.Finite :=
    (hFL x).apx (ejQ x) (hL x)
  have hJs (x : M) : (J x).space = (F ∘ (e (c x)).symm) '' (L x).space :=
    (hFL x).akX (ejQ x)
  let U : M → Set M :=
    fun x => (e (c x)).source ∩ (e (c x)) ⁻¹' interior (L x).space
  have hU (x : M) : IsOpen (U x) :=
    (e (c x)).continuousOn.isOpen_inter_preimage (e (c x)).open_source isOpen_interior
  have hxU (x : M) : x ∈ U x := ⟨hc x, hxL x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  obtain ⟨K, hK, hKs, _⟩ := SimplicialComplex.bcW
    (fun x : t => J x) (fun x => hJ x)
  refine ⟨K, hK, hKs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    rw [hJs x] at hx
    obtain ⟨y, _, hy⟩ := hx
    exact ⟨(e (c x)).symm y, hy⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    apply mem_iUnion.mpr
    refine ⟨⟨x, hxt⟩, ?_⟩
    rw [hJs x]
    refine ⟨e (c x) y, interior_subset hyU.2, ?_⟩
    change F ((e (c x)).symm (e (c x) y)) = F y
    rw [(e (c x)).left_inv hyU.1]
end OpenPartialHomeomorph
end
section
open Set Topology
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : PreAbstractSimplicialComplex ι}
def cEh (c : A.aAa) (z : c.bundle.TotalSpace) : ZMod 2 := z.snd
def cVg (c : A.aAa) (x : A.asf) (b : ZMod 2) :
    c.bundle.TotalSpace := ⟨x, b⟩
def f6Q (c : A.aAa) (b : ZMod 2) (z : c.bundle.TotalSpace) :
    c.bundle.TotalSpace := c.cVg z.proj (c.cEh z + b)
theorem aaAa (c : A.aAa) (b : ZMod 2) :
    Continuous (c.f6Q b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let T := c.bundle.localTrivAt z.proj
  have hz : z ∈ T.source := c.bundle.mem_baseSet_at z.proj
  have htarget : ∀ᶠ y in 𝓝 z, c.f6Q b y ∈ T.source :=
    T.open_source.mem_nhds hz
  apply (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left htarget).mpr
  have heq : (T ∘ c.f6Q b) = fun y => ((T y).1, (T y).2 + b) := by
    funext y
    apply Prod.ext
    · rfl
    · change (c.cEh y + b) + c.value (c.bundle.indexAt y.proj)
          (c.bundle.indexAt z.proj) =
        (c.cEh y + c.value (c.bundle.indexAt y.proj) (c.bundle.indexAt z.proj)) + b
      abel
  change ContinuousAt (T ∘ c.f6Q b) z
  rw [heq]
  exact (T.continuousAt hz).fst.prodMk
    (((continuous_of_discreteTopology : Continuous (fun a : ZMod 2 => a + b))).continuousAt.comp
      (T.continuousAt hz).snd)
noncomputable def bpy (c : A.aAa)
    {x y : A.asf} (p : Path x y) : ZMod 2 :=
  c.cEh (c.isCoveringMap.liftPath p.toContinuousMap (c.cVg x 0) p.source 1)
theorem dXV (c : A.aAa)
    {x y : A.asf} (p : Path x y)
    {a b : c.bundle.TotalSpace} (L : Path a b)
    (hL : ∀ t, c.bundle.proj (L t) = p t) :
    c.bpy p = c.cEh b - c.cEh a := by
  let M : C(unitInterval, c.bundle.TotalSpace) :=
    ⟨fun t => c.f6Q (-c.cEh a) (L t),
      (c.aaAa _).comp L.continuous⟩
  have ha : a.proj = x := by simpa using hL 0
  have hzero : M 0 = c.cVg x 0 := by
    change c.f6Q (-c.cEh a) (L 0) = _
    rw [L.source]
    simp only [f6Q, add_neg_cancel, ha]
  have heq : M = c.isCoveringMap.liftPath p.toContinuousMap (c.cVg x 0) p.source :=
    (c.isCoveringMap.eq_liftPath_iff' p.source).mpr ⟨funext hL, hzero⟩
  change c.cEh
    (c.isCoveringMap.liftPath p.toContinuousMap (c.cVg x 0) p.source 1) = _
  rw [← heq]
  change c.cEh (L 1) + -c.cEh a = _
  rw [L.target, sub_eq_add_neg]
theorem aaAb (c : A.aAa) (x : A.asf) :
    c.bpy (Path.refl x) = 0 := by
  simpa only [sub_self] using c.dXV (Path.refl x)
    (Path.refl (c.cVg x 0)) (fun _ => rfl)
theorem mHX (c : A.aAa)
    {x y z : A.asf} (p : Path x y) (q : Path y z) :
    c.bpy (p.trans q) = c.bpy p + c.bpy q := by
  let L := c.isCoveringMap.liftPath p.toContinuousMap (c.cVg x 0) p.source
  have hL (t) : c.bundle.proj (L t) = p t :=
    congr_fun (c.isCoveringMap.liftPath_lifts p.toContinuousMap (c.cVg x 0) p.source) t
  have hLy : q 0 = c.bundle.proj (L 1) := q.source.trans
    ((hL 1).trans p.target).symm
  let M := c.isCoveringMap.liftPath q.toContinuousMap (L 1) hLy
  have hM (t) : c.bundle.proj (M t) = q t :=
    congr_fun (c.isCoveringMap.liftPath_lifts q.toContinuousMap (L 1) hLy) t
  let LP : Path (c.cVg x 0) (L 1) :=
    ⟨L, c.isCoveringMap.liftPath_zero p.toContinuousMap (c.cVg x 0) p.source, rfl⟩
  let MP : Path (L 1) (M 1) :=
    ⟨M, c.isCoveringMap.liftPath_zero q.toContinuousMap (L 1) hLy, rfl⟩
  have hLM (t) : c.bundle.proj ((LP.trans MP) t) = (p.trans q) t := by
    simp only [Path.trans_apply]
    split_ifs <;> first | exact hL _ | exact hM _
  have ajC := c.dXV (p.trans q) (LP.trans MP) hLM
  change c.bpy (p.trans q) = c.cEh (M 1) - 0 at ajC
  rw [sub_zero] at ajC
  have hq := c.dXV q MP hM
  change c.bpy (p.trans q) = c.cEh (L 1) + c.bpy q
  exact ajC.trans (by rw [hq]; abel)
theorem aaAc (c : A.aAa)
    {x y : A.asf} {p q : Path x y} (h : p.Homotopic q) :
    c.bpy p = c.bpy q :=
  congrArg c.cEh
    (c.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel h
      (c.cVg x 0) p.source q.source)
end PreAbstractSimplicialComplex.aAa
end
section
open Set Geometry bnj
namespace PoincareMT.aY.a2b
variable {V I : Type*} [Fintype V] [Fintype I] [Qe V] [Qe I]
abbrev Coordinate (V I : Type*) := V ⊕ (I × Bool)
abbrev Ambient (V I : Type*) := Coordinate V I → ℝ
noncomputable def vertex (v : V) : Ambient V I := Pi.single (Sum.inl v) 1
noncomputable def e0a (i : I) (b : Bool) : Ambient V I :=
  Pi.single (Sum.inr (i, b)) 1
def arm (ends : I → Bool → V) (i : I) (b : Bool) : Set (Ambient V I) :=
  aSo {Sum.inl (ends i b), Sum.inr (i, b)}
def bridge (i : I) : Set (Ambient V I) :=
  aSo {Sum.inr (i, false), Sum.inr (i, true)}
def edge (ends : I → Bool → V) (i : I) : Set (Ambient V I) :=
  arm ends i false ∪ bridge i ∪ arm ends i true
def carrier (ends : I → Bool → V) : Set (Ambient V I) :=
  Set.range vertex ∪ ⋃ i, edge ends i
private theorem qMg {J : Type*} [Fintype J] [Qe J] (a b : J) :
    aSo {a, b} = segment ℝ (Pi.single a 1) (Pi.single b 1) := by
  rw [f5x]
  simp only [Finset.coe_pair, image_pair, convexHull_pair]
theorem kb4 (ends : I → Bool → V) (i : I) (b : Bool) :
    arm ends i b = segment ℝ (vertex (ends i b)) (e0a i b) :=
  qMg _ _
theorem aanC (i : I) :
    (bridge i : Set (Ambient V I)) =
      segment ℝ (e0a i false) (e0a i true) := qMg _ _
theorem fsA (ends : I → Bool → V) (v : V) :
    vertex v ∈ carrier ends := Or.inl ⟨v, rfl⟩
theorem eZ5 (ends : I → Bool → V) (i : I) :
    edge ends i ⊆ carrier ends := fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
theorem mCQ (ends : I → Bool → V) (i : I) (b : Bool) :
    e0a i b ∈ edge ends i := by
  cases b
  · exact Or.inl (Or.inl ((kb4 ends i false).symm ▸ right_mem_segment _ _ _))
  · exact Or.inr ((kb4 ends i true).symm ▸ right_mem_segment _ _ _)
noncomputable def edgePath (ends : I → Bool → V) (i : I) :
    Path (⟨vertex (ends i false), fsA ends _⟩ : carrier ends)
      ⟨vertex (ends i true), fsA ends _⟩ := by
  let u : carrier ends := ⟨e0a i false,
    eZ5 ends i (mCQ ends i false)⟩
  let v : carrier ends := ⟨e0a i true,
    eZ5 ends i (mCQ ends i true)⟩
  have h₀ : segment ℝ (vertex (ends i false)) (u : Ambient V I) ⊆ carrier ends := by
    rw [← kb4]
    exact fun _ hx => eZ5 ends i (Or.inl (Or.inl hx))
  have h₁ : segment ℝ (u : Ambient V I) (v : Ambient V I) ⊆ carrier ends := by
    rw [← aanC]
    exact fun _ hx => eZ5 ends i (Or.inl (Or.inr hx))
  have h₂ : segment ℝ (v : Ambient V I) (vertex (ends i true)) ⊆ carrier ends := by
    rw [segment_symm, ← kb4]
    exact fun _ hx => eZ5 ends i (Or.inr hx)
  exact ((Path.cU9 _ _ u h₀).trans (Path.cU9 _ u v h₁)).trans
    (Path.cU9 _ v _ h₂)
theorem aanD (ends : I → Bool → V) (i : I) :
    (edgePath ends i 0 : Ambient V I) = vertex (ends i false) :=
  congrArg Subtype.val (edgePath ends i).source
theorem aanE (ends : I → Bool → V) (i : I) :
    (edgePath ends i 1 : Ambient V I) = vertex (ends i true) :=
  congrArg Subtype.val (edgePath ends i).target
end PoincareMT.aY.a2b
end
section
open Set Geometry
namespace PoincareMT.aY
theorem mDN
    {E : Type*} [Qa E] [Qb ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (x : E) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      J.space = connectedComponentIn K.space x := by
  let C := connectedComponentIn K.space x
  let J : SimplicialComplex ℝ E := {
    faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ C}
    indep := fun hs => K.indep hs.1
    isRelLowerSet_faces := by
      intro s hs
      refine ⟨K.nonempty_of_mem_faces hs.1,?_⟩
      intro t hts ht
      exact ⟨K.down_closed hs.1 hts ht,(convexHull_mono hts).trans hs.2⟩
    inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨J,hK.subset (fun _ hs => hs.1),?_⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨s,hs,hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    exact hs.2 hys
  · intro y hy
    obtain ⟨s,hs,hys⟩ := SimplicialComplex.mem_space_iff.mp
      (connectedComponentIn_subset K.space x hy)
    have hsub := (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
      hys (K.convexHull_subset_space hs)
    rw [← connectedComponentIn_eq hy] at hsub
    exact SimplicialComplex.mem_space_iff.mpr ⟨s,⟨hs,hsub⟩,hys⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (G H : SimplicialComplex ℝ E)
theorem qUW (hG : G.faces.Finite) (hHG : H ≤ G)
    (v : H.vertices)
    (hdegree : (H.lJ.pZ.neighborSet v).ncard =
      (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard) :
    Subtype.val '' H.lJ.pZ.neighborSet v =
      Subtype.val '' G.lJ.pZ.neighborSet
        ⟨v.val, hHG v.property⟩ := by
  rw [H.iPn, G.iPn]
  have ace : H.aaQ {v.val} ≤ G.aaQ {v.val} :=
    fun a ha => ⟨hHG ha.1, ha.2.1, hHG ha.2.2⟩
  have aeu : (H.aaQ {v.val}).vertices ⊆ (G.aaQ {v.val}).vertices :=
    fun _ hx => ace hx
  have hfinite : G.vertices.Finite := hG.preimage Finset.singleton_injective.injOn
  refine Set.eq_of_subset_of_ncard_le aeu ?_ ?_
  · simpa only [H.cpl, G.cpl] using
      hdegree.ge
  · exact hfinite.subset fun _ hx => (G.cwm {v.val} hx).1
theorem qUX (hG : G.faces.Finite) (hHG : H ≤ G)
    (hdegree : ∀ v : H.vertices,
      (H.lJ.pZ.neighborSet v).ncard =
        (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard)
    (D : H.lJ.pZ.ConnectedComponent) :
    ∃ D₀ : G.lJ.pZ.ConnectedComponent,
      Subtype.val '' D.supp = Subtype.val '' D₀.supp ∧
      Subtype.val '' {v : H.vertices | v ∈ D.supp ∧
        (H.lJ.pZ.neighborSet v).ncard = 1} =
      Subtype.val '' {v : G.vertices | v ∈ D₀.supp ∧
        (G.lJ.pZ.neighborSet v).ncard = 1} := by
  have bUS := G.qUW H hG hHG
  have hadj (v w : H.vertices) : H.lJ.pZ.Adj v w ↔
      G.lJ.pZ.Adj ⟨v.val, hHG v.property⟩
        ⟨w.val, hHG w.property⟩ := by
    constructor
    · intro h
      obtain ⟨z, hz, heq⟩ := (bUS v (hdegree v)).subset ⟨w, h, rfl⟩
      have heq' : z = ⟨w.val, hHG w.property⟩ := Subtype.ext heq
      exact heq' ▸ hz
    · intro h
      obtain ⟨z, hz, heq⟩ := (bUS v (hdegree v)).symm.subset
        ⟨⟨w.val, hHG w.property⟩, h, rfl⟩
      have heq' : z = w := Subtype.ext heq
      exact heq' ▸ hz
  let f : H.lJ.pZ →g G.lJ.pZ :=
    ⟨fun v => ⟨v.val, hHG v.property⟩, fun {v w} h => (hadj v w).mp h⟩
  have hclosed (v w : G.vertices) (hv : v.val ∈ H.vertices)
      (hvw : G.lJ.pZ.Adj v w) : w.val ∈ H.vertices := by
    obtain ⟨z, _, hz⟩ := (bUS ⟨v.val, hv⟩ (hdegree ⟨v.val, hv⟩)).symm.subset
      ⟨w, hvw, rfl⟩
    exact hz ▸ z.property
  have hreach (v w : G.vertices) (hr : G.lJ.pZ.Reachable v w) :
      v.val ∈ H.vertices → w.val ∈ H.vertices := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact id
    | @cons v z w hadj p ih => exact fun hv => ih (hclosed v z hv hadj)
  obtain ⟨v, hv⟩ := D.nonempty_supp
  let D₀ := G.lJ.pZ.connectedComponentMk (f v)
  have hv₀ : f v ∈ D₀.supp := rfl
  have aas (w : G.vertices) (hw : w ∈ D₀.supp) : w.val ∈ H.vertices :=
    hreach (f v) w (D₀.reachable_of_mem_supp hv₀ hw) v.property
  let back : D₀.toSimpleGraph →g H.lJ.pZ :=
    ⟨fun w => ⟨w.val.val, aas w.val w.property⟩,
      fun {w z} h => (hadj _ _).mpr h⟩
  have hmem (w : H.vertices) : w ∈ D.supp ↔ f w ∈ D₀.supp := by
    constructor
    · intro hw
      exact SimpleGraph.ConnectedComponent.sound ((D.reachable_of_mem_supp hw hv).map f)
    · intro hw
      have hr := (D₀.reachable_toSimpleGraph hw hv₀).map back
      have hr' : H.lJ.pZ.Reachable w v := hr
      exact (SimpleGraph.ConnectedComponent.sound hr').trans hv
  refine ⟨D₀, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨f w, (hmem w).mp hw, rfl⟩
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨⟨w.val, aas w hw⟩, (hmem _).mpr hw, rfl⟩
  · apply Subset.antisymm
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨f w, ⟨(hmem w).mp hw.1, (hdegree w).symm.trans hw.2⟩, rfl⟩
    · rintro x ⟨w, hw, rfl⟩
      let w' : H.vertices := ⟨w.val, aas w hw.1⟩
      exact ⟨w', ⟨(hmem w').mpr hw.1, (hdegree w').trans hw.2⟩, rfl⟩
theorem aaMg (hG : G.faces.Finite) (hHG : H ≤ G)
    (hdegree : ∀ v : H.vertices,
      (H.lJ.pZ.neighborSet v).ncard =
        (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard)
    (R : Set E)
    (h : ¬ ∃ D : G.lJ.pZ.ConnectedComponent,
      (∃ v : D, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ D.supp ∧
        (G.lJ.pZ.neighborSet v).ncard = 1} ⊆ R) :
    ¬ ∃ D : H.lJ.pZ.ConnectedComponent,
      (∃ v : D, (H.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : H.vertices | v ∈ D.supp ∧
        (H.lJ.pZ.neighborSet v).ncard = 1} ⊆ R := by
  rintro ⟨D, ⟨v, hv⟩, hR⟩
  obtain ⟨D₀, _, heq⟩ := G.qUX H hG hHG hdegree D
  have bJC : (v.val : E) ∈ Subtype.val '' {w : G.vertices | w ∈ D₀.supp ∧
      (G.lJ.pZ.neighborSet w).ncard = 1} :=
    heq.subset ⟨v.val, ⟨v.property, hv⟩, rfl⟩
  obtain ⟨w, hw, _⟩ := bJC
  exact h ⟨D₀, ⟨⟨w, hw.1⟩, hw.2⟩, heq ▸ hR⟩
theorem mFX
    {F : Type*} [Qa F] [Qb ℝ F]
    (hG : G.faces.Finite) (hHG : H ≤ G)
    (hdegree : ∀ v : H.vertices,
      (H.lJ.pZ.neighborSet v).ncard =
        (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard)
    (s : Finset F) (A : F →ᴬ[ℝ] E)
    (h : ∀ a : Finset F, a ⊆ s → a.card = 2 →
      ¬ ∃ D : G.lJ.pZ.ConnectedComponent,
        (∃ v : D, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ D.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set F))) :
    ∀ a : Finset F, a ⊆ s → a.card = 2 →
      ¬ ∃ D : H.lJ.pZ.ConnectedComponent,
        (∃ v : D, (H.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : H.vertices | v ∈ D.supp ∧
          (H.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set F)) := by
  intro a ha hac
  exact G.aaMg H hG hHG hdegree _ (h a ha hac)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qe E]
    (G : SimplicialComplex ℝ E) {A B : Set E}
omit [Qe E] in
theorem mK4
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : G.space ⊆ A ∪ B) {s : Finset E} (hs : s ∈ G.faces)
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hxA : x ∈ A) :
    convexHull ℝ (s : Set E) ⊆ A := by
  intro y hy
  rcases hcover (G.convexHull_subset_space hs hy) with hyA | hyB
  · exact hyA
  · obtain ⟨z, hz, hzA, hzB⟩ := isPreconnected_closed_iff.mp
      (convex_convexHull ℝ (s : Set E)).isPreconnected A B hA hB
      (fun z hz => hcover (G.convexHull_subset_space hs hz)) ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
    exact False.elim (disjoint_left.mp hdis hzA hzB)
omit [Qe E] in
theorem aaMv
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : G.space ⊆ A ∪ B) :
    (G.ayT A).space = G.space ∩ A := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := G.nonempty_of_mem_faces hs.1
    exact ⟨G.convexHull_subset_space hs.1 hxs,
      G.mK4 hA hB hdis hcover hs.1
        (subset_convexHull ℝ _ hv) (hs.2 v hv) hxs⟩
  · rintro ⟨hx, hxA⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine mem_space_iff.mpr ⟨s, ⟨hs, ?_⟩, hxs⟩
    intro v hv
    exact G.mK4 hA hB hdis hcover hs hxs hxA
      (subset_convexHull ℝ _ hv)
omit [Qe E] in
theorem aaMw
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : G.space ⊆ A ∪ B) {s t : Finset E}
    (hs : s ∈ (G.ayT A).faces) (ht : t ∈ G.faces) (hst : s ⊆ t) :
    t ∈ (G.ayT A).faces := by
  obtain ⟨v, hv⟩ := G.nonempty_of_mem_faces hs.1
  refine ⟨ht, fun w hw => ?_⟩
  exact G.mK4 hA hB hdis hcover ht
    (subset_convexHull ℝ _ (hst hv)) (hs.2 v hv) (subset_convexHull ℝ _ hw)
theorem aaMx
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : G.space ⊆ A ∪ B) {p : E} (hp : p ∈ (G.ayT A).vertices) :
    (G.ayT A).aaQ {p} = G.aaQ {p} := by
  apply SimplicialComplex.ext
  ext t
  change (t ∈ (G.ayT A).faces ∧ Disjoint {p} t ∧
      {p} ∪ t ∈ (G.ayT A).faces) ↔
    (t ∈ G.faces ∧ Disjoint {p} t ∧ {p} ∪ t ∈ G.faces)
  constructor
  · exact fun ht => ⟨ht.1.1, ht.2.1, ht.2.2.1⟩
  · intro ht
    have aEF := G.aaMw hA hB hdis hcover
      hp ht.2.2 Finset.subset_union_left
    exact ⟨(G.ayT A).down_closed aEF Finset.subset_union_right
      (G.nonempty_of_mem_faces ht.1), ht.2.1, aEF⟩
theorem aaMy
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hcover : G.space ⊆ A ∪ B) (v : (G.ayT A).vertices) :
    ((G.ayT A).lJ.pZ.neighborSet v).ncard =
      (G.lJ.pZ.neighborSet
        ⟨v.val, G.ciX A v.property⟩).ncard := by
  rw [(G.ayT A).cpl, G.cpl,
    G.aaMx hA hB hdis hcover v.property]
theorem mIT
    {X : Type*} [Qg X] (hG : G.faces.Finite)
    (f : E → X) (hf : Qh f G.space) {P Q : Set X}
    (hP : IsClosed P) (hQ : IsClosed Q) (hdis : Disjoint P Q)
    (hcover : f '' G.space ⊆ P ∪ Q) :
    ∃ (H : SimplicialComplex ℝ E) (hHG : H ≤ G), H.faces.Finite ∧
      H.space = G.space ∩ f ⁻¹' P ∧ f '' H.space = (f '' G.space) ∩ P ∧
      ∀ v : H.vertices,
        (H.lJ.pZ.neighborSet v).ncard =
          (G.lJ.pZ.neighborSet
            ⟨v.val, hHG v.property⟩).ncard := by
  let A := G.space ∩ f ⁻¹' P
  let B := G.space ∩ f ⁻¹' Q
  have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed
    (G.adC hG).isClosed hP
  have hBc : IsClosed B := hf.preimage_isClosed_of_isClosed
    (G.adC hG).isClosed hQ
  have hAB : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hdis hx.2 hy.2
  have hcov : G.space ⊆ A ∪ B := by
    intro x hx
    rcases hcover ⟨x, hx, rfl⟩ with hp | hq
    · exact Or.inl ⟨hx, hp⟩
    · exact Or.inr ⟨hx, hq⟩
  have oD : (G.ayT A).space = G.space ∩ f ⁻¹' P := by
    rw [G.aaMv hAc hBc hAB hcov]
    exact inter_eq_right.mpr inter_subset_left
  refine ⟨G.ayT A, G.ciX A,
    G.bUR A hG, oD, ?_, ?_⟩
  · rw [oD, image_inter_preimage]
  · exact G.aaMy hAc hBc hAB hcov
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E Y : Type*} [Qa E] [Qb ℝ E]
  [Qg Y] [T1Space Y]
theorem m9z (K : SimplicialComplex ℝ E)
    {f : E → Y} (hc : Qh f K.space) {D : Set Y} (hD : D.Finite)
    (hf : MapsTo f K.space D) {s : Finset E} (hs : s ∈ K.faces)
    {x y : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) : f x = f y := by
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.constant_of_mapsTo
    hD.isDiscrete (hc.mono (K.convexHull_subset_space hs))
    (fun _ hz => hf (K.convexHull_subset_space hs hz)) hx hy
theorem i0d (K : SimplicialComplex ℝ E)
    {f : E → Y} (hc : Qh f K.space) {D : Set Y} (hD : D.Finite)
    (hf : MapsTo f K.space D) (a : Y) :
    (K.ayT {x | f x = a}).space = K.space ∩ f ⁻¹' {a} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (K.ayT {x | f x = a}).mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
    refine ⟨K.convexHull_subset_space hs.1 hxs, ?_⟩
    exact (K.m9z hc hD hf hs.1 hxs
      (subset_convexHull ℝ _ hv)).trans (hs.2 v hv)
  · rintro ⟨hx, hxa⟩
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
    apply (K.ayT {x | f x = a}).mem_space_iff.mpr
    refine ⟨s, ⟨hs, ?_⟩, hxs⟩
    intro v hv
    exact (K.m9z hc hD hf hs
      (subset_convexHull ℝ _ hv) hxs).trans hxa
theorem ab1i (K : SimplicialComplex ℝ E)
    {f : E → Y} (hc : Qh f K.space) (a b : Y)
    (hf : MapsTo f K.space ({a, b} : Set Y)) :
    K.space = (K.ayT {x | f x = a}).space ∪
      (K.ayT {x | f x = b}).space := by
  rw [K.i0d hc ((finite_singleton b).insert a) hf a,
    K.i0d hc ((finite_singleton b).insert a) hf b]
  ext x
  constructor
  · intro hx
    rcases hf hx with ha | hb
    · exact Or.inl ⟨hx, ha⟩
    · exact Or.inr ⟨hx, hb⟩
  · rintro (hx | hx)
    · exact hx.1
    · exact hx.1
theorem abZ1 (K : SimplicialComplex ℝ E)
    {f : E → Y} (hc : Qh f K.space) {D : Set Y} (hD : D.Finite)
    (hf : MapsTo f K.space D) (a : Y) :
    IsClopen {x : K.space | f x = a} := by
  have rqd : Continuous (fun x : K.space => f x) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  refine ⟨isClosed_singleton.preimage rqd, ?_⟩
  have abZ : IsClosed (D \ {a}) := (hD.subset sdiff_subset).isClosed
  have oW : {x : K.space | f x = a} =
      ((fun x : K.space => f x) ⁻¹' (D \ {a}))ᶜ := by
    ext x
    constructor
    · intro hx hnot
      exact hnot.2 hx
    · intro hx
      by_contra hne
      exact hx ⟨hf x.property, hne⟩
  rw [oW]
  exact (abZ.preimage rqd).isOpen_compl
theorem ab1j (K : SimplicialComplex ℝ E)
    {f : E → Y} (hc : Qh f K.space) {D : Set Y} (hD : D.Finite)
    (hf : MapsTo f K.space D) (w : Y → ℝ) :
    K.n9 (fun x => w (f x)) := by
  intro s hs
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨ContinuousAffineMap.const ℝ E (w (f v)), ?_⟩
  intro x hx
  exact congrArg w (K.m9z hc hD hf hs hx
    (subset_convexHull ℝ _ hv))
theorem ab1k (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {f : E → Y} (hc : Qh f K.space)
    {D : Set Y} (hD : D.Finite) (hf : MapsTo f K.space D) (w : Y → ℝ) :
    fF (fun x => w (f x)) K.space :=
  (K.ab1j hc hD hf w).afb hK
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsj
    {E : Type*} [Qa E] [Qb ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2)
    {z : E → ℝ} (hz : K.n9 z) {c : ℝ}
    (hreg : ∀ v ∈ K.vertices, z v ≠ c) : (K.space ∩ {x | z x = c}).Finite := by
  classical
  have n8 (s : Finset E) (hs : s ∈ K.faces) :
      (convexHull ℝ (s : Set E) ∩ {x | z x = c}).Finite := by
    obtain ⟨A, hA⟩ := hz s hs
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    have hbound := hcard s hs
    rcases (show s.card = 1 ∨ s.card = 2 by omega) with hs1 | hs2
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hs1
      apply (finite_singleton p).subset
      simpa only [Finset.coe_singleton, convexHull_singleton] using
        (inter_subset_left : convexHull ℝ (({p} : Finset E) : Set E) ∩ {x | z x = c} ⊆ _)
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hs2
      let B : E →ᵃ[ℝ] ℝ := A.toAffineMap - AffineMap.const ℝ E c
      have hB (x : E) (hx : x ∈ convexHull ℝ (({p, q} : Finset E) : Set E)) :
          B x = z x - c := by change A x - c = z x - c; rw [← hA hx]
      by_cases hdiff : B p ≠ B q
      · apply Set.Subsingleton.finite
        intro x hx y hy
        have w8 {w : E} (hw : w ∈ convexHull ℝ (({p, q} : Finset E) : Set E)) :
            w ∈ affineSpan ℝ ({p, q} : Set E) :=
          convexHull_subset_affineSpan _ (by simpa only [Finset.coe_pair] using hw)
        have hx0 : B x = 0 := by rw [hB x hx.1, hx.2, sub_self]
        have hy0 : B y = 0 := by rw [hB y hy.1, hy.2, sub_self]
        exact (B.eBm hdiff (w8 hx.1) hx0).trans
          (B.eBm hdiff (w8 hy.1) hy0).symm
      · have heq := not_not.mp hdiff
        have hempty : convexHull ℝ (({p, q} : Finset E) : Set E) ∩ {x | z x = c} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have aPP : x ∈ segment ℝ p q := by simpa only [Finset.coe_pair, convexHull_pair] using hx.1
          have himage := mem_image_of_mem B aPP
          rw [image_segment, ← heq, segment_same, mem_singleton_iff] at himage
          have hpH : p ∈ convexHull ℝ (({p, q} : Finset E) : Set E) :=
            subset_convexHull ℝ _ (by simp)
          have hpV : p ∈ K.vertices := K.down_closed hs (by simp) (Finset.singleton_nonempty p)
          have hzpc : z p = c := by rw [hB x hx.1, hB p hpH, hx.2] at himage; linarith
          exact hreg p hpV hzpc
        rw [hempty]
        exact finite_empty
  apply (hK.biUnion n8).subset
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx.1
  exact mem_iUnion₂.mpr ⟨s, hs, hxs, hx.2⟩
theorem acsl
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    {S : Set E} {z : E → ℝ} (hz : fF z S)
    (lines : Finset (AffineSubspace ℝ E))
    (hdim : ∀ A ∈ lines, Module.finrank ℝ A.direction ≤ 1)
    (hcover : ∀ x ∈ S, ∃ A ∈ lines, x ∈ A)
    {a b : ℝ} (hab : a < b) :
    ∃ (c : ℝ) (K : SimplicialComplex ℝ E),
      c ∈ Ioo a b ∧ K.faces.Finite ∧ K.space = S ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧ K.n9 z ∧
      (∀ v ∈ K.vertices, z v ≠ c) ∧ (S ∩ {x | z x = c}).Finite ∧
      ∀ x ∈ S ∩ {x | z x = c}, ∃ s ∈ K.faces, s.card = 2 ∧
        x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨K, hK, hKs, q7⟩ := hz
  have hcard : ∀ s ∈ K.faces, s.card ≤ 2 := fun _ hs =>
    K.cLB lines hdim (fun x hx => hcover x (hKs.subset hx)) hs
  obtain ⟨c, hc, ls4⟩ := (Ioo_infinite hab).exists_notMem_finite
    ((K.asy hK).image z)
  have hreg (v : E) (hv : v ∈ K.vertices) : z v ≠ c :=
    fun heq => ls4 ⟨v, hv, heq⟩
  have hfinite := acsj K hK hcard q7 hreg
  refine ⟨c, K, hc, hK, hKs, hcard, q7, hreg, hKs ▸ hfinite, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.aYl hK (hKs.symm.subset hx.1)
  refine ⟨s, hs, ?_, hxs⟩
  have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hbound := hcard s hs
  by_contra hn
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  have hxv : x = v := by
    simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
      using intrinsicInterior_subset hxs
  exact hreg v hs (hxv ▸ hx.2)
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.cwR [FiniteDimensional ℝ F]
    (hf : K.n9 f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ Module.finrank ℝ F + 1 := by
  classical
  let L := hf.afc hi
  have hsL : s.image f ∈ L.faces :=
    (hf.aNm hi (K.subset_space hs)).mpr hs
  have hcard := (L.indep hsL).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have himage : (s.image f).card = s.card :=
    Finset.card_image_iff.mpr (hi.mono (K.subset_space hs))
  simpa only [Fintype.card_coe, himage] using hcard
theorem n9.q1p [Qe F]
    (hf : K.n9 f) (hi : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    {t : Finset F} (ht : t ∈ (hf.afc hi).faces)
    (hst : s.image f ⊆ t) {n : ℕ} (htcard : t.card = n) :
    ∃ u ∈ K.faces, s ⊆ u ∧ u.card = n ∧ u.image f = t := by
  rw [hf.aq0] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu, ?_, ?_, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ :=
      Finset.mem_image.mp (hst (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact hi (K.subset_space hu hy) (K.subset_space hs hx) hyx ▸ hy
  · exact (Finset.card_image_iff.mpr (hi.mono (K.subset_space hu))).symm.trans htcard
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem acc1 :
    ¬ IsOfFinOrder (G := FundamentalGroup (AddCircle p) 0)
      (Path.Homotopic.Quotient.mk (bGW p)) := by
  let e := PoincareMT.aY.acr.gcR
    p (Fact.out : 0 < p) 0
  intro h
  have hfin : IsOfFinOrder (e (Path.Homotopic.Quotient.mk (bGW p))) :=
    (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mpr h
  exact nch p (e.injective (hfin.eq_one'.trans e.map_one.symm))
end AddCircle
namespace PoincareMT.aY
variable {X : Type*} [Qg X] {p : ℝ} [Fact (0 < p)]
theorem accS
    (f : C(AddCircle p, X)) (r : C(X, AddCircle p))
    (h : Function.LeftInverse r f) :
    ¬ IsOfFinOrder (G := FundamentalGroup X (f 0)) (Path.Homotopic.Quotient.mk
      ((AddCircle.bGW p).map f.continuous)) := by
  have hinj := FundamentalGroup.dJ2 f r h 0
  exact fun hf => AddCircle.acc1 p
    ((Function.Injective.isOfFinOrder_iff (f := FundamentalGroup.map f 0) hinj).mp hf)
namespace buA
end buA
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
theorem iLC :
    Set.MapsTo (bni 1 a ha ha1)
      (Metric.ball 0 2) (Metric.ball 0 2) := by
  intro x hx
  have hmem : bni 1 a ha ha1 x ∈ Metric.ball 0 (1 + a) := by
    rw [← gPU ha ha1]
    exact Set.mem_image_of_mem _ hx
  exact Metric.ball_subset_ball (by linarith) hmem
variable {A : l5.{u}} (B : ahm A)
noncomputable def coE : ahm A := by
  let e := bni 1 a ha ha1
  let f := B.map ∘ e
  let g := e.symm ∘ B.inverse
  have hf : Qd (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    B.agA.comp e.contMDiff.contMDiffOn (iLC ha ha1)
  have hsub : f '' Metric.ball 0 2 ⊆ B.map '' Metric.ball 0 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_image_of_mem _ (iLC ha ha1 hx)
  have hg : Qd (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    e.symm.contMDiff.comp_contMDiffOn (B.yF.mono hsub)
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro x hx
    change e.symm (B.inverse (B.map (e x))) = x
    rw [B.tA (iLC ha ha1 hx), e.symm_apply_apply]
  exact {
    map := f
    inverse := g
    agA := hf
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg f (hleft hx)
    open_embedding := dW2 Metric.isOpen_ball hf hg hleft }
theorem aai0 (x : cZ) :
    (coE ha ha1 B).map x =
      B.map (bni 1 a ha ha1 x) := rfl
theorem dW9 :
    (coE ha ha1 B).closedBall = B.closedBall := by
  change (B.map ∘ bni 1 a ha ha1) '' Metric.closedBall 0 1 =
    B.map '' Metric.closedBall 0 1
  rw [Set.image_comp, kaW ha ha1]
theorem kba :
    (coE ha ha1 B).map '' Metric.ball 0 2 =
      B.map '' Metric.ball 0 (1 + a) := by
  change (B.map ∘ bni 1 a ha ha1) '' Metric.ball 0 2 = _
  rw [Set.image_comp, gPU ha ha1]
theorem aafC :
    (coE ha ha1 B).map 0 = B.map 0 := by
  change B.map (bwF (dfO 1 a ha ha1) 0) = B.map 0
  rw [aadn]
theorem iKM (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (coE ha ha1 B).map ((1 + s) • z.val) =
      B.map ((1 + a * s) • z.val) := by
  rw [aai0,
    gPV ha ha1 z (1 + s) (by linarith [hs.1]),
    add_sub_cancel_left]
theorem qFR (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (coE ha ha1 B).map ((1 - s) • z.val) =
      B.map ((1 - a * s) • z.val) := by
  have hs' : -s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [sub_eq_add_neg, mul_neg] using
    iKM ha ha1 B z hs'
end PoincareMT.M38
end
section
universe u v
namespace PoincareMT
variable {n : Nat} {pieces : Fin n -> l5.{u}}
  {A C : l5.{u}}
def aAF.toAssembly (U : aAF pieces C) :
    aAG pieces C where
  initial := C
  disjoint_union := U
  operations := Relation.ReflTransGen.refl
def aAG.tail (S : aAG pieces A)
    (h : bhQ A C) : aAG pieces C where
  initial := S.initial
  disjoint_union := S.disjoint_union
  operations := Relation.ReflTransGen.tail S.operations h
def aAG.trans (S : aAG pieces A)
    (h : Relation.ReflTransGen bhQ A C) :
    aAG pieces C where
  initial := S.initial
  disjoint_union := S.disjoint_union
  operations := Relation.ReflTransGen.trans S.operations h
def aAF.mA9 {m : Nat}
    (U : aAF pieces C) (e : Equiv (Fin m) (Fin n)) :
    aAF (fun i => pieces (e i)) C where
  region i := U.region (e i)
  aKS i := U.aKS (e i)
  by2 i := U.by2 (e i)
  identify i := U.identify (e i)
  pairwise_disjoint i j hij := U.pairwise_disjoint (e i) (e j)
    (fun h => hij (e.injective h))
  cover := (e.surjective.iUnion_comp U.region).trans U.cover
def aAG.mA9 {m : Nat}
    (S : aAG pieces C) (e : Equiv (Fin m) (Fin n)) :
    aAG (fun i => pieces (e i)) C where
  initial := S.initial
  disjoint_union := S.disjoint_union.mA9 e
  operations := S.operations
end PoincareMT
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (B : ahm A)
theorem c4i : IsOpen (B.map '' Metric.ball 0 2) := by
  convert B.open_embedding.isOpen_range using 1
  ext y
  simp only [Set.mem_image, Set.mem_range, Subtype.exists]
  constructor <;> rintro ⟨z, hz, he⟩ <;> exact ⟨z, hz, he⟩
theorem cUV {x : A.carrier} (hx : x ∈ B.map '' Metric.ball 0 2) :
    B.inverse x ∈ Metric.ball 0 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [B.tA hz]
theorem bGR (r : ℝ) (hr : r < 2) :
    IsCompact (B.map '' Metric.closedBall 0 r) :=
  (isCompact_closedBall (0 : cZ) r).image_of_continuousOn
    (B.agA.continuousOn.mono (Metric.closedBall_subset_ball hr))
theorem aagz : B.map 0 ∈ B.closedBall := by
  exact Set.mem_image_of_mem B.map (by simp)
theorem cwb : B.closedBall ⊆ B.map '' Metric.ball 0 2 :=
  Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
theorem gQk {x : A.carrier}
    (hx : x ∈ B.map '' Metric.ball 0 2) :
    x ∈ B.closedBall ↔ ‖B.inverse x‖ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hz' : z ∈ Metric.ball 0 2 := Metric.closedBall_subset_ball (by norm_num) hz
    have jU : B.inverse x = z := by rw [← hzx, B.tA hz']
    rw [jU]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  · intro h
    exact ⟨B.inverse x, by simpa only [Metric.mem_closedBall, dist_zero_right] using h,
      B.z7 hx⟩
noncomputable def cDO (f : cZ → cZ) :
    A.carrier → A.carrier := by
  classical
  exact fun x => if x ∈ B.map '' Metric.ball 0 2 then B.map (f (B.inverse x)) else x
theorem dHw (f : cZ → cZ)
    {x : A.carrier} (hx : x ∈ B.map '' Metric.ball 0 2) :
    cDO B f x = B.map (f (B.inverse x)) := by
  classical
  simp only [cDO, if_pos hx]
theorem eBh (f : cZ → cZ)
    {x : A.carrier} (hx : x ∉ B.map '' Metric.ball 0 2) :
    cDO B f x = x := by
  classical
  simp only [cDO, if_neg hx]
theorem mBL (f : cZ → cZ)
    (hf : ∀ z, 3 / 2 ≤ ‖z‖ → f z = z)
    {x : A.carrier} (hx : x ∉ B.map '' Metric.closedBall 0 (3 / 2)) :
    cDO B f x = x := by
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · have hnorm : 3 / 2 < ‖B.inverse x‖ := by
      by_contra! hn
      exact hx ⟨B.inverse x,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hn, B.z7 hu⟩
    rw [dHw B f hu, hf _ hnorm.le, B.z7 hu]
  · exact eBh B f hu
theorem mBK (f : cZ → cZ)
    {S : Set cZ} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hmap : Set.MapsTo f S (Metric.ball 0 2))
    (o9 : ∀ z, 3 / 2 ≤ ‖z‖ → f z = z)
    (D : Set A.carrier)
    (hD : ∀ x ∈ D, x ∈ B.map '' Metric.ball 0 2 → B.inverse x ∈ S) :
    Qd (𝓡 3) (𝓡 3) ∞ (cDO B f) D := by
  have hfs : Qd (𝓡 3) (𝓡 3) ∞ f S := contMDiffOn_iff_contDiffOn.mpr hf
  intro x hx
  by_cases hu : x ∈ B.map '' Metric.ball 0 2
  · have hs : B.inverse x ∈ S := hD x hx hu
    have hi := B.yF.contMDiffAt ((c4i B).mem_nhds hu)
    have agG := hfs.contMDiffAt (hS.mem_nhds hs)
    have hm := B.agA.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmap hs))
    have hcomp : Qc (𝓡 3) (𝓡 3) ∞
        (fun y => B.map (f (B.inverse y))) x := hm.comp x (agG.comp x hi)
    apply (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(c4i B).mem_nhds hu] with y hy
    exact dHw B f hy
  · have hk : x ∉ B.map '' Metric.closedBall 0 (3 / 2) := by
      intro hk
      exact hu ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num))) hk)
    have hopen := (bGR B (3 / 2) (by norm_num)).isClosed.isOpen_compl
    have hid : Qc (𝓡 3) (𝓡 3) ∞ (id : A.carrier → A.carrier) x := contMDiffAt_id
    apply (hid.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hopen.mem_nhds hk] with y hy
    exact mBL B f o9 hy
end PoincareMT.M38
end
section
open Set Topology Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qIV (A : l5.{u})
    (p : A.carrier) {O : Set A.carrier} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ B : ahm A, B.map 0 = p ∧
      B.map '' Metric.ball 0 2 ⊆ O ∧ B.closedBall ⊆ O := by
  let c := chartAt cZ p
  have hcp : p ∈ c.source := mem_chart_source _ p
  have hV : IsOpen (c.target ∩ c.symm ⁻¹' O) := c.symm.isOpen_inter_preimage hO
  have hpoint : c p ∈ c.target ∩ c.symm ⁻¹' O := by
    refine ⟨c.map_source hcp, ?_⟩
    change c.symm (c p) ∈ O
    rwa [c.left_inv hcp]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpoint)
  let a : ℝ := r / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  let L : cZ → cZ := fun z => c p + a • z
  let R : cZ → cZ := fun z => a⁻¹ • (z - c p)
  have hL : Qi (𝓡 3) (𝓡 3) ∞ L :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.const_smul a))
  have hR : Qi (𝓡 3) (𝓡 3) ∞ R :=
    contMDiff_iff_contDiff.mpr ((contDiff_id.sub contDiff_const).const_smul a⁻¹)
  have hLV {z : cZ} (hz : z ∈ Metric.ball 0 2) :
      L z ∈ c.target ∩ c.symm ⁻¹' O := by
    apply hball
    have hz' : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    change dist (c p + a • z) (c p) < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      a * ‖z‖ < a * 2 := mul_lt_mul_of_pos_left hz' ha
      _ < r := by dsimp only [a]; linarith
  let f : cZ → A.carrier := c.symm ∘ L
  let g : A.carrier → cZ := R ∘ c
  have hf : Qd (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    contMDiffOn_chart_symm.comp hL.contMDiffOn (fun _ hz => (hLV hz).1)
  have hsource : f '' Metric.ball 0 2 ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hLV hz).1
  have hg : Qd (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    hR.comp_contMDiffOn (contMDiffOn_chart.mono hsource)
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro z hz
    change a⁻¹ • (c (c.symm (L z)) - c p) = z
    rw [c.right_inv (hLV hz).1]
    change a⁻¹ • (c p + a • z - c p) = z
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  let B : ahm A := {
    map := f
    inverse := g
    agA := hf
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨z, hz, rfl⟩
      exact congrArg f (hleft hz)
    open_embedding := dW2 Metric.isOpen_ball hf hg hleft }
  have himage : B.map '' Metric.ball 0 2 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hLV hz).2
  refine ⟨B, ?_, himage, ?_⟩
  · change c.symm (c p + a • 0) = p
    simpa only [smul_zero, add_zero] using c.left_inv hcp
  · exact (Set.image_mono (Metric.closedBall_subset_ball (by norm_num))).trans himage
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
noncomputable def bcU (S : l5.{u})
    (U : TopologicalSpace.Opens S.carrier) : l5.{u} where
  carrier := U
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
noncomputable def c4e (S : l5.{u})
    (U : TopologicalSpace.Opens S.carrier) (x : U) :
    ak4 (bcU S U) S Set.univ U := by
  classical
  let inverse : S.carrier → U := fun y => if hy : y ∈ U then ⟨y, hy⟩ else x
  have yQ (y : S.carrier) (hy : y ∈ U) : (inverse y).1 = y := by
    simp [inverse, hy]
  refine
    { map := Subtype.val
      inverse := inverse
      aoi := ?_
      axZ := ?_
      tA := ?_
      z7 := yQ
      agA := contMDiff_subtype_val.contMDiffOn
      yF := ?_ }
  · apply Set.Subset.antisymm
    · rintro y ⟨z, _, rfl⟩
      exact z.property
    · intro y hy
      exact ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩
  · apply Set.eq_univ_of_forall
    intro y
    refine ⟨y.1, y.2, ?_⟩
    apply Subtype.ext
    exact yQ y.1 y.2
  · intro y _
    apply Subtype.ext
    exact yQ y.1 y.2
  · intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U inverse U y).mp
    have h : Qd (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ inverse) U :=
      contMDiffOn_id.congr (fun z hz => yQ z hz)
    exact h y hy
def bDL (S : l5.{u}) (x : S.carrier) :
    TopologicalSpace.Opens S.carrier := by
  let : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) S.carrier
  exact ⟨connectedComponent x, isOpen_connectedComponent⟩
noncomputable def av7 (S : l5.{u}) (x : S.carrier) :
    l5.{u} :=
  bcU S (bDL S x)
noncomputable def eA0 (S : l5.{u})
    (x : S.carrier) :
    ak4 (av7 S x) S Set.univ (connectedComponent x) :=
  c4e S (bDL S x) ⟨x, mem_connectedComponent⟩
theorem eA1 (S : l5.{u}) (x : S.carrier) :
    IsConnected (Set.univ : Set (av7 S x).carrier) := by
  change IsConnected (Set.univ : Set (connectedComponent x))
  let : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact isConnected_univ
theorem kad (S : l5.{u})
    (hS : IsCompact (Set.univ : Set S.carrier)) (x : S.carrier) :
    IsCompact (Set.univ : Set (av7 S x).carrier) := by
  change IsCompact (Set.univ : Set (connectedComponent x))
  let : CompactSpace S.carrier := isCompact_univ_iff.mp hS
  let : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  exact isCompact_univ
theorem dsM (S : l5.{u})
    (hS : IsCompact (Set.univ : Set S.carrier)) :
    Finite (ConnectedComponents S.carrier) := by
  let : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) S.carrier
  let : CompactSpace S.carrier := isCompact_univ_iff.mp hS
  infer_instance
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
noncomputable def dsV : aSY phi → aVW :=
  Function.surjInv (dsU phi).surjective
theorem gQs (p : aSY phi) :
    mq (dsV phi p) = p :=
  Function.surjInv_eq (dsU phi).surjective p
@[instance_reducible]
noncomputable def eBj :
    ChartedSpace cZ (aSY phi) :=
  (bBk phi).chartedSpaceOfRightInverse
    (gQs phi)
theorem aajw (a b : aVW) :
    let e := ((bBk phi).localInverseAt a).trans
      (chartAt cZ a)
    let e' := ((bBk phi).localInverseAt b).trans
      (chartAt cZ b)
    ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
  let sa := (bBk phi).localInverseAt a
  let sb := (bBk phi).localInverseAt b
  let ca := chartAt cZ a
  let cb := chartAt cZ b
  let e := sa.trans ca
  let e' := sb.trans cb
  change ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source
  apply ContMDiffOn.contDiffOn
  intro z hz
  have hz' : z ∈ ca.target ∧ ca.symm z ∈ sa.target ∧
      mq (ca.symm z) ∈ sb.source ∧ sb (mq (ca.symm z)) ∈ cb.source := by
    simpa only [e, e', OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.coe_trans_symm, sa, sb,
      (bBk phi).localInverseAt_symm,
      Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, and_assoc] using hz
  have hca : Qc (𝓡 3) (𝓡 3) ∞ ca.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (ca.open_target.mem_nhds hz'.1)
  have aer : Qc (𝓡 3) (𝓡 3) ∞ (sb ∘ mq) (ca.symm z) :=
    (mCs phi b).contMDiffAt
      ((sb.open_source.preimage (dsU phi).continuous).mem_nhds hz'.2.2.1)
  have hcb : Qc (𝓡 3) (𝓡 3) ∞ cb (sb (mq (ca.symm z))) :=
    contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hz'.2.2.2)
  have hcomp := (hcb.comp z (aer.comp z hca)).contMDiffWithinAt
    (s := (e.symm.trans e').source)
  simpa only [e, e', OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.coe_trans_symm, sa, sb,
    (bBk phi).localInverseAt_symm, Function.comp_assoc]
    using hcomp
theorem fsq :
    letI := eBj phi
    IsManifold (𝓡 3) ∞ (aSY phi) := by
  let := eBj phi
  apply isManifold_of_contDiffOn (𝓡 3) ∞ (aSY phi)
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id,
    Set.inter_univ] using aajw phi
    (dsV phi p) (dsV phi p')
attribute [local instance] eBj fsq
theorem qKN : Qi (𝓡 3) (𝓡 3) ∞ mq := by
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨(dsU phi).continuous.continuousAt, ?_⟩
  let p : aSY phi := mq x
  let a := dsV phi p
  let s := (bBk phi).localInverseAt a
  let c := chartAt cZ a
  have hp : p ∈ s.source ∧ s p ∈ c.source := mem_chart_source cZ p
  have hs : Qc (𝓡 3) (𝓡 3) ∞ (s ∘ mq) x :=
    (mCs phi a).contMDiffAt
      ((s.open_source.preimage (dsU phi).continuous).mem_nhds hp.1)
  have hc : Qc (𝓡 3) (𝓡 3) ∞ c (s p) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp.2)
  change Qc (𝓡 3) (𝓡 3) ∞ (c ∘ (s ∘ mq)) x
  exact hc.comp x hs
theorem kbx (p : aSY phi) :
    Qc (𝓡 3) (𝓡 3) ∞
      ((bBk phi).localInverseAt
        (dsV phi p)) p := by
  let a := dsV phi p
  let s := (bBk phi).localInverseAt a
  let c := chartAt cZ a
  let e := chartAt cZ p
  have hp : p ∈ e.source := mem_chart_source _ p
  have hc : s p ∈ c.source := hp.2
  have hcs : Qc (𝓡 3) (𝓡 3) ∞ c.symm (e p) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have he : Qc (𝓡 3) (𝓡 3) ∞ e p :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hp)
  apply (hcs.comp p he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  exact (c.left_inv hy.2).symm
theorem aajx (a : aVW) :
    Qd (𝓡 3) (𝓡 3) ∞
      ((bBk phi).localInverseAt a)
      ((bBk phi).localInverseAt a).source := by
  let b := (bBk phi).localInverseAt a
  intro p hp
  let s := (bBk phi).localInverseAt
    (dsV phi p)
  have hs : p ∈ s.source := by
    rw [← gQs phi p]
    exact (bBk phi).apply_self_mem_localInverseAt_source
  have heq : mq (s p) = p :=
    (bBk phi).apply_localInverseAt_of_mem hs
  have hb : Qc (𝓡 3) (𝓡 3) ∞ (b ∘ mq) (s p) :=
    (mCs phi a).contMDiffAt
      ((b.open_source.preimage (dsU phi).continuous).mem_nhds (by
        change mq (s p) ∈ b.source
        rw [heq]
        exact hp))
  have hcomp := hb.comp p (kbx phi p)
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [s.open_source.mem_nhds hs] with y hy
  exact congrArg b
    ((bBk phi).apply_localInverseAt_of_mem hy).symm
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
theorem aad8 (x : vG)
    (u v : Qf (𝓡 3) x) :
    cwc.inner (-x)
      (mfderiv (𝓡 3) (𝓡 3) (Neg.neg : vG → vG) x u)
      (mfderiv (𝓡 3) (𝓡 3) (Neg.neg : vG → vG) x v) =
      cwc.inner x u v := by
  let inc : vG → EuclideanSpace ℝ (Fin 4) := Subtype.val
  let neg : vG → vG := Neg.neg
  have hc := mfderiv_comp x
    ((contMDiff_coe_sphere (n := 3) (m := ∞) (-x)).mdifferentiableAt (by simp))
    ((contMDiff_neg_sphere (n := 3) (m := ∞) x).mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 4) (inc ∘ neg) x =
    (mfderiv (𝓡 3) (𝓡 4) inc (-x)).comp (mfderiv (𝓡 3) (𝓡 3) neg x) at hc
  rw [show inc ∘ neg = -inc from rfl, mfderiv_neg] at hc
  simp only [qIu]
  change inner ℝ
    (((mfderiv (𝓡 3) (𝓡 4) inc (-x)).comp (mfderiv (𝓡 3) (𝓡 3) neg x)) u)
    (((mfderiv (𝓡 3) (𝓡 4) inc (-x)).comp (mfderiv (𝓡 3) (𝓡 3) neg x)) v) = _
  rw [← hc]
  simp only [ContinuousLinearMap.neg_apply, inner_neg_neg]
  rfl
variable {Q : Type*} [Qg Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
theorem aad9 (C : bMj Q)
    (x : vG) :
    (mfderiv (𝓡 3) (𝓡 3) C.cover (-x)).comp
      (mfderiv (𝓡 3) (𝓡 3) (Neg.neg : vG → vG) x) =
      mfderiv (𝓡 3) (𝓡 3) C.cover x := by
  have he : C.cover ∘ (Neg.neg : vG → vG) = C.cover := by
    funext y
    exact (C.fibers (-y) y).mpr (Or.inr rfl)
  have hc := mfderiv_comp x
    ((C.aHq.contMDiff (-x)).mdifferentiableAt (by simp))
    ((contMDiff_neg_sphere (n := 3) (m := ∞) x).mdifferentiableAt (by simp))
  rw [he] at hc
  exact hc.symm
theorem aaea (C : bMj Q)
    (x y : vG) (hxy : C.cover x = C.cover y)
    (u v : Qf (𝓡 3) x) (u' v' : Qf (𝓡 3) y)
    (hu : mfderiv (𝓡 3) (𝓡 3) C.cover x u = mfderiv (𝓡 3) (𝓡 3) C.cover y u')
    (hv : mfderiv (𝓡 3) (𝓡 3) C.cover x v = mfderiv (𝓡 3) (𝓡 3) C.cover y v') :
    cwc.inner x u v = cwc.inner y u' v' := by
  have hi (z : vG) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) C.cover z) :=
    (C.aHq.mfderivToContinuousLinearEquiv (by simp) z).injective
  rcases (C.fibers x y).mp hxy with h | h
  · subst y
    rw [hi x hu, hi x hv]
  · subst x
    let A := mfderiv (𝓡 3) (𝓡 3) (Neg.neg : vG → vG) y
    have hA (w : Qf (𝓡 3) y) :
        mfderiv (𝓡 3) (𝓡 3) C.cover (-y) (A w) =
          mfderiv (𝓡 3) (𝓡 3) C.cover y w :=
      congrArg (fun L => L w) (aad9 C y)
    have heu : u = A u' := hi (-y) (hu.trans (hA u').symm)
    have hev : v = A v' := hi (-y) (hv.trans (hA v').symm)
    rw [heu, hev]
    exact aad8 y u' v'
theorem qIv (C : bMj Q) :
    ∃ g : RiemannianMetric 3 Q,
      ∀ (x : vG) (u v : Qf (𝓡 3) x),
        cwc.inner x u v = g.inner (C.cover x)
          (mfderiv (𝓡 3) (𝓡 3) C.cover x u) (mfderiv (𝓡 3) (𝓡 3) C.cover x v) := by
  obtain ⟨g, hg, _⟩ := Poincare.Gluing.eoe
    (A := Unit) (P := fun _ => vG)
    (fun _ => cwc) (fun _ => C.cover) (fun _ => C.aHq)
    (fun y => by obtain ⟨x, hx⟩ := C.surjective y; exact ⟨(), x, hx⟩)
    (fun _ _ => aaea C)
  exact ⟨g, hg ()⟩
noncomputable def eBa (C : bMj Q) :
    RiemannianMetric 3 Q := Classical.choose (qIv C)
theorem qIl (C : bMj Q)
    (x : vG) (u v : Qf (𝓡 3) x) :
    cwc.inner x u v = (eBa C).inner (C.cover x)
      (mfderiv (𝓡 3) (𝓡 3) C.cover x u) (mfderiv (𝓡 3) (𝓡 3) C.cover x v) :=
  Classical.choose_spec (qIv C) x u v
noncomputable def mAH (C : bMj Q) :
    aO (eBa C) := by
  refine (eBa C).eJE
    (N := fun _ : Unit => vG) (fun _ => cwc)
    (fun _ => iKW) (fun _ => C.cover)
    (fun _ => C.aHq.contMDiff) ?_
    (fun _ => qIl C) ?_
  · intro _ x
    change (C.aHq.mfderivToContinuousLinearEquiv
      (by simp) x).toContinuousLinearMap.IsInvertible
    exact ContinuousLinearMap.isInvertible_equiv
  · intro y
    obtain ⟨x, hx⟩ := C.surjective y
    exact ⟨(), x, hx⟩
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
def cDF {A B C : l5.{u}}
    {U : Set A.carrier} {V : Set B.carrier} {W : Set C.carrier}
    (e : ak4 A B U V)
    (f : ak4 B C V W) : ak4 A C U W where
  map := f.map ∘ e.map
  inverse := e.inverse ∘ f.inverse
  aoi := by rw [Set.image_comp, e.aoi, f.aoi]
  axZ := by rw [Set.image_comp, f.axZ, e.axZ]
  tA := by
    intro x hx
    have he : e.map x ∈ V := e.aoi.subset (Set.mem_image_of_mem _ hx)
    change e.inverse (f.inverse (f.map (e.map x))) = x
    rw [f.tA he, e.tA hx]
  z7 := by
    intro x hx
    have hf : f.inverse x ∈ V := f.axZ.subset (Set.mem_image_of_mem _ hx)
    change f.map (e.map (e.inverse (f.inverse x))) = x
    rw [e.z7 hf, f.z7 hx]
  agA := f.agA.comp e.agA (by
    intro x hx
    exact e.aoi.subset (Set.mem_image_of_mem _ hx))
  yF := e.yF.comp f.yF (by
    intro x hx
    exact f.axZ.subset (Set.mem_image_of_mem _ hx))
noncomputable def mBq {A B : l5.{u}}
    (e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (U : Set A.carrier) : ak4 A B U (e '' U) where
  map := e
  inverse := e.symm
  aoi := rfl
  axZ := e.symm_image_image U
  tA := fun _ _ => e.symm_apply_apply _
  z7 := fun _ _ => e.apply_symm_apply _
  agA := e.contMDiff.contMDiffOn
  yF := e.symm.contMDiff.contMDiffOn
noncomputable def qIO {n : ℕ} {pieces : Fin n → l5.{u}}
    {A B : l5.{u}}
    (D : aAF pieces A)
    (e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    aAF pieces B where
  region := fun i => e '' D.region i
  aKS := fun i => e.toHomeomorph.isOpenMap _ (D.aKS i)
  by2 := fun i => e.toHomeomorph.isClosedMap _ (D.by2 i)
  identify := fun i => cDF (D.identify i) (mBq e (D.region i))
  pairwise_disjoint := fun i j hij =>
    (Set.disjoint_image_iff e.injective).mpr (D.pairwise_disjoint i j hij)
  cover := by
    rw [← Set.image_iUnion, D.cover]
    exact Set.image_univ_of_surjective e.surjective
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
  (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 A.carrier ∞)
noncomputable def b7w (a : ℝ) (z : e8) : A.carrier :=
  c (z.1, a * z.2)
noncomputable def iKL (a : ℝ) (x : A.carrier) : e8 :=
  ((c.symm x).1, (c.symm x).2 / a)
variable {ε a : ℝ} (ha : 0 < a) (haε : a ≤ ε)
  (hc : c.source = Set.univ ×ˢ Set.Ioo (-ε) ε)
include ha haε hc
theorem mAg {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) : (z.1, a * z.2) ∈ c.source := by
  rw [hc]
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_left hz.2.1 ha
    nlinarith
  · have h := mul_lt_mul_of_pos_left hz.2.2 ha
    nlinarith
theorem kaq :
    Set.LeftInvOn (iKL c a) (b7w c a)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro z hz
  change ((c.symm (c (z.1, a * z.2))).1, (c.symm (c (z.1, a * z.2))).2 / a) = z
  have hleft := c.toPartialEquiv.left_inv
    (mAg c ha haε hc hz)
  change ((c.toPartialEquiv.symm (c.toPartialEquiv (z.1, a * z.2))).1,
    (c.toPartialEquiv.symm (c.toPartialEquiv (z.1, a * z.2))).2 / a) = z
  rw [hleft]
  apply Prod.ext
  · rfl
  · exact mul_div_cancel_left₀ z.2 ha.ne'
theorem qFN :
    Set.LeftInvOn (b7w c a) (iKL c a)
      (b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  rintro _ ⟨z, hz, rfl⟩
  exact congrArg (b7w c a) (kaq c ha haε hc hz)
theorem z9B :
    b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆ c.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact c.map_source (mAg c ha haε hc hz)
theorem qFO :
    Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (b7w c a)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
  c.contMDiffOn_toFun.comp
    (contMDiff_fst.prodMk
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)).contMDiffOn
    (fun _ hz => mAg c ha haε hc hz)
theorem qFP :
    Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (iKL c a)
      (b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :=
  (contMDiff_fst.prodMk
    ((contDiff_id.div_const a).contMDiff.comp contMDiff_snd)).comp_contMDiffOn
    (c.contMDiffOn_invFun.mono (z9B c ha haε hc))
omit haε hc in
theorem z9C :
    b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) =
      c '' (Set.univ ×ˢ Set.Ioo (-a) a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(z.1, a * z.2), ⟨Set.mem_univ _, ?_, ?_⟩, rfl⟩
    · have h := mul_lt_mul_of_pos_left hz.2.1 ha
      nlinarith
    · have h := mul_lt_mul_of_pos_left hz.2.2 ha
      nlinarith
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(z.1, z.2 / a), ⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact (lt_div_iff₀ ha).mpr (by linarith [hz.2.1])
    · exact (div_lt_iff₀ ha).mpr (by linarith [hz.2.2])
    · change c (z.1, a * (z.2 / a)) = c z
      rw [mul_div_cancel₀ _ ha.ne']
theorem qFQ :
    IsOpen (b7w c a '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  rw [z9C c ha]
  apply c.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
  intro z hz
  change z ∈ c.source
  rw [hc]
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
omit ha haε hc in
theorem mAh :
    b7w c a '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      c '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
  apply Set.image_congr
  intro z hz
  have hz0 : z.2 = 0 := hz.2
  have hzero : a * z.2 = z.2 := by rw [hz0, mul_zero]
  exact congrArg c (Prod.ext rfl hzero)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff NNReal
namespace PoincareMT.M38
variable (g : cZ → cZ) {c : ℝ≥0}
  (hg : LipschitzWith c g) (hc : c < 1)
include hg in
theorem aajj :
    ApproximatesLinearOn (fun x => x + g x)
      (ContinuousLinearEquiv.refl ℝ cZ : cZ →L[ℝ] cZ)
      Set.univ c := by
  intro x _ y _
  have h := hg.dist_le_mul x y
  simp only [dist_eq_norm] at h
  convert h using 1
  congr 1
  change x + g x - (y + g y) - (x - y) = g x - g y
  abel
noncomputable def mCl : cZ ≃ₜ cZ := by
  have hn : ‖((ContinuousLinearEquiv.refl ℝ cZ).symm :
      cZ →L[ℝ] cZ)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ cZ‖₊ = 1
    exact ContinuousLinearMap.nnnorm_id
  exact ApproximatesLinearOn.toHomeomorph (fun x => x + g x)
    (f' := ContinuousLinearEquiv.refl ℝ cZ)
    (aajj g hg) (Or.inr (by rwa [hn, inv_one]))
include hg hc in
theorem qKD (x : cZ) :
    IsUnit ((1 : cZ →L[ℝ] cZ) + fderiv ℝ g x) := by
  have hbound : ‖-fderiv ℝ g x‖ < 1 := by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hg).trans_lt (by exact_mod_cast hc)
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hbound
noncomputable def qKE (x : cZ) :
    cZ ≃L[ℝ] cZ :=
  ContinuousLinearEquiv.ofUnit (qKD g hg hc x).unit
theorem aajk (x : cZ) :
    (qKE g hg hc x : cZ →L[ℝ] cZ) =
      1 + fderiv ℝ g x :=
  (qKD g hg hc x).unit_spec
theorem aajl (hsmooth : ContDiff ℝ ∞ g)
    (x : cZ) :
    HasFDerivAt (mCl g hg hc)
      (qKE g hg hc x : cZ →L[ℝ] cZ) x := by
  rw [aajk]
  exact (hasFDerivAt_id x).add ((hsmooth.differentiable (by simp)) x).hasFDerivAt
noncomputable def mAW (hsmooth : ContDiff ℝ ∞ g) :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toEquiv := (mCl g hg hc).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add hsmooth)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    ((mCl g hg hc).contDiff_symm
      (aajl g hg hc hsmooth) (contDiff_id.add hsmooth))
theorem aacm (hsmooth : ContDiff ℝ ∞ g) (x : cZ) :
    mAW g hg hc hsmooth x = x + g x := rfl
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem aac7 (Q : l5)
    (B : aYj Q) :
    ∀ a : (c4g Q B.projection B.a12).carrier,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fr8 Q B.projection B.a12) a ≠ 0 := by
  intro a
  let q := dsK Q B.projection B.a12
  let h := fr8 Q B.projection B.a12
  let t₀ := h a
  obtain ⟨U, hU, haU, f, g, himage, hleft, _, _, hg, r8⟩ :=
    B.dTl (B.projection (q a))
  have hginv (p : aZ × auS) (hp : p ∈ univ ×ˢ U) :
      B.projection (g p) = p.2 := by
    obtain ⟨y, hy, hfy⟩ := himage.symm ▸ hp
    rw [← hfy, hleft hy, r8 y hy]
  have hrel : B.projection (q a) = asV t₀ :=
    a03.eA7 B.projection a
  have hp₀ : ((f (q a)).1, asV t₀) = f (q a) :=
    Prod.ext rfl (hrel.symm.trans (r8 (q a) haU).symm)
  let Γ : ℝ → Q.carrier := fun t => g ((f (q a)).1, asV t)
  have hΓ₀ : Γ t₀ = q a := by
    change g ((f (q a)).1, asV t₀) = q a
    rw [hp₀, hleft haU]
  have hΓ : Qc 𝓘(ℝ, ℝ) (𝓡 3) ∞ Γ t₀ :=
    (hg.contMDiffAt ((isOpen_univ.prod hU).mem_nhds
      ⟨mem_univ _, hrel ▸ haU⟩)).comp t₀
        (contMDiffAt_const.prodMk (cvV t₀))
  let L := (gPO Q
    B.projection B.a12) a
  let γ := fun t => L.localInverse (Γ t)
  have hγ₀ : γ t₀ = a := by
    change L.localInverse (Γ t₀) = a
    rw [hΓ₀]
    exact L.localInverse_left_inv L.localInverse_mem_target
  have hγ : Qc 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t₀ := by
    apply ContMDiffAt.comp t₀ _ hΓ
    rw [hΓ₀]
    exact L.localInverse_contMDiffAt
  have hh : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ h :=
    mAf Q B.projection B.a12
  let E := g53 t₀
  have lB : (fun t => h (γ t)) =ᶠ[𝓝 t₀] id := by
    have heU : asV ⁻¹' U ∈ 𝓝 t₀ :=
      cvV.continuous.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hrel ▸ haU))
    have hΓU : Γ ⁻¹' L.localInverse.source ∈ 𝓝 t₀ :=
      hΓ.continuousAt.preimage_mem_nhds
        (by rw [hΓ₀]; exact L.localInverse.open_source.mem_nhds L.localInverse_mem_source)
    have hγE : (fun t => h (γ t)) ⁻¹' E.localInverse.target ∈ 𝓝 t₀ :=
      (hh.continuous.continuousAt.comp hγ.continuousAt).preimage_mem_nhds
        (by
          change E.localInverse.target ∈ 𝓝 (h (γ t₀))
          rw [hγ₀]
          exact E.localInverse.open_target.mem_nhds E.localInverse_mem_target)
    filter_upwards [heU, hΓU, hγE,
      E.localInverse.open_target.mem_nhds E.localInverse_mem_target] with t ht hΓt hγt htE
    have he : asV (h (γ t)) = asV t := by
      change asV (a03.height B.projection (γ t)) = asV t
      rw [← a03.eA7 B.projection (γ t)]
      change B.projection (q (L.localInverse (Γ t))) = asV t
      exact (congrArg B.projection (L.localInverse_right_inv hΓt)).trans
        (hginv _ ⟨mem_univ _, ht⟩)
    exact (E.localInverse_left_inv hγt).symm.trans
      ((congrArg E.localInverse he).trans (E.localInverse_left_inv htE))
  intro hzero
  have hd := mfderiv_comp t₀ (hh.mdifferentiable (by simp) (γ t₀))
    (hγ.mdifferentiableAt (by simp))
  rw [hγ₀, hzero, ContinuousLinearMap.zero_comp] at hd
  have hid := lB.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h ∘ γ) t₀ =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t₀ at hid
  rw [hd, mfderiv_id] at hid
  have hbad := congrArg (fun e : ℝ →L[ℝ] ℝ => e 1) hid
  change (0 : ℝ) = 1 at hbad
  exact zero_ne_one hbad
end PoincareMT.M38
end
