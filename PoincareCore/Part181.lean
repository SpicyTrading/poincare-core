/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval
import PoincareCore.Part177
import PoincareCore.Part176
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => TopologicalSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private def zS6 {X : Type*} [Qe X] (L U : Set X) :
    (L ∩ U : Set X) ≃ₜ ((Subtype.val : L → X) ⁻¹' U) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
private def qy6 {X Y : Type*} [Qe X]
    [Qe Y] (H : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y :=
  (H.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have aiS : H ⁻¹' {y} = {H.symm y} := by
      ext x
      exact H.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton).toEquiv
theorem j8w
    (f f' : S2 → E3) (v : E3) (c : Real)
    (e d : OpenPartialHomeomorph E2 S2)
    (aMX : closedBall 0 1 ⊆ e.source)
    (dWt : d '' closedBall 0 1 = (e '' ball 0 1)ᶜ)
    (g : E2 → E3)
    (hcap : ∀ x ∈ closedBall 0 1, f' (d x) = g x)
    (hoff : ∀ p ∈ e '' closedBall 0 1, f' p = f p)
    (kO : ∀ x ∈ closedBall 0 1, inner Real v (g x) ≠ c) :
    let L := (fun p => inner Real v (f p)) ⁻¹' {c}
    let L' := (fun p => inner Real v (f' p)) ⁻¹' {c}
    ∃ H : L' ≃ₜ ((Subtype.val : L → S2) ⁻¹' (e '' ball 0 1)),
      ∀ x : L', (H x).val.val = x.val := by
  obtain ⟨oW, _⟩ := qy7
    f f' v c e d aMX dWt g hcap hoff kO
  exact ⟨(Homeomorph.setCongr oW).trans (zS6 _ _), fun _ => rfl⟩
theorem zS7
    (f ayM ay8 : S2 → E3) (v : E3) {c ε a : Real}
    (ha : 0 < a) (haε : a < ε)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (ju : ∀ q t, t ∈ Ioo (-ε) ε → inner Real v (f (T (q, t))) = c + t)
    (p : S2) (hp : inner Real v (f p) = c)
    (hcenter : range (fun q : S1 => T (q, 0)) =
      connectedComponentIn ((fun p => inner Real v (f p)) ⁻¹' {c}) p)
    (ap9 apw aWH aWI : OpenPartialHomeomorph E2 S2)
    (dWr : closedBall 0 1 ⊆ ap9.source)
    (dsj : closedBall 0 1 ⊆ apw.source)
    (hdisjoint : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1))
    (abC : T '' (univ ×ˢ Icc (-a) a) =
      (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ)
    (zS8 : aWH '' closedBall 0 1 = (ap9 '' ball 0 1)ᶜ)
    (zS9 : aWI '' closedBall 0 1 = (apw '' ball 0 1)ᶜ)
    (aKt aKs : E2 → E3)
    (zTa : ∀ x ∈ closedBall 0 1, ayM (aWH x) = aKt x)
    (zTb : ∀ x ∈ closedBall 0 1, ay8 (aWI x) = aKs x)
    (zTc : ∀ p ∈ ap9 '' closedBall 0 1, ayM p = f p)
    (zTd : ∀ p ∈ apw '' closedBall 0 1, ay8 p = f p)
    (zTe : ∀ x ∈ closedBall 0 1, inner Real v (aKt x) ≠ c)
    (zTf : ∀ x ∈ closedBall 0 1, inner Real v (aKs x) ≠ c)
    [Finite (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {c}))] :
    let L := (fun p => inner Real v (f p)) ⁻¹' {c}
    let bge := (fun p => inner Real v (ayM p)) ⁻¹' {c}
    let bBf := (fun p => inner Real v (ay8 p)) ⁻¹' {c}
    Finite (ConnectedComponents bge) ∧ Finite (ConnectedComponents bBf) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) + 1 =
        Nat.card (ConnectedComponents L) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) <
        Nat.card (ConnectedComponents L) := by
  let L := (fun p => inner Real v (f p)) ⁻¹' {c}
  let U : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
  let bge := (fun p => inner Real v (ayM p)) ⁻¹' {c}
  let bBf := (fun p => inner Real v (ay8 p)) ⁻¹' {c}
  obtain ⟨hU, hV, hcard, hlt⟩ := zTg
    ha haε T hsource ju p hp hcenter ap9 apw dWr dsj hdisjoint abC
  let : Finite (ConnectedComponents U) := hU
  let : Finite (ConnectedComponents V) := hV
  obtain ⟨dRM, _⟩ := j8w
    f ayM v c ap9 aWH dWr zS8 aKt zTa zTc zTe
  obtain ⟨cbc, _⟩ := j8w
    f ay8 v c apw aWI dsj zS9 aKs zTb zTd zTf
  let gOZ : ConnectedComponents bge ≃ ConnectedComponents U :=
    qy6 dRM
  let gO0 : ConnectedComponents bBf ≃ ConnectedComponents V :=
    qy6 cbc
  let : Finite (ConnectedComponents bge) := Finite.of_equiv _ gOZ.symm
  let : Finite (ConnectedComponents bBf) := Finite.of_equiv _ gO0.symm
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · exact (congrArg₂ (fun m n : Nat => m + n + 1)
      (Nat.card_congr gOZ) (Nat.card_congr gO0)).trans hcard
  · rw [Nat.card_congr gOZ, Nat.card_congr gO0]
    exact hlt
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
theorem zBJ
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h) {b : Real}
    (l7 : ∀ q, h q = b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    (C : Fin 2 → S1 → S2) (hC : ∀ i, ContMDiff (𝓡 1) (𝓡 2) ∞ (C i))
    (hCi : ∀ i, Injective (C i))
    (hCd : ∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (C i) q))
    (oW : {q | h q = b} = range (C 0) ∪ range (C 1))
    (l : S2 → Real) (hl : Continuous l)
    (hzero : ∀ q, h q ≤ b → l q ≠ 0)
    (hneg : ∀ q, l (C 0 q) < 0) (hpos : ∀ q, 0 < l (C 1 q))
    (habove : ∃ q, b < h q) :
    ∃ p : Fin 2 → S2, ∃ d : Fin 2 → Qb E2 S2,
      (∀ i, h (p i) < b ∧ closedBall 0 1 ⊆ (d i).source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d i) (d i).source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d i).symm (d i).target ∧
        d i '' closedBall 0 1 = closure (connectedComponentIn (h ⁻¹' Iio b) (p i)) ∧
        d i '' ball 0 1 = connectedComponentIn (h ⁻¹' Iio b) (p i) ∧
        d i '' sphere (0 : E2) 1 = range (C i)) ∧
      l (p 0) < 0 ∧ 0 < l (p 1) ∧
      (∀ q ∈ d 0 '' closedBall 0 1, l q < 0) ∧
      (∀ q ∈ d 1 '' closedBall 0 1, 0 < l q) ∧
      Disjoint (d 0 '' closedBall 0 1) (d 1 '' closedBall 0 1) ∧
      d 0 '' closedBall 0 1 ∪ d 1 '' closedBall 0 1 = h ⁻¹' Iic b ∧
      d 0 '' ball 0 1 ∪ d 1 '' ball 0 1 = h ⁻¹' Iio b := by
  let W (p : S2) := connectedComponentIn (h ⁻¹' Iio b) p
  have hcl (p : S2) : closure (W p) ⊆ h ⁻¹' Iic b :=
    closure_minimal
      ((connectedComponentIn_subset _ _).trans (fun _ hx => le_of_lt (show h _ < b from hx)))
      (isClosed_Iic.preimage hh.continuous)
  have qq2 {p : S2} (hp : h p < b) (hpl : l p < 0) :
      ∀ q ∈ closure (W p), l q < 0 := by
    have hn : W p ⊆ {q | l q ≤ 0} := by
      intro q hq
      exact (isPreconnected_connectedComponentIn.gt_of_ne hl.continuousOn
        (fun z hz => hzero z (hcl p (subset_closure hz)))
        ⟨p, mem_connectedComponentIn hp, hpl⟩ hq).le
    have hclosed := closure_minimal hn (isClosed_le hl continuous_const)
    intro q hq
    exact lt_of_le_of_ne (hclosed hq) (hzero q (hcl p hq))
  have qq3 {p : S2} (hp : h p < b) (hpl : 0 < l p) :
      ∀ q ∈ closure (W p), 0 < l q := by
    have hn : W p ⊆ {q | 0 ≤ l q} := by
      intro q hq
      exact (isPreconnected_connectedComponentIn.lt_of_ne hl.continuousOn
        (fun z hz => hzero z (hcl p (subset_closure hz)))
        ⟨p, mem_connectedComponentIn hp, hpl⟩ hq).le
    have hclosed := closure_minimal hn (isClosed_le continuous_const hl)
    intro q hq
    exact lt_of_le_of_ne (hclosed hq) (hzero q (hcl p hq)).symm
  have eeK (i : Fin 2) (q : S1) : h (C i q) = b := by
    have hm : C i q ∈ range (C 0) ∪ range (C 1) := by
      fin_cases i
      · exact Or.inl (mem_range_self q)
      · exact Or.inr (mem_range_self q)
    have hm' : C i q ∈ {q | h q = b} := oW.symm ▸ hm
    exact hm'
  let u : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨⟨p₀, _, hp₀, hl₀⟩, _⟩ := zBK
    hh (l7 _ (eeK 0 u)) (eeK 0 u) isOpen_univ (mem_univ _)
      l hl (hneg u)
  obtain ⟨⟨p₁, _, hp₁, hl₁⟩, _⟩ := zBL
    hh (l7 _ (eeK 1 u)) (eeK 1 u) isOpen_univ (mem_univ _)
      l hl (hpos u)
  obtain ⟨j₀, d₀, hs₀, hd₀, mrc, hc₀, ho₀, hb₀⟩ :=
    mrd hh.continuous C hC hCi hCd
      oW l hl hzero hneg hpos habove hp₀
  obtain ⟨j₁, d₁, hs₁, hd₁, j6k, hc₁, ho₁, hb₁⟩ :=
    mrd hh.continuous C hC hCi hCd
      oW l hl hzero hneg hpos habove hp₁
  have hb₀' : d₀ '' sphere (0 : E2) 1 = range (C 0) := by
    fin_cases j₀
    · exact hb₀
    · have hm : C 1 u ∈ closure (W p₀) := hc₀ ▸
        image_mono sphere_subset_closedBall (hb₀.symm ▸ mem_range_self u)
      exact (not_lt_of_ge (hpos u).le (qq2 hp₀ hl₀ _ hm)).elim
  have hb₁' : d₁ '' sphere (0 : E2) 1 = range (C 1) := by
    fin_cases j₁
    · have hm : C 0 u ∈ closure (W p₁) := hc₁ ▸
        image_mono sphere_subset_closedBall (hb₁.symm ▸ mem_range_self u)
      exact (not_lt_of_ge (hneg u).le (qq3 hp₁ hl₁ _ hm)).elim
    · exact hb₁
  let p : Fin 2 → S2 := ![p₀, p₁]
  let d : Fin 2 → Qb E2 S2 := ![d₀, d₁]
  have ad5 (i : Fin 2) : h (p i) < b ∧ closedBall 0 1 ⊆ (d i).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d i) (d i).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d i).symm (d i).target ∧
      d i '' closedBall 0 1 = closure (W (p i)) ∧
      d i '' ball 0 1 = W (p i) ∧ d i '' sphere (0 : E2) 1 = range (C i) := by
    fin_cases i
    · exact ⟨hp₀, hs₀, hd₀, mrc, hc₀, ho₀, hb₀'⟩
    · exact ⟨hp₁, hs₁, hd₁, j6k, hc₁, ho₁, hb₁'⟩
  have cW (i : Fin 2) : frontier (closure (W (p i))) = range (C i) := by
    rw [← (d i).bF5 (ad5 i).2.1 (ad5 i).2.2.2.2.1]
    exact (ad5 i).2.2.2.2.2.2
  have alR (x : S2) (hx : h x < b) : ∃ i, W x = W (p i) := by
    obtain ⟨i, D, hs, _, _, hc, _, hb⟩ :=
      mrd hh.continuous C hC hCi hCd
        oW l hl hzero hneg hpos habove hx
    have hfx : frontier (closure (W x)) = range (C i) := by
      rw [← D.bF5 hs hc]
      exact hb
    exact ⟨i, (zBd hh.continuous
      (hC i) (hCi i) (hCd i) (eeK i) habove hx (ad5 i).1
      hfx.subset (cW i).subset).1⟩
  have hopen : d₀ '' ball 0 1 ∪ d₁ '' ball 0 1 = h ⁻¹' Iio b := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact connectedComponentIn_subset _ _ (ho₀ ▸ hx)
      · exact connectedComponentIn_subset _ _ (ho₁ ▸ hx)
    · intro x hx
      obtain ⟨i, hi⟩ := alR x hx
      have hm : x ∈ d i '' ball 0 1 := (ad5 i).2.2.2.2.2.1.symm ▸
        (hi ▸ mem_connectedComponentIn hx)
      fin_cases i
      · exact Or.inl hm
      · exact Or.inr hm
  have hclosed : d₀ '' closedBall 0 1 ∪ d₁ '' closedBall 0 1 = h ⁻¹' Iic b := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact hcl p₀ (hc₀ ▸ hx)
      · exact hcl p₁ (hc₁ ▸ hx)
    · intro x hx
      rcases lt_or_eq_of_le (show h x ≤ b from hx) with hlt | heq
      · rcases hopen.symm ▸ (show x ∈ h ⁻¹' Iio b from hlt) with hx | hx
        · exact Or.inl (image_mono ball_subset_closedBall hx)
        · exact Or.inr (image_mono ball_subset_closedBall hx)
      · have hm : x ∈ range (C 0) ∪ range (C 1) :=
          oW ▸ (show x ∈ {q | h q = b} from heq)
        rcases hm with hm | hm
        · exact Or.inl (image_mono sphere_subset_closedBall (hb₀'.symm ▸ hm))
        · exact Or.inr (image_mono sphere_subset_closedBall (hb₁'.symm ▸ hm))
  have hn (x : S2) (hx : x ∈ d₀ '' closedBall 0 1) : l x < 0 :=
    qq2 hp₀ hl₀ x (hc₀ ▸ hx)
  have hp' (x : S2) (hx : x ∈ d₁ '' closedBall 0 1) : 0 < l x :=
    qq3 hp₁ hl₁ x (hc₁ ▸ hx)
  refine ⟨p, d, ad5, hl₀, hl₁, hn, hp', ?_, hclosed, hopen⟩
  exact disjoint_left.mpr (fun x hx₀ hx₁ => not_lt_of_ge (hp' x hx₁).le (hn x hx₀))
end Poincare.Manifold.kG.akl.Terminal
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Rect" => rectangle (4 * (8 : ℝ)) 1
local notation "I" => unitInterval
theorem acfx
    (e : Rect ≃ₜ Rect) (he : e.f8)
    (hfix : ∀ x : Rect, (x : P2) ∈ frontier Rect → e x = x) :
    ∃ (H : I → Rect ≃ₜ Rect) (F Fi : (ℝ × P2) → P2),
      H 0 = Homeomorph.refl Rect ∧ H 1 = e ∧
      (∀ t : I, ∀ x : Rect, (x : P2) ∈ frontier Rect → H t x = x) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Rect) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Rect) ∧
      (∀ t : I, ∀ x : Rect, F (t, x) = (H t x : P2)) ∧
      (∀ t : I, ∀ x : Rect, Fi (t, x) = ((H t).symm x : P2)) := by
  classical
  let a : P2 ≃ᴬ[ℝ] P2 := ContinuousAffineEquiv.constVAdd ℝ P2 (-16, 0)
  let C : Set P2 := a '' Rect
  let A : Rect ≃ₜ C := a.toHomeomorph.image Rect
  let ec : C ≃ₜ C := A.symm.trans (e.trans A)
  have hec : ec.f8 := he.f7n a a
  have cW : a '' frontier Rect = frontier C := a.toHomeomorph.image_frontier Rect
  have ncn (x : C) (hx : (x : P2) ∈ frontier C) : ec x = x := by
    obtain ⟨y, hy, hay⟩ := cW.symm ▸ hx
    have hAx : (A.symm x : P2) = y := by
      change a.symm x = y
      rw [← hay, a.symm_apply_apply]
    change A (e (A.symm x)) = x
    rw [hfix (A.symm x) (hAx.symm ▸ hy), A.apply_symm_apply]
  have aLJ : C = Icc (-16 : ℝ) 16 ×ˢ Icc (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ( -16 + y.1 ∈ Icc (-16 : ℝ) 16) ∧ 0 + y.2 ∈ Icc (-1 : ℝ) 1
      refine ⟨?_, by simpa using hy.2⟩
      constructor <;> linarith [hy.1.1, hy.1.2]
    · intro hx
      refine ⟨(x.1 + 16, x.2), ⟨?_, hx.2⟩, ?_⟩
      · constructor <;> linarith [hx.1.1, hx.1.2]
      · change (-16 + (x.1 + 16), 0 + x.2) = x
        apply Prod.ext <;> ring
  let L : Fin 4 → P2 →ₗ[ℝ] ℝ :=
    ![(1 / 16 : ℝ) • LinearMap.fst ℝ ℝ ℝ,
      (-1 / 16 : ℝ) • LinearMap.fst ℝ ℝ ℝ,
      LinearMap.snd ℝ ℝ ℝ, -LinearMap.snd ℝ ℝ ℝ]
  have hL : ∀ i, L i ≠ 0 := by
    intro i hz
    have h := congrArg (fun f : P2 →ₗ[ℝ] ℝ => f (1, 1)) hz
    fin_cases i <;> norm_num [L] at h
  have hrep : C = {x | ∀ i, L i x ≤ 1} := by
    rw [aLJ]
    ext x
    simp only [mem_prod, mem_Icc, mem_ofPred_eq, Fin.forall_fin_succ,
      L, Matrix.cons_val_zero, Matrix.cons_val_succ,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.neg_apply, Fin.forall_fin_zero, and_true]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      constructor
      · linarith
      · exact ⟨by linarith, h3, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, h2⟩
  obtain ⟨Hc, Fc, Fic, hzero, hone, nT, hFc, ncC, hv, hiv⟩ :=
    hec.ruP ncn L hL hrep
  let H : I → Rect ≃ₜ Rect := fun t => A.trans ((Hc t).trans A.symm)
  let j : (ℝ × P2) ≃ᴬ[ℝ] (ℝ × P2) :=
    (ContinuousAffineEquiv.refl ℝ ℝ).prodCongr a
  have cAF : j.symm '' (Icc (0 : ℝ) 1 ×ˢ C) = Icc (0 : ℝ) 1 ×ˢ Rect := by
    ext p
    constructor
    · rintro ⟨q, ⟨ht, ⟨x, hx, hax⟩⟩, rfl⟩
      refine ⟨ht, ?_⟩
      change a.symm q.2 ∈ Rect
      rw [← hax, a.symm_apply_apply]
      exact hx
    · intro hp
      exact ⟨j p, ⟨hp.1, ⟨p.2, hp.2, rfl⟩⟩, j.symm_apply_apply p⟩
  have hFP := (hFc.b72 j).postcomp a.symm.toContinuousAffineMap
  have i1B := (ncC.b72 j).postcomp a.symm.toContinuousAffineMap
  rw [cAF] at hFP i1B
  refine ⟨H, a.symm ∘ (Fc ∘ j), a.symm ∘ (Fic ∘ j), ?_, ?_, ?_,
    hFP, i1B, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (A.symm (Hc 0 (A x)) : P2) = x
    rw [hzero]
    simp
  · apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (A.symm (Hc 1 (A x)) : P2) = e x
    rw [hone]
    simp [ec]
  · intro t x hx
    change A.symm (Hc t (A x)) = x
    rw [nT t (A x) (cW ▸ mem_image_of_mem a hx), A.symm_apply_apply]
  · intro t x
    change a.symm (Fc ((t : ℝ), a x)) = a.symm (Hc t (A x))
    exact congrArg a.symm (hv t (A x))
  · intro t x
    change a.symm (Fic ((t : ℝ), a x)) = a.symm ((Hc t).symm (A x))
    exact congrArg a.symm (hiv t (A x))
theorem aceZ
    (e : Rect ≃ₜ Rect) (he : e.f8)
    (hfix : ∀ x : Rect, (x : P2) ∈ frontier Rect → e x = x) :
    ∃ (A : I → m9 8 1 ≃ₜ m9 8 1)
      (g gi : (ℝ × P2) → P2),
      A 0 = Homeomorph.refl (m9 8 1) ∧
      fF g (Icc (0 : ℝ) 1 ×ˢ m9 8 1) ∧
      fF gi (Icc (0 : ℝ) 1 ×ˢ m9 8 1) ∧
      (∀ t : I, ∀ x : m9 8 1, g (t, x) = (A t x : P2)) ∧
      (∀ t : I, ∀ x : m9 8 1, gi (t, x) = ((A t).symm x : P2)) ∧
      Continuous (fun p : I × m9 8 1 => A p.1 p.2) ∧
      Continuous (fun p : I × m9 8 1 => (A p.1).symm p.2) ∧
      (∀ (t : I) (side : Bool) z, A t (ab3 side z) = ab3 side z) ∧
      ∀ (s : ℝ) (hs : s ∈ Icc 0 (4 * (8 : ℝ))) (u : Icc (-1 : ℝ) 1),
        (A 1 ⟨aen 8 (by norm_num) ((s : AddCircle (4 * (8 : ℝ))), u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : P2) =
        aen 8 (by norm_num)
          (((e ⟨(s, u), hs, u.property⟩ : P2).1 : AddCircle (4 * (8 : ℝ))),
            (e ⟨(s, u), hs, u.property⟩ : P2).2) := by
  obtain ⟨H, F, Fi, hzero, hone, nT, hF, hFi, hv, hiv⟩ :=
    acfx e he hfix
  have q7 (x : Rect)
      (hx : (x : P2).1 = 0 ∨ (x : P2).1 = 4 * (8 : ℝ) ∨
        (x : P2).2 = -1 ∨ (x : P2).2 = 1) : (x : P2) ∈ frontier Rect := by
    change (x : P2) ∈ frontier (Icc (0 : ℝ) (4 * 8) ×ˢ Icc (-1 : ℝ) 1)
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
      frontier_Icc (by norm_num : (0 : ℝ) ≤ 4 * 8),
      frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    have hp := x.property
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    rcases hx with h | h | h | h
    · exact Or.inr ⟨Or.inl h, hp.2⟩
    · exact Or.inr ⟨Or.inr h, hp.2⟩
    · exact Or.inl ⟨hp.1, Or.inl h⟩
    · exact Or.inl ⟨hp.1, Or.inr h⟩
  obtain ⟨A, g, gi, hg, hgi, hgv, hgiv, hc, hci, apy, p8⟩ :=
    acff H F Fi hF hFi hv hiv
      (fun t x hx => nT t x (q7 x hx))
  refine ⟨A, g, gi, ?_, hg, hgi, hgv, hgiv, hc, hci, apy, ?_⟩
  · apply Homeomorph.ext
    intro x
    obtain ⟨s, hs, hxs⟩ := a4R
      (L := 8) (d := 1) (by norm_num) (by norm_num) x
    let u : Icc (-1 : ℝ) 1 := ⟨depth 8 x, arO.mp x.property⟩
    have h := p8 0 s hs u
    rw [hzero] at h
    apply Subtype.ext
    have hx : (⟨aen 8 (by norm_num) ((s : AddCircle (4 * (8 : ℝ))), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ :
        m9 8 1) = x := Subtype.ext hxs.symm
    rw [hx] at h
    exact h.trans hxs.symm
  · intro s hs u
    simpa only [hone] using p8 1 s hs u
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
theorem rvz
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {r : E → ℝ × ℝ}
    (hr : ContinuousOn r K.space) (ju : ∀ x ∈ K.space, (r x).2 ∈ Ioo (-d) d)
    (hf : fF
      (fun x => aen L hL (((r x).1 : AddCircle (4 * L)), (r x).2)) K.space) :
    fF r K.space := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨e, heS, heval, cdb⟩ := iSx hL hd oT
  apply K.duf hK
  intro x
  let a := (r x).1 - 2 * L
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  let C := Q.trans e
  have hxC : r x ∈ C.source := by
    change (((r x).1 ∈ Ioo a (a + 4 * L)) ∧ (r x).2 ∈ univ) ∧ Q (r x) ∈ e.source
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · dsimp [a]; linarith
    · dsimp [a]; linarith
    · rw [heS]
      exact ⟨mem_univ _, ju x x.property⟩
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNW⟩ :=
    K.a7f hK x
      (C.open_source.preimage hr.domRestrict) hxC
  have blh (y : E) (hy : y ∈ N.space) : r y ∈ C.source :=
    hNW (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
  have hCv (y : E) : C (r y) =
      aen L hL (((r y).1 : AddCircle (4 * L)), (r y).2) := by
    change e (Q (r y)) = _
    rw [heval]
    rfl
  have aXy : C ∈ jz (ℝ × ℝ) := cdb a
  have hInv := ((aTW (ℝ × ℝ) C).mp aXy).2
  have hlocal := hInv.afH (hf.restrict N hN hNK) (by
    intro y hy
    dsimp only
    rw [← hCv]
    exact C.mapsTo (blh y hy))
  have hrN : fF r N.space := hlocal.congr (by
    intro y hy
    change C.symm (aen L hL (((r y).1 : AddCircle (4 * L)), (r y).2)) = r y
    rw [← hCv, C.left_inv (blh y hy)])
  obtain ⟨J, hJ, hJs, hrJ⟩ := hrN
  exact ⟨J, W, hJ, hW, hxW, fun y hy => hJs.symm.subset (hWN hy), hrJ⟩
local notation "I" => unitInterval
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
private instance : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
theorem rvO
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma)
    (f : ℝ → ℝ × ℝ) (hf : fF f (Icc 0 1))
    (hfv : ∀ t : I, f t = (gamma t : ℝ × ℝ))
    (hzero : gamma 0 = ab3 false 0)
    (hone : gamma 1 = ab3 true 0) :
    ∃ (n : ℤ) (r : ℝ → ℝ × ℝ), fF r (Icc 0 1) ∧
      InjOn r (Icc 0 1) ∧ r 0 = (0, -1) ∧ r 1 = (32 * (n : ℝ), 1) ∧
      (∀ t : I, (r t).2 = depth 8 (gamma t : ℝ × ℝ)) ∧
      (∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t) ∧
      (∀ (t s : I) (k : ℤ), r t = r s + (32 * (k : ℝ), 0) → t = s ∧ k = 0) := by
  classical
  obtain ⟨C, hC⟩ := cEp
    (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 4 * (1 : ℝ) < 8)
  let angular : C(I, Circle) :=
    ⟨fun t => (C.symm (gamma t)).1, continuous_fst.comp (C.symm.continuous.comp gamma.continuous)⟩
  have bWl : C (0, ⟨-1, by simp⟩) = ab3 false 0 := Subtype.ext (hC _)
  have eHE : C (0, ⟨1, by simp⟩) = ab3 true 0 := Subtype.ext (hC _)
  have nc3 : angular 0 = (0 : ℝ) := by
    change (C.symm (gamma 0)).1 = _
    rw [hzero, ← bWl, C.symm_apply_apply]
    rfl
  let cov := AddCircle.isCoveringMap_coe (4 * (8 : ℝ))
  let lift := cov.liftPath angular 0 nc3
  have hlift (t : I) : (lift t : Circle) = angular t :=
    congrFun (cov.liftPath_lifts angular 0 nc3) t
  have acgt : lift 0 = 0 := cov.liftPath_zero angular 0 nc3
  have acgu : (lift 1 : Circle) = 0 := by
    rw [hlift]
    change (C.symm (gamma 1)).1 = 0
    rw [hone, ← eHE, C.symm_apply_apply]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mp acgu
  have hn' : lift 1 = 32 * (n : ℝ) := by
    rw [← hn]
    simp [zsmul_eq_mul]
    ring
  let rr : C(I, ℝ × ℝ) :=
    ⟨fun t => (lift t, ((C.symm (gamma t)).2 : ℝ)), by fun_prop⟩
  let r : ℝ → ℝ × ℝ := fun t => if ht : t ∈ Icc 0 1 then rr ⟨t, ht⟩ else 0
  have aDn (t : I) : r t = rr t := by simp only [r, dif_pos t.property]
  have aAt (t : I) :
      aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t := by
    rw [aDn]
    change aen 8 (by norm_num) ((lift t : Circle), ((C.symm (gamma t)).2 : ℝ)) = _
    rw [hlift]
    exact (hC (C.symm (gamma t))).symm.trans (congrArg Subtype.val (C.apply_symm_apply _))
  have ju (t : I) : (r t).2 = depth 8 (gamma t : ℝ × ℝ) := by
    rw [← aAt t, bpu (by norm_num) ?_]
    have ht := (C.symm (gamma t)).2.property
    rw [aDn]
    change 4 * |((C.symm (gamma t)).2 : ℝ)| < 8
    have := abs_le.mpr ht
    linarith
  have e05 := hf
  obtain ⟨K, hK, hKs, _⟩ := e05
  have euJ : ContinuousOn r K.space := by
    rw [hKs]
    exact continuousOn_iff_continuous_domRestrict.mpr
      (rr.continuous.congr fun t => (aDn t).symm)
  have aYp : fF r (Icc 0 1) := by
    rw [← hKs]
    apply rvz (L := 8) (d := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) K hK euJ
    · intro t ht
      rw [aDn ⟨t, hKs.subset ht⟩]
      have hv := (C.symm (gamma ⟨t, hKs.subset ht⟩)).2.property
      change -(3 / 2 : ℝ) < ((C.symm (gamma ⟨t, hKs.subset ht⟩)).2 : ℝ) ∧
        ((C.symm (gamma ⟨t, hKs.subset ht⟩)).2 : ℝ) < 3 / 2
      constructor <;> linarith [hv.1, hv.2]
    · apply (hKs.symm ▸ hf).congr
      intro t ht
      exact (hfv ⟨t, hKs.subset ht⟩).trans (aAt ⟨t, hKs.subset ht⟩).symm
  have aXZ (t s : I) (k : ℤ)
      (heq : r t = r s + (32 * (k : ℝ), 0)) : t = s ∧ k = 0 := by
    have p8 : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]; ring⟩
    have aap : gamma t = gamma s := by
      apply Subtype.ext
      rw [← aAt t, ← aAt s, heq]
      simp only [Prod.fst_add, Prod.snd_add, add_zero, AddCircle.coe_add, p8]
    have hts := hinj aap
    refine ⟨hts, ?_⟩
    have he := congrArg Prod.fst heq
    rw [hts] at he
    have hk : (k : ℝ) = 0 := by change (r s).1 = (r s).1 + 32 * (k : ℝ) at he; linarith
    exact_mod_cast hk
  refine ⟨n, r, aYp, ?_, ?_, ?_, ju, aAt, aXZ⟩
  · intro t ht s hs heq
    exact congrArg Subtype.val (hinj (Subtype.ext ((aAt ⟨t, ht⟩).symm.trans
      ((congrArg (fun z : ℝ × ℝ => aen 8 (by norm_num) ((z.1 : Circle), z.2)) heq).trans
        (aAt ⟨s, hs⟩)))))
  · change r ((0 : I) : ℝ) = _
    rw [aDn 0]
    change (lift 0, ((C.symm (gamma 0)).2 : ℝ)) = _
    rw [acgt, hzero, ← bWl, C.symm_apply_apply]
  · change r ((1 : I) : ℝ) = _
    rw [aDn 1]
    change (lift 1, ((C.symm (gamma 1)).2 : ℝ)) = _
    rw [hn', hone, ← eHE, C.symm_apply_apply]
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
theorem rvY :
    bjU '' segment ℝ p₀ p₁ =
      range (fun t : I => (axd (t, 0) : P2)) := by
  have hval (t : I) : bjU (AffineMap.lineMap p₀ p₁ (t : ℝ)) =
      (axd (t, 0) : P2) := by
    rw [cWT]
    have w8 : AffineMap.lineMap p₀ p₁ (t : ℝ) = (2 * (t : ℝ) - 1, 0) := by
      ext <;> simp [AffineMap.lineMap_apply_module', smul_eq_mul]
      ring
    rw [w8]
    rfl
  rw [segment_eq_image_lineMap]
  apply Subset.antisymm
  · rintro x ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, (hval ⟨t, ht⟩).symm⟩
  · rintro x ⟨t, rfl⟩
    exact ⟨AffineMap.lineMap p₀ p₁ (t : ℝ),
      ⟨t, t.property, rfl⟩, hval t⟩
theorem acf6
    {W : Set P2} {a b : ℝ}
    (hW : c8 ℝ W {p₀, p₁}) (oT : b - a < 32)
    (aa9 : W ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (kZ : W \ {p₀, p₁} ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ) :
    ∃ (H : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      H 0 = Homeomorph.refl Ann ∧
      (∀ t : I, ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → H t x = x) ∧
      Continuous (fun z : I × Ann => H z.1 z.2) ∧
      Continuous (fun z : I × Ann => (H z.1).symm z.2) ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F ((t : ℝ), x) = (H t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi ((t : ℝ), x) = ((H t).symm x : P2)) ∧
      ∀ x : Ann, (x : P2) ∈ bjU '' W ↔
        (H 1 x : P2) ∈ bjU '' segment ℝ p₀ p₁ := by
  obtain ⟨S, hS, d0t, hp₀, hp₁, hpne, hU, hV, fCY, gTV, bNk⟩ :=
    rvV hW oT aa9 kZ
  let U := bjU '' W
  let V := bjU '' segment ℝ p₀ p₁
  have hUS : U ⊆ S := by
    intro x hx
    by_cases he : x ∈ ({bjU p₀, bjU p₁} : Set P2)
    · rcases he with rfl | rfl
      · exact hS.1 hp₀
      · exact hS.1 hp₁
    · exact (fCY ⟨hx, he⟩).1
  have hVS : V ⊆ S := by
    intro x hx
    by_cases he : x ∈ ({bjU p₀, bjU p₁} : Set P2)
    · rcases he with rfl | rfl
      · exact hS.1 hp₀
      · exact hS.1 hp₁
    · exact (gTV ⟨hx, he⟩).1
  obtain ⟨u, hu, hu0, hu1⟩ := hU.aDH hpne
  obtain ⟨v, hv, hv0, hv1⟩ := hV.aDH hpne
  let q : U ≃ₜ V := u.symm.trans v
  have hq : q.f8 := hu.symm.trans hv
  have eoJ (x : U)
      (hx : (x : P2) ∈ ({bjU p₀, bjU p₁} : Set P2)) :
      (q x : P2) = x := by
    rcases hx with hx | hx
    · have hxu : x = u 0 := Subtype.ext (hx.trans hu0.symm)
      rw [hxu]
      change (v (u.symm (u 0)) : P2) = u 0
      rw [u.symm_apply_apply]
      exact hv0.trans hu0.symm
    · have hxu : x = u 1 := Subtype.ext (hx.trans hu1.symm)
      rw [hxu]
      change (v (u.symm (u 1)) : P2) = u 1
      rw [u.symm_apply_apply]
      exact hv1.trans hu1.symm
  obtain ⟨e, he, _, a4o, _, frQ⟩ :=
    ncv hS hU hV hp₀ hp₁ hpne
      fCY gTV q hq eoJ
  obtain ⟨H, F, Fi, hzero, nT, gdN, hc, hci, hF, hFi, hFv, b3O, hHe⟩ :=
    rvZ hS d0t bNk e he a4o
  refine ⟨H, F, Fi, hzero, nT, hc, hci, hF, hFi, hFv, b3O, ?_⟩
  intro x
  by_cases hx : (x : P2) ∈ S
  · have hv := congrArg (fun y : Ann => (y : P2)) (hHe ⟨x, hx⟩)
    change (H 1 x : P2) = (e ⟨x, hx⟩ : P2) at hv
    rw [hv]
    exact frQ ⟨x, hx⟩
  · rw [gdN 1 x (fun h => hx (interior_subset h))]
    exact iff_of_false (fun h => hx (hUS h)) (fun h => hx (hVS h))
end PoincareMT.aY.dO
end
section
open Set
namespace amA
private theorem abrH {Z X : Type*}
    [Qe Z] [Qe X] [Nonempty Z]
    (e d : Qb Z X) (heq : EqOn e d (e.source ∩ d.source))
    (mD : ∀ x ∈ e.source, ∀ y ∈ d.source, e x = d y → x = y) :
    ∃ c : Qb Z X, c.source = e.source ∪ d.source ∧
      EqOn c e e.source ∧ EqOn c d d.source := by
  obtain ⟨F, hF, hFe, hFd⟩ := e.iV0 d heq
  let U := e.source ∪ d.source
  have hU : IsOpen U := e.open_source.union d.open_source
  have awv : InjOn F U := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact e.injOn hx hy (by simpa only [hFe hx, hFe hy] using hxy)
    · exact mD x hx y hy (by simpa only [hFe hx, hFd hy] using hxy)
    · exact (mD y hy x hx (by simpa only [hFe hy, hFd hx] using hxy.symm)).symm
    · exact d.injOn hx hy (by simpa only [hFd hx, hFd hy] using hxy)
  have b0K : IsLocalHomeomorph (U.domRestrict F) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hF.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => z.property))
  let c := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (awv.toPartialEquiv F U) hF.continuousOn b0K.isOpenMap hU
  exact ⟨c, rfl, hFe, hFd⟩
variable {B X : Type*} [MetricSpace B] [LocallyCompactSpace B] [Nonempty B]
  [MetricSpace X]
theorem abrG
    (c1 c2 : Qb (B × Ico (0 : ℝ) 1) X)
    (i : B → X) (hi : Function.Injective i)
    {K1 K2 : Set B} (hK1 : Qd K1) (hK2 : Qd K2)
    (faw : ∀ b ∈ K1, aeM b ∈ c1.source)
    (rc7 : ∀ b ∈ K2, aeM b ∈ c2.source)
    (dxR : ∀ b, aeM b ∈ c1.source → c1 (aeM b) = i b)
    (fEv : ∀ b, aeM b ∈ c2.source → c2 (aeM b) = i b) :
    ∃ c : Qb (B × Ico (0 : ℝ) 1) X,
      (∀ b ∈ K1 ∪ K2, aeM b ∈ c.source) ∧
      ∀ b, aeM b ∈ c.source → c (aeM b) = i b := by
  classical
  let : Nonempty (B × Ico (0 : ℝ) 1) := ⟨aeM (Classical.arbitrary B)⟩
  obtain ⟨d, hdS, _, gQM, V, hV, hKV, hVS, hagree⟩ :=
    abrd c1 c2 i (hK1.inter_right hK2.isClosed)
      (fun b hb => faw b hb.1) (fun b hb => rc7 b hb.2) dxR fEv
  have cGA (b : B) (hb : b ∈ K2) : aeM b ∈ d.source :=
    hdS.symm ▸ rc7 b hb
  have csB : Continuous (aeM : B → B × Ico (0 : ℝ) 1) :=
    continuous_id.prodMk continuous_const
  let E1 := (aeM '' K1) \ V
  let E2 := (aeM '' K2) \ V
  have hE1 : Qd E1 := (hK1.image csB).diff hV
  have hE2 : Qd E2 := (hK2.image csB).diff hV
  have m0e : E1 ⊆ c1.source := by
    rintro z ⟨⟨b, hb, rfl⟩, _⟩
    exact faw b hb
  have m0f : E2 ⊆ d.source := by
    rintro z ⟨⟨b, hb, rfl⟩, _⟩
    exact cGA b hb
  have abrI : Disjoint E1 E2 := by
    apply disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨b, hb, rfl⟩ := hz1.1
    obtain ⟨a, ha, hab⟩ := hz2.1
    have he : a = b := congrArg Prod.fst hab
    exact hz1.2 (hKV ⟨b, ⟨hb, he ▸ ha⟩, rfl⟩)
  have abrJ : Qd (c1 '' E1) :=
    hE1.image_of_continuousOn (c1.continuousOn.mono m0e)
  have abrK : Qd (d '' E2) :=
    hE2.image_of_continuousOn (d.continuousOn.mono m0f)
  have abrL : Disjoint (c1 '' E1) (d '' E2) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hvalue⟩
    obtain ⟨b, hb, rfl⟩ := hz.1
    obtain ⟨a, ha, rfl⟩ := hw.1
    have hab : a = b := hi ((gQM a (m0f hw)).symm.trans
      (hvalue.trans (dxR b (m0e hz))))
    exact hz.2 (hKV ⟨b, ⟨hb, hab ▸ ha⟩, rfl⟩)
  obtain ⟨P1, P2, hP1, hP2, hE1P, hE2P, abrO⟩ :=
    normal_separation hE1.isClosed hE2.isClosed abrI
  obtain ⟨R1, R2, hR1, hR2, hE1R, hE2R, abrR⟩ :=
    normal_separation abrJ.isClosed abrK.isClosed abrL
  let V1 := P1 ∩ (c1.source ∩ c1 ⁻¹' R1)
  let V2 := P2 ∩ (d.source ∩ d ⁻¹' R2)
  have hV1 : IsOpen V1 := hP1.inter
    (c1.continuousOn.isOpen_inter_preimage c1.open_source hR1)
  have hV2 : IsOpen V2 := hP2.inter
    (d.continuousOn.isOpen_inter_preimage d.open_source hR2)
  have hE1V : E1 ⊆ V1 := fun z hz => ⟨hE1P hz, m0e hz, hE1R ⟨z, hz, rfl⟩⟩
  have hE2V : E2 ⊆ V2 := fun z hz => ⟨hE2P hz, m0f hz, hE2R ⟨z, hz, rfl⟩⟩
  let A1 := V1 ∪ V
  let A2 := V2 ∪ V
  have hA1 : IsOpen A1 := hV1.union hV
  have hA2 : IsOpen A2 := hV2.union hV
  have iOp : A1 ⊆ c1.source := by
    rintro z (hz | hz)
    · exact hz.2.1
    · exact (hVS hz).1
  have m0g : A2 ⊆ d.source := by
    rintro z (hz | hz)
    · exact hz.2.1
    · exact (hVS hz).2
  let e1 := c1.restr A1
  let e2 := d.restr A2
  have klK : e1.source = A1 := by
    change c1.source ∩ interior A1 = A1
    rw [hA1.interior_eq, inter_eq_right.mpr iOp]
  have klL : e2.source = A2 := by
    change d.source ∩ interior A2 = A2
    rw [hA2.interior_eq, inter_eq_right.mpr m0g]
  have heq : EqOn e1 e2 (e1.source ∩ e2.source) := by
    intro z hz
    have hz1 : z ∈ A1 := klK ▸ hz.1
    have hz2 : z ∈ A2 := klL ▸ hz.2
    rcases hz1 with hz1 | hzV
    · rcases hz2 with hz2 | hzV
      · exact (disjoint_left.mp abrO hz1.1 hz2.1).elim
      · exact hagree hzV
    · exact hagree hzV
  have mD : ∀ x ∈ e1.source, ∀ y ∈ e2.source, e1 x = e2 y → x = y := by
    intro x hx y hy hxy
    have hx1 : x ∈ A1 := klK ▸ hx
    have hy2 : y ∈ A2 := klL ▸ hy
    change c1 x = d y at hxy
    by_cases hxV : x ∈ V
    · exact d.injOn (hVS hxV).2 (m0g hy2) ((hagree hxV).symm.trans hxy)
    by_cases hyV : y ∈ V
    · exact c1.injOn (iOp hx1) (hVS hyV).1 (hxy.trans (hagree hyV).symm)
    have mlS : x ∈ V1 := hx1.resolve_right hxV
    have hyV2 : y ∈ V2 := hy2.resolve_right hyV
    exact (disjoint_left.mp abrR (hxy ▸ mlS.2.2) hyV2.2.2).elim
  obtain ⟨c, hcS, hce1, hce2⟩ := abrH e1 e2 heq mD
  refine ⟨c, ?_, ?_⟩
  · intro b hb
    rw [hcS, klK, klL]
    rcases hb with hb | hb
    · apply Or.inl
      by_cases hbV : aeM b ∈ V
      · exact Or.inr hbV
      · exact Or.inl (hE1V ⟨⟨b, hb, rfl⟩, hbV⟩)
    · apply Or.inr
      by_cases hbV : aeM b ∈ V
      · exact Or.inr hbV
      · exact Or.inl (hE2V ⟨⟨b, hb, rfl⟩, hbV⟩)
  · intro b hb
    have hb' : aeM b ∈ e1.source ∪ e2.source := hcS ▸ hb
    rcases hb' with hb' | hb'
    · exact (hce1 hb').trans (dxR b (iOp (klK ▸ hb')))
    · exact (hce2 hb').trans (gQM b (m0g (klL ▸ hb')))
end amA
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem gWz (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) (c : ℝ) :
    ∃ f : (E × ℝ) ≃ᴬ[ℝ] F,
      (∀ p, A (f p) = c + p.2) ∧ ∀ y, (f.symm y).2 = A y - c := by
  classical
  let B := A - AffineMap.const ℝ F c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  obtain ⟨a, R, hleft, hright, ha⟩ := B.ccX (F := E) hB hdim
  obtain ⟨v, hv⟩ := (LinearMap.surjective hA) (1 : ℝ)
  have mLw (x : E) : A (a x) = c := by
    have h := ha x
    change A (a x) - c = 0 at h
    linarith
  let g : (E × ℝ) →ᵃ[ℝ] F :=
    a.toAffineMap.comp (LinearMap.fst ℝ E ℝ).toAffineMap +
      ((LinearMap.snd ℝ E ℝ).smulRight v).toAffineMap
  have hg (p : E × ℝ) : g p = a p.1 + p.2 • v := rfl
  have b7m (p : E × ℝ) : A (g p) = c + p.2 := by
    rw [hg, add_comm (a p.1)]
    change A (p.2 • v +ᵥ a p.1) = c + p.2
    rw [A.map_vadd, map_smul, hv, mLw]
    change p.2 * 1 + c = c + p.2
    ring
  have hginj : Function.Injective g := by
    intro p q hpq
    have ht : p.2 = q.2 := by
      have h := congrArg A hpq
      rw [b7m, b7m] at h
      linarith
    have fO : a p.1 = a q.1 := by
      rw [hg, hg, ht] at hpq
      exact add_right_cancel hpq
    exact Prod.ext (hleft.injective fO) ht
  have hgsurj : Function.Surjective g := by
    intro y
    let t := A y - c
    let z := y - t • v
    have hyz : y - z = t • v := by dsimp [z]; abel
    have hzA : A z = c := by
      have h := A.linearMap_vsub y z
      change A.linear (y - z) = A y - A z at h
      rw [hyz, map_smul, hv] at h
      change t * 1 = A y - A z at h
      dsimp [t] at h
      linarith
    have hzB : z ∈ {x | B x = 0} := by
      change A z - c = 0
      exact sub_eq_zero.mpr hzA
    refine ⟨(R z, t), ?_⟩
    rw [hg, hright hzB]
    exact sub_add_cancel y (t • v)
  let f := (AffineEquiv.ofBijective ⟨hginj, hgsurj⟩).toContinuousAffineEquiv
  have hf (p : E × ℝ) : A (f p) = c + p.2 := b7m p
  refine ⟨f, hf, ?_⟩
  intro y
  have h := hf (f.symm y)
  rw [f.apply_symm_apply] at h
  linarith
theorem bHe.affine_image {S C d : Set E} {A : E → ℝ} {a : ℝ}
    (hcap : bHe S C d A a) (f : E ≃ᴬ[ℝ] F)
    (A' : F → ℝ) (b : ℝ) (j8 : ∀ x, A' (f x) ≤ b ↔ A x ≤ a) :
    bHe (f '' S) (f '' C) (f '' d) A' b := by
  obtain ⟨B, hB, hBC, gbR, hBE⟩ := hcap
  have fSI : f '' (S ∩ {x | A x ≤ a}) = (f '' S) ∩ {y | A' y ≤ b} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, (j8 x).mpr hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxb⟩
      exact ⟨x, ⟨hx, (j8 x).mp hxb⟩, rfl⟩
  have fq : f '' (d ∪ (S ∩ {x | A x ≤ a})) =
      (f '' d) ∪ ((f '' S) ∩ {y | A' y ≤ b}) := by
    rw [image_union, fSI]
  have hball := hB.affine_image f.toContinuousAffineMap f.injective.injOn
  change c8 ((ℝ × ℝ) × ℝ) (f '' B)
    (f '' (d ∪ (S ∩ {x | A x ≤ a}))) at hball
  have ayC := hBE.rmG f
  rw [fq] at hball ayC
  refine ⟨f '' B, hball, ?_, ?_, ayC⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (f.toHomeomorph.image_interior C).subset ⟨x, hBC hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (j8 x).mpr (gbR hx)
theorem rmO
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F → ℝ) (c t : ℝ)
    (ju : ∀ p, A (f p) = c + p.2) {S C : Set F} {d : Set (E × ℝ)} :
    bHe S C (f '' d) A (c + t) ↔
      bHe (f ⁻¹' S) (f ⁻¹' C) d Prod.snd t := by
  constructor
  · intro h
    have j8 (y : F) : (f.symm y).2 ≤ t ↔ A y ≤ c + t := by
      have hh := ju (f.symm y)
      rw [f.apply_symm_apply] at hh
      constructor <;> intro hy <;> linarith
    have wL := h.affine_image f.symm Prod.snd t j8
    simpa only [f.image_symm, f.preimage_image] using wL
  · intro h
    have j8 (p : E × ℝ) : A (f p) ≤ c + t ↔ p.2 ≤ t := by
      rw [ju]
      exact add_le_add_iff_left c
    have yI := h.affine_image f A (c + t) j8
    simpa only [f.image_preimage] using yI
theorem abRH (K : SimplicialComplex ℝ E) {r t : ℝ}
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.f8) {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (hdK : d ⊆ K.space) (ht : t ∈ Icc (-r) r) :
    c8 (ℝ × ℝ) (bMG e d t) (bMG e q t) := by
  let D : Set (E × ℝ) := K.space ×ˢ Icc (-r) r
  let i : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)
  have hi : Function.Injective i := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  have hdi := hd.affine_image i hi.injOn
  have m7c : i '' d ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hdK hx, ht⟩
  obtain ⟨g, hg, hge⟩ := he
  have hginj : InjOn g D := by
    intro x hx y hy hxy
    have hsub : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hge, hge]
      exact hxy
    exact congrArg Subtype.val (e.injective hsub)
  have himage (s : Set E) (hs : s ⊆ K.space) :
      g '' (i '' s) = bMG e s t := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨(x, t), hs hx, ht⟩, hx, rfl, hge _⟩
    · rintro ⟨p, hp, hpt, rfl⟩
      refine ⟨(p : E × ℝ), ⟨(p : E × ℝ).1, hp, ?_⟩, (hge p).symm⟩
      exact Prod.ext rfl hpt.symm
  have hpair := hdi.aqT hg m7c hginj
  rwa [himage d hdK, himage q (hd.1.trans hdK)] at hpair
theorem abRI
    (K : SimplicialComplex ℝ E) {r t c : ℝ}
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.f8)
    (a5D : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = 3) (jU : ∀ p, A (f p) = c + p.2)
    {S actual : Set F} {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (hdK : d ⊆ K.space) (ht : t ∈ Icc (-r) r)
    (adi : ∀ p, f (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (sW : S ∩ {y | A y - c ∈ Icc (-r) r} ⊆ f '' (K.space ×ˢ Icc (-r) r))
    (adD : c8 (ℝ × ℝ) actual (S ∩ {y | A y = c + t}))
    (abRJ : actual ⊆ {y | A y = c + t}) :
    f '' bMG e d t = actual := by
  have lW : f '' bMG e q t = S ∩ {y | A y = c + t} := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, hpt, rfl⟩, rfl⟩
      refine ⟨(adi p).mpr hp, ?_⟩
      change A (f (e p : E × ℝ)) = c + t
      rw [jU, a5D, hpt]
    · intro hy
      have cDs : A y - c ∈ Icc (-r) r := by
        have heq : A y - c = t := by rw [hy.2]; ring
        rw [heq]
        exact ht
      obtain ⟨z, hz, hzy⟩ := sW ⟨hy.1, cDs⟩
      let p := e.symm ⟨z, hz⟩
      have m7d : f (e p : E × ℝ) = y := by
        change f (e (e.symm ⟨z, hz⟩) : E × ℝ) = y
        rw [e.apply_symm_apply]
        exact hzy
      have hpq : (p : E × ℝ).1 ∈ q := (adi p).mp (m7d.symm ▸ hy.1)
      have hpt : (p : E × ℝ).2 = t := by
        have h := congrArg A m7d
        rw [jU, a5D, hy.2] at h
        linarith
      exact ⟨(e p : E × ℝ), ⟨p, hpq, hpt, rfl⟩, m7d⟩
  have sO := (abRH K e he hd hdK ht).affine_image
    f.toContinuousAffineMap f.injective.injOn
  change c8 (ℝ × ℝ) (f '' bMG e d t)
    (f '' bMG e q t) at sO
  rw [lW] at sO
  have adH : f '' bMG e d t ⊆ {y | A y = c + t} := by
    rintro _ ⟨_, ⟨p, _, hpt, rfl⟩, rfl⟩
    change A (f (e p : E × ℝ)) = c + t
    rw [jU, a5D, hpt]
  exact sO.m3q adD A hA hdim adH abRJ
theorem abIv
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    {r c : ℝ} (hr : 0 < r)
    (e : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc (-r) r))
    (he : e.f8)
    (a5D : ∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2)
    (hstart : ∀ p : (K.space ×ˢ Icc (-r) r : Set (E × ℝ)),
      (p : E × ℝ).2 = 0 → e p = p)
    (f : (E × ℝ) ≃ᴬ[ℝ] F) (A : F →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ F = 3) (jU : ∀ p, A (f p) = c + p.2)
    {S C : Set F} {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (hdK : d ⊆ interior K.space) (hdC : ∀ x ∈ d, f (x, (0 : ℝ)) ∈ interior C)
    (adi : ∀ p, f (e p : E × ℝ) ∈ S ↔ (p : E × ℝ).1 ∈ q)
    (sW : S ∩ {y | A y - c ∈ Icc (-r) r} ⊆ f '' (K.space ×ˢ Icc (-r) r))
    (disks : ℝ → Set F)
    (a5d : ∀ t ∈ Icc (-r) r,
      c8 (ℝ × ℝ) (disks (c + t)) (S ∩ {y | A y = c + t}) ∧
        disks (c + t) ⊆ {y | A y = c + t}) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      ∀ a b : ℝ, |a - c| ≤ ε → |b - c| ≤ ε → a ≤ b →
        bHe S C (disks a) A a →
          bHe S C (disks b) A b := by
  have hdC' : ∀ x ∈ d, (x, (0 : ℝ)) ∈ interior (f ⁻¹' C) := by
    intro x hx
    exact (f.toHomeomorph.preimage_interior C).subset (hdC x hx)
  have dyr : (f ⁻¹' S) ∩ {p | p.2 ∈ Icc (-r) r} ⊆ K.space ×ˢ Icc (-r) r := by
    intro p hp
    have hh : A (f p) - c = p.2 := by rw [jU]; ring
    have hfp : f p ∈ S ∩ {y | A y - c ∈ Icc (-r) r} := by
      refine ⟨hp.1, ?_⟩
      change A (f p) - c ∈ Icc (-r) r
      rw [hh]
      exact hp.2
    obtain ⟨z, hz, hzp⟩ := sW hfp
    exact f.injective hzp ▸ hz
  obtain ⟨ε, hε, hεr, hstep⟩ := abEg K hK hcv hr e he
    a5D hstart hd.isCompact hdK hdC' hd.1 adi dyr
  have sO (t : ℝ) (ht : t ∈ Icc (-r) r) :
      f '' bMG e d t = disks (c + t) :=
    abRI K e he a5D f A hA hdim jU hd
      (hdK.trans interior_subset) ht adi sW (a5d t ht).1 (a5d t ht).2
  refine ⟨ε, hε, hεr, ?_⟩
  intro a b ha hb hab hcap
  have haI : a - c ∈ Icc (-r) r := by
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    constructor <;> linarith
  have hbI : b - c ∈ Icc (-r) r := by
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    constructor <;> linarith
  have hca : c + (a - c) = a := by ring
  have hcb : c + (b - c) = b := by ring
  have cAg : bHe (f ⁻¹' S) (f ⁻¹' C)
      (bMG e d (a - c)) Prod.snd (a - c) := by
    apply (rmO f A c (a - c) jU).mp
    simpa only [sO (a - c) haI, hca] using hcap
  have j6 := hstep (a - c) (b - c) ha hb (sub_le_sub_right hab c) cAg
  have wL := (rmO f A c (b - c) jU).mpr j6
  simpa only [sO (b - c) hbI, hcb] using wL
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abGy {E F : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {R D : Set E} {S : Set F} (a : E ≃ᴬ[ℝ] V3)
    (cho : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) (a '' R))
    (hR : Qd R) (hreg : closure (interior R) = R) (hDR : D ⊆ R)
    (b : closedBall (0 : V2) 1 ≃ₜ D) (hb : b.f8)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere (0 : V2) 1)
    (e : S ≃ₜ frontier R) (he : e.f8) :
    Nonempty (aqk R D b) := by
  obtain ⟨_, ⟨JF, hJF, cW, _⟩, _⟩ := he.symm
  exact abFg hR hreg hDR b hb JF hJF cW
    (fun p => abE6 a cho hDR b hb kZ p.property)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
  {C : cdk T c}
structure rhR
    (P : dZV T C) (p : T.disk.vertices) where
  map : E × ℝ → E
  afd : fF map
    ((T.aV1 p ∩ frontier R) ×ˢ I)
  injective : InjOn map ((T.aV1 p ∩ frontier R) ×ˢ I)
  image_eq : map '' ((T.aV1 p ∩ frontier R) ×ˢ I) =
    (T.aiQ p).space ∩ frontier R
  central : ∀ x ∈ T.aV1 p ∩ frontier R, map (x, 0) = x
  rim : ∀ x ∈ (T.aV1 p ∩ frontier R) ×ˢ I,
    map x ∈ ((T.aiQ p).link p).space ↔
      x.1 ∈ ((T.aiQ p).link p).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ x ∈ (T.aV1 p ∩ frontier R) ×ˢ I,
    0 ≤ C.labels.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.aV1 p ∩ frontier R) ×ˢ I,
    C.labels.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  dYB : ∀ s ∈ T.disk.faces, s ∈ T.boundary.faces →
    (p : E) ∈ s → s.card = 2 → ∀ t ∈ I,
      map (s.centroid ℝ id, t) = P.map s (s.centroid ℝ id, t)
theorem dZV.iWF
    (P : dZV T C)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p : T.disk.vertices) (ah0 : (p : E) ∈ frontier R) :
    Nonempty (rhR P p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let A := T.aV1 p ∩ frontier R
  let F := (T.aiQ p).space ∩ frontier R
  let Q := F ∩ ((T.aiQ p).link p).space
  obtain ⟨a, ha, hA, hf, hzero, ajO⟩ := T.iWC C p ah0
  have haA (i : Bool) : a i ∈ A := by
    apply hA.1
    cases i <;> simp
  have haQ (i : Bool) : a i ∈ Q := by
    apply (ajO.symm.subset ?_).1
    cases i <;> simp
  have bOz (i : Bool) : ∃ s : Finset E, s ∈ T.disk.faces ∧ s ∈ T.boundary.faces ∧
      (p : E) ∈ s ∧ s.card = 2 ∧ s.centroid ℝ id = a i :=
    (T.fwR kZ p (a i)).mp
      ⟨haA i, (haQ i).2⟩
  choose s hsD hsF hps hsc hsa using bOz
  have bjQ (i : Bool) : 2 ≤ (s i).card := by rw [hsc i]
  have bEj (i : Bool) : a i ∈ T.apH (s i) := by
    rw [← hsa i]
    have hxD : (s i).centroid ℝ id ∈ D := T.beI.subset
      (T.disk.convexHull_subset_space (hsD i)
        ((s i).centroid_mem_convexHull (T.disk.nonempty_of_mem_faces (hsD i))))
    exact ⟨⟨(T.ambient.m6 (s i)).vertices_subset_space
      (T.ambient.blJ (T.aQa (hsD i))),
      T.dZW hxD⟩, hxD⟩
  let fiber : Bool → ℝ → E := fun i t => P.map (s i) (a i, t)
  have hI := aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have aiS (i : Bool) : fF (fiber i) I := by
    let j : ℝ →ᴬ[ℝ] E × ℝ :=
      (ContinuousAffineMap.const ℝ ℝ (a i)).prod (ContinuousAffineMap.id ℝ ℝ)
    have hj : fF j I := ⟨K, hK, hKI, K.wY j⟩
    exact (P.afd (s i) (hsD i) (bjQ i)).comp hj
      (fun _ ht => ⟨bEj i, ht⟩)
  have hfi (i : Bool) : InjOn (fiber i) I := by
    intro x hx y hy he
    exact congrArg Prod.snd
      (P.injective (s i) (hsD i) (bjQ i) ⟨bEj i, hx⟩ ⟨bEj i, hy⟩ he)
  have hfa (i : Bool) : fiber i 0 = a i :=
    P.central (s i) (hsD i) (bjQ i) (a i) (bEj i)
  have aNM (i : Bool) : fiber i '' I = T.ad3 (s i) ∩ frontier R := by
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
      0 ≤ C.labels.height p (fiber i t) ↔ 0 ≤ t :=
    P.positive _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  have hfneg (i : Bool) (t : ℝ) (ht : t ∈ I) :
      C.labels.height p (fiber i t) ≤ 0 ↔ t ≤ 0 :=
    P.negative _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  obtain ⟨H, hH, hH0, hHF, hHQ, hHP, hHM⟩ := gWy a
    (T.iWA p ah0) hA ha (C.labels.height p) hf hzero ajO
    fiber aiS hfi hfa hfQ hdis hfpos hfneg
  obtain ⟨g, hg, hgH⟩ := hH
  have bVa (x : E) (hx : x ∈ A) :
      x ∈ ((T.aiQ p).link p).space ↔ x ∈ ({a false, a true} : Set E) := by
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
    have j6 := (T.fwR kZ p
      (t.centroid ℝ id)).mpr ⟨t, htD, htF, hpt, htc, rfl⟩
    have he := (bVa _ j6.1).mp j6.2
    have aas (i : Bool) (hi : t.centroid ℝ id = a i) :
        g (t.centroid ℝ id, v) = P.map t (t.centroid ℝ id, v) := by
      have hts : t = s i := by
        have h : (⟨t, T.aQa htD⟩ : T.ambient.faces) =
            ⟨s i, T.aQa (hsD i)⟩ := T.ambient.aGt
          (show (t.centroid ℝ id) = (s i).centroid ℝ id from hi.trans (hsa i).symm)
        exact congrArg Subtype.val h
      rw [hi, ← hgH ⟨(a i, v), haA i, hv⟩]
      exact (hHF i ⟨v, hv⟩).trans (by change P.map (s i) _ = P.map t _; rw [hts])
    rcases he with he | he
    · exact aas false he
    · exact aas true he
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] (V2 × ℝ)}
  {C : cdk T c}
  {P : dZV T C} {p : T.disk.vertices}
theorem knk.iW0
    (F : knk P p) :
    ∃ H : (T.aV1 p ×ˢ I : Set (E × ℝ)) ≃ₜ T.ad3 {(p : E)},
      H.f8 ∧
      (∀ (x : E) (hx : x ∈ T.aV1 p),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x) ∧
      (∀ (x : E × ℝ) (hx : x ∈ (T.ak6 {(p : E)} ∩ D) ×ˢ I),
        (H ⟨x, ⟨(T.duV p).1 hx.1, hx.2⟩⟩ : E) = F.map x) ∧
      ∀ x : (T.aV1 p ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ frontier R ↔ (x : E × ℝ).1 ∈ frontier R := by
  classical
  let B := T.aV1 p
  let N := T.ad3 {(p : E)}
  let Q := T.ak6 {(p : E)}
  let q := Q ∩ D
  let h := C.labels.height p
  let Np := N ∩ {x | 0 ≤ h x}
  let Nm := N ∩ {x | h x ≤ 0}
  let Sp := (Q ∩ {x | 0 ≤ h x}) ∪ B
  let Sm := (Q ∩ {x | h x ≤ 0}) ∪ B
  have hB : c8 (ℝ × ℝ) B q := T.duV p
  have bYx : IsClosed R := by
    rw [← T.dZX]
    exact (T.region.adC (T.finite.subset T.gWV)).isClosed
  have hQN : Q ⊆ N := by
    have hq : Q = (((T.aiQ p).link p).space ∩ R) ∪
        ((T.aiQ p).space ∩ frontier R) := by
      simp only [Q, aqk.ak6,
        Finset.centroid_singleton, id_eq, aqk.aiQ]
    rw [hq]
    rintro x (hx | hx)
    · have ace : (T.aiQ p).link p ≤ T.aiQ p := fun _ hs => hs.1
      exact ⟨SimplicialComplex.zV ace hx.1, hx.2⟩
    · exact ⟨hx.1, bYx.frontier_subset hx.2⟩
  have hbase : B = N ∩ D := by
    rw [show B = (T.aiQ p).space ∩ D from T.eEd p]
    ext x
    change (x ∈ (T.aiQ p).space ∧ x ∈ D) ↔
      (x ∈ (T.aiQ p).space ∧ x ∈ R) ∧ x ∈ D
    constructor
    · exact fun hx => ⟨⟨hx.1, T.dZW hx.2⟩, hx.2⟩
    · exact fun hx => ⟨hx.1.1, hx.2⟩
  have dhD (x : E) (hx : x ∈ N) : x ∈ B ↔ h x = 0 := by
    have he := C.labels.height_eq_zero_iff p
      (T.ei2 p (Finset.mem_singleton_self _) hx) hx.2
    rw [hbase]
    exact (and_iff_right hx).trans he.symm
  have kS (x : E × ℝ) (hx : x ∈ q ×ˢ I) : F.map x ∈ B ↔ x.2 = 0 := by
    rw [dhD _ (hQN (F.inside hx))]
    constructor
    · intro he
      exact le_antisymm ((F.negative x hx).mp he.le) ((F.positive x hx).mp he.ge)
    · intro ht
      exact le_antisymm ((F.negative x hx).mpr ht.le) ((F.positive x hx).mpr ht.ge)
  obtain ⟨a5s, aKQ⟩ := T.fwZ p
    (C.labels.weight p) (C.labels.nonzero p)
  change c8 V Np Sp at a5s
  change (Sp \ B).Nonempty at aKQ
  have fvC := T.fwZ p
    (-C.labels.weight p) (neg_ne_zero.mpr (C.labels.nonzero p))
  have iW5 : c8 V Nm Sm ∧ (Sm \ B).Nonempty := by
    simpa only [Nm, Sm, h, B, N, Q, cjl.height,
      neg_mul, neg_nonneg]
      using fvC
  obtain ⟨iW6, dfj⟩ := iW5
  have aeB : q ×ˢ I+ ⊆ q ×ˢ I := fun _ hx =>
    ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩
  obtain ⟨K, hK, hKs, _⟩ := F.afd
  let a : (E × ℝ) →ᵃ[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap.toAffineMap
  obtain ⟨L, hL, hLs⟩ := K.bKa hK {a}
  have bQL : L.space = q ×ˢ I+ := by
    rw [hLs, hKs]
    ext x
    simp only [Finset.mem_singleton, forall_eq, mem_inter_iff, mem_prod, mem_Icc]
    change (((x.1 ∈ q ∧ -1 ≤ x.2 ∧ x.2 ≤ 1) ∧ -x.2 ≤ 0) ↔
      (x.1 ∈ q ∧ 0 ≤ x.2 ∧ x.2 ≤ 1))
    constructor
    · exact fun hx => ⟨hx.1.1, neg_nonpos.mp hx.2, hx.1.2.2⟩
    · exact fun hx => ⟨⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩,
        neg_nonpos.mpr hx.2.1⟩
  have hFp : fF F.map (q ×ˢ I+) := by
    rw [← bQL]
    exact F.afd.restrict L hL (bQL.subset.trans aeB)
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hj : fF j (q ×ˢ I+) :=
    ⟨L, hL, bQL, L.wY j⟩
  have bXT : MapsTo j (q ×ˢ I+) (q ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -x.2 ∈ I
    constructor <;> linarith [hx.2.1, hx.2.2]
  let Fm := F.map ∘ j
  have hFm : fF Fm (q ×ˢ I+) := F.afd.comp hj bXT
  have him : InjOn Fm (q ×ˢ I+) := by
    intro x hx y hy he
    have he' := F.injective (bXT hx) (bXT hy) he
    change (x.1, -x.2) = (y.1, -y.2) at he'
    have fO := congrArg (fun z : E × ℝ => z.1) he'
    have kJ := congrArg (fun z : E × ℝ => z.2) he'
    exact Prod.ext fO (neg_injective kJ)
  have iW7 : MapsTo F.map (q ×ˢ I+) Sp := by
    intro x hx
    exact Or.inl ⟨F.inside (aeB hx), (F.positive x (aeB hx)).mpr hx.2.1⟩
  have dSu : MapsTo Fm (q ×ˢ I+) Sm := by
    intro x hx
    exact Or.inl ⟨F.inside (bXT hx),
      (F.negative (j x) (bXT hx)).mpr (neg_nonpos.mpr hx.2.1)⟩
  have iW8 (x : E) (hx : x ∈ q) : Fm (x, 0) = x := by
    change F.map (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact F.central x hx
  have iW9 (x : E × ℝ) (hx : x ∈ q ×ˢ I+) : Fm x ∈ B ↔ x.2 = 0 := by
    change F.map (j x) ∈ B ↔ x.2 = 0
    rw [kS _ (bXT hx)]
    change -x.2 = 0 ↔ x.2 = 0
    exact neg_eq_zero
  obtain ⟨HP, hHP, fw0, iXa, _, _⟩ := a5s.fuq hB
    subset_union_right aKQ F.map hFp (F.injective.mono aeB) iW7 F.central
    (fun x hx => kS x (aeB hx))
  obtain ⟨HM, hHM, iXb, iXc, _, _⟩ := iW6.fuq hB
    subset_union_right dfj Fm hFm him dSu iW8 iW9
  have nZ : Nm ∩ Np = B := by
    ext x
    constructor
    · intro hx
      exact (dhD x hx.1.1).mpr (le_antisymm hx.1.2 hx.2.2)
    · intro hx
      have hxN := (hbase.subset hx).1
      have hz := (dhD x hxN).mp hx
      exact ⟨⟨hxN, hz.le⟩, hxN, hz.ge⟩
  have hcover : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (h x) 0).elim (fun hz => Or.inl ⟨hx, hz⟩)
        (fun hz => Or.inr ⟨hx, hz⟩)
  obtain ⟨H, hH, cWw, cV0⟩ :=
    hB.m1n HM HP hHM hHP iXb fw0 nZ hcover
  have hcenter (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (cWw                   (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (fw0 x hx)
  have kH (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F.map x := by
    by_cases ht : 0 ≤ x.2
    · exact (cWw x ⟨hB.1 hx.1, ht, hx.2.2⟩).trans
        (iXa x ⟨hx.1, ht, hx.2.2⟩)
    · have ht' : x.2 ≤ 0 := (lt_of_not_ge ht).le
      have hy : (x.1, -x.2) ∈ q ×ˢ I+ :=
        ⟨hx.1, neg_nonneg.mpr ht', by linarith [hx.2.1]⟩
      have hval := (cV0 x ⟨hB.1 hx.1, hx.2.1, ht'⟩).trans
        (iXc (x.1, -x.2) hy)
      have hvalue : Fm (x.1, -x.2) = F.map x := by
        change F.map (x.1, - -x.2) = F.map x
        simp only [neg_neg, Prod.mk.eta]
      exact hval.trans hvalue
  refine ⟨H, hH, hcenter, kH, ?_⟩
  intro x
  constructor
  · intro hxF
    obtain ⟨y, hy, hyx⟩ := F.fwY ⟨(H x).property.1, hxF⟩
    have he : H ⟨y, ⟨hB.1 hy.1, hy.2⟩⟩ = H x :=
      Subtype.ext ((kH y hy).trans hyx)
    have hey : y = (x : E × ℝ) := congrArg Subtype.val (H.injective he)
    have hyF : y.1 ∈ frontier R := (F.proper y hy).mp (hyx.symm ▸ hxF)
    exact congrArg Prod.fst hey ▸ hyF
  · intro hxF
    have hxq : (x : E × ℝ).1 ∈ q := by
      rw [show q = T.ak6 {(p : E)} ∩ D from rfl, T.cWy]
      exact Or.inr ⟨x.property.1, hxF⟩
    rw [kH (x : E × ℝ) ⟨hxq, x.property.2⟩]
    exact (F.proper x ⟨hxq, x.property.2⟩).mpr hxF
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.abGn
    (T : aqk R D b) (p : T.disk.vertices)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2) (hps : (p : E) ∈ s) :
    T.apH s ⊆ T.ak6 {(p : E)} ∩ D ∧
      T.ad3 s ⊆ T.ak6 {(p : E)} := by
  have hne : {(p : E)} ≠ s := by
    intro heq
    have h := congrArg Finset.card heq
    rw [Finset.card_singleton, hcard] at h
    omega
  have hsub := T.eiS p.property hs
    ((Finset.singleton_subset_iff.mpr hps).ssubset_of_ne hne)
  exact ⟨fun _ hx => ⟨hsub hx.1, hx.2⟩, hsub⟩
theorem aqk.iXk
    (T : aqk R D b) (p : T.disk.vertices) :
    T.aV1 p ∩ ((T.aiQ p).link p).space =
      ⋃ s ∈ T.disk.faces, ⋃ (_ : s.card = 2), ⋃ (_ : (p : E) ∈ s), T.apH s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  let N := T.aiQ p
  let L := T.disk.m6 {(p : E)}
  have hLN : L ≤ N := T.ambient.bG0
    T.disk T.aQa {(p : E)}
  have ab8 : L.jZ p = L := by
    simpa only [L, Finset.centroid_singleton, id_eq] using
      T.disk.bpt p.property
  have ace : (L.link p).space = L.space ∩ (N.link p).space :=
    N.cEv L hLN p ab8
  ext x
  constructor
  · intro hx
    have hxL : x ∈ (L.link p).space := ace.symm.subset hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxL
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      (T.disk.bD8 f).mp hf.1.1
    have z4 (u : Finset E) (hu : u ∈ a) : (p : E) ∈ u ∧ u ≠ {(p : E)} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : T.disk.faces) = ⟨u, q7 u hu⟩ :=
        T.disk.aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      refine ⟨bW7 ▸ hpv (Finset.mem_singleton_self _), ?_⟩
      intro hueq
      apply hf.2.1
      simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
    obtain ⟨v, hv, aFM⟩ := a.exists_min_image Finset.card ha
    have asM (u : Finset E) (hu : u ∈ a) : v ⊆ u := by
      rcases hchain v hv u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (aFM u hu)).symm.subset
    have hnot : ¬ v ⊆ {(p : E)} := fun h => (z4 v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (z4 v hv).1))
    obtain ⟨q, hqv, bEZ⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ (p : E) := by simpa only [Finset.mem_singleton] using bEZ
    let s : Finset E := {(p : E), q}
    have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(z4 v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ T.disk.faces := T.disk.down_closed (q7 v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have cKU : f ∈ (T.disk.m6 s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, q7 u hu, hsv.trans (asM u hu), huy⟩
    have brx : x ∈ T.apH s := by
      rw [T.kng]
      exact (T.disk.m6 s).convexHull_subset_space cKU hxf
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨hcard, hps, brx⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    have hxN : x ∈ N.space := SimplicialComplex.zV
      (T.ambient.a04 (Finset.singleton_subset_iff.mpr hps)) hx.1.1
    exact ⟨(T.eEd p).symm.subset ⟨hxN, hx.2⟩,
      T.e3W p hs hcard hps hx.1.1⟩
theorem aqk.iXd
    (T : aqk R D b) (p : T.disk.vertices) :
    T.ak6 {(p : E)} ∩ D =
      (⋃ s ∈ T.disk.faces, ⋃ (_ : s.card = 2), ⋃ (_ : (p : E) ∈ s), T.apH s) ∪
        (T.aV1 p ∩ frontier R) := by
  rw [T.cWy, T.iXk]
theorem aqk.iW3
    (T : aqk R D b) {s : Finset E}
    (hs : s ∈ T.disk.faces) (hsF : s ∉ T.boundary.faces) :
    T.apH s ∩ frontier R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hx.2.2 (T.e4m hs hsF hx.1.1.1)
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem bHe.abEs
    {S C : Set E} (A : E → ℝ) (d : ℝ → Set E) {a b : ℝ} (hab : a ≤ b)
    (hlocal : ∀ c ∈ Icc a b, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
        |u - c| ≤ ε → |v - c| ≤ ε → u ≤ v →
        bHe S C (d u) A u → bHe S C (d v) A v)
    (hstart : bHe S C (d a) A a) :
    bHe S C (d b) A b := by
  classical
  choose ε hε hstep using fun c : Icc a b => hlocal c c.property
  let U : Icc a b → Set (Icc a b) :=
    fun c => {t | (t : ℝ) ∈ Ioo ((c : ℝ) - ε c) ((c : ℝ) + ε c)}
  have hU : ∀ c, IsOpen (U c) := fun _ => isOpen_Ioo.preimage continuous_subtype_val
  have hcover : univ ⊆ ⋃ c, U c := by
    intro t _
    apply mem_iUnion.mpr
    refine ⟨t, ?_⟩
    change (t : ℝ) - ε t < (t : ℝ) ∧ (t : ℝ) < (t : ℝ) + ε t
    constructor <;> linarith [hε t]
  obtain ⟨t, ht0, dMq, ⟨N, htN⟩, ahG⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hU hcover
  have hcap : ∀ n : ℕ, bHe S C (d (t n)) A (t n) := by
    intro n
    induction n with
    | zero => simpa only [ht0] using hstart
    | succ n ih =>
      obtain ⟨c, hc⟩ := ahG n
      have hn : t n ≤ t (n + 1) := dMq (Nat.le_succ n)
      have hleft := hc (left_mem_Icc.mpr hn)
      have hright := hc (right_mem_Icc.mpr hn)
      change (c : ℝ) - ε c < (t n : ℝ) ∧ (t n : ℝ) < (c : ℝ) + ε c at hleft
      change (c : ℝ) - ε c < (t (n + 1) : ℝ) ∧
        (t (n + 1) : ℝ) < (c : ℝ) + ε c at hright
      have hl : |(t n : ℝ) - (c : ℝ)| ≤ ε c :=
        abs_le.mpr ⟨by linarith [hleft.1], by linarith [hleft.2]⟩
      have hr : |(t (n + 1) : ℝ) - (c : ℝ)| ≤ ε c :=
        abs_le.mpr ⟨by linarith [hright.1], by linarith [hright.2]⟩
      exact hstep c (t n) (t (n + 1)) (t n).property (t (n + 1)).property hl hr hn ih
  simpa only [htN N le_rfl] using hcap N
theorem abEt [FiniteDimensional ℝ E]
    {S C T : Set E} (A : E → ℝ) (d : ℝ → Set E) {a b : ℝ} (hab : a ≤ b)
    (hlocal : ∀ c ∈ Icc a b, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b →
        |u - c| ≤ ε → |v - c| ≤ ε → u ≤ v →
        bHe S C (d u) A u → bHe S C (d v) A v)
    (hstart : bHe S C (d a) A a)
    (hdim : Module.finrank ℝ E = 3)
    (hT : c8 ((ℝ × ℝ) × ℝ) T (d b ∪ (S ∩ {x | b ≤ A x})))
    (hTE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1})
      ((d b ∪ (S ∩ {x | b ≤ A x})) ×ˢ {(1 : ℝ)}))
    (hd : c8 (ℝ × ℝ) (d b) (S ∩ {x | A x = b}))
    (aiW : d b ⊆ {x | A x = b}) (cnE : d b ∩ S = S ∩ {x | A x = b})
    (gbS : T ⊆ {x | b ≤ A x}) (fxo : T ∩ {x | A x = b} = d b)
    (jG : (S ∩ {x | A x < b}).Nonempty)
    (j4 : (S ∩ {x | b < A x}).Nonempty) (hTC : T ⊆ interior C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hC : Qd C) (a3t : Convex ℝ C) (aYC : (interior C).Nonempty)
    (hKC : K.space = C) : Set.bY7 S C := by
  have j6 := bHe.abEs A d hab hlocal hstart
  exact j6.abEn hdim hT hTE hd aiW cnE gbS fxo
    jG j4 hTC K hK hC a3t aYC hKC
end PoincareMT.aY.a3B
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abHg
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ K.faces) (hcard : ∀ j, (s j).card = 3)
    (a p : Bool → E)
    (ha : ∀ j, a j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (hp : ∀ j, p j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hfzero : ∀ j, f j 0 = a j)
    {R : ℝ} (hR : 0 < R)
    (awY : ∀ j x, x ∈ box R → (f j x ∈ K.space ↔ x.2 = 0))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (bRR : ∀ j x, (L j (f j x)).2 = x.2)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ j x, (L j x).1.1 = A x)
    (bJQ : ∀ j x, A (f j x) = x.1.1)
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (as2 : ∀ j x, x ∈ box R → x.1.1 = 0 → (f j x ∈ d ↔ 0 ≤ x.2))
    (B : SimplicialComplex ℝ E) (hB : B.faces.Finite)
    {C : Set E} (hC : Qd C) (hcv : Convex ℝ C)
    (hBC : B.space = C) (hzero : (0 : E) ∈ interior C)
    (Z : Finset (E →ₗ[ℝ] ℝ)) (hZ : C = {x | ∀ Q ∈ Z, Q x ≤ 1})
    (hpC : ∀ j, p j ∈ frontier C) (hpne : p false ≠ p true)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPS : P.boundary ℝ = frontier C ∩ K.space)
    (a35 : P.boundary ℝ ∩ {x | A x = 0} = {p false, p true})
    (gb6 : ∃ x ∈ P.boundary ℝ, A x < 0)
    (iYD : ∃ x ∈ P.boundary ℝ, 0 < A x)
    (hcone : C ∩ K.space = convexJoin ℝ {0} (P.boundary ℝ))
    (ρ : Bool → ℝ) (hρ : ∀ j, 1 < ρ j) (hpa : ∀ j, p j = ρ j • a j)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (ahi : ∀ j t z, L j (f j ((t, 0), z)) = ((t, σ j), z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (H : Qb E ((ℝ × ℝ) × ℝ))
      (F : ((ℝ × ℝ) × ℝ) → E),
      δ ∈ Ioo 0 ε ∧ δ < R ∧ H.source = interior C ∧
      F = H.symm ∘ aYr δ (σ false) (σ true) ∧
      F '' box δ ⊆ interior C ∧
      fF F (box δ) ∧ InjOn F (box δ) ∧
      c8 ((ℝ × ℝ) × ℝ) (F '' box δ) (F '' cpZ δ) ∧
      (∀ x ∈ box δ, A (F x) = x.1.1) ∧
      (∀ x ∈ box δ, F x ∈ K.space ↔ x.2 = 0) ∧
      (∀ j t z, t ∈ Icc (-δ) δ → z ∈ Icc (-δ) δ →
        F ((t, if j then δ else -δ), z) = f j ((t, 0), z)) ∧
      (∀ j, f j '' box δ ⊆ H.source) ∧
      (∀ j x, x ∈ box δ → H (f j x) = L j (f j x)) ∧
      (∀ x ∈ box δ,
        H (F x) = aYr δ (σ false) (σ true) x) ∧
      F '' (({0} ×ˢ Icc (-δ) δ) ×ˢ {0}) =
        segment ℝ 0 (a false) ∪ segment ℝ 0 (a true) := by
  have hLa (j : Bool) : L j (a j) = ((0, σ j), 0) := by
    rw [← hfzero j]
    exact ahi j 0 0
  let iYE (j : Bool) : ℝ := ρ j * σ j
  have abHh : iYE false < 0 :=
    mul_neg_of_pos_of_neg (zero_lt_one.trans (hρ false)) bKs
  have abHi : 0 < iYE true :=
    mul_pos (zero_lt_one.trans (hρ true)) a6u
  have hLp (j : Bool) : L j (p j) = ((0, iYE j), 0) := by
    rw [hpa j, map_smul, hLa j]
    simp only [iYE, Prod.smul_mk, smul_eq_mul, mul_zero]
  obtain ⟨D, G, ψ, r, O, hD, hDc, brQ, asP, hG, amm, hGL,
    hpos, hneg, adH⟩ :=
    K.abHj hK hbound s hs hcard a p ha hp f hfzero
      hR awY L bRR A hA hdim ju bJQ hd aiW as2
      B hB hC hcv hBC hzero Z hZ hpC hpne P hP amM hPS a35 gb6 iYD
      iYE abHh abHi hLp (fun _ => R) (fun _ => hR)
  simp only [forall_and] at amm
  rcases amm with ⟨_, _, aV4, hr, _, _, _, _, _, hO, hpO, hOP, afR⟩
  have abHk : P.boundary ℝ ⊆ frontier C := by
    rw [hPS]
    exact inter_subset_left
  have abHl : (P.boundary ℝ).Nonempty := ⟨gb6.choose, gb6.choose_spec.1⟩
  have abHm (x : frontier C) :
      (x : E) ∈ P.boundary ℝ ↔ (G x : (ℝ × ℝ) × ℝ).2 = 0 := by
    rw [hPS]
    exact (and_iff_right x.property).trans (adH x)
  obtain ⟨T, e, η, hη, _, he, _, _, a5D, e4o, aas, agg, knv, _⟩ :=
    hG.abHn hC hcv hzero brQ asP
      hdim A hpos hneg abHk abHl abHm ψ r (fun j => (hr j).1)
      p L afR (fun j i => hGL i j) ju f a hfzero hpC ρ hρ hpa
      O hO hpO hOP σ ahi (lt_min hε hR)
  have abHo (x : C) :
      (e x : (ℝ × ℝ) × ℝ).2 = 0 ↔ (x : E) ∈ K.space := by
    rw [e4o x, ← hcone]
    exact and_iff_right x.property
  let Q (j : Bool) : Set E := ψ j '' c5P (r j) (false, false)
  have hpQ (j : Bool) : p j ∈ Q j :=
    ⟨0, ⟨left_mem_uIcc, left_mem_uIcc⟩, aV4 j⟩
  have ri1 (j : Bool) : p j ∈ C := hC.isClosed.frontier_subset (hpC j)
  have mJ := he.abHp hdim hcv hzero
    Q p a ri1 hpQ ρ hρ hpa L (fun j => aas j (false, false)) σ bKs a6u hLa
  obtain ⟨H, δ, F, hδ, hsource, _, _, hInv, hF, hPT, akw, awv,
    _, _, hball, e4p, yI, bph, cVo, abHq⟩ :=
    he.abHr hdim A a5D abHo σ (bKs.trans a6u)
      mJ f L hη.1 agg knv ahi
  let N := aYr δ (σ false) (σ true)
  have dsp := (e4q hδ.1 (bKs.trans a6u)).2.1
  have gHn (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box δ) : N x ∈ H.target :=
    hPT (dsp.subset (mem_image_of_mem _ hx))
  have bLS : F '' box δ ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hF, Function.comp_apply, ← hsource]
    exact H.map_target (gHn x hx)
  have abHs (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box δ) : H (F x) = N x := by
    rw [hF, Function.comp_apply]
    exact H.right_inv (gHn x hx)
  have lP := e.abHt H.symm hInv hcv
    (interior_subset hzero) Q p a ri1 hpQ ρ hρ hpa L
    (fun j => aas j (false, false)) σ bKs a6u hLa
  refine ⟨δ, H, F, ⟨hδ.1, hδ.2.trans (hη.2.trans_le (min_le_left _ _))⟩,
    hδ.2.trans (hη.2.trans_le (min_le_right _ _)), hsource, hF, bLS,
    akw, awv, hball, bph, cVo, abHq, e4p, yI,
    abHs, ?_⟩
  calc
    F '' (({0} ×ˢ Icc (-δ) δ) ×ˢ {0}) =
        H.symm '' (N '' (({0} ×ˢ Icc (-δ) δ) ×ˢ {0})) := by
      rw [hF]
      exact (image_image H.symm N _).symm
    _ = H.symm '' (({0} ×ˢ Icc (σ false) (σ true)) ×ˢ {0}) := by
      rw [ri2 hδ.1 (bKs.trans a6u)]
    _ = _ := lP
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "W" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem rmg {N : Set E} {a z q : E}
    (hN : c8 ℝ N {a, z}) (f : E → ℝ)
    (hf : ContinuousOn f N) (hzero : N ∩ {x | f x = 0} = {q})
    (hsign : (f a < 0 ∧ 0 < f z) ∨ (0 < f a ∧ f z < 0)) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧ F '' I = N ∧
      F 0 = q ∧ (∀ t ∈ I, F t ∈ ({a, z} : Set E) ↔ t ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
      ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
  have aj4 {an ap : E} (hpair : c8 ℝ N {an, ap})
      (hn : f an < 0) (hp : 0 < f ap) :
      ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧ F '' I = N ∧
        F 0 = q ∧ (∀ t ∈ I, F t ∈ ({an, ap} : Set E) ↔
          t ∈ ({-1, 1} : Set ℝ)) ∧
        (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
        ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
    obtain ⟨F, hF, hi, him, h0, gcr, anH, hpos, hneg⟩ :=
      riL hpair f hf hzero hn hp
    refine ⟨F, hF, hi, him, h0, ?_, hpos, hneg⟩
    intro t ht
    constructor
    · rintro (he | he)
      · exact Or.inl (hi ht (by norm_num) (he.trans gcr.symm))
      · exact Or.inr (hi ht (by norm_num) (he.trans anH.symm))
    · rintro (rfl | rfl)
      · exact Or.inl gcr
      · exact Or.inr anH
  rcases hsign with h | h
  · exact aj4 hN h.1 h.2
  · obtain ⟨F, hF, hi, him, h0, lW, hpos, hneg⟩ :=
      aj4 (by simpa only [pair_comm] using hN) h.2 h.1
    exact ⟨F, hF, hi, him, h0, by simpa only [pair_comm] using lW, hpos, hneg⟩
variable [DecidableEq E] {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
theorem cdk.iWu
    (C : cdk T c) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 3) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∧ F 0 = s.centroid ℝ id ∧
      (∀ t ∈ I, F t ∈ T.ak6 s ↔ t ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
        0 ≤ C.labels.height p (F t) ↔ 0 ≤ t) ∧
      ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
        C.labels.height p (F t) ≤ 0 ↔ t ≤ 0 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p0, hp0⟩ := T.disk.nonempty_of_mem_faces hs
  let p : T.disk.vertices := ⟨p0, T.disk.ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  let H := (T.aB3 p).chart
  let N := T.ambient.m6 s
  have lU := T.e4m hs (T.ei5 kZ hs hcard)
  have hNR : N.space ⊆ R := lU.trans interior_subset
  have hN : T.ad3 s = N.space := inter_eq_left.mpr hNR
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, _, hpair, _, ace⟩ :=
    T.iWx h3 hs hcard
  have hNF : N.space ∩ frontier R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun x hx => hx.2.2 (lU hx.1)
  have hQR : (N.link (s.centroid ℝ id)).space ⊆ R := by
    rw [ace]
    exact hpair.1.trans hNR
  have hQ : T.ak6 s = {t.centroid ℝ id, u.centroid ℝ id} := by
    change ((N.link (s.centroid ℝ id)).space ∩ R) ∪ (N.space ∩ frontier R) = _
    rw [inter_eq_left.mpr hQR, hNF, union_empty]
    exact ace
  have hsource := T.ei2 p hps
  have hzero : T.ad3 s ∩ {x | C.labels.height p x = 0} =
      {s.centroid ℝ id} := by
    rw [← T.duR hs hcard]
    ext x
    exact and_congr_right (fun hx => C.labels.height_eq_zero_iff p (hsource hx) hx.2)
  let ell : W →ₗ[ℝ] ℝ := C.labels.weight p • LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : W →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    apply C.labels.nonzero p
    change C.labels.weight p * 1 = 0 at hz
    simpa only [mul_one] using hz
  have ab8 {v : Finset E} (hv : v ∈ T.ambient.faces) (hsv : s ⊆ v) :
      v ∈ (T.ambient.jZ p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have eiQ : ∀ x ∈ s, ell (H x) = 0 := by
    intro x hx
    exact (C.labels.height_eq_zero_iff p
      (T.bKr p ((T.ambient.jZ p).subset_space
        (ab8 (T.aQa hs) Subset.rfl) hx))
      (T.dZW (T.beI.subset (T.disk.subset_space hs hx)))).mpr
      (T.beI.subset (T.disk.subset_space hs hx))
  have hsign := (T.bBx p).cWc
    (H.injOn.mono (T.bKr p)) (ab8 (T.aQa hs) Subset.rfl)
    (ab8 ht hst) (ab8 hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell eiQ
  obtain ⟨F, hF, hi, him, h0, lW, hpos, hneg⟩ := rmg
    (hN.symm ▸ hpair) (C.labels.height p)
    ((C.labels.erF p).mono hsource) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_, ?_⟩
  · simpa only [hQ] using lW
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    have he : 0 ≤ C.labels.height q (F r) ↔ 0 ≤ C.labels.height p (F r) :=
      ⟨fun h => ((C.agreement s hs p q hps hqs).symm.subset ⟨hx, h⟩).2,
        fun h => ((C.agreement s hs p q hps hqs).subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    have he : C.labels.height q (F r) ≤ 0 ↔ C.labels.height p (F r) ≤ 0 :=
      ⟨fun h => ((C.gW3 hs p q hps hqs).symm.subset ⟨hx, h⟩).2,
        fun h => ((C.gW3 hs p q hps hqs).subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)
theorem cdk.iWH
    (C : cdk T c) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2)
    (hsF : s ∈ T.boundary.faces) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∩ frontier R ∧ F 0 = s.centroid ℝ id ∧
      (∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
        0 ≤ C.labels.height p (F t) ↔ 0 ≤ t) ∧
      ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
        C.labels.height p (F t) ≤ 0 ↔ t ≤ 0 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  obtain ⟨p0, hp0⟩ := T.disk.nonempty_of_mem_faces hs
  let p : T.disk.vertices := ⟨p0, T.disk.ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  have ah0 : (p : E) ∈ frontier R :=
    T.bh4.subset (T.boundary.subset_space hsF hps)
  obtain ⟨f, hf, hfi, _, aeh⟩ := T.gWY p ah0
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
    T.knj hs hsF hcard
  let L := T.boundary.m6 s
  have hpair := (T.boundary.dgQ
    (fun v hv => T.riB h3 hv) hsF ht hu hcard htc huc
    hst hsu htu k9).1
  have bYx : IsClosed R := T.dZX ▸
    (T.region.adC (T.finite.subset T.gWV)).isClosed
  have hFR : frontier R ⊆ R := fun _ hx => bYx.closure_eq.subset hx.1
  have hNF : T.ad3 s ∩ frontier R = L.space := by
    have he := T.ambient.aQO
      T.boundary T.boundary_le s
    rw [T.bh4] at he
    change ((T.ambient.m6 s).space ∩ R) ∩ frontier R = L.space
    rw [inter_assoc, inter_eq_right.mpr hFR]
    exact he
  have hsource := T.ei2 p hps
  have hzero : (T.ad3 s ∩ frontier R) ∩
      {x | C.labels.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.duT kZ hs hcard hsF]
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1,
        (C.labels.height_eq_zero_iff p (hsource hx.1.1) hx.1.1.2).mp hx.2⟩, hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, hx.2⟩,
        (C.labels.height_eq_zero_iff p (hsource hx.1.1) hx.1.1.2).mpr hx.1.2⟩
  let ell : (ℝ × ℝ) →ₗ[ℝ] ℝ := C.labels.weight p • LinearMap.snd ℝ ℝ ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : (ℝ × ℝ) →ₗ[ℝ] ℝ => m (0, 1)) he
    apply C.labels.nonzero p
    change C.labels.weight p * 1 = 0 at hz
    simpa only [mul_one] using hz
  have heval (x : E) : ell (f x) = C.labels.height p x := by
    rw [aeh]
    rfl
  have ab8 {v : Finset E} (hv : v ∈ T.boundary.faces) (hsv : s ⊆ v) :
      v ∈ (T.boundary.jZ p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have eiQ : ∀ x ∈ s, ell (f x) = 0 := by
    intro x hx
    rw [heval]
    have bb5 : s ∈ (T.ambient.jZ p).faces :=
      ⟨T.aQa hs, by simpa only [Finset.insert_eq_of_mem hps] using T.aQa hs⟩
    have hxD := T.beI.subset (T.disk.subset_space hs hx)
    exact (C.labels.height_eq_zero_iff p
      (T.bKr p ((T.ambient.jZ p).subset_space bb5 hx))
      (T.dZW hxD)).mpr hxD
  have hsign := hf.cWc hfi (ab8 hsF Subset.rfl)
    (ab8 ht hst) (ab8 hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell eiQ
  change (ell (f (t.centroid ℝ id)) < 0 ∧ 0 < ell (f (u.centroid ℝ id))) ∨
    (0 < ell (f (t.centroid ℝ id)) ∧ ell (f (u.centroid ℝ id)) < 0) at hsign
  simp only [heval] at hsign
  obtain ⟨F, hF, hi, him, h0, _, hpos, hneg⟩ := rmg
    (hNF.symm ▸ hpair) (C.labels.height p)
    ((C.labels.erF p).mono (inter_subset_left.trans hsource)) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_⟩
  · intro q hqs r hr
    have hx := (him.subset (mem_image_of_mem F hr)).1
    have he : 0 ≤ C.labels.height q (F r) ↔ 0 ≤ C.labels.height p (F r) :=
      ⟨fun h => ((C.agreement s hs p q hps hqs).symm.subset ⟨hx, h⟩).2,
        fun h => ((C.agreement s hs p q hps hqs).subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx := (him.subset (mem_image_of_mem F hr)).1
    have he : C.labels.height q (F r) ≤ 0 ↔ C.labels.height p (F r) ≤ 0 :=
      ⟨fun h => ((C.gW3 hs p q hps hqs).symm.subset ⟨hx, h⟩).2,
        fun h => ((C.gW3 hs p q hps hqs).subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (B : ahm A)
theorem aabx :
    IsConnected (B.map '' Metric.ball (0 : cZ) 2) := by
  let : ConnectedSpace (Metric.ball (0 : cZ) 2) := qG6
  have h := isConnected_range B.open_embedding.continuous
  change IsConnected (Set.range (B.map ∘
    (Subtype.val : Metric.ball (0 : cZ) 2 → cZ))) at h
  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h
theorem iKB :
    B.map '' Metric.ball (0 : cZ) 2 ⊆ connectedComponent (B.map 0) :=
  (aabx B).subset_connectedComponent ⟨0, by simp, rfl⟩
theorem mAG (x : A.carrier)
    (hx : B.map 0 ∈ connectedComponent x) :
    B.map '' Metric.ball (0 : cZ) 2 ⊆ connectedComponent x := by
  simpa only [connectedComponent_eq hx] using iKB B
noncomputable def gPX (x : A.carrier) (hx : B.map 0 ∈ connectedComponent x) :
    ahm (av7 A x) := by
  let E := eA0 A x
  have hmap (z : cZ) (hz : z ∈ Metric.ball (0 : cZ) 2) :
      E.map (E.inverse (B.map z)) = B.map z :=
    E.z7 (mAG B x hx ⟨z, hz, rfl⟩)
  refine {
    map := E.inverse ∘ B.map
    inverse := B.inverse ∘ E.map
    agA := E.yF.comp B.agA
      (fun z hz => mAG B x hx ⟨z, hz, rfl⟩)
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
  · have hE : Topology.IsOpenEmbedding E.map :=
      (bDL A x).isOpen.isOpenEmbedding_subtypeVal
    apply Topology.IsOpenEmbedding.of_comp _ hE
    have hfun : E.map ∘
        (fun z : Metric.ball (0 : cZ) 2 => (E.inverse ∘ B.map) z.val) =
          (fun z : Metric.ball (0 : cZ) 2 => B.map z.val) := by
      funext z
      exact hmap z.val z.property
    rw [hfun]
    exact B.open_embedding
theorem aaby (x : A.carrier) (hx : B.map 0 ∈ connectedComponent x)
    {z : cZ} (hz : z ∈ Metric.ball (0 : cZ) 2) :
    ((gPX B x hx).map z).val = B.map z :=
  (eA0 A x).z7
    (mAG B x hx ⟨z, hz, rfl⟩)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def bM7
    {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V) (hU : IsOpen U) (hV : IsOpen V) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞ where
  toFun := E.map
  invFun := E.inverse
  source := U
  target := V
  map_source' := fun x hx => E.aoi.subset (Set.mem_image_of_mem _ hx)
  map_target' := fun y hy => E.axZ.subset (Set.mem_image_of_mem _ hy)
  left_inv' := E.tA
  right_inv' := E.z7
  open_source := hU
  open_target := hV
  contMDiffOn_toFun := E.agA
  contMDiffOn_invFun := E.yF
theorem aaiO (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → A.carrier) := by
  intro x
  let d := bM7 (c4e A U x) isOpen_univ U.isOpen
  exact ⟨d, Set.mem_univ x, fun _ _ => rfl⟩
theorem mBD (A : l5.{u})
    (U V : TopologicalSpace.Opens A.carrier) (hUV : U ≤ V) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (TopologicalSpace.Opens.inclusion hUV) := by
  intro x
  let eU := c4e A U x
  let eV := c4e A V (Set.inclusion hUV x)
  let dU := bM7 eU isOpen_univ U.isOpen
  let dV := bM7 eV isOpen_univ V.isOpen
  refine ⟨dU.trans dV.symm, ⟨Set.mem_univ x, hUV x.property⟩, ?_⟩
  intro y _
  apply Subtype.ext
  exact (eV.z7 (hUV y.property)).symm
noncomputable def aaiT (A : l5.{u})
    (B : ahm A) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) cZ A.carrier ∞ where
  toFun := B.map
  invFun := B.inverse
  source := Metric.ball 0 2
  target := B.map '' Metric.ball 0 2
  map_source' := fun x hx => Set.mem_image_of_mem _ hx
  map_target' := by
    rintro y ⟨x, hx, rfl⟩
    rwa [B.tA hx]
  left_inv' := B.tA
  right_inv' := B.z7
  open_source := Metric.isOpen_ball
  open_target := by
    have h := B.open_embedding.isOpen_range
    change IsOpen (Set.range (B.map ∘
      (Subtype.val : Metric.ball (0 : cZ) 2 → cZ))) at h
    simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h
  contMDiffOn_toFun := B.agA
  contMDiffOn_invFun := B.yF
theorem mBw (A : l5.{u})
    (B : ahm A) {x : cZ} (hx : x ∈ Metric.ball 0 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B.map x :=
  ⟨aaiT A B, hx, fun _ _ => rfl⟩
theorem aaiP (A : l5.{u})
    (B : ahm A) :
    letI : Nonempty auW := coF
    letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : auW => B.map x.val) := by
  letI : Nonempty auW := coF
  letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  exact (Poincare.bHw (𝓡 3)
    (auW : Set cZ) auW.isOpen ∞ x).comp (𝓡 3) A.carrier
      (mBw A B x.property)
theorem aaiU (A B : l5.{u}) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Sum.inl : A.carrier → (a5Y A B).carrier) := by
  intro x
  let d := bM7 (f4N A B ⟨x⟩)
    isOpen_univ isOpen_range_inl
  exact ⟨d, Set.mem_univ x, fun _ _ => rfl⟩
theorem aaiV (A B : l5.{u}) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Sum.inr : B.carrier → (a5Y A B).carrier) := by
  intro x
  let d := bM7 (mzG A B ⟨x⟩)
    isOpen_univ isOpen_range_inr
  exact ⟨d, Set.mem_univ x, fun _ _ => rfl⟩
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
theorem kar :
    bQD F T hT ≤ aEE F T hT P Set.univ := by
  intro x hx
  change x ∈ (aEE F T hT P Set.univ : Set _)
  rw [mAo]
  exact Or.inl hx
theorem kas :
    azS F T hT ≤ aEE F T hT P Set.univ := by
  intro x hx
  change x ∈ (aEE F T hT P Set.univ : Set _)
  rw [mAo]
  exact Or.inr hx
noncomputable def qKx :
    bQD F T hT → aEE F T hT P Set.univ :=
  Set.inclusion (kar F T hT P)
noncomputable def dsT :
    azS F T hT → aEE F T hT P Set.univ :=
  Set.inclusion (kas F T hT P)
theorem aaiW : IsOpenEmbedding (qKx F T hT P) :=
  .inclusion (kar F T hT P)
    ((bQD F T hT).isOpen.preimage continuous_subtype_val)
theorem mCh : IsOpenEmbedding (dsT F T hT P) :=
  .inclusion (kas F T hT P)
    ((azS F T hT).isOpen.preimage continuous_subtype_val)
noncomputable def c4l :
    cwf F T hT → aEE F T hT P Set.univ :=
  qKx F T hT P ∘ (fsn F T hT).symm
theorem qKu : IsOpenEmbedding (c4l F T hT P) :=
  (aaiW F T hT P).comp
    (fsn F T hT).symm.isOpenEmbedding
theorem mCd :
    Disjoint (Set.range (c4l F T hT P))
      (Set.range (dsT F T hT P)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, rfl⟩ ⟨z, hz⟩
  have heq := congrArg Subtype.val hz
  exact z.property (heq.symm ▸ interior_subset
    ((fsn F T hT).symm y).property)
theorem aaiC :
    Set.range (c4l F T hT P) ∪ Set.range (dsT F T hT P) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx := x.property
  change x.val ∈ (aEE F T hT P Set.univ : Set _) at hx
  rw [mAo] at hx
  rcases hx with hr | hd
  · left
    refine ⟨fsn F T hT ⟨x.val, hr⟩, ?_⟩
    dsimp [c4l]
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext rfl
  · exact Or.inr ⟨⟨x.val, hd⟩, Subtype.ext rfl⟩
theorem qKs (i : Fin (F.event T hT).w6)
    (x : auW) (hx : 1 < ‖x.val‖) :
    aL9 F T hT P Set.univ (⟨i, Set.mem_univ i⟩, true) x =
      dsT F T hT P ((P i).aL8 x) := by
  apply Subtype.ext
  rw [eZD F T hT P Set.univ _ hx]
  change (P i).collar (bpn true (bud x.val)) =
    ((P i).aL8 x).val
  rw [(P i).gPM hx]
  rfl
theorem mCe (i : Fin (F.event T hT).w6)
    (x : auW) (hx : 1 < ‖x.val‖) :
    aL9 F T hT P Set.univ (⟨i, Set.mem_univ i⟩, false) x =
      c4l F T hT P
        ⟨(P i).ball.map x.val, ((P i).iLz x.property).mpr hx⟩ := by
  apply Subtype.ext
  rw [eZD F T hT P Set.univ _ hx]
  have hn : ‖x.val‖ < 2 := by
    simpa only [auW, TopologicalSpace.Opens.mem_mk, Metric.mem_ball,
      dist_zero_right] using x.property
  have hs : 1 - ‖x.val‖ ∈ Set.Ioo (-1 : ℝ) 0 := by constructor <;> linarith
  have h := (P i).cKM (aAq x.val) (1 - ‖x.val‖) hs
  rw [show 1 - (1 - ‖x.val‖) = ‖x.val‖ by ring, cLi] at h
  change (P i).collar (bpn false (bud x.val)) =
    (F.event T hT).abT.inverse ((P i).ball.map x.val)
  rw [dW4]
  dsimp [bud]
  simpa only [neg_sub] using h
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier]
namespace auV
variable {i : Fin (F.event T hT).w6} (P : auV F T hT i)
noncomputable def cDI : bQD F T hT :=
  ⟨P.collar (aAq (0 : cZ), -(1 / 2)),
    P.eZE ⟨(aAq (0 : cZ), -(1 / 2)),
      by norm_num, rfl⟩⟩
theorem qF0 : P.cDI.val ∈
    P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) :=
  ⟨(aAq (0 : cZ), -(1 / 2)), by norm_num, rfl⟩
theorem aafZ :
    IsConnected (P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0)) := by
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  apply (isConnected_univ.prod (isConnected_Ioo neg_one_lt_zero)).image
  exact P.b7v.continuousOn_toFun.mono
    (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩)
theorem z8n :
    (P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) ∩
        interior (F.event T hT).acu =
      P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
  ext y
  constructor
  · rintro ⟨⟨⟨z, s⟩, hs, rfl⟩, hy⟩
    have hneg : s < 0 := by
      by_contra h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hpos | hzero
      · exact P.gPY
          ⟨(z, s), ⟨Set.mem_univ _, hpos, hs.2.2⟩, rfl⟩ (interior_subset hy)
      · have hs0 : s = 0 := hzero.symm
        subst s
        have hf : P.collar (z, 0) ∈ frontier (F.event T hT).acu := by
          rw [(F.event T hT).bm0]
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [← P.eA4]
          exact ⟨(z, 0), by simp, rfl⟩
        exact hf.2 hy
    exact ⟨(z, s), ⟨Set.mem_univ _, hs.2.1, hneg⟩, rfl⟩
  · intro hy
    have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆
        Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
      fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩
    exact ⟨Set.image_mono hsub hy, P.eZE hy⟩
theorem aaf0 (x : bQD F T hT)
    (agN : ConnectedComponents.mk P.cDI = ConnectedComponents.mk x) :
    P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) ⊆
      connectedComponentIn (interior (F.event T hT).acu) x.val := by
  have hp : P.cDI.val ∈
      connectedComponentIn (interior (F.event T hT).acu) x.val := by
    rw [connectedComponentIn_eq_image
      (show x.val ∈ interior (F.event T hT).acu from x.property)]
    exact ⟨P.cDI, ConnectedComponents.coe_eq_coe'.mp agN, rfl⟩
  rw [connectedComponentIn_eq hp]
  exact P.aafZ.isPreconnected.subset_connectedComponentIn
    P.qF0 P.eZE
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
  (S R : Set (Fin (F.event T hT).w6)) (hSR : S ⊆ R)
include hSR
theorem mAt : cUM F T hT P S ⊆ cUM F T hT P R := by
  rintro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨i.val, hSR i.property⟩, hi⟩
theorem aaas :
    cUM F T hT P R =
      cUM F T hT P S ∪ cUM F T hT P (R \ S) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    by_cases hs : i.val ∈ S
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i.val, hs⟩, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i.val, i.property, hs⟩, hi⟩)
  · rintro x (hx | hx)
    · exact mAt F T hT P S R hSR hx
    · exact mAt F T hT P (R \ S) R Set.diff_subset hx
theorem iKO : aEE F T hT P R ≤ aEE F T hT P S :=
  Set.compl_subset_compl.mpr (mAt F T hT P S R hSR)
noncomputable def dfJ :
    aEE F T hT P R → aEE F T hT P S :=
  TopologicalSpace.Opens.inclusion (iKO F T hT P S R hSR)
theorem mAu :
    IsOpenEmbedding (dfJ F T hT P S R hSR) :=
  .inclusion (iKO F T hT P S R hSR)
    ((aEE F T hT P R).isOpen.preimage continuous_subtype_val)
def dfK (a : S × Bool) : R × Bool :=
  (⟨a.1.val, hSR a.1.property⟩, a.2)
theorem aaat :
    Function.Injective (dfK F T hT S R hSR) := by
  intro a b h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun z => z.1.val) h)
  · exact congrArg (fun z : R × Bool => z.2) h
theorem qGm (a : S × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    dfJ F T hT P S R hSR
      (aL9 F T hT P R (dfK F T hT S R hSR a) x) =
        aL9 F T hT P S a x := by
  apply Subtype.ext
  change (aL9 F T hT P R (dfK F T hT S R hSR a) x).val = _
  rw [eZD F T hT P R _ hx,
    eZD F T hT P S _ hx]
  rfl
theorem mAv (y : aEE F T hT P S) :
    y.val ∈ aEE F T hT P R ↔ y.val ∉ cUM F T hT P (R \ S) := by
  change y.val ∉ cUM F T hT P R ↔ _
  rw [aaas F T hT P S R hSR]
  exact not_or.trans (and_iff_right y.property)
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
noncomputable def aai2
    (x : azS F T hT)
    (c4m : ∀ i,
      ConnectedComponents.mk (P i).bDM ≠ ConnectedComponents.mk x) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (av7 (F.slice (F.event T hT).kQ) x.val).carrier
      (av7 (bcU (F.slice (F.event T hT).kQ)
        (azS F T hT)) x).carrier ∞ := by
  let A := F.slice (F.event T hT).kQ
  let O := bcU A (azS F T hT)
  have heq := qKA F T hT P x c4m
  have hsub : connectedComponent x.val ⊆ (F.event T hT).acuᶜ := by
    rw [← heq]
    exact connectedComponentIn_subset _ _
  let forward : (av7 A x.val).carrier → (av7 O x).carrier :=
    fun y => ⟨⟨y.val, hsub y.property⟩, by
      have hy : y.val ∈ connectedComponent x.val := y.property
      rw [← heq, connectedComponentIn_eq_image
        (show x.val ∈ (F.event T hT).acuᶜ from x.property)] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have he : z = (⟨y.val, hsub y.property⟩ : azS F T hT) :=
        Subtype.ext hzy
      exact he ▸ hz⟩
  let inverse : (av7 O x).carrier → (av7 A x.val).carrier :=
    fun y => ⟨y.val.val, by
      change y.val.val ∈ connectedComponent x.val
      rw [← heq, connectedComponentIn_eq_image
        (show x.val ∈ (F.event T hT).acuᶜ from x.property)]
      exact ⟨y.val, y.property, rfl⟩⟩
  refine {
    toEquiv := {
      toFun := forward
      invFun := inverse
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff (bDL O x) forward).mp
    apply (ContMDiff.subtypeVal_comp_iff (azS F T hT)
      (Subtype.val ∘ forward)).mp
    exact contMDiff_subtype_val (U := bDL A x.val)
  · apply (ContMDiff.subtypeVal_comp_iff (bDL A x.val) inverse).mp
    exact (contMDiff_subtype_val (U := azS F T hT)).comp
      (contMDiff_subtype_val (U := bDL O x))
noncomputable def aai1
    (x : azS F T hT)
    (c4m : ∀ i,
      ConnectedComponents.mk (P i).bDM ≠ ConnectedComponents.mk x) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (av7 (F.slice (F.event T hT).kQ) x.val).carrier
      (av7 (aN6 F T hT P)
        (azT F T hT P x)).carrier ∞ :=
  (aai2 F T hT P x c4m).trans
    (qKB F T hT P x c4m)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
def eA3 {A B : l5.{u}}
    {U : Set A.carrier} {V : Set B.carrier}
    (e : ak4 A B U V) (W : Set A.carrier) (hW : W ⊆ U) :
    ak4 A B W (e.map '' W) where
  map := e.map
  inverse := e.inverse
  aoi := rfl
  axZ := e.tA.image_image' hW
  tA := e.tA.mono hW
  z7 := e.z7.mono
    (fun _ hy => e.aoi.subset (Set.image_mono hW hy))
  agA := e.agA.mono hW
  yF := e.yF.mono
    (fun _ hy => e.aoi.subset (Set.image_mono hW hy))
noncomputable def kaf {m n : ℕ}
    {gPJ : Fin m → l5.{u}}
    {gPK : Fin n → l5.{u}}
    {B D : l5.{u}}
    (UB : aAF gPJ B) (UD : aAF gPK D)
    (hB : Nonempty B.carrier) (hD : Nonempty D.carrier) :
    aAF (Fin.append gPJ gPK) (a5Y B D) := by
  refine {
    region := Fin.append (fun i => Sum.inl '' UB.region i) (fun i => Sum.inr '' UD.region i)
    aKS := ?_
    by2 := ?_
    identify := ?_
    pairwise_disjoint := ?_
    cover := ?_ }
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact isOpenMap_inl _ (UB.aKS j)
    · intro j
      simp only [Fin.append_right]
      exact isOpenMap_inr _ (UD.aKS j)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact isClosedMap_inl _ (UB.by2 j)
    · intro j
      simp only [Fin.append_right]
      exact isClosedMap_inr _ (UD.by2 j)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left, Fin.append_left]
      exact cDF (UB.identify j)
        (eA3 (f4N B D hB) (UB.region j) (Set.subset_univ _))
    · intro j
      rw [Fin.append_right, Fin.append_right]
      exact cDF (UD.identify j)
        (eA3 (mzG B D hD) (UD.region j) (Set.subset_univ _))
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j hij
        simp only [Fin.append_left]
        exact (Set.disjoint_image_iff Sum.inl_injective).mpr
          (UB.pairwise_disjoint i j (fun h => hij (congrArg (Fin.castAdd n) h)))
      · intro j _
        simp only [Fin.append_left, Fin.append_right]
        apply Set.disjoint_left.mpr
        rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
        cases he
    · intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j _
        simp only [Fin.append_left, Fin.append_right]
        apply Set.disjoint_left.mpr
        rintro _ ⟨x, _, rfl⟩ ⟨y, _, he⟩
        cases he
      · intro j hij
        simp only [Fin.append_right]
        exact (Set.disjoint_image_iff Sum.inr_injective).mpr
          (UD.pairwise_disjoint i j (fun h => hij (congrArg (Fin.natAdd m) h)))
  · apply Set.eq_univ_of_forall
    intro x
    cases x with
    | inl x =>
        have hx : x ∈ ⋃ i, UB.region i := UB.cover.symm ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply Set.mem_iUnion.mpr
        refine ⟨Fin.castAdd n i, ?_⟩
        simp only [Fin.append_left]
        exact ⟨x, hi, rfl⟩
    | inr x =>
        have hx : x ∈ ⋃ i, UD.region i := UD.cover.symm ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply Set.mem_iUnion.mpr
        refine ⟨Fin.natAdd m i, ?_⟩
        simp only [Fin.append_right]
        exact ⟨x, hi, rfl⟩
end PoincareMT.M38
end
