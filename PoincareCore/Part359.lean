/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part351
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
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
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5A
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {a b : ℝ}
    {j : (Fin 2 → ℝ) → X0}
    (P : uY e
      (R ∩ aau phi ⁻¹' AddCircle.nV p a b) j)
    (hN : IsCompact (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (hopen : IsOpen ((Subtype.val :
      ↥(R ∩ aau phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X0 → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, aau phi x = (b : C0) - (f x : C0))
    (hpos : ∀ x ∈ U,
      x ∈ interior (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U,
      x ∈ frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      IsCompact A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.2 = wM phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      (R ∩ aau psi ⁻¹' {(b : C0)}) =
        ((R ∩ aau phi ⁻¹' {(b : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ aau psi ⁻¹' {(a : C0)}) =
        (R ∩ aau phi ⁻¹' {(a : C0)}) ∧
      (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
        P.vY := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := he.locallyCompactSpace
  let N := R ∩ aau phi ⁻¹' AddCircle.nV p a b
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    acr.gXW he hN ejA hA0
      hU aSt hf asx (fun x hx => hpos x (aSt hx))
      (fun x hx => hzero x (aSt hx)) hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    acr.gXX P hN he hopen isOpen_interior
      ejz cWV ho0 (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Continuous old := continuous_const.min (continuous_const.max cWV)
  have hgc : Continuous g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X0 → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : ι) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X0) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X0) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier N \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X0, ℝ) := ⟨fun x => old x - g x, hoc.sub hgc⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((ho i).add (hg i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X0) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx).symm
  obtain ⟨psi, hPL, hF, hF0, fO, kJ, apq, G, hG⟩ :=
    jw.rsi hd F0 w hw ara
  have hnormal (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).2 = rG phi x := by
    have h := congrArg Prod.snd (hG t x)
    exact h
  have d0r (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).1.2 = wM phi x := by
    have h := congrArg (fun z : (C0 × C0) × C0 => z.1.2) (hG t x)
    exact h
  have bvl (x : X0) (hx : x ∉ interior A) :
      aau psi x = aau phi x := by
    rw [apq, ara x hx, AddCircle.coe_zero, add_zero]
  have cEW (x : X0) (hx : x ∈ interior A) :
      aau psi x = (b : C0) - (g x : C0) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    rw [apq, zW x (aSt bjT)]
    change (b : C0) - (f x : C0) + ((old x - g x : ℝ) : C0) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have dvm (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (b : C0) - (u : C0) ≠ (a : C0) := by
    intro h
    have huI : b - u ∈ Ioc (b + rm - p) (b + rm - p + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have haI : a ∈ Ioc (b + rm - p) (b + rm - p + p) := by constructor <;> linarith
    rw [← AddCircle.coe_sub] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc huI haI).mp h
    linarith [hu.2]
  refine ⟨psi, A, G.toHomotopy.toContinuousMap, hA, heA, hSA, hAU,
    G.apply_zero, G.apply_one, (fun t x hx => G.prop t x hx), hnormal,
    d0r, hPL, hF, hF0, fO, kJ, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier N ↔ x ∈ R ∩ aau phi ⁻¹' {(b : C0)} := by
        change _ ↔ x ∈ R ∧ aau phi x = (b : C0)
        rw [and_iff_right hxR, zW x hxU,
          (AddCircle.gXY p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      change (x ∈ R ∧ aau psi x = (b : C0)) ↔ _
      rw [and_iff_right hxR, cEW x hx, (AddCircle.gXY p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      change (x ∈ R ∧ aau psi x = (b : C0)) ↔
        ((x ∈ R ∧ aau phi x = (b : C0)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      rw [bvl x hx]
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · ext x
    change (x ∈ R ∧ aau psi x = (a : C0)) ↔
      (x ∈ R ∧ aau phi x = (a : C0))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [cEW x hx, zW x (aSt bjT)]
      simp only [dvm _ (aUM x), dvm _ (hbound x (aSt bjT)), and_false]
    · rw [bvl x hx]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      change (x ∈ R ∧ aau psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, cEW x hx,
        (AddCircle.m88 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change (x ∈ R ∧ aau psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ aau phi x ∈ AddCircle.nV p a b) ∧ x ∉ P.acw
      rw [and_iff_left bcT, bvl x hx]
end PoincareMT.aY
end
