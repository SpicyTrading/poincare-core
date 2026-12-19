/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part040
import PoincareCore.Part038
import PoincareCore.Part039
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ContDiffOn
local notation:max "Qd" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev P := E2 × Real
theorem zSp
    {f : S2 -> E3} (hf : Topology.IsEmbedding f) (p : S2)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (F : Qa P E3) (hF0 : 0 ∈ F.source) (hFp : F 0 = f p)
    (j8s : ∀ x, (x, 0) ∈ F.source -> F (x, 0) = f (e x)) :
    ∃ G : Qa P E3,
      0 ∈ G.source ∧ G.source ⊆ F.source ∧ G.target ⊆ F.target ∧
      (G : P -> E3) = F ∧ (G.symm : E3 -> P) = F.symm ∧
      range f ∩ G.target = G '' (G.source ∩ {z : P | z.2 = 0}) := by
  let A : Set S2 := e.target ∩ e.symm ⁻¹' {x : E2 | (x, 0) ∈ F.source}
  have hA : IsOpen A := e.continuousOn_symm.isOpen_inter_preimage e.open_target
    (F.open_source.preimage (continuous_id.prodMk continuous_const))
  have hpA : p ∈ A := by
    have iJr : e.symm p = 0 := by rw [← hep, e.left_inv he0]
    refine ⟨hep ▸ e.map_source he0, ?_⟩
    change (e.symm p, 0) ∈ F.source
    rw [iJr]
    exact hF0
  obtain ⟨O, hO, hOA⟩ := hf.isInducing.isOpen_iff.mp hA
  have zSq : f p ∈ O := by
    change p ∈ f ⁻¹' O
    rw [hOA]
    exact hpA
  let G := (F.symm.restrOpen O hO).symm
  have hGs : G.source = F.source ∩ F ⁻¹' O := rfl
  have hGt : G.target = F.target ∩ O := rfl
  have aQ4 : (G : P -> E3) = F := rfl
  refine ⟨G, ?_, ?_, ?_, aQ4, rfl, ?_⟩
  · rw [hGs]
    exact ⟨hF0, by simpa only [mem_preimage, hFp] using zSq⟩
  · rw [hGs]
    exact inter_subset_left
  · rw [hGt]
    exact inter_subset_left
  · ext y
    constructor
    · rintro ⟨⟨q, rfl⟩, hy⟩
      have hqA : q ∈ A := by
        rw [← hOA]
        exact (show f q ∈ F.target ∩ O from hy).2
      have hzero : (e.symm q, 0) ∈ F.source := hqA.2
      have heq : F (e.symm q, 0) = f q := by
        rw [j8s _ hzero, e.right_inv hqA.1]
      refine ⟨(e.symm q, 0), ⟨?_, rfl⟩, heq⟩
      rw [hGs]
      exact ⟨hzero, by rw [mem_preimage, heq]; exact (show f q ∈ F.target ∩ O from hy).2⟩
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      refine ⟨?_, G.map_source hz⟩
      have hzF : z ∈ F.source := (show z ∈ F.source ∩ F ⁻¹' O from hz).1
      have hz0 : z = (z.1, 0) := Prod.ext rfl hzt
      refine ⟨e z.1, ?_⟩
      rw [aQ4, hz0, j8s _ (hz0 ▸ hzF)]
theorem zSr
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (f q)) p = 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qd (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qd (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    ∃ F : Qa P E3,
      0 ∈ F.source ∧ F.source ⊆ e.source ×ˢ univ ∧ F 0 = f p ∧
      Qc Real ∞ F F.source ∧ Qc Real ∞ F.symm F.target ∧
      (∀ z ∈ F.source, F z = f (e z.1) + z.2 • (v : E3)) ∧
      range f ∩ F.target = F '' (F.source ∩ {z : P | z.2 = 0}) := by
  obtain ⟨F, hF0, hFs, hFp, hF, hFi, hFeq⟩ :=
    zSn hf v p hp e he0 hep he hei
  obtain ⟨G, hG0, hGs, hGt, aQ4, zSs, adi⟩ :=
    zSp hf.isEmbedding p e he0 hep F hF0 hFp
      (fun x hx => by simpa only [zero_smul, add_zero] using hFeq (x, 0) hx)
  refine ⟨G, hG0, hGs.trans hFs, ?_, ?_, ?_, ?_, adi⟩
  · rw [aQ4, hFp]
  · rw [aQ4]
    exact hF.mono hGs
  · rw [zSs]
    exact hFi.mono hGt
  · intro z hz
    rw [aQ4]
    exact hFeq z (hGs hz)
theorem zSt
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (v p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (f q)) p = 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qd (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qd (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 -> Real)
    (zF : ∀ x ∈ e.source, inner Real (v : E3) (f (e x)) =
      inner Real (v : E3) (f p) + ∑ i : Fin 2, σ i * x i ^ 2) :
    ∃ F : Qa P E3,
      0 ∈ F.source ∧ F.source ⊆ e.source ×ˢ univ ∧ F 0 = f p ∧
      Qc Real ∞ F F.source ∧ Qc Real ∞ F.symm F.target ∧
      (∀ z ∈ F.source, F z = f (e z.1) + z.2 • (v : E3)) ∧
      range f ∩ F.target = F '' (F.source ∩ {z : P | z.2 = 0}) ∧
      ∀ z ∈ F.source, inner Real (v : E3) (F z) =
        inner Real (v : E3) (f p) + (∑ i : Fin 2, σ i * z.1 i ^ 2) + z.2 := by
  obtain ⟨F, hF0, hFs, hFp, hF, hFi, hFeq, adi⟩ :=
    zSr hf v p hp e he0 hep he hei
  refine ⟨F, hF0, hFs, hFp, hF, hFi, hFeq, adi, ?_⟩
  intro z hz
  rw [hFeq z hz, inner_add_right, inner_smul_right, zF z.1 (hFs hz).1]
  simp
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zKJ (z : Real) :
    HasDerivAt ciw (4 * z^2 * (3 - 4 * z) + (291 / 50) * z - 4) z := by
  convert! (((hasDerivAt_const z (1 : Real)).sub ((hasDerivAt_id z).pow 2)).mul
    ((((hasDerivAt_id z).const_mul 2).sub_const 1).pow 2)).sub
    (((hasDerivAt_id z).pow 2).const_mul (9 / 100 : Real)) using 1
  dsimp [ciw]
  ring
theorem zKK :
    StrictMonoOn ciw (Icc (3 / 5 : Real) (5 / 8)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (by unfold ciw; fun_prop)
  intro z hz
  have hz' : z ∈ Icc (3 / 5 : Real) (5 / 8) := interior_subset hz
  rw [(zKJ z).deriv]
  have hs : (9 / 25 : Real) ≤ z^2 := by nlinarith [hz'.1]
  have xg : (1 / 2 : Real) ≤ 3 - 4 * z := by linarith [hz'.2]
  have hmul := mul_le_mul_of_nonneg_left xg (show 0 ≤ 4 * z^2 by positivity)
  nlinarith [hz'.1]
theorem gNP {p q : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hq : mfderiv (𝓡 2) 𝓘(Real, Real) height q = 0)
    (hpz : (p : E3) 2 ∈ Icc (3 / 5 : Real) (5 / 8))
    (hqz : (q : E3) 2 ∈ Icc (3 / 5 : Real) (5 / 8)) : p = q := by
  apply muf hp hq
  apply zKK.injOn hpz hqz
  rw [iIS hp, iIS hq]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
noncomputable def e62
    (F : Qa (Qb ℝ (Fin 2)) M)
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qc ℝ ∞ lo X) :
    Qa (Qb ℝ (Fin 2)) M :=
  (((m8.toHomeomorph.toOpenPartialHomeomorph.trans
      (P.coordinates hX hlo)).trans
    m8.symm.toHomeomorph.toOpenPartialHomeomorph).trans F)
omit [T2Space M] [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] in
theorem adL3
    (F : Qa (Qb ℝ (Fin 2)) M)
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qc ℝ ∞ lo X)
    (z : Qb ℝ (Fin 2)) :
    e62 F P hX hlo z =
      F (m8.symm (P.coordinates hX hlo (m8 z))) := rfl
omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
theorem fGl
    (F : Qa (Qb ℝ (Fin 2)) M)
    (hF : Qd (𝓡 2) (𝓡 2) ∞ F F.source)
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qc ℝ ∞ lo X) :
    Qd (𝓡 2) (𝓡 2) ∞ (e62 F P hX hlo)
      (e62 F P hX hlo).source := by
  let H := (m8.toHomeomorph.toOpenPartialHomeomorph.trans
    (P.coordinates hX hlo)).trans m8.symm.toHomeomorph.toOpenPartialHomeomorph
  have hH : Qc ℝ ∞ H H.source := m8.symm.contDiff.comp_contDiffOn
    ((P.eoL hX hlo).comp m8.contDiff.contDiffOn
      (fun _ hz => hz.1.2))
  exact hF.comp (hH.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
theorem gpM
    (F : Qa (Qb ℝ (Fin 2)) M)
    (auc : Qd (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qc ℝ ∞ lo X) :
    Qd (𝓡 2) (𝓡 2) ∞ (e62 F P hX hlo).symm
      (e62 F P hX hlo).target := by
  let H := (m8.toHomeomorph.toOpenPartialHomeomorph.trans
    (P.coordinates hX hlo)).trans m8.symm.toHomeomorph.toOpenPartialHomeomorph
  have hH : Qc ℝ ∞ H.symm H.target := m8.symm.contDiff.comp_contDiffOn
    ((P.ldc hX hlo).comp m8.contDiff.contDiffOn
      (fun _ hz => hz.2.1))
  exact hH.contMDiffOn.comp (auc.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
structure ajc
    (F : Qa (Qb ℝ (Fin 2)) M)
    (lo : ℝ → ℝ) (a b ua wa ub wb ra rb : ℝ) where
  dNY : 0 < ra
  erL : 0 < rb
  domain : Set ℝ
  acq : IsOpen domain
  ajT : Qc ℝ ∞ lo domain
  adn : Icc a b ⊆ domain
  cuts : aF9 lo a b ua wa ub wb
  interface : fbJ cuts domain ra rb
  pair : ∀ i : Fin interface.count,
    bCf (e62 F cuts acq ajT)
      (fun _ => 0) (interface.aKJ acq ajT i).aur
      (interface.g2c acq ajT (Fin.castSucc_lt_succ (i := i)))
noncomputable def oE5
    (F : Qa (Qb ℝ (Fin 2)) M)
    (hF : Qd (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : Qd (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {lo : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X) (hlo : Qc ℝ ∞ lo X)
    {a b ua wa ub wb ra rb : ℝ} (hI : Icc a b ⊆ X)
    (P : aF9 lo a b ua wa ub wb) (hra : 0 < ra) (hrb : 0 < rb)
    (B : fbJ P X ra rb)
    (ajU : ∀ x ∈ X, ∀ z : ℝ, 0 ≤ z → z < P.radius →
      m8.symm (x, lo x + z) ∈ F.source)
    (p : M) (lC : F.target ⊆ (chartAt (Qb ℝ (Fin 2)) p).source) :
    ajc F lo a b ua wa ub wb ra rb := by
  classical
  let C := e62 F P hX hlo
  have aqI (i : Fin B.count) :
      Nonempty (bCf C (fun _ => 0)
        (B.aKJ hX hlo i).aur
        (B.g2c hX hlo (Fin.castSucc_lt_succ (i := i)))) := by
    let G := B.aKJ hX hlo i
    apply adL4 C
      (fGl F hF P hX hlo)
      (gpM F auc P hX hlo)
      G.parameter.open_target contDiffOn_const (G.cPe hlo)
      (B.g2c hX hlo Fin.castSucc_lt_succ)
      (fun t ht => G.dk4 ht) (fun t ht => (G.c8z ht).1)
      ?_ p (fun z hz => lC hz.1)
    intro z hz
    have hG := G.fbL hX hlo hz
    refine ⟨⟨⟨mem_univ _, hG⟩, mem_univ _⟩, ?_⟩
    change m8.symm (P.coordinates hX hlo (m8 z)) ∈ F.source
    rw [P.a33 hX hlo]
    rw [aF9.coordinates, g18] at hG
    exact ajU _ hG.2 _ hz.2.1 (hz.2.2.trans_lt (G.c8z hz.1).2)
  exact {
    dNY := hra
    erL := hrb
    domain := X
    acq := hX
    ajT := hlo
    adn := hI
    cuts := P
    interface := B
    pair := fun i => Classical.choice (aqI i) }
namespace ajc
variable {F : Qa (Qb ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
noncomputable abbrev coordinates : Qa (Qb ℝ (Fin 2)) M :=
  e62 F B.cuts B.acq B.ajT
noncomputable abbrev cut : Fin (B.interface.count + 1) → ℝ := B.interface.bxb
noncomputable abbrev aur (i : Fin B.interface.count) : ℝ → ℝ :=
  (B.interface.aKJ B.acq B.ajT i).aur
omit [T2Space M] in
theorem aof : StrictMono B.cut :=
  B.interface.g2c B.acq B.ajT
omit [T2Space M] in
@[simp] theorem aJ7 : B.cut 0 = 0 := B.interface.rZ9
omit [T2Space M] in
@[simp] theorem aId : B.cut (Fin.last B.interface.count) = 1 :=
  B.interface.r0a
omit [T2Space M] in
theorem a1s (i : Fin B.interface.count) :
    B.aur i (B.cut i.castSucc) = B.interface.height i.castSucc ∧
      B.aur i (B.cut i.succ) = B.interface.height i.succ :=
  (B.interface.aKJ B.acq B.ajT i).a1s
noncomputable def face (i : Fin B.interface.count × Bool) : auq M := (B.pair i.1).face i.2
def rE : Set (Qb ℝ (Fin 2)) :=
  ⋃ i, dNU (fun _ => 0) (B.aur i) (B.cut i.castSucc) (B.cut i.succ)
noncomputable def vertex (i : Fin (B.interface.count + 1) × Bool) : M :=
  B.coordinates (m8.symm
    (B.cut i.1, if i.2 then B.interface.height i.1 else 0))
omit [T2Space M] in
theorem cover : (⋃ i, (B.face i).carrier) = B.coordinates '' B.rE := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨i, side⟩, rfl⟩, hz⟩
    obtain ⟨w, hw, rfl⟩ := (B.pair i).c1g side hz
    exact ⟨w, mem_iUnion.mpr ⟨i, hw⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    have h := mem_image_of_mem B.coordinates hi
    rw [← (B.pair i).cover] at h
    rcases h with h | h
    · exact mem_iUnion.mpr ⟨(i, false), h⟩
    · exact mem_iUnion.mpr ⟨(i, true), h⟩
omit [T2Space M] in
theorem dkT :
    (⋃ i : Fin B.interface.count, Icc (B.cut i.castSucc) (B.cut i.succ)) = Icc (0 : ℝ) 1 := by
  simpa only [B.aJ7, B.aId] using
    jk5 B.interface.count_pos B.cut B.aof.monotone
omit [T2Space M] in
theorem adL5 {i j : Fin B.interface.count} (hij : (i : ℕ) + 1 = j) :
    (B.pair i).lower.boundary 0 = (B.pair j).upper.boundary 2 := by
  have he : i.succ = j.castSucc := Fin.ext hij
  apply (B.pair i).r26 (B.pair j) (congrArg B.cut he)
  change B.aur i (B.cut i.succ) = B.aur j (B.cut j.castSucc)
  rw [(B.a1s i).2, (B.a1s j).1, he]
theorem adL6 {i j : Fin B.interface.count} (hij : (i : ℕ) + 1 = j) :
    (B.pair i).lower.carrier ∩ (B.pair j).upper.carrier =
      ((B.pair i).lower.boundary 0).map '' Icc (0 : ℝ) 1 := by
  have he : i.succ = j.castSucc := Fin.ext hij
  apply (B.pair i).adL7 (B.pair j) (congrArg B.cut he)
  change B.aur i (B.cut i.succ) = B.aur j (B.cut j.castSucc)
  rw [(B.a1s i).2, (B.a1s j).1, he]
omit [T2Space M] in
theorem adL8 {i j : Fin B.interface.count} (hij : (i : ℕ) + 1 < j)
    (s t : Bool) : Disjoint (B.face (i, s)).carrier (B.face (j, t)).carrier := by
  apply (B.pair i).adL9 (B.pair j) ?_ s t
  exact B.aof (show i.succ < j.castSucc from hij)
private theorem r27 {i j : Fin B.interface.count} (hij : i < j) (s t : Bool) :
    (∃ k l : Fin 3, (B.face (i, s)).boundary k = (B.face (j, t)).boundary l ∧
      (B.face (i, s)).carrier ∩ (B.face (j, t)).carrier =
        ((B.face (i, s)).boundary k).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin (B.interface.count + 1) × Bool,
      (B.face (i, s)).carrier ∩ (B.face (j, t)).carrier ⊆ {B.vertex v} := by
  by_cases hnext : (i : ℕ) + 1 = j
  · have he : i.succ = j.castSucc := Fin.ext hnext
    have hx {z : M} (hz : z ∈ (B.face (i, s)).carrier ∩ (B.face (j, t)).carrier) :
        (m8 (B.coordinates.symm z)).1 = B.cut i.succ := by
      have hleft := (B.pair i).c8D hz.1
      have hright := (B.pair j).c8D hz.2
      exact le_antisymm hleft.1.2 (he ▸ hright.1.1)
    cases s <;> cases t
    · right
      refine ⟨(j.castSucc, false), ?_⟩
      intro z hz
      exact (B.pair j).fGr hz.2 ((hx hz).trans (congrArg B.cut he))
    · exact Or.inl ⟨0, 2, B.adL5 hnext, B.adL6 hnext⟩
    · right
      refine ⟨(i.succ, true), ?_⟩
      intro z hz
      have h := (B.pair i).fbN hz.1 (hx hz)
      simpa [vertex, (B.a1s i).2] using h
    · right
      refine ⟨(i.succ, true), ?_⟩
      intro z hz
      have h := (B.pair i).fbN hz.1 (hx hz)
      simpa [vertex, (B.a1s i).2] using h
  · right
    refine ⟨(0, false), ?_⟩
    have hsep : (i : ℕ) + 1 < j := by have hval : (i : ℕ) < j := hij; omega
    rw [disjoint_iff_inter_eq_empty.mp (B.adL8 hsep s t)]
    exact empty_subset _
theorem kRV (i j : Fin B.interface.count × Bool) (hij : i ≠ j) :
    (∃ k l : Fin 3, (B.face i).boundary k = (B.face j).boundary l ∧
      (B.face i).carrier ∩ (B.face j).carrier =
        ((B.face i).boundary k).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin (B.interface.count + 1) × Bool, (B.face i).carrier ∩ (B.face j).carrier ⊆ {B.vertex v} := by
  rcases i with ⟨i, s⟩
  rcases j with ⟨j, t⟩
  by_cases heq : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hij rfl)
    · exact Or.inl ⟨1, 1, (B.pair i).kz1, (B.pair i).nxm⟩
    · left
      refine ⟨1, 1, (B.pair i).kz1.symm, ?_⟩
      change (B.pair i).upper.carrier ∩ (B.pair i).lower.carrier = _
      rw [inter_comm, (B.pair i).nxm, (B.pair i).kz1]
      rfl
    · exact False.elim (hij rfl)
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · exact B.r27 hlt s t
    · rcases B.r27 hgt t s with ⟨k, l, u6, hinter⟩ | ⟨v, hv⟩
      · left
        refine ⟨l, k, u6.symm, ?_⟩
        rw [inter_comm, hinter, u6]
      · right
        exact ⟨v, by rwa [inter_comm]⟩
private theorem i8F {c d : ℝ} (hcd : c ≤ d) :
    (fun t : ℝ => c + t * (d - c)) '' Icc (0 : ℝ) 1 = Icc c d := by
  have he : (fun t : ℝ => c + t * (d - c)) = AffineMap.lineMap c d := by
    funext t
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring
  rw [he, ← segment_eq_image_lineMap ℝ, segment_eq_Icc hcd]
omit [T2Space M] in
theorem eJ7 (q : ℝ × ℝ) :
    B.coordinates (m8.symm q) =
      F (m8.symm (B.cuts.coordinates B.acq B.ajT q)) := by
  rw [adL3, m8.apply_symm_apply]
omit [T2Space M] in
theorem jyt (i : Fin B.interface.count) :
    ((B.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 =
      (fun q : ℝ × ℝ => F (m8.symm q)) ''
        segment ℝ
          (B.interface.cut i.castSucc,
            lo (B.interface.cut i.castSucc) + B.interface.height i.castSucc)
          (B.interface.cut i.succ,
            lo (B.interface.cut i.succ) + B.interface.height i.succ) := by
  let G := B.interface.aKJ B.acq B.ajT i
  calc
    _ = (fun t => B.coordinates (m8.symm (t, B.aur i t))) ''
        Icc (B.cut i.castSucc) (B.cut i.succ) := by
      rw [← i8F (B.aof Fin.castSucc_lt_succ).le, image_image]
      congr 1
      funext t
      exact (B.pair i).kzY t
    _ = (fun q : ℝ × ℝ => F (m8.symm q)) ''
        ((fun t => B.cuts.coordinates B.acq B.ajT (t, G.aur t)) ''
          Icc (B.cut i.castSucc) (B.cut i.succ)) := by
      rw [image_image]
      congr 1
    _ = _ := congrArg (fun S => (fun q : ℝ × ℝ => F (m8.symm q)) '' S)
      (G.kzl B.acq B.ajT)
omit [T2Space M] in
theorem fbM (t : ℝ) :
    B.coordinates (m8.symm (t, 0)) =
      F (m8.symm (a + t * (b - a), lo (a + t * (b - a)))) := by
  rw [B.eJ7, B.cuts.a33,
    i8k B.cuts.A_zero B.cuts.cGR]
omit [T2Space M] in
theorem adMa :
    (⋃ i : Fin B.interface.count, ((B.pair i).lower.boundary 2).map '' Icc (0 : ℝ) 1) =
      (fun x => F (m8.symm (x, lo x))) '' Icc a b := by
  have hcell (i : Fin B.interface.count) :
      ((B.pair i).lower.boundary 2).map '' Icc (0 : ℝ) 1 =
        (fun t => B.coordinates (m8.symm (t, 0))) ''
          Icc (B.cut i.castSucc) (B.cut i.succ) := by
    rw [← i8F (B.aof Fin.castSucc_lt_succ).le, image_image]
    congr 1
    funext t
    exact (B.pair i).fFS t
  simp_rw [hcell]
  rw [← image_iUnion, B.dkT]
  have hab : a ≤ b := by
    have hsep := B.cuts.separated 0 (show (0 : ℝ) ∈ Ioo (-B.cuts.radius) B.cuts.radius from
      ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩)
    simpa only [B.cuts.A_zero, B.cuts.cGR] using hsep.le
  rw [← i8F hab, image_image]
  congr 1
  funext t
  exact B.fbM t
private theorem r28 {f : ℝ → ℝ} {x u w r : ℝ}
    (C : c8B f x u w) (hr : 0 ≤ r) (cKl : r ∈ C.parameter.source) :
    (fun z => (C.horizontal z, f (C.horizontal z) + z)) '' Icc (0 : ℝ) (C.parameter r) =
      segment ℝ (x, f x) (x + r * u, f x + r * w) := by
  have hI : Icc (0 : ℝ) r ⊆ C.parameter.source := by
    obtain ⟨l, hl, s, _, hs⟩ := C.nvR
    rw [hs] at cKl ⊢
    intro t ht
    exact ⟨hl.trans_le ht.1, ht.2.trans_lt cKl.2⟩
  have himage : C.parameter '' Icc (0 : ℝ) r = Icc (0 : ℝ) (C.parameter r) := by
    simpa only [C.dQF] using
      (C.parameter.continuousOn.mono hI).image_Icc_of_monotoneOn hr
        (C.strictMono.monotoneOn.mono hI)
  rw [← himage, image_image]
  calc
    _ = (fun t : ℝ => (x + t * u, f x + t * w)) '' Icc (0 : ℝ) r := by
      apply image_congr
      intro t ht
      rw [C.eJS (C.parameter.map_source (hI ht)), C.parameter.left_inv (hI ht)]
    _ = (AffineMap.lineMap (x, f x) (x + u, f x + w)) '' segment ℝ (0 : ℝ) r := by
      rw [segment_eq_Icc hr]
      congr 1
      funext t
      ext <;> simp [AffineMap.lineMap_apply] <;> ring
    _ = _ := by
      rw [image_segment]
      congr 1
      · simp
      · ext <;> simp [AffineMap.lineMap_apply] <;> ring
def agr : Fin B.interface.count := ⟨0, B.interface.count_pos⟩
def agp : Fin B.interface.count := ⟨B.interface.count - 1, by
  have hn := B.interface.count_pos
  omega⟩
omit [T2Space M] in
theorem fbO :
    ((B.pair B.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 =
      (fun q : ℝ × ℝ => F (m8.symm q)) ''
        segment ℝ (a, lo a) (a + ra * ua, lo a + ra * wa) := by
  have fO : B.agr.castSucc = 0 := rfl
  have ju : B.aur B.agr (B.cut B.agr.castSucc) =
      B.cuts.left.parameter ra := by
    rw [(B.a1s B.agr).1, fO, B.interface.dyB]
  have hη : 0 ≤ B.cuts.left.parameter ra := by
    rw [← B.interface.dyB]
    exact (B.interface.cGQ 0).1.le
  calc
    _ = (fun z => B.coordinates (m8.symm (0, z))) ''
        Icc (0 : ℝ) (B.cuts.left.parameter ra) := by
      rw [← i8F hη, image_image]
      congr 1
      funext t
      rw [(B.pair B.agr).left_edge]
      change B.coordinates (m8.symm
        (B.cut B.agr.castSucc, 0 + t * (B.aur B.agr
          (B.cut B.agr.castSucc) - 0))) = _
      rw [ju, fO, B.aJ7]
    _ = (fun q : ℝ × ℝ => F (m8.symm q)) ''
        ((fun z => (B.cuts.left.horizontal z, lo (B.cuts.left.horizontal z) + z)) ''
          Icc (0 : ℝ) (B.cuts.left.parameter ra)) := by
      rw [image_image]
      congr 1
      funext z
      rw [B.eJ7, B.cuts.a33, fGp]
    _ = _ := congrArg (fun S => (fun q : ℝ × ℝ => F (m8.symm q)) '' S)
      (r28 B.cuts.left B.dNY.le B.interface.ce3)
omit [T2Space M] in
theorem ffy :
    ((B.pair B.agp).lower.boundary 0).map '' Icc (0 : ℝ) 1 =
      (fun q : ℝ × ℝ => F (m8.symm q)) ''
        segment ℝ (b, lo b) (b + rb * ub, lo b + rb * wb) := by
  have hlast : B.agp.succ = Fin.last B.interface.count := by
    apply Fin.ext
    dsimp [agp]
    have hn := B.interface.count_pos
    omega
  have ju : B.aur B.agp (B.cut B.agp.succ) =
      B.cuts.right.parameter rb := by
    rw [(B.a1s B.agp).2, hlast, B.interface.cGM]
  have hη : 0 ≤ B.cuts.right.parameter rb := by
    rw [← B.interface.cGM]
    exact (B.interface.cGQ (Fin.last B.interface.count)).1.le
  calc
    _ = (fun z => B.coordinates (m8.symm (1, z))) ''
        Icc (0 : ℝ) (B.cuts.right.parameter rb) := by
      rw [← i8F hη, image_image]
      congr 1
      funext t
      rw [(B.pair B.agp).right_edge]
      change B.coordinates (m8.symm
        (B.cut B.agp.succ, 0 + t * (B.aur B.agp
          (B.cut B.agp.succ) - 0))) = _
      rw [ju, hlast, B.aId]
    _ = (fun q : ℝ × ℝ => F (m8.symm q)) ''
        ((fun z => (B.cuts.right.horizontal z, lo (B.cuts.right.horizontal z) + z)) ''
          Icc (0 : ℝ) (B.cuts.right.parameter rb)) := by
      rw [image_image]
      congr 1
      funext z
      rw [B.eJ7, B.cuts.a33, fbv]
    _ = _ := congrArg (fun S => (fun q : ℝ × ℝ => F (m8.symm q)) '' S)
      (r28 B.cuts.right B.erL.le B.interface.ce2)
end ajc
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private theorem kz8 (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem kz9 {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    uIcc a b ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => ⟨(le_min ha.1 hb.1).trans hx.1, hx.2.trans (max_le ha.2 hb.2)⟩
private theorem r3y (a b c d : ℝ)
    (hc : c ∉ Ioo a b) (hd : d ∉ Ioo a b) :
    Icc a b ⊆ Icc c d ∨ (Icc a b ∩ Icc c d ⊆ {a}) ∨
      (Icc a b ∩ Icc c d ⊆ {b}) := by
  by_cases hca : c ≤ a
  · by_cases hbd : b ≤ d
    · exact Or.inl (fun _ hx => ⟨hca.trans hx.1, hx.2.trans hbd⟩)
    · have hda : d ≤ a := le_of_not_gt (fun had => hd ⟨had, lt_of_not_ge hbd⟩)
      exact Or.inr (Or.inl (fun _ hx => mem_singleton_iff.mpr
        (le_antisymm (hx.2.2.trans hda) hx.1.1)))
  · have hbc : b ≤ c := le_of_not_gt (fun hcb => hc ⟨lt_of_not_ge hca, hcb⟩)
    exact Or.inr (Or.inr (fun _ hx => mem_singleton_iff.mpr
      (le_antisymm hx.1.2 (hbc.trans hx.2.1))))
private theorem adM0 {a b c d : ℝ} (hab : a ≠ b)
    (hca : c ∉ Ioo (min a b) (max a b)) (hda : d ∉ Ioo (min a b) (max a b))
    (hac : a ∉ Ioo (min c d) (max c d)) (hbc : b ∉ Ioo (min c d) (max c d)) :
    uIcc a b = uIcc c d ∨
      (uIcc a b ∩ uIcc c d ⊆ {a}) ∨ (uIcc a b ∩ uIcc c d ⊆ {b}) := by
  have hmin {x y l r : ℝ} (hx : x ∉ Ioo l r) (hy : y ∉ Ioo l r) :
      min x y ∉ Ioo l r := by
    by_cases h : x ≤ y
    · simpa only [min_eq_left h] using hx
    · simpa only [min_eq_right (le_of_not_ge h)] using hy
  have hmax {x y l r : ℝ} (hx : x ∉ Ioo l r) (hy : y ∉ Ioo l r) :
      max x y ∉ Ioo l r := by
    by_cases h : x ≤ y
    · simpa only [max_eq_right h] using hy
    · simpa only [max_eq_left (le_of_not_ge h)] using hx
  rcases r3y (min a b) (max a b) (min c d) (max c d)
      (hmin hca hda) (hmax hca hda) with hsub | hleft | hright
  · change uIcc a b ⊆ uIcc c d at hsub
    rcases r3y (min c d) (max c d) (min a b) (max a b)
        (hmin hac hbc) (hmax hac hbc) with hrev | hleft | hright
    · exact Or.inl (subset_antisymm hsub hrev)
    · have ha := mem_singleton_iff.mp (hleft ⟨hsub left_mem_uIcc, left_mem_uIcc⟩)
      have hb := mem_singleton_iff.mp (hleft ⟨hsub right_mem_uIcc, right_mem_uIcc⟩)
      exact False.elim (hab (ha.trans hb.symm))
    · have ha := mem_singleton_iff.mp (hright ⟨hsub left_mem_uIcc, left_mem_uIcc⟩)
      have hb := mem_singleton_iff.mp (hright ⟨hsub right_mem_uIcc, right_mem_uIcc⟩)
      exact False.elim (hab (ha.trans hb.symm))
  · by_cases h : a ≤ b
    · change uIcc a b ∩ uIcc c d ⊆ {min a b} at hleft
      exact Or.inr (Or.inl (by simpa only [min_eq_left h] using hleft))
    · change uIcc a b ∩ uIcc c d ⊆ {min a b} at hleft
      exact Or.inr (Or.inr (by simpa only [min_eq_right (le_of_not_ge h)] using hleft))
  · by_cases h : a ≤ b
    · change uIcc a b ∩ uIcc c d ⊆ {max a b} at hright
      exact Or.inr (Or.inr (by simpa only [max_eq_right h] using hright))
    · change uIcc a b ∩ uIcc c d ⊆ {max a b} at hright
      exact Or.inr (Or.inl (by simpa only [max_eq_left (le_of_not_ge h)] using hright))
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
  {F G : Qa Plane M} {b c : AffineBasis (Fin 3) ℝ Plane}
  {S T : Finset M}
namespace dm0
variable (R : dm0 F b S)
omit [T2Space M] in
theorem g2A (t : R.mesh.Triangle) :
    (R.face t).carrier ⊆ F '' convexHull ℝ (range b) := by
  rw [R.aCZ, ← R.support]
  exact image_mono (aMZ R.mesh t)
omit [T2Space M] in
theorem r3z (t : R.mesh.Triangle) (j : Fin 3) :
    F (acE R.mesh t j) ∈ frontier (R.face t).carrier := by
  rw [(R.face t).bLg]
  fin_cases j
  · refine mem_iUnion.mpr ⟨1, 0, by simp, ?_⟩
    simp [R.amf, adz]
  · refine mem_iUnion.mpr ⟨0, 0, by simp, ?_⟩
    simp [R.amf, adz]
  · refine mem_iUnion.mpr ⟨0, 1, by simp, ?_⟩
    simp [R.amf, adz]
omit [T2Space M] in
theorem r3A {q : M} (hq : q ∈ S) (t : R.mesh.Triangle)
    (hqt : q ∈ (R.face t).carrier) : q ∈ frontier (R.face t).carrier := by
  obtain ⟨z, ⟨j, rfl⟩, rfl⟩ := R.kz5 q hq t hqt
  exact R.r3z t j
omit [T2Space M] in
theorem r3B (t : R.mesh.Triangle) (i : Fin 3) :
    (R.face t).carrier ∩ (F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) ⊆
      frontier (R.face t).carrier := by
  rcases R.r3r t i with ⟨k, hk⟩ | ⟨j, hj⟩
  · rw [hk]
    exact (R.face t).aPE k
  · intro q hq
    rw [mem_singleton_iff.mp (hj hq)]
    exact R.r3z t j
include R in
omit [T2Space M] in
theorem r3C (i : Fin 3) (edge : aVx M)
    (hinj : InjOn edge.map (Icc (0 : ℝ) 1))
    (hsub : edge.map '' Icc (0 : ℝ) 1 ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) :
    ∃ a d : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1 ∧ a ≠ d ∧
      F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) a) = edge.map 0 ∧
      F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) d) = edge.map 1 ∧
      edge.map '' Icc (0 : ℝ) 1 =
        (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a d ∧
      edge.map '' Ioo (0 : ℝ) 1 =
        (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) ''
          Ioo (min a d) (max a d) := by
  let e : ℝ → M := F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))
  let param : M → ℝ := fun q => b.coord (i.succAbove 1) (F.symm q)
  have hsrc (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) v ∈ F.source := by
    apply R.kz6
    apply segment_subset_convexHull (mem_range_self (i.succAbove 0))
      (mem_range_self (i.succAbove 1))
    rw [← affineSegment_eq_segment, ← kz8]
    exact mem_image_of_mem _ hv
  have u7 (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : param (e v) = v := by
    dsimp only [param, e, Function.comp_apply]
    rw [F.left_inv (hsrc v hv)]
    have w8 : adz (b (i.succAbove 0)) (b (i.succAbove 1)) v =
        AffineMap.lineMap (b (i.succAbove 0)) (b (i.succAbove 1)) v := by
      simp [adz, AffineMap.lineMap_apply, add_comm]
    have hne : i.succAbove 1 ≠ i.succAbove 0 := by
      intro h
      have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective h
      norm_num at h10
    rw [w8, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      b.coord_apply_ne hne, b.coord_apply_eq]
    ring
  have hsub' : edge.map '' Icc (0 : ℝ) 1 ⊆ e '' Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨z, hz, hzq⟩ := hsub hq
    rw [← kz8] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨v, hv, hzq⟩
  let f : ℝ → ℝ := param ∘ edge.map
  have hf (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      f v ∈ Icc (0 : ℝ) 1 ∧ e (f v) = edge.map v := by
    obtain ⟨w, hw, heq⟩ := hsub' (mem_image_of_mem _ hv)
    have hfw : f v = w := by change param (edge.map v) = w; rw [← heq, u7 w hw]
    exact ⟨hfw ▸ hw, by rw [hfw, heq]⟩
  have htarget (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : edge.map v ∈ F.target := by
    rw [← (hf v hv).2]
    exact F.map_source (hsrc (f v) (hf v hv).1)
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuous_barycentric_coord b (i.succAbove 1)).comp_continuousOn
      (F.symm.continuousOn.comp edge.smooth.continuousOn htarget)
  have hfi : InjOn f (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    apply hinj hs ht
    rw [← (hf s hs).2, ← (hf t ht).2, heq]
  have hne : f 0 ≠ f 1 := by
    intro heq
    have h01 := hfi (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) heq
    norm_num at h01
  have hclosed : f '' Icc (0 : ℝ) 1 = uIcc (f 0) (f 1) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' (by norm_num) hfi with hmono | hanti
    · have hle := (hmono (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)).le
      rw [hcont.image_Icc_of_monotoneOn (by norm_num) hmono.monotoneOn, uIcc_of_le hle]
    · have hle := (hanti (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)).le
      rw [hcont.image_Icc_of_antitoneOn (by norm_num) hanti.antitoneOn, uIcc_of_ge hle]
  have hopen : f '' Ioo (0 : ℝ) 1 = Ioo (min (f 0) (f 1)) (max (f 0) (f 1)) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' (by norm_num) hfi with hmono | hanti
    · have hle := (hmono (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)).le
      rw [hcont.image_Ioo_of_strictMonoOn (by norm_num) hmono, min_eq_left hle, max_eq_right hle]
    · have hle := (hanti (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)).le
      rw [hcont.image_Ioo_of_strictAntiOn (by norm_num) hanti, min_eq_right hle, max_eq_left hle]
  refine ⟨f 0, f 1, (hf 0 (by simp)).1, (hf 1 (by simp)).1, hne,
    (hf 0 (by simp)).2, (hf 1 (by simp)).2, ?_, ?_⟩
  · calc
      edge.map '' Icc (0 : ℝ) 1 = (e ∘ f) '' Icc (0 : ℝ) 1 :=
        image_congr (fun v hv => (hf v hv).2.symm)
      _ = e '' uIcc (f 0) (f 1) := by rw [image_comp, hclosed]
  · calc
      edge.map '' Ioo (0 : ℝ) 1 = (e ∘ f) '' Ioo (0 : ℝ) 1 :=
        image_congr (fun v hv => (hf v ⟨hv.1.le, hv.2.le⟩).2.symm)
      _ = e '' Ioo (min (f 0) (f 1)) (max (f 0) (f 1)) := by rw [image_comp, hopen]
omit [T2Space M] in
private theorem r3D (t : R.mesh.Triangle) {A : Set M}
    (hA : A.Subsingleton) (hsub : A ⊆ (R.face t).carrier) (hmarks : A ⊆ (S : Set M)) :
    ∃ j : Fin 3, A ⊆ {F (acE R.mesh t j)} := by
  by_cases hne : A.Nonempty
  · obtain ⟨q, hq⟩ := hne
    obtain ⟨z, ⟨j, rfl⟩, hj⟩ := R.kz5 q (hmarks hq) t (hsub hq)
    exact ⟨j, fun x hx => mem_singleton_iff.mpr ((hA hx hq).trans hj.symm)⟩
  · exact ⟨0, by simp [not_nonempty_iff_eq_empty.mp hne]⟩
variable (Q : dm0 G c T)
theorem adM1
    (t : R.mesh.Triangle) (u : Q.mesh.Triangle) (k l i : Fin 3)
    (hR : ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))
    (hQ : ((Q.face u).boundary l).map '' Icc (0 : ℝ) 1 ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))
    (hR0 : ((R.face t).boundary k).map 0 ∈ T) (hR1 : ((R.face t).boundary k).map 1 ∈ T)
    (hQ0 : ((Q.face u).boundary l).map 0 ∈ S) (hQ1 : ((Q.face u).boundary l).map 1 ∈ S) :
    ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 =
        ((Q.face u).boundary l).map '' Icc (0 : ℝ) 1 ∨
      ((((R.face t).boundary k).map '' Icc (0 : ℝ) 1) ∩
        (((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) ⊆
          {F (acE R.mesh t (k.succAbove 0))}) ∨
      ((((R.face t).boundary k).map '' Icc (0 : ℝ) 1) ∩
        (((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) ⊆
          {F (acE R.mesh t (k.succAbove 1))}) := by
  let e : ℝ → M := F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))
  obtain ⟨a, d, ha, hd, had, ha0, hd1, bYx, czw⟩ :=
    R.r3C i ((R.face t).boundary k) (R.bH3 t k) hR
  obtain ⟨a', d', ha', hd', _, ha0', hd1', fpG, dWd⟩ :=
    R.r3C i ((Q.face u).boundary l) (Q.bH3 u l) hQ
  change e a = _ at ha0
  change e d = _ at hd1
  change e a' = _ at ha0'
  change e d' = _ at hd1'
  have r3E (v : ℝ) (hvS : e v ∈ S) : v ∉ Ioo (min a d) (max a d) := by
    intro hv
    have hmem : e v ∈ ((R.face t).boundary k).map '' Ioo (0 : ℝ) 1 := by
      rw [czw]
      exact mem_image_of_mem e hv
    exact disjoint_left.mp (R.nxy t k) hmem hvS
  have r3F (v : ℝ) (hvT : e v ∈ T) : v ∉ Ioo (min a' d') (max a' d') := by
    intro hv
    have hmem : e v ∈ ((Q.face u).boundary l).map '' Ioo (0 : ℝ) 1 := by
      rw [dWd]
      exact mem_image_of_mem e hv
    exact disjoint_left.mp (Q.nxy u l) hmem hvT
  have hcases := adM0 had
    (r3E a' (ha0' ▸ hQ0)) (r3E d' (hd1' ▸ hQ1))
    (r3F a (ha0 ▸ hR0)) (r3F d (hd1 ▸ hR1))
  have hinter : (((R.face t).boundary k).map '' Icc (0 : ℝ) 1) ∩
      (((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) =
      e '' (uIcc a d ∩ uIcc a' d') := by
    rw [bYx, fpG, ← (R.r3s i).image_inter
      (kz9 ha hd) (kz9 ha' hd')]
  rcases hcases with heq | hleft | hright
  · exact Or.inl (by rw [bYx, fpG, heq])
  · right
    left
    rw [hinter]
    rintro q ⟨v, hv, rfl⟩
    rw [mem_singleton_iff.mp (hleft hv), ha0]
    simp [R.amf, adz]
  · right
    right
    rw [hinter]
    rintro q ⟨v, hv, rfl⟩
    rw [mem_singleton_iff.mp (hright hv), hd1]
    simp [R.amf, adz]
omit [T2Space M] in
theorem adM2 (t : R.mesh.Triangle) (v : Fin 3)
    (hv : F (acE R.mesh t v) ∈ F '' frontier (convexHull ℝ (range b))) :
    F (acE R.mesh t v) ∈ S := by
  have hmem : F (acE R.mesh t v) ∈
      (⋃ t, F '' range (acE R.mesh t)) ∩
        (F '' frontier (convexHull ℝ (range b))) :=
    ⟨mem_iUnion.mpr ⟨t, mem_image_of_mem F (mem_range_self v)⟩, hv⟩
  rwa [R.r3l] at hmem
theorem adM3
    (i j : Fin 3) (a d a' d' : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hd' : d' ∈ Icc (0 : ℝ) 1)
    (kz7 : F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) a) ∈ S)
    (adM4 : F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) d) ∈ S)
    (adM5 : G (adz (c (j.succAbove 0)) (c (j.succAbove 1)) a') ∈ T)
    (adM6 : G (adz (c (j.succAbove 0)) (c (j.succAbove 1)) d') ∈ T)
    (r3G : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) =
      (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a d)
    (r3H : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) =
      (G ∘ adz (c (j.succAbove 0)) (c (j.succAbove 1))) '' uIcc a' d')
    (caH : (S : Set M) ∩ (G '' convexHull ℝ (range c)) =
      (T : Set M) ∩ (F '' convexHull ℝ (range b)))
    (t : R.mesh.Triangle) (u : Q.mesh.Triangle) :
    ((∃ k l : Fin 3,
        (R.face t).carrier ∩ (Q.face u).carrier =
          ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 =
          ((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (R.face t).carrier ∩ (Q.face u).carrier ⊆
        {F (acE R.mesh t v)}) ∧
    (R.face t).carrier ∩ (Q.face u).carrier ⊆
      frontier (R.face t).carrier ∩ frontier (Q.face u).carrier := by
  let H := (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c))
  have hHF : H ⊆ F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
    dsimp only [H]
    rw [r3G, ← kz8, image_image]
    exact image_mono (kz9 ha hd)
  have hHG : H ⊆ G '' affineSegment ℝ (c (j.succAbove 0)) (c (j.succAbove 1)) := by
    dsimp only [H]
    rw [r3H, ← kz8, image_image]
    exact image_mono (kz9 ha' hd')
  have bpx : H ⊆ G '' frontier (convexHull ℝ (range c)) := by
    apply hHG.trans (image_mono ?_)
    rw [dyu]
    exact subset_iUnion_of_subset j (subset_refl _)
  have mD : (R.face t).carrier ∩ (Q.face u).carrier ⊆ H :=
    fun _ hq => ⟨R.g2A t hq.1, Q.g2A u hq.2⟩
  have cW : (R.face t).carrier ∩ (Q.face u).carrier ⊆
      frontier (R.face t).carrier ∩ frontier (Q.face u).carrier := by
    intro q hq
    exact ⟨R.r3B t i ⟨hq.1, hHF (mD hq)⟩,
      Q.r3B u j ⟨hq.2, hHG (mD hq)⟩⟩
  have r3I {q : M} (hq : q ∈ S) (hH : q ∈ H) : q ∈ T := by
    have hp : q ∈ (S : Set M) ∩ (G '' convexHull ℝ (range c)) := ⟨hq, hH.2⟩
    rw [caH] at hp
    exact hp.1
  have nxC {q : M} (hq : q ∈ T) (hH : q ∈ H) : q ∈ S := by
    have hp : q ∈ (T : Set M) ∩ (F '' convexHull ℝ (range b)) := ⟨hq, hH.1⟩
    rw [← caH] at hp
    exact hp.1
  refine ⟨?_, cW⟩
  have hR := R.r3v t i a d ha hd kz7 adM4
  have hQ := Q.r3v u j a' d' ha' hd' adM5 adM6
  rw [← r3G] at hR
  rw [← r3H] at hQ
  change (∃ k, (R.face t).carrier ∩ H = _) ∨ (∃ v, (R.face t).carrier ∩ H ⊆ _) at hR
  change (∃ l, (Q.face u).carrier ∩ H = _) ∨ (∃ w, (Q.face u).carrier ∩ H ⊆ _) at hQ
  rcases hR with ⟨k, hk⟩ | ⟨v, hv⟩
  · rcases hQ with ⟨l, hl⟩ | ⟨w, hw⟩
    · have hkH : ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆ H := by
        rw [← hk]
        exact inter_subset_right
      have hlH : ((Q.face u).boundary l).map '' Icc (0 : ℝ) 1 ⊆ H := by
        rw [← hl]
        exact inter_subset_right
      obtain ⟨_, _, _, _, _, _, hk0, hk1⟩ :=
        R.nxB t k i (hkH.trans hHF)
      obtain ⟨_, _, _, _, _, _, hl0, hl1⟩ :=
        Q.nxB u l j (hlH.trans hHG)
      have hinter : (R.face t).carrier ∩ (Q.face u).carrier =
          (((R.face t).boundary k).map '' Icc (0 : ℝ) 1) ∩
            (((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) := by
        rw [← hk, ← hl]
        ext q
        exact ⟨fun hq => ⟨⟨hq.1, mD hq⟩, ⟨hq.2, mD hq⟩⟩,
          fun hq => ⟨hq.1.1, hq.2.1⟩⟩
      rcases R.adM1 Q t u k l i
        (hkH.trans hHF) (hlH.trans hHF)
        (r3I hk0 (hkH ⟨0, by simp, rfl⟩))
        (r3I hk1 (hkH ⟨1, by simp, rfl⟩))
        (nxC hl0 (hlH ⟨0, by simp, rfl⟩))
        (nxC hl1 (hlH ⟨1, by simp, rfl⟩)) with heq | hleft | hright
      · exact Or.inl ⟨k, l, by rw [hinter, ← heq, inter_self], heq⟩
      · exact Or.inr ⟨k.succAbove 0, hinter ▸ hleft⟩
      · exact Or.inr ⟨k.succAbove 1, hinter ▸ hright⟩
    · have hpoint : (R.face t).carrier ∩ (Q.face u).carrier ⊆
          {G (acE Q.mesh u w)} :=
        fun _ hq => hw ⟨hq.2, mD hq⟩
      right
      apply R.r3D t
        (fun _ hx _ hy => (mem_singleton_iff.mp (hpoint hx)).trans
          (mem_singleton_iff.mp (hpoint hy)).symm) inter_subset_left
      intro q hq
      apply nxC ?_ (mD hq)
      have heq := mem_singleton_iff.mp (hpoint hq)
      rw [heq]
      exact Q.adM2 u w
        (heq ▸ bpx (mD hq))
  · exact Or.inr ⟨v, fun q hq => hv ⟨hq.1, mD hq⟩⟩
omit [T2Space M] in
theorem adM7 {q : M}
    (aXV : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆ {q})
    (hqS : q ∈ S) (hqT : q ∈ T) (t : R.mesh.Triangle) (u : Q.mesh.Triangle) :
    (∃ v : Fin 3, (R.face t).carrier ∩ (Q.face u).carrier ⊆
      {F (acE R.mesh t v)}) ∧
    (R.face t).carrier ∩ (Q.face u).carrier ⊆
      frontier (R.face t).carrier ∩ frontier (Q.face u).carrier := by
  have hpoint : (R.face t).carrier ∩ (Q.face u).carrier ⊆ {q} :=
    fun _ hz => aXV ⟨R.g2A t hz.1, Q.g2A u hz.2⟩
  refine ⟨R.r3D t
    (fun _ hx _ hy => (mem_singleton_iff.mp (hpoint hx)).trans
      (mem_singleton_iff.mp (hpoint hy)).symm)
    inter_subset_left (fun z hz => (mem_singleton_iff.mp (hpoint hz)) ▸ hqS), ?_⟩
  intro z hz
  have heq := mem_singleton_iff.mp (hpoint hz)
  exact ⟨R.r3A (heq ▸ hqS) t hz.1,
    Q.r3A (heq ▸ hqT) u hz.2⟩
omit [T2Space M] in
theorem adM8
    (aXV : Disjoint (F '' convexHull ℝ (range b)) (G '' convexHull ℝ (range c)))
    (t : R.mesh.Triangle) (u : Q.mesh.Triangle) :
    Disjoint (R.face t).carrier (Q.face u).carrier :=
  aXV.mono (R.g2A t) (Q.g2A u)
end dm0
end PoincareMT.Topology.Surface
end
