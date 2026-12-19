/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Finset.Max
import PoincareCore.Part295
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem qrL
    (C : Fin 2 → S1 → E2) (hi : Injective (fun x : Fin 2 × S1 => C x.1 x.2)) :
    Disjoint (range (C 0)) (range (C 1)) := by
  apply disjoint_left.mpr
  rintro x ⟨q, hq⟩ ⟨u, hu⟩
  have he : (0 : Fin 2) = 1 :=
    congrArg Prod.fst (@hi (0, q) (1, u) (hq.trans hu.symm))
  exact (by decide : (0 : Fin 2) ≠ 1) he
private theorem zDI (t s : Real) (i : Fin 2) :
    bcQ t (WithLp.toLp 2 ![s, (i : Real)]) =
      aUW t (Fin.rev i) s := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [Fin.rev, bcQ, b7o, aUW,
      a9v, b2L]
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zAF
    (d : alJ M P p e)
    (R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    {a t : Real} (aby : 8 * d.r < a) (ht : 0 < t) (htr : t < d.r ^ 2)
    (oW : ∀ x ∈ agC a,
      (R x ∈ d.A (inner Real (M.v : E3) (g p) - t) ↔ -(x 0)^2 + (x 1)^2 = -t) ∧
      (R x ∈ d.B (inner Real (M.v : E3) (g p) - t) ↔ -(x 0)^2 + (x 1)^2 = -t))
    (C D : Fin 2 → S1 → E2)
    (hC : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i))
    (hD : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D i))
    (hCi : Injective (fun x : Fin 2 × S1 => C x.1 x.2))
    (hDi : Injective (fun x : Fin 2 × S1 => D x.1 x.2))
    (hCA : (⋃ i, range (C i)) = d.A (inner Real (M.v : E3) (g p) - t))
    (hDB : (⋃ i, range (D i)) = d.B (inner Real (M.v : E3) (g p) - t))
    (ake : ∀ i j, i ≠ j → (aOI (C i) (C j) ↔ aOI (D i) (D j)))
    (hcenter : ∀ i, R (aUW t i 0) ∈ range (C i) ∩ range (D i))
    (N : Set E2) (hN : closure N ⊆ R '' aiU (4 * d.r)) :
    ∃ K : Set E2, Qe K ∧ Disjoint K (closure N) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' range (C i) = range (D i)) ∧
        Φ 1 '' d.A (inner Real (M.v : E3) (g p) - t) =
          d.B (inner Real (M.v : E3) (g p) - t) ∧
        ∃ U : Set E2, IsOpen U ∧ closure N ⊆ U ∧ ∀ u, EqOn (Φ u) id U := by
  have ha : 0 < a := by linarith [d.r_pos]
  have hra : d.r < a := by linarith [d.r_pos]
  have hta : t < a ^ 2 := by nlinarith [d.r_pos]
  have hrad : 6 * d.r ≤ aFW a t := by
    have hsq := f3l hta.le
    have hpos := (bUy hta).le
    have afuK : (8 * d.r) ^ 2 < a ^ 2 := by nlinarith [d.r_pos]
    nlinarith [sq_nonneg d.r]
  have bgc := qrL C hCi
  have bbj := qrL D hDi
  have zDJ := qpV C
    (fun i => (hC i).contMDiff.continuous) bgc _ hCA R ha ht hta
    (fun x hx => (oW x hx).1) (fun i => (hcenter i).1)
  have zDK := qpV D
    (fun i => (hD i).contMDiff.continuous) bbj _ hDB R ha ht hta
    (fun x hx => (oW x hx).2) (fun i => (hcenter i).2)
  let C' : Fin 2 → S1 → E2 := fun i => C (Fin.rev i)
  let D' : Fin 2 → S1 → E2 := fun i => D (Fin.rev i)
  have mqD : Disjoint (range (C' 0)) (range (C' 1)) := bgc.symm
  have mqE : Disjoint (range (D' 0)) (range (D' 1)) := bbj.symm
  have hn (i j : Fin 2) (hij : i ≠ j) :
      aOI (C' i) (C' j) ↔ aOI (D' i) (D' j) :=
    ake (Fin.rev i) (Fin.rev j) (fun he => hij (Fin.rev_injective he))
  have u6 (i : Fin 2) (s : Real) (hs : s ∈ Ioo (-(6 * d.r)) (6 * d.r)) :
      R (bcQ t (WithLp.toLp 2 ![s, (i : Real)])) ∈
        range (C' i) ∩ range (D' i) := by
    rw [zDI]
    have hs' : s ∈ Icc (-aFW a t) (aFW a t) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨zDJ (Fin.rev i) s hs', zDK (Fin.rev i) s hs'⟩
  have hCl (x : E2) (hx : x ∈ aiU a)
      (hm : R x ∈ range (C' 0) ∪ range (C' 1)) : -(x 0)^2 + (x 1)^2 = -t := by
    apply (oW x (bJP a hx)).1.mp
    apply hCA.subset
    rcases hm with h | h
    · exact mem_iUnion_of_mem 1 h
    · exact mem_iUnion_of_mem 0 h
  have hDl (x : E2) (hx : x ∈ aiU a)
      (hm : R x ∈ range (D' 0) ∪ range (D' 1)) : -(x 0)^2 + (x 1)^2 = -t := by
    apply (oW x (bJP a hx)).2.mp
    apply hDB.subset
    rcases hm with h | h
    · exact mem_iUnion_of_mem 1 h
    · exact mem_iUnion_of_mem 0 h
  obtain ⟨_, K, hK, cr4, Φ, h0, hΦ, hΦi, hfix, hmatch, U, hU, mqF, iHz⟩ :=
    zzA R C' D'
      (fun i => hC (Fin.rev i)) (fun i => hD (Fin.rev i)) mqD mqE hn
      ha ht hta (show 0 < 4 * d.r by linarith [d.r_pos])
      (show 4 * d.r < 5 * d.r by linarith [d.r_pos])
      (show 5 * d.r < 6 * d.r by linarith [d.r_pos]) hrad u6 hCl hDl
  have dl4 : closure N ⊆ R '' agC (4 * d.r) :=
    hN.trans (image_mono (bJP _))
  have hm (i : Fin 2) : Φ 1 '' range (C i) = range (D i) := by
    have hh := hmatch (Fin.rev i)
    simpa only [C', D', Fin.rev_rev] using hh
  refine ⟨K, hK, cr4.mono_right dl4, Φ, h0, hΦ, hΦi, hfix, hm, ?_,
    U, hU, dl4.trans mqF, iHz⟩
  rw [← hCA, ← hDB, image_iUnion]
  exact iUnion_congr hm
end Poincare.Manifold.kG.akl.Terminal
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
theorem cjg.iTZ
    (N : cjg D a b W ε)
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3) (amu : IsOpen W)
    (hW : W ∩ D.cMB ⊆ {D.projected a}) :
    ∃ Small : Set t.Carrier,
      Qe Small ∧ Qe (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W ∧
      D.projected a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      (∀ u, EqOn (N.ambient u) id (D.endpoint '' K.space \ Small)) ∧
      ∀ x y : K.space, x ≠ y →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) =
          (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint y)) →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ N.ambient 1 '' Small) →
        ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
          (N.ambient 1 ∘ D.endpoint) K.space (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ W := by
  obtain ⟨Small, biS, aFL, hinner, dhk, hcenter, hfix⟩ := N.mWh
  refine ⟨Small, biS, aFL, dhk, hcenter, hfix, ?_⟩
  intro x y hxy hpair dFw
  let p := step.projection ∘ step.inclusion
  let d := N.ambient 1 ∘ D.endpoint
  have hne : d x ≠ d y := fun h ↦
    hxy (D.eDx.injective ((N.ambient 1).injective h))
  obtain ⟨v, hv, hvp⟩ := dFw
  obtain ⟨z, hzJ, hzs⟩ := hinner hv
  have b7T := N.aTZ (interior_subset hzJ)
  have iT1 : N.chart.symm z ∈ N.window.right.target :=
    N.window.bG6.symm.subset ((N.bc4 (N.chart.map_target b7T)).2.2)
  have hpoint : p (d x) = N.chart.symm z := by
    change p v = p (d x) at hvp
    rw [← hvp, ← hzs]
    change p (N.window.right.symm (N.chart.symm z)) = N.chart.symm z
    exact (congrFun N.window.arF _).symm.trans (N.window.right.right_inv iT1)
  have hxQ : p (d x) ∈ N.chart.source := hpoint.symm ▸ N.chart.map_target b7T
  obtain ⟨fuK, eSO⟩ := iQP N.window
    (mem_image_of_mem d x.property) (mem_image_of_mem d y.property)
    hne hpair ((N.bc4 hxQ).2.2)
  have cly : N.chart (p (d x)) = z := by rw [hpoint, N.chart.right_inv b7T]
  have hz0 : (N.coordinates z).2 = 0 := by
    have hl : p (d x) ∈ p '' (D.endpoint '' K.space ∩ N.window.left.source) := by
      rw [← N.iT2 1]
      exact fuK
    have h := (N.eih _ hxQ).mp hl
    rwa [cly] at h
  have hzK : z ∈ N.bnE.space := by
    apply N.iT3.subset
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := eSO
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change N.window.right v ∈ N.chart.source
      rw [congrFun N.window.arF v, hvp]
      exact hxQ
    · change N.chart (N.window.right v) = z
      rw [congrFun N.window.arF v, hvp]
      exact cly
  obtain ⟨T, hzT, _, hTW, aw1, _, hleft, hright⟩ := N.mWi
    hcard hW hzK hzJ hz0 W amu (N.bc4 (N.chart.map_target b7T)).1
  have bt2 : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTW hv).2.2
  obtain ⟨B, hBs⟩ := b3w.kka
    s.charts p d K.space (s.projection ⁻¹' R) x y N.window T
    (N.coordinates.trans khi) hne hpair (hpoint.symm ▸ hzT)
    (fun _ hz ↦ (N.bc4 (hTW hz).2.1).2.2) aw1
    (fun v hv ↦ (hleft v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (fun v hv ↦ (hright v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
    (Or.inl bt2)
  exact ⟨B, fun v hv ↦ (hTW (hBs ▸ hv)).1⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open scoped BigOperators
namespace PoincareMT.aY.dO.Annuli
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
local notation "Band" => m9 1 (1 / 8)
local notation "Ann" => m9 8 1
open Classical in
set_option maxHeartbeats 800000 in
theorem q5b
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (N : Bool → Set E) (hN : ∀ b, IsClosed (N b))
    (iTF : Disjoint (N false) (N true))
    (hconn : IsPreconnected (K.space ∪ ⋃ b, N b))
    (c : ∀ b, Band ≃ₜ N b)
    (j8 : ∀ b x, (c b x : E) ∈ K.space ↔
      depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8)
    (B : Bool × Bool → SimplicialComplex ℝ E) (hBK : ∀ i, B i ≤ K)
    (gamma : ∀ i, Q2 ≃ₜ (B i).space) (kN : ∀ i, (gamma i).f8)
    (hdis : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (B i).faces then 1 else 2)
    (oW : ∀ i x, (c i.1 x : E) ∈ (B i).space ↔
      depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (ajC : 0 ≤ K.aiu)
    (iSF : ∀ i (T : Set E), T ⊆ K.space →
      ¬ c8 (ℝ × ℝ) T (B i).space) :
    ∃ (r : Bool → Bool → K.lJ.pZ.ConnectedComponent)
      (D : K.lJ.pZ.ConnectedComponent) (s t : Bool)
      (H : Ann ≃ₜ (K.abX D).space),
      (∀ b u, B (b, u) ≤ K.abX (r b u)) ∧
      cjf r D = {(false, s), (true, t)} ∧
      H.f8 ∧
      (∀ x, (H x : E) ∈ (B (false, s)).space ↔ depth 8 x = -1) ∧
      ∀ x, (H x : E) ∈ (B (true, t)).space ↔ depth 8 x = 1 := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  let : Fintype K.lJ.pZ.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨r₀, hr₀, dtl⟩ := abdO K hK hpure abz
    B hBK hdis gamma kN (by
      intro a ha hac
      convert k9 a ha hac using 1
      split_ifs <;> rfl)
  obtain ⟨r₁, hr₁, abdP, abdQ⟩ := abdR K hK
    N hN iTF hconn c j8 B hBK gamma kN oW
  let r := fun b u ↦ r₀ (b, u)
  have hre : r = r₁ := by
    funext b u
    obtain ⟨x, hx⟩ := (cVz (B (b, u)) (hK.subset (hBK (b, u)))
      (gamma (b, u)) (kN (b, u))).2.2.1.nonempty
    exact (f9I K (B (b, u)) (r b u) (r₁ b u)
      (hr₀ (b, u)) hx).mp (SimplicialComplex.zV (hr₁ b u) hx)
  have hcard (D) : Nat.card {i // r₀ i = D} = (cjf r D).card :=
    Nat.subtype_card _ (by intro i; simp only [cjf, Finset.mem_filter,
      Finset.mem_univ, true_and]; rfl)
  have hbound (D) : (K.abX D).aiu ≤
      2 - ((cjf r D).card : ℤ) := by
    simpa only [hcard D] using dtl D
  have n8 (D) (a) (ha : a ∈ (K.abX D).faces)
      (i) (hi : a ∈ (B i).faces) : r₀ i = D := by
    obtain ⟨v, hv⟩ := (B i).nonempty_of_mem_faces hi
    exact (f9I K (B i) (r₀ i) D (hr₀ i)
      ((B i).subset_space hi hv)).mp ((K.abX D).subset_space ha hv)
  have q6L (D) : ∀ a ∈ (K.abX D).faces,
      ∃ t ∈ (K.abX D).faces, t.card = 3 ∧ a ⊆ t := by
    intro a ha
    obtain ⟨t, ht, htc, hat⟩ := hpure a ha.1
    exact ⟨t, K.cc8 D ha ht hat, htc, hat⟩
  have q6M (D) : ∀ v ∈ (K.abX D).vertices,
      IsConnected ((K.abX D).link v).space := by
    intro v hv
    rw [← SimplicialComplex.aYo,
      K.cVQ D hv, SimplicialComplex.aYo]
    exact abz v hv.1
  have mVC (D) (hd : (cjf r D).card = 1) :
      (K.abX D).aiu ≠ 1 := by
    intro hcount
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
    have hir : r₀ i = D := by
      have hmem : i ∈ cjf r D := hi.symm ▸ Finset.mem_singleton_self i
      simpa only [cjf, Finset.mem_filter, Finset.mem_univ, true_and, r] using hmem
    have hBi : B i ≤ K.abX D := by simpa only [hir] using hr₀ i
    have hb : ∀ a ∈ (K.abX D).faces, a.card = 2 →
        {t | t ∈ (K.abX D).faces ∧ t.card = 3 ∧ a ⊆ t}.ncard =
          if a ∈ (B i).faces then 1 else 2 := by
      intro a ha hac
      have hm : (∃ j, a ∈ (B j).faces) ↔ a ∈ (B i).faces := by
        constructor
        · rintro ⟨j, hj⟩
          have hjr : j ∈ cjf r D := by
            simpa only [cjf, Finset.mem_filter, Finset.mem_univ, true_and, r] using
              n8 D a ha j hj
          rw [hi, Finset.mem_singleton] at hjr
          exact hjr ▸ hj
        · exact fun h ↦ ⟨i, h⟩
      rw [K.cEA D ha 3, k9 a ha.1 hac]
      simp only [hm]
    exact iSF i _ (SimplicialComplex.zV (K.aqj D))
      (iTG (K.abX D) (B i)
        (hK.subset (K.aqj D)) (q6L D) (q6M D)
        (K.bD4 D).isConnected hcount hBi
        (gamma i) (kN i) hb)
  have hsum : 0 ≤ ∑ D, (K.abX D).aiu := by
    rwa [← K.abdS hK]
  obtain ⟨_, D, s, t, hzero, hrs, hrt, aeG⟩ := abdT r
    (hre.symm ▸ abdP) (hre.symm ▸ abdQ)
    (fun D ↦ (K.abX D).aiu) hbound mVC hsum
  let pick : Bool → Bool × Bool := fun b ↦ if b then (true, t) else (false, s)
  have bmn (b) : r₀ (pick b) = D := by cases b <;> assumption
  have hBD (b) : B (pick b) ≤ K.abX D := by
    simpa only [bmn b] using hr₀ (pick b)
  have hbD : ∀ a ∈ (K.abX D).faces, a.card = 2 →
      {v | v ∈ (K.abX D).faces ∧ v.card = 3 ∧ a ⊆ v}.ncard =
        if ∃ b, a ∈ (B (pick b)).faces then 1 else 2 := by
    intro a ha hac
    have hm : (∃ i, a ∈ (B i).faces) ↔ ∃ b, a ∈ (B (pick b)).faces := by
      constructor
      · rintro ⟨i, hi⟩
        have hir : i ∈ cjf r D := by
          simpa only [cjf, Finset.mem_filter, Finset.mem_univ, true_and, r] using
            n8 D a ha i hi
        rw [aeG, Finset.mem_insert, Finset.mem_singleton] at hir
        rcases hir with rfl | rfl
        · exact ⟨false, hi⟩
        · exact ⟨true, hi⟩
      · rintro ⟨b, hb⟩
        exact ⟨pick b, hb⟩
    rw [K.cEA D ha 3, k9 a ha.1 hac]
    simp only [hm]
  obtain ⟨H, hH, hH0, hH1⟩ := mVA (K.abX D)
    (hK.subset (K.aqj D)) (q6L D) (q6M D)
    (K.bD4 D).isConnected hzero (fun b ↦ B (pick b)) hBD
    (fun b ↦ gamma (pick b)) (fun b ↦ kN (pick b))
    (hdis (by simp [pick])) hbD
  exact ⟨r, D, s, t, H, fun b u ↦ hr₀ (b, u), aeG, hH,
    fun x ↦ (hH0 x).symm, fun x ↦ (hH1 x).symm⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abdv
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q, (f x : V3) = h (coordinates x))
    (period : Circle ≃ₜ Q) {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k))
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (hdis : Disjoint (A 0) (A 1))
    (f₀ : P2 → s.Carrier) (hf₀ : e5 s.charts f₀ Ann)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (period z))
    (τ : (P2 × ℝ) → s.Carrier) (hτ : e5 s.charts τ (aeU l d))
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qf (4 * l)) = (w.2 : Qf (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qf (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t)) :
    (∀ k, closure (B k).outer.inside ⊆
      {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1}) ∨
      ∃ j : Fin 2, aeD 8 1 ⊆ (B j.rev).outer.inside ∧
        closure (B j.rev).outer.inside ⊆ (B j).inner.inside := by
  have aIE (j : Fin 2)
      (he : aeD 8 1 ⊆ (B j).outer.inside)
      (hc : closure (B j.rev).outer.inside ⊆
        {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1}) : False :=
    abdt L retained s hS ae5 period hd oT
      A B j hA he hc f₀ hf₀ oL τ hτ abD hvalue
  rcases (Annuli.ehW (B 0) (hA 0)).2.2.2 with he₀ | hc₀
  · have eSr : aeD 8 1 ⊆ (B 0).outer.inside :=
      fun x hx ↦ (B 0).nested (subset_closure (he₀ hx))
    rcases (Annuli.ehW (B 1) (hA 1)).2.2.2 with he₁ | hc₁
    · have he₁' : aeD 8 1 ⊆ (B 1).outer.inside :=
        fun x hx ↦ (B 1).nested (subset_closure (he₁ hx))
      rcases Annuli.mTP (B 0) (B 1) hdis with hn | hn | hh
      · exact Or.inr ⟨0, he₁', hn⟩
      · exact Or.inr ⟨1, eSr, hn⟩
      · have hx : (4, 4) ∈ aeD 8 1 := by norm_num [aeD]
        exact (disjoint_left.mp hh (subset_closure (eSr hx))
          (subset_closure (he₁' hx))).elim
    · exact (aIE 0 eSr hc₁).elim
  · rcases (Annuli.ehW (B 1) (hA 1)).2.2.2 with he₁ | hc₁
    · have he₁' : aeD 8 1 ⊆ (B 1).outer.inside :=
        fun x hx ↦ (B 1).nested (subset_closure (he₁ hx))
      exact (aIE 1 he₁' hc₀).elim
    · refine Or.inl ?_
      intro k
      fin_cases k
      · exact hc₀
      · exact hc₁
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abb4
    {X : Type*} (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (h₀ : closure B₀.outer.inside ⊆ interior J.space)
    (h₁ : closure B₁.outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside)) (hd : 0 < d)
    (H : closure B₀.inner.inside ≃ₜ closure B₁.inner.inside) (hH : H.f8)
    (f g : P2 → X)
    (aYq : ∀ x : closure B₀.inner.inside, g (H x) = f x)
    (aWN : ∀ x : closure B₁.inner.inside, g (H.symm x) = f x)
    (hout : EqOn g f (J.space \ (B₀.outer.inside ∪ B₁.outer.inside)))
    (af9 : ∀ z ∈ A₀ ∪ A₁, ∀ w ∈ J.space, g w = g z → w = z)
    (W : Set X) (hpre : J.space ∩ f ⁻¹' W = A₀ ∪ A₁) (hgA : g '' (A₀ ∪ A₁) ⊆ W)
    (M : asJ f J.space) (i k : M.Index)
    (cEL : (fun p : m9 L d ↦ (B₀.chart p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (cEM : (fun p : m9 L d ↦ (B₁.chart p : P2)) ''
      {p | depth L p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A₀, x ∈ aac f J.space → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A₁, x ∈ aac f J.space → x ∈ M.pieces k) :
    let K := (closure B₀.inner.inside ∪ closure B₁.inner.inside) ∪
      (J.space \ (B₀.outer.inside ∪ B₁.outer.inside))
    ∃ (j : K → P2) (U V : Set P2) (F : U ≃ₜ V),
      K ⊆ J.space ∧ Function.Injective j ∧ Continuous j ∧ range j = K ∧
      (∃ p : P2 → P2, fF p K ∧ ∀ x : K, p x = j x) ∧
      (∀ x, g (j x) = f x) ∧
      (∀ x, j x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space) ∧
      {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac g J.space = j '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      U ⊆ K ∧ V ⊆ J.space ∧
      IsOpen ((Subtype.val : J.space → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : J.space → P2) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K, (F x : P2) = j ⟨x, hx⟩) ∧
      (∀ x : U, g (F x) = f x) ∧
      (∀ x : K, (x : P2) ∈ aac f J.space → (x : P2) ∈ U) ∧
      aac g J.space ⊆ V := by
  dsimp only
  let K := (closure B₀.inner.inside ∪ closure B₁.inner.inside) ∪
    (J.space \ (B₀.outer.inside ∪ B₁.outer.inside))
  obtain ⟨j, hKS, hji, hjc, hrange, aas, cW, _, _, _, hcover, hrel, hnew, hPL⟩ :=
    abb5 J hJ B₀ B₁ h₀ h₁ hdis H hH f g
      aYq aWN hout af9
  have hK : IsCompact K := hPL.choose_spec.1.isCompact
  have hA₀ : IsClosed A₀ := B₀.bwT.symm.choose_spec.1.isCompact.isClosed
  have hA₁ : IsClosed A₁ := B₁.bwT.symm.choose_spec.1.isCompact.isClosed
  obtain ⟨_, _, aeG, _, _⟩ := M.q5p i k B₀ B₁ hd hd hdis
    cEL cEM ba4 a5v
  have kO (x : K) (hx : (x : P2) ∈ aac f J.space) : (x : P2) ∉ A₀ ∪ A₁ := by
    intro h
    exact disjoint_left.mp aeG
      (h.elim (fun h ↦ Or.inl (ba4 x h hx)) (fun h ↦ Or.inr (a5v x h hx))) x.property
  have kS (x : K) (hx : j x ∈ A₀ ∪ A₁) : (x : P2) ∈ A₀ ∪ A₁ := by
    have hfx : f x ∈ W := (aas x) ▸ hgA (mem_image_of_mem g hx)
    exact hpre.subset ⟨hKS x.property, hfx⟩
  have e2R : J.space ⊆ K ∪ (A₀ ∪ A₁) := by
    dsimp only [K]
    rw [← hrange]
    exact hcover.symm.subset
  obtain ⟨U, V, F, hUK, hVS, hU, hV, hF, eDf, an4, dr5⟩ :=
    iSI hKS hK (hA₀.union hA₁) (hA₀.union hA₁)
      j hji hjc (fun x ↦ hKS (hrange.subset (mem_range_self x))) aas
      e2R hcover.symm.subset kS kO hnew
  exact ⟨j, U, V, F, hKS, hji, hjc, hrange, hPL, aas, cW, hrel, hnew,
    hUK, hVS, hU, hV, hF, eDf, an4, dr5⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abb8
    {X : Type*} [Qb X]
    (J : SimplicialComplex ℝ P2) (_hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d : ℝ} (B : ∀ k, azb L d (A k))
    (ate : ∀ k, closure (B k).outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure (B 0).outer.inside) (closure (B 1).outer.inside))
    (H : closure (B 0).inner.inside ≃ₜ closure (B 1).inner.inside)
    (hHb : ∀ x : closure (B 0).inner.inside,
      (H x : P2) ∈ (B 1).inner.boundary ℝ ↔ (x : P2) ∈ (B 0).inner.boundary ℝ)
    (f g : P2 → X) (a : Fin 2 → P2 → X) (W R : Set X)
    (ha : ∀ k, Function.Injective (fun p : m9 L d ↦ a k p))
    (haW : ∀ k, a k '' m9 L d ⊆ W)
    (cpw : Disjoint (a 0 '' m9 L d) (a 1 '' m9 L d))
    (aYq : ∀ x : closure (B 0).inner.inside, g (H x) = f x)
    (aWN : ∀ x : closure (B 1).inner.inside, g (H.symm x) = f x)
    (hout : EqOn g f (J.space \ ((B 0).outer.inside ∪ (B 1).outer.inside)))
    (ad6 : ∀ k (p : m9 L d), g ((B k).chart p) = a k p)
    (aHl : J.space ∩ f ⁻¹' W = A 0 ∪ A 1)
    (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (hW : W ⊆ interior R) :
    (∀ z ∈ A 0 ∪ A 1, ∀ w ∈ J.space, g w = g z → w = z) ∧
      MapsTo g J.space R ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) := by
  have eDj (k : Fin 2) : closure (B k).inner.inside ⊆ interior J.space :=
    (B k).nested.trans (subset_closure.trans (ate k))
  have dha (k : Fin 2) := (eDj k).trans interior_subset
  obtain ⟨hcover, _, _, _, _, _, _, ht0, ht1, hto⟩ :=
    q5z (B 0) (B 1)
      ((ate 0).trans interior_subset) ((ate 1).trans interior_subset) hdis
  have iSW (x : closure (B 0).inner.inside) : g x = f (H x) := by
    simpa only [Homeomorph.symm_apply_apply] using aWN (H x)
  have iSX (x : closure (B 1).inner.inside) : g x = f (H.symm x) := by
    simpa only [Homeomorph.apply_symm_apply] using aYq (H.symm x)
  have azf (k : Fin 2) (x : A k) :
      ((B k).chart ((B k).chart.symm x) : P2) = x :=
    congrArg Subtype.val ((B k).chart.apply_symm_apply x)
  have hgW (k : Fin 2) (x : P2) (hx : x ∈ A k) : g x ∈ W := by
    change g (⟨x, hx⟩ : A k) ∈ W
    rw [← azf k ⟨x, hx⟩, ad6]
    exact haW k (mem_image_of_mem (a k) ((B k).chart.symm ⟨x, hx⟩).property)
  have hginj : InjOn g (A 0 ∪ A 1) := by
    intro x hx y hy heq
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, x ∈ A k := hx.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
    obtain ⟨l, hl⟩ : ∃ l : Fin 2, y ∈ A l := hy.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
    let p := (B k).chart.symm ⟨x, hk⟩
    let q := (B l).chart.symm ⟨y, hl⟩
    have hp : ((B k).chart p : P2) = x := azf k ⟨x, hk⟩
    have hq : ((B l).chart q : P2) = y := azf l ⟨y, hl⟩
    have he : a k p = a l q := by rw [← ad6, ← ad6, hp, hq]; exact heq
    by_cases hkl : k = l
    · subst l
      exact hp.symm.trans ((congrArg (fun v ↦ ((B k).chart v : P2)) (ha k he)).trans hq)
    · have hnot : Disjoint (a k '' m9 L d) (a l '' m9 L d) := by
        fin_cases k <;> fin_cases l
        · exact False.elim (hkl rfl)
        · exact cpw
        · exact cpw.symm
        · exact False.elim (hkl rfl)
      exact False.elim (disjoint_left.mp hnot ⟨p, p.property, rfl⟩ ⟨q, q.property, he.symm⟩)
  have af9 : ∀ z ∈ A 0 ∪ A 1, ∀ w ∈ J.space, g w = g z → w = z := by
    intro z hz w hw heq
    have hzW : g z ∈ W := hz.elim (hgW 0 z) (hgW 1 z)
    have hwW : g w ∈ W := heq.symm ▸ hzW
    apply hginj _ hz heq
    rcases hcover.symm.subset hw with ((hwI | hwA) | (hwI | hwA)) | hwO
    · rw [iSW ⟨w, hwI⟩] at hwW
      have hbd := ht1.subset ⟨aHl.subset ⟨dha 1 (H ⟨w, hwI⟩).property, hwW⟩,
        (H ⟨w, hwI⟩).property⟩
      exact Or.inl ((b3v (B 0)).2 ((hHb ⟨w, hwI⟩).mp hbd))
    · exact Or.inl hwA
    · rw [iSX ⟨w, hwI⟩] at hwW
      have hbd := ht0.subset ⟨aHl.subset ⟨dha 0 (H.symm ⟨w, hwI⟩).property, hwW⟩,
        (H.symm ⟨w, hwI⟩).property⟩
      have dYp := (hHb (H.symm ⟨w, hwI⟩)).mpr hbd
      rw [H.apply_symm_apply] at dYp
      exact Or.inr ((b3v (B 1)).2 dYp)
    · exact Or.inr hwA
    · rw [hout hwO] at hwW
      exact (hto.subset ⟨aHl.subset ⟨hwO.1, hwW⟩, hwO⟩).elim
        (fun h ↦ Or.inl ((b3v (B 0)).1 h))
        (fun h ↦ Or.inr ((b3v (B 1)).1 h))
  have hinc (k : Fin 2) : A k ⊆ interior J.space :=
    (B k).carrier.subset.trans (sdiff_subset.trans (ate k))
  refine ⟨af9, ?_, ?_⟩
  · intro x hx
    rcases hcover.symm.subset hx with ((hxI | hxA) | (hxI | hxA)) | xQ
    · rw [iSW ⟨x, hxI⟩]; exact hin (dha 1 (H ⟨x, hxI⟩).property)
    · exact interior_subset (hW (hgW 0 x hxA))
    · rw [iSX ⟨x, hxI⟩]; exact hin (dha 0 (H.symm ⟨x, hxI⟩).property)
    · exact interior_subset (hW (hgW 1 x hxA))
    · rw [hout xQ]; exact hin xQ.1
  · intro x hx
    rcases hcover.symm.subset hx with ((hxI | hxA) | (hxI | hxA)) | xQ
    · rw [iSW ⟨x, hxI⟩, cW _ (dha 1 (H ⟨x, hxI⟩).property)]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (eDj 1 (H ⟨x, hxI⟩).property) h)
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (eDj 0 hxI) h)
    · exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (hW (hgW 0 x hxA)) h)
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (hinc 0 hxA) h)
    · rw [iSX ⟨x, hxI⟩, cW _ (dha 0 (H.symm ⟨x, hxI⟩).property)]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (eDj 0 (H.symm ⟨x, hxI⟩).property) h)
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (eDj 1 hxI) h)
    · exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (hW (hgW 1 x hxA)) h)
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (hinc 1 hxA) h)
    · rw [hout xQ]; exact cW x xQ.1
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem q5i
    {X : Type*} (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (ate : closure B₀.outer.inside ⊆ interior J.space)
    (ake : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside) (hH : H.f8)
    (f g : P2 → X) (aas : ∀ x : closure B₁.inner.inside, g (H x) = f x)
    (hout : EqOn g f (J.space \ B₀.outer.inside))
    (af9 : ∀ z ∈ A₀, ∀ w ∈ J.space, g w = g z → w = z) :
    let K := closure B₁.inner.inside ∪ (J.space \ B₀.outer.inside)
    ∃ copy : K → P2,
      K ⊆ J.space ∧ Function.Injective copy ∧ Continuous copy ∧
      (∀ x, copy x ∈ J.space) ∧ (∀ x, g (copy x) = f x) ∧
      (∀ x, copy x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space) ∧
      (∀ x : closure B₁.inner.inside, copy ⟨x, Or.inl x.property⟩ = (H x : P2)) ∧
      (∀ x : {x : P2 // x ∈ J.space \ B₀.outer.inside},
        copy ⟨x, Or.inr x.property⟩ = x) ∧
      range copy ∪ A₀ = J.space ∧
      {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (copy v.1, copy v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac g J.space = copy '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      ∃ F : P2 → P2, fF F K ∧ ∀ x : K, F x = copy x := by
  classical
  dsimp only
  obtain ⟨_, _, _, O, _, _, _, _, _, _, _, _, hO, hOs,
    hcover, _, _, hIO, hQS, _⟩ := q5t J hJ B₀ B₁ ate ake
  have eDj : closure B₀.inner.inside ⊆ interior J.space :=
    B₀.nested.trans (subset_closure.trans ate)
  have hQI : closure B₁.inner.inside ⊆ B₀.inner.inside :=
    B₁.nested.trans (subset_closure.trans ake)
  have bCh : closure B₁.inner.inside ⊆ interior J.space :=
    hQI.trans (subset_closure.trans eDj)
  have hIO' : Disjoint (closure B₀.inner.inside) (J.space \ B₀.outer.inside) := by
    simpa only [hOs] using hIO
  have hQO : Disjoint (closure B₁.inner.inside) (J.space \ B₀.outer.inside) :=
    hIO'.mono_left (hQI.trans subset_closure)
  have cMw : IsClosed (J.space \ B₀.outer.inside) :=
    (J.adC hJ).isClosed.sdiff
      (B₀.outer.aP6 B₀.aN9 B₀.aOa)
  let jA : closure B₁.inner.inside → P2 := fun x ↦ H x
  let jB : {x : P2 // x ∈ J.space \ B₀.outer.inside} → P2 := Subtype.val
  let copy := bBt hQO jA jB
  have hrA : range jA = closure B₀.inner.inside := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (H y).property
    · intro hx
      exact ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩
  have hrB : range jB = J.space \ B₀.outer.inside := Subtype.range_val
  have hr : range copy = closure B₀.inner.inside ∪ (J.space \ B₀.outer.inside) := by
    rw [c5d, hrA, hrB]
  have hci : Function.Injective copy := dYP hQO
    (Subtype.val_injective.comp H.injective) Subtype.val_injective (by rwa [hrA, hrB])
  have hcc : Continuous copy := eCZ hQO isClosed_closure cMw
    (continuous_subtype_val.comp H.continuous) continuous_subtype_val
  have hcov : range copy ∪ A₀ = J.space := by
    rw [hr]
    simpa only [hOs, union_right_comm] using hcover
  have dI4 (x : {x : P2 // x ∈ closure B₁.inner.inside ∪
      (J.space \ B₀.outer.inside)}) :
      g (copy x) = f x := dYQ hQO aas (fun y ↦ hout y.property) x
  have fq (x : {x : P2 // x ∈ closure B₁.inner.inside ∪
      (J.space \ B₀.outer.inside)}) :
      copy x ∈ frontier J.space ↔ (x : P2) ∈ frontier J.space := by
    rcases x.property with hx | hx
    · rw [show copy x = jA ⟨x, hx⟩ from cja hQO jA jB x hx]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (eDj (H ⟨x, hx⟩).property) h)
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (bCh hx) h)
    · rw [show copy x = jB ⟨x, hx⟩ from cwS hQO jA jB x hx]
  refine ⟨copy, union_subset hQS sdiff_subset, hci, hcc,
    fun x ↦ hcov.subset (Or.inl (mem_range_self x)), dI4, fq,
    fun x ↦ cja hQO jA jB _ x.property,
    fun x ↦ cwS hQO jA jB _ x.property,
    hcov, eCR copy hci hcov dI4 af9,
    e2r copy hci hcov dI4 af9, ?_⟩
  obtain ⟨F, hF, aos⟩ := hH
  have hid : fF (id : P2 → P2) (J.space \ B₀.outer.inside) :=
    ⟨O, hO, hOs, O.wY (ContinuousAffineMap.id ℝ P2)⟩
  exact dY5 hQO jA jB
    ⟨F, hF, fun x ↦ (aos x).symm⟩ ⟨id, hid, fun _ ↦ rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-(1 / 2 : ℝ)))
local notation "Middle" => Set.prod Q (Icc (-(1 / 2 : ℝ)) 0)
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
variable {F X ι : Type*} [Qc F] [Qd ℝ F]
  [FiniteDimensional ℝ F] [Qb X] [T2Space X]
  (e : ι → Qa X F)
  {l r L d : ℝ} {A : Fin 2 → Set P2}
  (B : ∀ k, azb l r (A k)) (j : Fin 2)
structure cwZ (f : P2 → X) (τ : (P2 × ℝ) → X) where
  outer : Cyl ≃ₜ (aeD L (-d) \ (B j).outer.inside : Set P2)
  inner : Cyl ≃ₜ (closure (B j.rev).inner.inside \ interior (aeD L d) : Set P2)
  mT5 : outer.f8
  mT6 : inner.f8
  e2P : aeD L (-d) \ (B j).outer.inside ⊆ m9 L d
  e2Q : closure (B j.rev).inner.inside \ interior (aeD L d) ⊆
    m9 L d
  mT7 : ∀ x : Cyl, x.val.2 = -1 ↔ depth L (outer x : P2) = -d
  mT8 : ∀ x : Cyl, x.val.2 = 1 ↔ depth L (inner x : P2) = d
  q5C : ∀ x : (aeD L (-d) \ (B j).outer.inside : Set P2), depth L x < d
  q5D : ∀ x : (closure (B j.rev).inner.inside \ interior (aeD L d) : Set P2),
    -d < depth L x
  q5E : ∀ x : Cyl, (outer x : P2) ∈ A j ∪ A j.rev ↔ x.val.2 = 1
  q5F : ∀ x : Cyl, (inner x : P2) ∈ A j ∪ A j.rev ↔ x.val.2 = -1
  annulus : P2 → X
  map : (V2 × ℝ) → X
  a0e : (aeD L (-d) \ (B j).outer.inside : Set P2) ≃ₜ Left
  br0 : m9 l r ≃ₜ Middle
  a59 : (closure (B j.rev).inner.inside \ interior (aeD L d) : Set P2) ≃ₜ Right
  abck : Topology.IsEmbedding (fun x : m9 l r ↦ annulus x)
  abcl : e5 e annulus (m9 l r)
  kjo : annulus '' m9 l r ⊆ τ '' aeU l r
  dX5 : e5 e map Cyl
  iSY : a0e.f8
  br0_PL : br0.f8
  iSZ : a59.f8
  kjp : ∀ x, map (a0e x) = f x
  fuX : ∀ x, map (br0 x) = annulus x
  kjq : ∀ x, map (a59 x) = f x
  image : map '' Cyl =
    (f '' (aeD L (-d) \ (B j).outer.inside) ∪ annulus '' m9 l r) ∪
      f '' (closure (B j.rev).inner.inside \ interior (aeD L d))
  kjr : ∀ x, (a0e x).val.2 = ((outer.symm x).val.2 - 3) / 4
  br0_lower : ∀ x, (br0 x).val.2 = -(1 / 2 : ℝ) ↔ depth l x = -r
  br0_upper : ∀ x, (br0 x).val.2 = 0 ↔ depth l x = r
  kjs : ∀ x, (a59 x).val.2 = ((inner.symm x).val.2 + 1) / 2
  q5G : ∀ z ∈ Middle, ∀ w ∈ Cyl, map w = map z → w = z
theorem q5H
    (lV : ∀ i k, (e i).symm.trans (e k) ∈ jz F)
    (hr : 0 < r) (oT : 4 * r < l) {b : ℝ} (hb : 0 < b) (hbr : b < r)
    (hd : 0 < d) (abcp : 2 * d < L)
    (hA : ∀ k, A k ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aZe : aeD L d ⊆ (B j.rev).outer.inside)
    (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (f : P2 → X) (hf : e5 e f (m9 L d))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU l r))
    (abD : ∀ z ∈ aeU l r, ∀ w ∈ aeU l r,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qf (4 * l)) = (w.2 : Qf (4 * l)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * l)) (u : Icc (-r) r),
      f ((B k).chart ⟨aen l (by linarith) ((s : Qf (4 * l)), u),
        ax1 hr oT _ u⟩) = τ (a05 k u, s))
    (hpre : ∀ x ∈ m9 L d,
      f x ∈ τ '' aeU l r ↔ x ∈ A j ∪ A j.rev) :
    Nonempty (cwZ (L := L) (d := d) e B j f τ) := by
  obtain ⟨outer, inner, o9, hinner, hOU, hIU, abcq, iIf, hOA, hAO, hAI, hIA,
    q5I, q5J, abcr, abcs⟩ := abbb
      (B j) (B j.rev) (hA j) (hA j.rev) aZe aF5 hd abcp
  obtain ⟨a, g, a0e, br0, a59, q, b3x, ha, gUS, hg, fvE, abct, kje,
    _, gUN, cVZ, gUO, _, _, himage, eAI, llg, gJV, cV4⟩ :=
    abcu e lV hr oT hb hbr
      A (fun k ↦ (B k).chart) (fun k ↦ (B k).bwT) j outer inner o9 hinner hOU hIU
      hOA hAO hAI hIA f hf τ hτ abD hvalue
  have hainj : InjOn a (m9 l r) := by
    intro x hx y hy hxy
    exact congrArg (fun z : m9 l r ↦ (z : P2))
      (b3x.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hleft : Left = Set.prod Q (Icc (-1 : ℝ) (-1 / 2)) := by
    congr 2
    ring
  have agG : Middle = Set.prod Q (Icc (-1 / 2 : ℝ) 0) := by
    congr 2
    ring
  let abcv := a0e.trans (Homeomorph.setCongr hleft)
  let abcw := br0.trans (Homeomorph.setCongr agG)
  have hs := abcx outer inner
    abcv abcw a59 hOU hIU hpre q5I q5J eAI cV4 hainj
      gUN cVZ gUO gUS
  have af9 : ∀ z ∈ Middle, ∀ w ∈ Cyl, g w = g z → w = z := by
    simpa only [← agG] using hs
  exact ⟨{
    outer := outer, inner := inner, mT5 := o9, mT6 := hinner
    e2P := hOU, e2Q := hIU, mT7 := abcq, mT8 := iIf
    q5C := abcr, q5D := abcs
    q5E := q5I, q5F := q5J
    annulus := a, map := g, a0e := a0e, br0 := br0, a59 := a59
    abck := b3x, abcl := ha, kjo := gUS, dX5 := hg
    iSY := fvE, br0_PL := abct, iSZ := kje
    kjp := gUN, fuX := cVZ, kjq := gUO, image := himage
    kjr := eAI, br0_lower := llg, br0_upper := gJV
    kjs := cV4, q5G := af9 }⟩
namespace cwZ
variable {e B j} {f : P2 → X} {τ : (P2 × ℝ) → X}
omit [FiniteDimensional ℝ F] [T2Space X] in
theorem gTH (D : cwZ (L := L) (d := d) e B j f τ)
    (Z : Set X)
    (hf : ∀ x ∈ m9 L d, f x ∈ Z ↔ depth L x = -d ∨ depth L x = d)
    (hτZ : Disjoint (τ '' aeU l r) Z) :
    ∀ x : Cyl, D.map x ∈ Z ↔ x.val.2 = -1 ∨ x.val.2 = 1 := by
  obtain ⟨hO, hI⟩ := abcy f Z hf D.e2P D.e2Q
    D.q5C D.q5D D.outer D.inner D.mT7 D.mT8
  exact abcz D.outer D.inner D.a0e D.br0 D.a59
    f D.annulus D.map D.kjp D.fuX D.kjq D.kjr D.kjs hO
      (fun x hx ↦ disjoint_left.mp hτZ (D.kjo ⟨x, x.property, rfl⟩) hx) hI
end cwZ
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-1 / 2))
local notation "Middle" => Set.prod Q (Icc (-1 / 2 : ℝ) 0)
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
theorem abbC
    {X : Type*} {f : P2 → X} {g : (V2 × ℝ) → X}
    {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (ba4 : ∀ p : m9 l₀ r₀,
      (B₀.chart p : P2) ∈ aac f (m9 L d) → depth l₀ p = 0)
    (a5v : ∀ p : m9 l₁ r₁,
      (B₁.chart p : P2) ∈ aac f (m9 L d) → depth l₁ p = 0)
    (outer : Cyl ≃ₜ (aeD L (-d) \ B₀.outer.inside : Set P2))
    (inner : Cyl ≃ₜ (closure B₁.inner.inside \ interior (aeD L d) : Set P2))
    (a0e : (aeD L (-d) \ B₀.outer.inside : Set P2) ≃ₜ Left)
    (a59 : (closure B₁.inner.inside \ interior (aeD L d) : Set P2) ≃ₜ Right)
    (fvE : a0e.f8) (kje : a59.f8)
    (hOU : aeD L (-d) \ B₀.outer.inside ⊆ m9 L d)
    (hIU : closure B₁.inner.inside \ interior (aeD L d) ⊆ m9 L d)
    (o9 : ∀ x : Cyl, (outer x : P2) ∈ A₀ ∪ A₁ ↔ x.val.2 = 1)
    (hinner : ∀ x : Cyl, (inner x : P2) ∈ A₀ ∪ A₁ ↔ x.val.2 = -1)
    (eAI : ∀ x, (a0e x).val.2 = ((outer.symm x).val.2 - 3) / 4)
    (cV4 : ∀ x, (a59 x).val.2 = ((inner.symm x).val.2 + 1) / 2)
    (gUN : ∀ x, g (a0e x) = f x) (gUO : ∀ x, g (a59 x) = f x)
    (af9 : ∀ z ∈ Middle, ∀ w ∈ Cyl, g w = g z → w = z) :
    let K := (aeD L (-d) \ B₀.outer.inside) ∪
      (closure B₁.inner.inside \ interior (aeD L d))
    ∃ (j : K → V2 × ℝ) (U : Set P2) (V : Set (V2 × ℝ)) (H : U ≃ₜ V),
      Function.Injective j ∧ Continuous j ∧
      (∃ J : P2 → V2 × ℝ, fF J K ∧ ∀ x : K, J x = j x) ∧
      (∀ x, g (j x) = f x) ∧
      (∀ x : (aeD L (-d) \ B₀.outer.inside : Set P2),
        j ⟨x, Or.inl x.property⟩ = (a0e x : V2 × ℝ)) ∧
      (∀ x : (closure B₁.inner.inside \ interior (aeD L d) : Set P2),
        j ⟨x, Or.inr x.property⟩ = (a59 x : V2 × ℝ)) ∧
      range j = Left ∪ Right ∧ (∀ x, j x ∈ Cyl) ∧
      {v : (V2 × ℝ) × (V2 × ℝ) |
        v.1 ∈ Cyl ∧ v.2 ∈ Cyl ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac g Cyl =
        j '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      U ⊆ K ∧ V ⊆ Cyl ∧
      IsOpen ((Subtype.val : m9 L d → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : Cyl → V2 × ℝ) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K, (H x : V2 × ℝ) = j ⟨x, hx⟩) ∧
      (∀ x : U, g (H x) = f x) ∧
      (∀ x : K, (x : P2) ∈ aac f (m9 L d) → (x : P2) ∈ U) ∧
      aac g Cyl ⊆ V := by
  dsimp only
  let O := aeD L (-d) \ B₀.outer.inside
  let I := closure B₁.inner.inside \ interior (aeD L d)
  let K := O ∪ I
  let B := closure B₀.outer.inside \ B₁.inner.inside
  have hdis : Disjoint O I := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hx.2 (B₀.nested (subset_closure (aF5 (subset_closure (B₁.nested hy.1)))))
  obtain ⟨j, hji, hjc, bJ1, hjO, hjI, dui, eDg, eDh, iSK, q5r⟩ :=
    abbD hdis a0e a59 fvE kje
      gUN gUO af9
  have hcompact : IsCompact K := fvE.choose_spec.1.isCompact.union
    kje.choose_spec.1.isCompact
  obtain ⟨hB, hcover, kO⟩ := abby B₀ B₁ hr₀ hr₁ ba4 a5v
  have hAB : A₀ ∪ A₁ ⊆ B := by
    intro x hx
    rcases hx with hx | hx
    · refine ⟨(B₀.carrier.subset hx).1, ?_⟩
      intro hh
      exact (B₀.carrier.subset hx).2
        (aF5 (subset_closure (B₁.nested (subset_closure hh))))
    · exact ⟨subset_closure (B₀.nested (subset_closure (aF5 (B₁.carrier.subset hx).1))),
        (B₁.carrier.subset hx).2⟩
  have kS : ∀ x : K, j x ∈ Middle → (x : P2) ∈ B := by
    intro x hx
    rcases x.property with ho | hi
    · have hcopy : j x = (a0e ⟨x, ho⟩ : V2 × ℝ) := hjO ⟨x, ho⟩
      rw [hcopy] at hx
      have ju := eAI ⟨x, ho⟩
      have hbound := (a0e ⟨x, ho⟩).property.2.2
      have heq : (outer.symm ⟨x, ho⟩).val.2 = 1 := by linarith [hx.2.1]
      have hh := (o9 (outer.symm ⟨x, ho⟩)).mpr heq
      apply hAB
      simpa only [Homeomorph.apply_symm_apply] using hh
    · have hcopy : j x = (a59 ⟨x, hi⟩ : V2 × ℝ) := hjI ⟨x, hi⟩
      rw [hcopy] at hx
      have ju := cV4 ⟨x, hi⟩
      have hbound := (a59 ⟨x, hi⟩).property.2.1
      have heq : (inner.symm ⟨x, hi⟩).val.2 = -1 := by linarith [hx.2.2]
      have hh := (hinner (inner.symm ⟨x, hi⟩)).mpr heq
      apply hAB
      simpa only [Homeomorph.apply_symm_apply] using hh
  have dgM : Cyl ⊆ range j ∪ Middle := by
    rw [dui]
    intro z hz
    by_cases hlo : z.2 ≤ -1 / 2
    · exact Or.inl (Or.inl ⟨hz.1, hz.2.1, hlo⟩)
    · by_cases hhi : 0 ≤ z.2
      · exact Or.inl (Or.inr ⟨hz.1, hhi, hz.2.2⟩)
      · exact Or.inr ⟨hz.1, (lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
  obtain ⟨U, V, H, hUK, hVT, hU, hV, hHj, bNs, an4, hnew⟩ :=
    iSI (union_subset hOU hIU) hcompact hB
      (isClosed_sphere.prod isClosed_Icc) j hji hjc eDg eDh hcover dgM
      kS (fun x hx hb ↦ disjoint_left.mp kO ⟨x.property, hx⟩ hb) q5r
  exact ⟨j, U, V, H, hji, hjc, bJ1, eDh, hjO, hjI, dui, eDg, iSK, q5r,
    hUK, hVT, hU, hV, hHj, bNs, an4, hnew⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abbv
    {A₀ A₁ U S : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hU : IsPreconnected U) (hUS : U ⊆ S)
    (cAU : Disjoint U A₀) (bPu : Disjoint U A₁) :
    U ⊆ closure B₁.inner.inside ∪ (S \ B₀.outer.inside) ∨
      Disjoint U (closure B₁.inner.inside ∪ (S \ B₀.outer.inside)) := by
  rcases fvB B₁ hU bPu with hi | ho₁
  · exact Or.inl (fun x hx ↦ Or.inl (subset_closure (hi hx)))
  rcases fvB B₀ hU cAU with hi₀ | ho₀
  · apply Or.inr
    apply disjoint_left.mpr
    rintro x hx (hi | ho)
    · exact ho₁ hx (subset_closure (B₁.nested hi))
    · exact ho.2 (B₀.nested (subset_closure (hi₀ hx)))
  · exact Or.inl (fun x hx ↦ Or.inr ⟨hUS hx, fun h ↦ ho₀ hx (subset_closure h)⟩)
theorem asJ.abbw
    {X : Type*} {f : P2 → X} {S A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (M : asJ f S) (i k : M.Index)
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (cEL : (fun p : m9 l₀ r₀ ↦ (B₀.chart p : P2)) ''
      {p | depth l₀ p = 0} = M.pieces i)
    (cEM : (fun p : m9 l₁ r₁ ↦ (B₁.chart p : P2)) ''
      {p | depth l₁ p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A₀, x ∈ aac f S → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A₁, x ∈ aac f S → x ∈ M.pieces k) :
    let K := closure B₁.inner.inside ∪ (S \ B₀.outer.inside)
    (∀ a, M.pieces a ⊆ K ∨ Disjoint (M.pieces a) K) ∧
      Disjoint (M.pieces i ∪ M.pieces k) K ∧
      ¬ M.pieces i ⊆ K ∧ ¬ M.pieces k ⊆ K := by
  dsimp only
  let K := closure B₁.inner.inside ∪ (S \ B₀.outer.inside)
  have hs₀ : M.pieces i ⊆ B₀.outer.inside \ closure B₀.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEL.symm.subset hx
    exact gUJ B₀ hr₀ p hp
  have hs₁ : M.pieces k ⊆ B₁.outer.inside \ closure B₁.inner.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := cEM.symm.subset hx
    exact gUJ B₁ hr₁ p hp
  have hi : Disjoint (M.pieces i) K := by
    apply disjoint_left.mpr
    rintro x hx (hi | ho)
    · exact (hs₀ hx).2 (subset_closure (aF5 (subset_closure (B₁.nested hi))))
    · exact ho.2 (hs₀ hx).1
  have hk : Disjoint (M.pieces k) K := by
    apply disjoint_left.mpr
    rintro x hx (hi | ho)
    · exact (hs₁ hx).2 hi
    · exact ho.2 (B₀.nested (subset_closure (aF5 (subset_closure (hs₁ hx).1))))
  refine ⟨?_, hi.union_left hk, ?_, ?_⟩
  · intro a
    by_cases hai : a = i
    · subst a
      exact Or.inr hi
    by_cases hak : a = k
    · subst a
      exact Or.inr hk
    exact abbv B₀ B₁
      (M.cwY a).isPreconnected (M.e2O a)
      (M.gUK i a hai ba4) (M.gUK k a hak a5v)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY i).nonempty
    exact disjoint_left.mp hi hx (hh hx)
  · intro hh
    obtain ⟨x, hx⟩ := (M.cwY k).nonempty
    exact disjoint_left.mp hk hx (hh hx)
theorem abbs
    {A₀ A₁ S G : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (ba4 : ∀ p : m9 l₀ r₀, (B₀.chart p : P2) ∈ G → depth l₀ p = 0)
    (a5v : ∀ p : m9 l₁ r₁, (B₁.chart p : P2) ∈ G → depth l₁ p = 0) :
    let K := closure B₁.inner.inside ∪ (S \ B₀.outer.inside)
    let B := closure B₀.outer.inside \ B₁.inner.inside
    IsClosed B ∧ S ⊆ K ∪ B ∧ Disjoint (K ∩ G) B := by
  dsimp only
  have dI1 := kjd B₀ hr₀ ba4
  have dI2 := kjd B₁ hr₁ a5v
  have ho : B₀.outer.boundary ℝ = closure B₀.outer.inside \ B₀.outer.inside := by
    rw [← B₀.outer.aDc B₀.aN9 B₀.aOa, frontier,
      (B₀.outer.aP6 B₀.aN9 B₀.aOa).interior_eq]
  have hi : B₁.inner.boundary ℝ = closure B₁.inner.inside \ B₁.inner.inside := by
    rw [← B₁.inner.aDc B₁.aGu B₁.aGv, frontier,
      (B₁.inner.aP6 B₁.aGu B₁.aGv).interior_eq]
  refine ⟨isClosed_closure.sdiff
    (B₁.inner.aP6 B₁.aGu B₁.aGv), ?_, ?_⟩
  · intro x hx
    by_cases hxo : x ∈ B₀.outer.inside
    · by_cases hxi : x ∈ B₁.inner.inside
      · exact Or.inl (Or.inl (subset_closure hxi))
      · exact Or.inr ⟨subset_closure hxo, hxi⟩
    · exact Or.inl (Or.inr ⟨hx, hxo⟩)
  · apply disjoint_left.mpr
    rintro x ⟨(hx | hx), hg⟩ hb
    · exact disjoint_left.mp dI2 hg (Or.inr (hi.symm.subset ⟨hx, hb.2⟩))
    · exact disjoint_left.mp dI1 hg (Or.inl (ho.symm.subset ⟨hb.1, hx.2⟩))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mU4
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : D.axis.vertices → E) (C : ∀ v, arZ e f S R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.jZ v).n9 (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.jZ v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.jZ v).ayT
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ (J : ax3 (D.sample → ℝ × V3)),
          J.disk = (D.complex.m6 s).space ∧
          J.rim = ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
          J.center = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ (swap : Bool) (eta : Fin 2 → Bool),
              (∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
                (C v).chart (D.inverse z) (aGw swap j).castSucc = 0)) ∧
              ∀ j b z, z ∈ J.disk →
                (ax3.side b (J.coordinate j z) ↔
                  ax3.side (if eta j then b else !b)
                    ((C v).chart (D.inverse z) (aGw swap j).castSucc)) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  choose x y C hC n8 mJ aer using
    fun v : D.axis.vertices => D.f9m v v.property
  refine ⟨x, y, C, hC, n8, mJ, aer, ?_⟩
  intro s hs hcard
  obtain ⟨p, hp⟩ := D.axis.nonempty_of_mem_faces hs
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, lW, jU, hcenter, aEF⟩ :=
    D.iTk lP s hs hcard p hp
  have e24 (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  refine ⟨J, hJ, lW, hcenter, e24, ?_⟩
  intro v hv
  obtain ⟨swap, eta, hzero, _, kH⟩ := D.iTl lP s hs hcard
    p v hp hv C0 (C v) hC0 (hC v) (n8 v) (mJ v) (aer v) J hJ jU e24
  exact ⟨swap, eta, hzero, kH⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X] {S : Set E}
  {e : ι → Qa X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
theorem anD.mVe
    (D : anD (e := e) (R := R) old i) (hself : old.mate i = i)
    {w : E} (hw : w ∈ S) (lP : f w ∈ D.core) :
    D.graph (f w) ∈ D.axis.space ↔ w ∈ old.pieces i := by
  have aar : D.graph (f w) ∈ D.axis.space ↔ f w ∈ f '' old.pieces i := by
    rw [D.cw2]
    constructor
    · rintro ⟨v, hv, r7⟩
      exact ⟨v, hv, (D.bgq (f w) lP (f v) r7.symm).symm⟩
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, congrArg D.graph hfv⟩
  rw [aar, old.cES i w hw, hself, union_self]
theorem anD.iTv
    (D : anD (e := e) (R := R) old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (phi : Fin 2 → P2 → E)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z)) :
    ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z ∈ old.pieces i ↔ z.1 = 0) := by
  intro j z hz
  have h := jw j z hz
  have lP : f (phi j z) ∈ D.core := h.2.1.symm ▸ (D.inverse _).property
  rw [← D.mVe hself h.1 lP, h.2.2,
    mJ _ (aXB j hz)]
  fin_cases j <;> simp [aVY]
theorem anD.mVf
    (D : anD (e := e) (R := R) old i) (hself : old.mate i = i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc a b = D.axis.space)
    (phi : Fin 2 → P2 → E)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z))
    (oL : S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) :
    (⋃ j, (fun s => phi j (0, s)) '' Icc a b) = old.pieces i := by
  have aeG := D.iTv hself sigma mJ phi jw
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext w
  constructor
  · intro hw
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hw
    exact (aeG j (0, s) ⟨hzero, hs⟩).mpr rfl
  · intro hw
    have hwD : w ∈ S := (old.aDw i hw).1
    have r7 : D.graph (f w) ∈ D.axis.space :=
      D.cw2.symm.subset ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hsig⟩ := cpJ.symm.subset r7
    change sigma ((0, 0), s) = D.graph (f w) at hsig
    have hsK : sigma ((0, 0), s) ∈ D.complex.space :=
      SimplicialComplex.zV D.aKw (hsig.symm ▸ r7)
    have hvalue : (D.inverse (sigma ((0, 0), s)) : X) = f w :=
      D.bgq _ (D.inverse _).property _ ((D.aTX _ hsK).trans hsig)
    have iTt : w ∈ S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) := by
      refine ⟨hwD, ((0, 0), s), ⟨?_, hs⟩, hvalue⟩
      rw [bQK]
      norm_num
    obtain ⟨j, z, hz, hzw⟩ := mem_iUnion.mp (oL.subset iTt)
    have hz0 : z.1 = 0 := (aeG j z hz).mp (hzw.symm ▸ hw)
    refine mem_iUnion.mpr ⟨j, z.2, hz.2, ?_⟩
    have zF : (0, z.2) = z := Prod.ext hz0.symm rfl
    exact (congrArg (phi j) zF).trans hzw
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem kjH
    {E F : Type*} (sigma : P2 × ℝ → E) {a b : ℝ}
    (closing : anl)
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (phi : Fin 2 → P2 → F) (graph : F → E)
    (r7 : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      graph (phi j z) = sigma (avw j z))
    (hsep : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → phi j z ≠ phi j.rev z)
    (lZ : ∀ j u, u ∈ Icc (-1 : ℝ) 1 →
      phi j (u, a) = phi (closing.index j) ((if closing.sign j.rev then u else -u), b)) :
    ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔
        (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = closing.index j ∧
          w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = closing.index k ∧
          z.1 = (if closing.sign k.rev then w.1 else -w.1))) := by
  have hindex (j k : Fin 2) (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
      (heq : phi j z = phi k z) : j = k := by
    by_contra hne
    have hk : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all [Fin.rev]
    exact hsep j z hz (hk ▸ heq)
  have cfU (j k : Fin 2) (z w : P2)
      (hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) (hza : z.2 = a) (hwb : w.2 = b)
      (hc : closing.linear (avw j z).1 = (avw k w).1)
      (heq : phi j z = phi k w) :
      k = closing.index j ∧ w.1 = (if closing.sign j.rev then z.1 else -z.1) := by
    have aae : closing.linear (avw j (z.1, 0)).1 =
        (avw k (w.1, 0)).1 := by
      simpa only [aVY] using hc
    rcases (kjI closing j k z.1 w.1).mp aae with h | h
    · exact h
    · have eh5 : z = (0, a) := Prod.ext h.1 hza
      have dJi : w = (0, b) := Prod.ext h.2 hwb
      rw [eh5, dJi] at heq
      have hc0 : phi j (0, a) = phi (closing.index j) (0, b) := by
        simpa using lZ j 0 (by norm_num)
      have hind := hindex (closing.index j) k (0, b) (dJi ▸ hw) (hc0.symm.trans heq)
      exact ⟨hind.symm, by rw [h.1, h.2]; simp⟩
  intro j k z hz w hw
  constructor
  · intro heq
    have heq' := (r7 j z hz).symm.trans ((congrArg graph heq).trans (r7 k w hw))
    rcases (abD ⟨_, aXB j hz⟩
      ⟨_, aXB k hw⟩).mp heq' with h | h | h
    · have hv := congrArg Subtype.val h
      have htime : z.2 = w.2 := by simpa only [aVY] using congrArg Prod.snd hv
      have aae : anl.refl.linear (avw j (z.1, 0)).1 =
          (avw k (w.1, 0)).1 := by
        simpa [anl.ddV, anl.refl,
          aVY] using congrArg Prod.fst hv
      have hh := (kjI anl.refl j k z.1 w.1).mp aae
      simp only [anl.refl, anl.index, aGw,
        Bool.false_eq_true, if_false, if_true] at hh
      rcases hh with ⟨hkj, jU⟩ | ⟨hz0, hw0⟩
      · exact Or.inl ⟨hkj.symm, Prod.ext jU.symm htime⟩
      · have hzw : z = w := Prod.ext (hz0.trans hw0.symm) htime
        exact Or.inl ⟨hindex j k z hz (hzw.symm ▸ heq), hzw⟩
    · have hza : z.2 = a := by simpa only [aVY] using h.1
      have hwb : w.2 = b := by simpa only [aVY] using h.2.1
      exact Or.inr (Or.inl ⟨hza, hwb, cfU j k z w hw hza hwb h.2.2 heq⟩)
    · have hwa : w.2 = a := by simpa only [aVY] using h.1
      have hzb : z.2 = b := by simpa only [aVY] using h.2.1
      exact Or.inr (Or.inr ⟨hwa, hzb, cfU k j w z hz hwa hzb h.2.2 heq.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hza, hwb, rfl, jU⟩ | ⟨hwa, hzb, rfl, jU⟩)
    · rfl
    · have eh5 : z = (z.1, a) := Prod.ext rfl hza
      have dJi : w = ((if closing.sign j.rev then z.1 else -z.1), b) := Prod.ext jU hwb
      rw [eh5, dJi]
      exact lZ j z.1 hz.1
    · have dJi : w = (w.1, a) := Prod.ext rfl hwa
      have eh5 : z = ((if closing.sign k.rev then w.1 else -w.1), b) := Prod.ext jU hzb
      rw [eh5, dJi]
      exact (lZ k w.1 hw.1).symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X] {S : Set E}
  {e : ι → Qa X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
theorem anD.q6m
    (D : anD (e := e) (R := R) old i)
    {w : E} (hw : w ∈ S) (lP : f w ∈ D.core) :
    D.graph (f w) ∈ D.axis.space ↔ w ∈ old.pieces i ∪ old.pieces (old.mate i) := by
  have aar : D.graph (f w) ∈ D.axis.space ↔ f w ∈ f '' old.pieces i := by
    rw [D.cw2]
    constructor
    · rintro ⟨v, hv, r7⟩
      exact ⟨v, hv, (D.bgq (f w) lP (f v) r7.symm).symm⟩
    · rintro ⟨v, hv, hfv⟩
      exact ⟨v, hv, congrArg D.graph hfv⟩
  rw [aar, old.cES i w hw]
theorem anD.q6n
    (D : anD (e := e) (R := R) old i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (phi : Fin 2 → P2 → E)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z)) :
    ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z ∈ old.pieces i ∪ old.pieces (old.mate i) ↔ z.1 = 0) := by
  intro j z hz
  have h := jw j z hz
  have lP : f (phi j z) ∈ D.core := h.2.1.symm ▸ (D.inverse _).property
  rw [← D.q6m h.1 lP, h.2.2,
    mJ _ (aXB j hz)]
  fin_cases j <;> simp [aVY]
theorem anD.abda
    (D : anD (e := e) (R := R) old i)
    {a b : ℝ} (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (mJ : ∀ z ∈ oN ×ˢ Icc a b,
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc a b = D.axis.space)
    (phi : Fin 2 → P2 → E)
    (jw : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      phi j z ∈ S ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z))
    (oL : S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) =
      ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) :
    (⋃ j, (fun s => phi j (0, s)) '' Icc a b) = old.pieces i ∪ old.pieces (old.mate i) := by
  have aeG := D.q6n sigma mJ phi jw
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext w
  constructor
  · intro hw
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hw
    exact (aeG j (0, s) ⟨hzero, hs⟩).mpr rfl
  · intro hw
    have hwD : w ∈ S := hw.elim (fun h ↦ old.e2O i h)
      (fun h ↦ old.e2O (old.mate i) h)
    have mVa : f w ∈ f '' old.pieces i :=
      (old.cES i w hwD).mpr hw
    have lP : f w ∈ D.core := interior_subset (D.bEi mVa)
    have r7 : D.graph (f w) ∈ D.axis.space :=
      (D.q6m hwD lP).mpr hw
    obtain ⟨s, hs, hsig⟩ := cpJ.symm.subset r7
    change sigma ((0, 0), s) = D.graph (f w) at hsig
    have hsK : sigma ((0, 0), s) ∈ D.complex.space :=
      SimplicialComplex.zV D.aKw (hsig.symm ▸ r7)
    have hvalue : (D.inverse (sigma ((0, 0), s)) : X) = f w :=
      D.bgq _ (D.inverse _).property _ ((D.aTX _ hsK).trans hsig)
    have iTt : w ∈ S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc a b)) := by
      refine ⟨hwD, ((0, 0), s), ⟨?_, hs⟩, hvalue⟩
      rw [bQK]
      norm_num
    obtain ⟨j, z, hz, hzw⟩ := mem_iUnion.mp (oL.subset iTt)
    have hz0 : z.1 = 0 := (aeG j z hz).mp (hzw.symm ▸ hw)
    refine mem_iUnion.mpr ⟨j, z.2, hz.2, ?_⟩
    have zF : (0, z.2) = z := Prod.ext hz0.symm rfl
    exact (congrArg (phi j) zF).trans hzw
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
open Classical in
set_option maxHeartbeats 1200000 in
theorem bnC.aba4
    (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ C₀ : P.model.boundary.lJ.pZ.ConnectedComponent,
      let A := P.model.boundary.abX C₀
      letI : Fintype A.faces :=
        (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
          P.model.boundary_le)).fintype
      let N := A.ai9 P.mark
      let C := A.aaB.auK N
      A.aiu = 0 ∧ (∀ b, P.aia b ≤ A) ∧
      C.faces.Finite ∧
      (∀ s ∈ C.faces, ∃ t ∈ C.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ C.vertices, IsConnected (C.link v).space) ∧
      IsPreconnected (C.space ∪ ⋃ b,
        (P.model.boundary.ai9 (P.aia b)).space) ∧
      ∃ (c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space)
        (B : Bool × Bool → SimplicialComplex ℝ (P.model.sample → ℝ × V3))
        (gamma : ∀ i, Q2 ≃ₜ (B i).space),
        (∀ b, (c b).f8) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔
          depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8) ∧
        (∀ i, B i ≤ C) ∧ (∀ i, (gamma i).f8) ∧
        Pairwise (fun i j ↦ Disjoint (B i).space (B j).space) ∧
        (∀ s, s ∈ (N ⊓ C).faces ↔ ∃ i, s ∈ (B i).faces) ∧
        (∀ s ∈ C.faces, s.card = 2 →
          {t | t ∈ C.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
            if ∃ i, s ∈ (B i).faces then 1 else 2) ∧
        (∀ i, (B i).space ⊆
          (P.model.boundary.ai9 (P.aia i.1)).space) ∧
        ∀ i x, (c i.1 x : P.model.sample → ℝ × V3) ∈ (B i).space ↔
          depth 1 x = if i.2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ) := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, hzero, lW, hC, hpure, abz, k9, hconn, c, hc, lP, j8⟩ :=
    P.aba3
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have fq : (N ⊓ C).space =
      ((P.model.boundary.ai9 (P.aia false)).space ∪
        (P.model.boundary.ai9 (P.aia true)).space) ∩ C.space := by
    rw [A.q48 P.mark]
    change N.space ∩ C.space = _
    rw [hN, (P.model.boundary.ai9 P.mark).ki8
      _ _ P.iSD]
  have hfinite : (N ⊓ C).faces.Finite := hC.subset (fun _ hs ↦ hs.2)
  obtain ⟨B, gamma, hBK, kN, hdis, q7, hBN, oW⟩ :=
    Annuli.q49 (N ⊓ C) hfinite
      (fun b ↦ (P.model.boundary.ai9 (P.aia b)).space) C.space
      P.gUH fq c hc j8
  refine ⟨C₀, hzero, lW, hC, hpure, abz, hconn, c, B, gamma,
    hc, lP, j8, ?_, kN, hdis, q7, ?_, hBN, oW⟩
  · intro i s hs
    exact (hBK i hs).2
  · intro s hs hsc
    have hm : s ∈ N.faces ↔ ∃ i, s ∈ (B i).faces := by
      rw [← q7]
      exact ⟨fun h ↦ ⟨h, hs⟩, fun h ↦ h.1⟩
    rw [k9 s hs hsc, hm]
    split_ifs <;> rfl
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
open Classical in
theorem bnC.aba2
    (P : bnC L retained d)
    (C₀ : P.model.boundary.lJ.pZ.ConnectedComponent)
    (lW : ∀ b, P.aia b ≤ P.model.boundary.abX C₀) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    let A := P.model.boundary.abX C₀
    letI : Fintype A.faces :=
      (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
        P.model.boundary_le)).fintype
    let N := A.ai9 P.mark
    let C := A.aaB.auK N
    ∀ (c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space)
      (_ : ∀ b, (c b).f8)
      (B : Bool × Bool → SimplicialComplex ℝ (P.model.sample → ℝ × V3))
      (gamma : ∀ i, sphere (0 : V2) 1 ≃ₜ (B i).space)
      (_ : ∀ i, (gamma i).f8)
      (_ : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
      (_ : ∀ s, s ∈ (N ⊓ C).faces ↔ ∃ i, s ∈ (B i).faces),
      C.aiu = A.aiu := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  dsimp only
  intro c hc B gamma kN avM q7
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have hunion : N.faces = ⋃ b : Bool,
      (P.model.boundary.ai9 (P.aia b)).faces := by
    rw [hN, P.iSD]
    ext s
    simp only [mem_union, mem_iUnion, Bool.exists_bool]
  obtain ⟨hpure, _, _⟩ := P.iSC
  have hdim : ∀ s ∈ A.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, htc⟩ := hpure s hs.1
    exact (Finset.card_le_card hst).trans_eq htc
  have hB : (N ⊓ A.aaB.auK N).faces =
      ⋃ i, (B i).faces := by
    ext s
    rw [q7]
    exact mem_iUnion.symm
  exact Annuli.q45 A hdim N
    (A.bJ4 P.mark)
    (fun b ↦ P.model.boundary.ai9 (P.aia b)) hunion
    P.gUH c hc B hB avM gamma kN
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.q9U
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ g : V2 → X, e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  obtain ⟨D, _, _, _, lP, _⟩ := old.abiN
    hf he hin cW i hi P hP hPi hPs hQ
  obtain ⟨G⟩ := D.abkm lP cW P hP hPi hPs
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  rcases G.abkn with hn | hn | hdis
  · exact G.q9W (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin cW 0 hn
  · exact G.q9W (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin cW 1 hn
  · exact G.abkd (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin cW hdis
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anD.mU0
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (hself : old.mate i = i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (L : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hL : ∀ k, (L k).faces.Finite) (hLK : ∀ k, (L k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → V2) (C : ∀ k, aU6 e f R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (L k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (L k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j))
    (closing : anl)
    (abD : ∀ z w : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (mJ : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    closing.swap = true ∧ closing.sign 0 = closing.sign 1 ∧
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, fF (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ D2 ∧ f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
          D.graph (f (phi j z)) = sigma (avw j z)) ∧
      (D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z ∈ old.pieces i ↔ z.1 = 0)) ∧
      (∀ j u, u ∈ Icc (-1 : ℝ) 1 →
        phi j (u, t 0) = phi (closing.index j)
          ((if closing.sign j.rev then u else -u), t (Fin.last (n + 2)))) ∧
      (∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
          (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ k = closing.index j ∧
            w.1 = (if closing.sign j.rev then z.1 else -z.1)) ∨
          (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ j = closing.index k ∧
            z.1 = (if closing.sign k.rev then w.1 else -w.1)))) ∧
      ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
        aac f D2) = old.pieces i := by
  obtain ⟨phi, hPL, hvalue, _hbranch, hsep, oL, hunique⟩ :=
    D.kjK lP t ht L hL hLK x y C hLC sigma oO himage label aae
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have bzc (z : P2) (hz : z ∈ oN) :
      sigma (z, t 0) = sigma (closing.linear z, t (Fin.last (n + 2))) :=
    (abD ⟨(z, t 0), hz, le_rfl, hab.le⟩
      ⟨(closing.linear z, t (Fin.last (n + 2))), (closing.e2W z).mp hz, hab.le, le_rfl⟩).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have lZ := kjL f
    (fun z => (D.inverse z : X)) sigma hab closing bzc phi hPL
      (fun j z hz => (hvalue j z hz).1) (fun j z hz => (hvalue j z hz).2.1) hunique
  have aeG := D.iTv hself sigma mJ phi hvalue
  have hcover := D.mVf hself sigma mJ cpJ phi hvalue oL
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have mVi := mVg sigma hab closing abD phi (D.graph ∘ f)
    (fun j s hs => by simpa [aVY] using (hvalue j (0, s) ⟨hzero, hs⟩).2.2)
    (fun j s hs => hsep j (0, s) ⟨hzero, hs⟩)
    (fun j => by simpa using lZ j 0 hzero)
  have hswap : closing.swap = true := q6s closing hab
    (fun j s => phi j (0, s))
    (fun j => (hPL j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hzero, hs⟩))
    (old.pieces i) (old.connected i).isPreconnected
    (by simpa [Set.iUnion_fin_add_one_eq_iUnion_succ] using hcover.symm)
    (fun j k s hs v hv => by simpa only [Subtype.mk.injEq] using mVi j k ⟨s, hs⟩ ⟨v, hv⟩)
  have hinj := kjM sigma closing abD phi (D.graph ∘ f)
    (fun j z hz => (hvalue j z hz).2.2)
  have hsign : closing.sign 0 = closing.sign 1 := by
    rcases abjg P hP amM (by norm_num) hab
      phi hPL hinj (by simpa only [hPs] using aeG) closing lZ with h | h
    · have hh := congrArg anl.swap h
      rw [hswap] at hh
      cases hh
    · exact h.2
  have htrace : ((⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∩
      aac f D2) = old.pieces i := by
    ext w
    constructor
    · rintro ⟨hw, iTw⟩
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
      by_cases hzero : z.1 = 0
      · exact (aeG j z hz).mpr hzero
      · obtain ⟨_, v, hv, hfv, hne⟩ := iTw
        have heq := hunique j z hz hzero v hv (hfv.symm.trans (hvalue j z hz).2.1)
        exact (hne heq.symm).elim
    · intro hw
      obtain ⟨j, s, hs, hsw⟩ := mem_iUnion.mp (hcover.symm.subset hw)
      exact ⟨mem_iUnion.mpr ⟨j, (0, s), ⟨hzero, hs⟩, hsw⟩, old.aDw i hw⟩
  exact ⟨hswap, hsign, phi, hPL, hvalue, oL, aeG, lZ,
    kjH sigma closing abD phi (D.graph ∘ f)
      (fun j z hz => (hvalue j z hz).2.2) hsep lZ, htrace⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
noncomputable def cEQ {E : Type*} (sign : Bool) (a b : ℝ)
    (phi : Fin 2 → P2 → E) (z : P2) : E :=
  if z.2 ≤ b then phi 0 ((if sign then z.1 else -z.1), z.2)
  else phi 1 (z.1, z.2 - (b - a))
private theorem iU9 (sign : Bool) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (if sign then u else -u) ∈ Icc (-1 : ℝ) 1 := by
  cases sign
  · change -u ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith [hu.1, hu.2]
  · exact hu
theorem iVa {E : Type*} (sign : Bool) (a b : ℝ)
    (phi : Fin 2 → P2 → E) {z : P2} (hz : z.2 ≤ b) :
    cEQ sign a b phi z = phi 0 ((if sign then z.1 else -z.1), z.2) :=
  if_pos hz
theorem q9A {E : Type*} (sign : Bool) {a b : ℝ}
    (phi : Fin 2 → P2 → E)
    (lZ : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b))
    {z : P2} (hu : z.1 ∈ Icc (-1 : ℝ) 1) (hz : b ≤ z.2) :
    cEQ sign a b phi z = phi 1 (z.1, z.2 - (b - a)) := by
  by_cases h : z.2 ≤ b
  · have hzb : z.2 = b := le_antisymm h hz
    rw [iVa sign a b phi h, hzb]
    simpa using (lZ z.1 hu).symm
  · exact if_neg h
private theorem q9B {a b : ℝ} (hab : a < b)
    (A : P2 →ᴬ[ℝ] P2) : fF A (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    gVE.kkK (show (0 : ℝ) < 1 by norm_num) hab
  exact ⟨K, hK, hKs, K.wY A⟩
theorem q59
    {E : Type*} [Qc E] [Qd ℝ E]
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (hPL : ∀ j, fF (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (lZ : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b)) :
    fF (cEQ sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) := by
  let A : P2 →ᴬ[ℝ] P2 :=
    (((if sign then (1 : ℝ) else -1) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hA (z : P2) : A z = ((if sign then z.1 else -z.1), z.2) := by
    cases sign <;> simp [A]
  let B : P2 →ᴬ[ℝ] P2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ P2 (b - a))
  have hB (z : P2) : B z = (z.1, z.2 - (b - a)) := rfl
  have fO : fF (cEQ sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    have hmap : MapsTo A (Icc (-1 : ℝ) 1 ×ˢ Icc a b) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
      intro z hz
      rw [hA]
      exact ⟨iU9 sign hz.1, hz.2⟩
    exact ((hPL 0).comp (q9B hab A) hmap).congr
      (fun z hz => by rw [Function.comp_apply, hA, iVa sign a b phi hz.2.2])
  have kJ : fF (cEQ sign a b phi)
      (Icc (-1 : ℝ) 1 ×ˢ Icc b (2 * b - a)) := by
    have hmap : MapsTo B (Icc (-1 : ℝ) 1 ×ˢ Icc b (2 * b - a))
        (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
      intro z hz
      rw [hB]
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    exact ((hPL 1).comp (q9B (by linarith) B) hmap).congr
      (fun z hz => by rw [Function.comp_apply, hB,
        q9A sign phi lZ hz.1 hz.2.1])
  let S (j : Bool) := Icc (-1 : ℝ) 1 ×ˢ (if j then Icc a b else Icc b (2 * b - a))
  have hlocal (j : Bool) : fF (cEQ sign a b phi) (S j) := by
    cases j
    · exact kJ
    · exact fO
  have hS : (⋃ j, S j) = Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a) := by
    ext z
    simp only [S, mem_iUnion, Bool.exists_bool, Bool.false_eq_true, if_false, if_true,
      mem_prod, mem_Icc]
    constructor
    · rintro (⟨hu, ht⟩ | ⟨hu, ht⟩) <;> exact ⟨hu, by constructor <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨hu, ht⟩
      by_cases h : z.2 ≤ b
      · exact Or.inr ⟨hu, ht.1, h⟩
      · exact Or.inl ⟨hu, le_of_not_ge h, ht.2⟩
  exact hS ▸ fF.iUnion hlocal
set_option maxHeartbeats 800000 in
theorem q6a {E : Type*}
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (abD : ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔ (j = k ∧ z = w) ∨
        (z.2 = a ∧ w.2 = b ∧ k = j.rev ∧ w.1 = (if sign then z.1 else -z.1)) ∨
        (w.2 = a ∧ z.2 = b ∧ j = k.rev ∧ z.1 = (if sign then w.1 else -w.1)))) :
    ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a),
      ∀ w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a),
      cEQ sign a b phi z = cEQ sign a b phi w ↔
        z.1 = w.1 ∧ (z.2 = w.2 ∨ (z.2 = a ∧ w.2 = 2 * b - a) ∨
          (w.2 = a ∧ z.2 = 2 * b - a)) := by
  intro z hz w hw
  have fO (v : P2) (hv : v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) (hvB : v.2 ≤ b) :
      ((if sign then v.1 else -v.1), v.2) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨iU9 sign hv.1, hv.2.1, hvB⟩
  have kJ (v : P2) (hv : v ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) (hvB : ¬v.2 ≤ b) :
      (v.1, v.2 - (b - a)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
    ⟨hv.1, by constructor <;> linarith [hv.2.1, hv.2.2]⟩
  by_cases hzB : z.2 ≤ b <;> by_cases hwB : w.2 ≤ b
  · simp only [cEQ, if_pos hzB, if_pos hwB]
    rw [abD 0 0 _ (fO z hz hzB) _ (fO w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [cEQ, if_pos hzB, if_neg hwB]
    rw [abD 0 1 _ (fO z hz hzB) _ (kJ w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [cEQ, if_neg hzB, if_pos hwB]
    rw [abD 1 0 _ (kJ z hz hzB) _ (fO w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
  · simp only [cEQ, if_neg hzB, if_neg hwB]
    rw [abD 1 1 _ (kJ z hz hzB) _ (kJ w hw hwB)]
    cases sign <;> simp [Fin.rev] <;> grind
theorem q6b {E : Type*}
    (sign : Bool) {a b : ℝ} (hab : a < b) (phi : Fin 2 → P2 → E)
    (lZ : ∀ u ∈ Icc (-1 : ℝ) 1, phi 1 (u, a) = phi 0 ((if sign then u else -u), b)) :
    cEQ sign a b phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) =
      (phi 0 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∪
        (phi 1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h : z.2 ≤ b
    · exact Or.inl ⟨((if sign then z.1 else -z.1), z.2),
        ⟨iU9 sign hz.1, hz.2.1, h⟩,
        (iVa sign a b phi h).symm⟩
    · exact Or.inr ⟨(z.1, z.2 - (b - a)),
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, (if_neg h).symm⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨((if sign then z.1 else -z.1), z.2),
        ⟨iU9 sign hz.1, hz.2.1, by linarith [hz.2.2]⟩, ?_⟩
      rw [iVa sign a b phi
        (z := ((if sign then z.1 else -z.1), z.2)) hz.2.2]
      cases sign <;> simp
    · refine ⟨(z.1, z.2 + (b - a)),
        ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, ?_⟩
      rw [q9A sign phi lZ
        (z := (z.1, z.2 + (b - a))) hz.1 (by dsimp; linarith [hz.2.1])]
      simp
theorem q6c {E : Type*}
    (sign : Bool) {a b : ℝ} (phi : Fin 2 → P2 → E) (A : Set E)
    (mJ : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A ↔ z.1 = 0))
    (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a (2 * b - a)) :
    cEQ sign a b phi z ∈ A ↔ z.1 = 0 := by
  by_cases h : z.2 ≤ b
  · rw [iVa sign a b phi h,
      mJ 0 ((if sign then z.1 else -z.1), z.2) ⟨iU9 sign hz.1, hz.2.1, h⟩]
    cases sign <;> simp
  · rw [show cEQ sign a b phi z = phi 1 (z.1, z.2 - (b - a)) from if_neg h]
    exact mJ 1 _ ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ax3
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
theorem abjB (b c : Bool)
    (e : ∀ j d, afy j d ≃ₜ J.radius j d)
    (he : ∀ j d, (e j d).f8)
    (dZv : ∀ j d (x : afy j d),
      (e j d x : E) = J.center ↔ (x : P2) = (0, 0))
    (dp0 : ∀ j d (x : afy j d),
      (e j d x : E) = J.endpoint j d ↔ (x : P2) = aoj j d) :
    ∃ f : ahI b c ≃ₜ J.quarter b c, f.f8 ∧
      (∀ x : afy 0 c,
        (f ⟨x, (bgr b c).1 (Or.inr (Or.inl x.property))⟩ : E) = e 0 c x) ∧
      ∀ x : afy 1 b,
        (f ⟨x, (bgr b c).1 (Or.inr (Or.inr x.property))⟩ : E) = e 1 b x := by
  have axH := gVF b c
  have d7u := J.kkJ b c
  have adq (x : afy 0 c) :
      (x : P2) ∈ afy 1 b ↔ (e 0 c x : E) ∈ J.radius 1 b := by
    have hs : (x : P2) ∈ afy 1 b ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact axH.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 c x : E) ∈ J.radius 1 b ↔ (e 0 c x : E) = J.center := by
      constructor
      · intro hx
        exact d7u.subset ⟨(e 0 c x).property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    exact hs.trans ((dZv 0 c x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ afy 0 c) (hy : x ∈ afy 1 b) :
      (e 0 c ⟨x, hx⟩ : E) = e 1 b ⟨x, hy⟩ := by
    have hz : x = (0, 0) := axH.subset ⟨hx, hy⟩
    exact ((dZv 0 c ⟨x, hx⟩).mpr hz).trans ((dZv 1 b ⟨x, hy⟩).mpr hz).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.a8h
    (e 0 c) (e 1 b) (he 0 c) (he 1 b) adq hagree
  have ehQ : aoj 0 c ∈ bQ9 b c :=
    Or.inl (right_mem_segment ℝ _ _)
  have ehR : aoj 1 b ∈ bQ9 b c :=
    Or.inr (right_mem_segment ℝ _ _)
  have fwj : (r ⟨aoj 0 c, ehQ⟩ : E) = J.endpoint 0 c :=
    (hr0 ⟨aoj 0 c, right_mem_segment ℝ _ _⟩).trans
      ((dp0 0 c ⟨aoj 0 c, right_mem_segment ℝ _ _⟩).mpr rfl)
  have fwk : (r ⟨aoj 1 b, ehR⟩ : E) = J.endpoint 1 b :=
    (hr1 ⟨aoj 1 b, right_mem_segment ℝ _ _⟩).trans
      ((dp0 1 b ⟨aoj 1 b, right_mem_segment ℝ _ _⟩).mpr rfl)
  have iVd (x : bQ9 b c) :
      (x : P2) ∈ ({aoj 0 c, aoj 1 b} : Set P2) ↔
        (r x : E) ∈ ({J.endpoint 0 c, J.endpoint 1 b} : Set E) := by
    have h0 : (r x : E) = J.endpoint 0 c ↔ (x : P2) = aoj 0 c := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwj.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 b c => (r y : E))
          (show x = ⟨aoj 0 c, ehQ⟩ from Subtype.ext h)).trans fwj
    have h1 : (r x : E) = J.endpoint 1 b ↔ (x : P2) = aoj 1 b := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwk.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 b c => (r y : E))
          (show x = ⟨aoj 1 b, ehR⟩ from Subtype.ext h)).trans fwk
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : c8 ℝ (bU5 b c)
      {aoj 0 c, aoj 1 b} := by
    simpa only [bU5, pair_comm] using kkM
      (aoj 1 b) (aoj 0 c)
      (kkN 1 b 0 c (by simp))
  obtain ⟨f, hf, hfR, _, _⟩ := (bgr b c).c42
    (J.iU8 b c) hOuter (J.mXR b c).2.1
    (kkO b c)
    (by simpa only [inter_comm] using (J.mXR b c).2.2) r hr iVd
  refine ⟨f, hf, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)
theorem abjA :
    ∃ (r : ∀ j b, afy j b ≃ₜ J.radius j b)
      (q : ∀ b c, ahI b c ≃ₜ J.quarter b c),
      (∀ j b, (r j b).f8) ∧ (∀ b c, (q b c).f8) ∧
      (∀ j b (x : afy j b), (r j b x : E) = J.center ↔ (x : P2) = (0, 0)) ∧
      (∀ j b (x : afy j b),
        (r j b x : E) = J.endpoint j b ↔ (x : P2) = aoj j b) ∧
      (∀ b c (x : afy 0 c),
        (q b c ⟨x, (bgr b c).1 (Or.inr (Or.inl x.property))⟩ : E) = r 0 c x) ∧
      ∀ b c (x : afy 1 b),
        (q b c ⟨x, (bgr b c).1 (Or.inr (Or.inr x.property))⟩ : E) = r 1 b x := by
  choose r hr hc he using fun (j : Fin 2) (b : Bool) =>
    (fvo j b).e0f
      (J.kkL j b) (dY1 j b).symm (J.gat j b).symm
  choose q hq hq0 hq1 using fun b c => J.abjB b c r hr hc he
  exact ⟨r, q, hr, hq, hc, he, hq0, hq1⟩
end PoincareMT.aY.dO.ax3
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem anD.f9r
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.inverse p : X) ∈ interior D.core := by
  apply D.bEi
  obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
  refine ⟨a, ha, ?_⟩
  exact (D.bgq _ (D.inverse p).property _
    ((D.aTX p (D.complex.vertices_subset_space (D.aKw hp))).trans hap.symm)).symm
theorem anD.cV5
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.complex.m6 {p}).space ⊆ (D.complex.jZ p).space := by
  intro z hz
  obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
  obtain ⟨t, ht, hst⟩ := D.complex.bHa (D.aKw hp) hs
  exact (D.complex.jZ p).convexHull_subset_space ht (hst hzs)
open Classical in
set_option maxHeartbeats 800000 in
theorem anD.f9n
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (n8 : (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) :
    let V := D.complex.m6 {p}
    let Z := V.space ∩ D.axis.space
    let bZ := Z ∩ (V.link p).space
    c8 ℝ Z bZ ∧
      ∀ (j : Fin 2) (b : Bool),
        let F := {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
          if b then 0 ≤ C.chart (D.inverse z) j.rev.castSucc
          else C.chart (D.inverse z) j.rev.castSucc ≤ 0}
        let O := F ∩ (V.link p).space
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ := by
  classical
  let V := D.complex.m6 {p}
  have aJo : p ∈ (D.complex.jZ p).space := by
    apply (D.complex.jZ p).vertices_subset_space
    exact ⟨D.aKw hp, by simpa using (show {p} ∈ D.complex.faces from D.aKw hp)⟩
  have hpzero := (mJ p aJo).mp (D.axis.vertices_subset_space hp)
  have aom : ∀ j : Fin 2, C.chart (D.inverse p) j.castSucc = 0 := by
    intro j
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have ad5 := q56 D.complex D.homeomorph D.inverse
    D.aU4 p (D.aKw hp) (D.f9r p hp) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _) aom
  have hZ : {z | z ∈ V.space ∧ C.chart (D.inverse z) 0 = 0 ∧
      C.chart (D.inverse z) 1 = 0} = V.space ∩ D.axis.space := by
    ext z
    constructor
    · rintro ⟨hz, hz0, hz1⟩
      exact ⟨hz, (mJ z (D.cV5 p hp hz)).mpr
        ⟨interior_subset (lP (D.inverse z).property), hz0, hz1⟩⟩
    · rintro ⟨hz, ha⟩
      exact ⟨hz, ((mJ z (D.cV5 p hp hz)).mp ha).2⟩
  dsimp only at ad5 ⊢
  dsimp only [V] at hZ
  convert ad5 using 1 <;> simp only [← hZ]
  · apply Iff.of_eq
    congr 12 <;> exact Subsingleton.elim _ _
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro b
    apply Iff.of_eq
    congr 12 <;> exact Subsingleton.elim _ _
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem qM7
    {E : Type*} [Qc E] [Qd ℝ E]
    {B : Set E} (c : m9 8 1 ≃ₜ B) (f : P2 → E)
    (hf : ∀ p : m9 8 1, (c p : E) = f p)
    (φ : P2 → E)
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
      (c ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) = φ (s,u))
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    f '' frontier (_root_.dO.aeD 8 u) =
      (fun s => φ (s,u)) '' Icc 0 (4 * 8) := by
  have hsub : frontier (_root_.dO.aeD 8 u) ⊆ m9 8 1 := by
    intro p hp
    rw [arO,
      (_root_.dO.bey 8 u p).mp hp]
    exact hu
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨s,hs,hsp⟩ := a4R
      (by norm_num : (0:ℝ)<1) (by norm_num : (4:ℝ)*1<8) ⟨p,hsub hp⟩
    have dHP := (_root_.dO.bey 8 u p).mp hp
    rw [dHP] at hsp
    refine ⟨s,hs,?_⟩
    rw [← hf ⟨p,hsub hp⟩]
    exact (p8 s hs ⟨u,hu⟩).symm.trans (congrArg (fun q => (c q : E))
      (Subtype.ext hsp.symm))
  · rintro ⟨s,hs,rfl⟩
    let p : m9 8 1 :=
      ⟨aen 8 (by norm_num) ((s:AddCircle (4*8:ℝ)),u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ ⟨u,hu⟩⟩
    refine ⟨p,?_,(hf p).symm.trans (p8 s hs ⟨u,hu⟩)⟩
    apply (_root_.dO.bey 8 u p).mpr
    exact bpu (by norm_num)
      (by have := abs_le.mpr hu; linarith) _
theorem mD2
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {A B q o : Set E} (hA : c8 P2 A q)
    (aDG : A ∩ B = q) (c : m9 8 1 ≃ₜ B) (hc : c.f8)
    (φ : P2 → E)
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
      (c ⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) = φ (s,u))
    (hinner : (fun s => φ (s,1)) '' Icc 0 (4*8) = q)
    (o9 : (fun s => φ (s,-1)) '' Icc 0 (4*8) = o) :
    c8 P2 (A ∪ B) o := by
  obtain ⟨f,hf,hcf⟩ := hc
  have hi := (qM7 c f hcf φ p8 (by norm_num : (1:ℝ)∈Icc (-1) 1)).trans hinner
  have ho := (qM7 c f hcf φ p8 (by norm_num : (-1:ℝ)∈Icc (-1) 1)).trans o9
  obtain ⟨hcover,ajN,lW⟩ := _root_.dO.kcn (L:=8) (by norm_num : (0:ℝ)<1)
  have hsub : frontier (_root_.dO.aeD 8 1) ⊆ m9 8 1 := by
    rw [←ajN]
    exact inter_subset_right
  have hmem (p : m9 8 1) :
      (p:P2) ∈ frontier (_root_.dO.aeD 8 1) ↔ (c p:E)∈q := by
    rw [←hi]
    constructor
    · exact fun hp => ⟨p,hp,(hcf p).symm⟩
    · rintro ⟨x,hx,hxp⟩
      have heq : c ⟨x,hsub hx⟩ = c p := Subtype.ext ((hcf _).trans hxp)
      exact congrArg Subtype.val (c.injective heq) ▸ hx
  have hs : c8 P2
      (_root_.dO.aeD 8 1 ∪ m9 8 1)
      (frontier (_root_.dO.aeD 8 (-1))) :=
    hcover.symm ▸ _root_.dO.brN (by norm_num : 2*(-1:ℝ)<8)
  exact ho ▸ (hs.kco
    (_root_.dO.brN (by norm_num : 2*(1:ℝ)<8))
    hA ajN aDG lW c ⟨f,hf,hcf⟩ hmem hcf).1
theorem aapL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    (side : Bool) {A T : Set E}
    (hA : c8 P2 A
      ((fun t => τ ((0, if side then 1 / 2 else -1 / 2),t)) '' Icc 0 β))
    (hAT : A ⊆ T)
    (adp : ∀ x ∈ oN ×ˢ Icc 0 β,
      τ x ∈ T ↔ x.1 ∈ alP 0) :
    let B : Bool → Set E := fun positive =>
      (τ ∘ bBm β side positive) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
    (∀ positive : Bool,
      c8 P2 (A ∪ B positive)
        ((fun t => τ ((if positive then 1 / 4 else -1 / 4,0),t)) '' Icc 0 β) ∧
      (A ∪ B positive) ∩ T = A ∧
      A ∪ B positive ⊆ A ∪ τ '' (oN ×ˢ Icc 0 β)) ∧
    (A ∪ B true) ∩ (A ∪ B false) = A := by
  classical
  dsimp only
  let B : Bool → Set E := fun positive =>
    (τ ∘ bBm β side positive) '' (Icc 0 (4 * 8) ×ˢ Icc (-1) 1)
  let q : Set E := (fun t => τ ((0, if side then 1 / 2 else -1 / 2),t)) '' Icc 0 β
  have hq : (fun s => τ ((0, if side then 1 / 2 else -1 / 2), β/32*s)) ''
      Icc 0 (4*8) = q := f5O hβ τ _
  obtain ⟨c,hc,hboth⟩ := qMR hβ τ hτ abD side
  rw [hq] at hc hboth
  have hBT (positive : Bool) : B positive ∩ T = q := by
    rw [←(hc positive).2.2.2.2.1]
    ext y
    constructor
    · rintro ⟨hy,hT⟩
      obtain ⟨x,hx,rfl⟩ := (hc positive).2.2.2.1 hy
      exact ⟨hy, x, ⟨hx, (bBn _ hx.1 0).mp
        ((adp x hx).mp hT)⟩, rfl⟩
    · rintro ⟨hy,x,⟨hx,hx0⟩,rfl⟩
      exact ⟨hy,(adp x hx).mpr
        ((bBn _ hx.1 0).mpr hx0)⟩
  have aDG (positive : Bool) : A ∩ B positive = q := by
    apply Subset.antisymm
    · intro y hy
      exact (hBT positive).subset ⟨hy.2,hAT hy.1⟩
    · intro y hy
      exact ⟨hA.1 hy, ((hBT positive).symm.subset hy).1⟩
  refine ⟨?_,?_⟩
  · intro positive
    refine ⟨?_,?_,union_subset_union_right A (hc positive).2.2.2.1⟩
    · apply mD2 hA (aDG positive) (c positive)
        (hc positive).1 (τ ∘ bBm β side positive) (hc positive).2.2.1
      · have hv (s : ℝ) : bBm β side positive (s,1) =
            ((0,if side then 1/2 else -1/2),β/32*s) := by
          cases side <;> cases positive <;> norm_num [df8]
        simpa only [Function.comp_apply, hv] using hq
      · have hv (s : ℝ) : bBm β side positive (s,-1) =
            ((if positive then 1/4 else -1/4,0),β/32*s) := by
          cases side <;> cases positive <;> norm_num [df8]
        simpa only [Function.comp_apply, hv] using f5O hβ τ
          (if positive then 1/4 else -1/4,0)
    · ext y
      constructor
      · rintro ⟨hy,hT⟩
        rcases hy with hy | hy
        · exact hy
        · exact hA.1 ((hBT positive).subset ⟨hy,hT⟩)
      · exact fun hy => ⟨Or.inl hy,hAT hy⟩
  · ext y
    constructor
    · rintro ⟨hy,hz⟩
      rcases hy with hy | hy
      · exact hy
      rcases hz with hz | hz
      · exact hz
      exact hA.1 (hboth.subset ⟨hy,hz⟩)
    · exact fun hy => ⟨Or.inl hy,Or.inl hy⟩
theorem aaps
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {β : ℝ} (hβ : 0 < β) (τ : C3 → E)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    (side : Bool) {A S : Set E} (hAS : Disjoint A S)
    (aaW : ∀ x ∈ oN ×ˢ Icc 0 β,
      τ x ∈ S ↔ x.1 ∈ alP 1) (positive : Bool) :
    (A ∪ (τ ∘ bBm β side positive) '' (Icc 0 (4*8) ×ˢ Icc (-1) 1)) ∩ S =
      (fun t => τ ((if positive then 1/4 else -1/4,0),t)) '' Icc 0 β := by
  obtain ⟨c,hc,_⟩ := qMR hβ τ hτ abD side
  rw [←f5O hβ τ (if positive then 1/4 else -1/4,0),
    ←(hc positive).2.2.2.2.2]
  ext y
  constructor
  · rintro ⟨hy,hyS⟩
    rcases hy with hy | hy
    · exact (Set.disjoint_left.mp hAS hy hyS).elim
    · obtain ⟨x,hx,rfl⟩ := (hc positive).2.2.2.1 hy
      exact ⟨hy,x,⟨hx,(bBn _ hx.1 1).mp
        ((aaW x hx).mp hyS)⟩,rfl⟩
  · rintro ⟨hy,x,⟨hx,hx0⟩,rfl⟩
    exact ⟨Or.inr hy,(aaW x hx).mpr
      ((bBn _ hx.1 1).mpr hx0)⟩
theorem aapr
    {n : ℕ} (L : Polygon V3 (n + 3)) (hL : L.vH)
    (hLi : Function.Injective L) {D T : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDT : D ⊆ T)
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F) (hFR : EqOn (F ∘ R) id T)
    {β : ℝ} (hβ : 0 < β) (τ : C3 → V3)
    (hτ : fF τ (oN ×ˢ Icc 0 β))
    (adp : ∀ x ∈ oN ×ˢ Icc 0 β,
      τ x ∈ T ↔ x.1 ∈ alP 0)
    (mJ : ∀ x ∈ oN ×ˢ Icc 0 β,
      τ x ∈ L.boundary ℝ ↔ x.1 = (0,0))
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      τ x = τ y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (y.2 = 0 ∧ x.2 = β))) :
    ∃ (side : Bool) (m : ℕ) (P : Polygon V3 (m + 3)) (inner : Set V3),
      Function.Injective P ∧ P.vH ∧
      P.boundary ℝ =
        (fun t => τ ((0, if side then 1/2 else -1/2),t)) '' Icc 0 β ∧
      c8 P2 inner (P.boundary ℝ) ∧
      inner ⊆ D \ L.boundary ℝ ∧
      (∀ c ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 β,
        τ ((0,if side then c else -c),t) ∈ D \ L.boundary ℝ) ∧
      (∀ c ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 β,
        τ ((0,if side then -c else c),t) ∉ D) ∧
      let B : Bool → Set V3 := fun positive =>
        (τ ∘ bBm β side positive) '' (Icc 0 (4*8) ×ˢ Icc (-1) 1)
      (∀ positive : Bool,
        c8 P2 (inner ∪ B positive)
          ((fun t => τ ((if positive then 1/4 else -1/4,0),t)) '' Icc 0 β) ∧
        (inner ∪ B positive) ∩ T = inner ∧
        inner ∪ B positive ⊆ inner ∪ τ '' (oN ×ˢ Icc 0 β)) ∧
      (inner ∪ B true) ∩ (inner ∪ B false) = inner := by
  obtain ⟨side,lU,abY,m,P,inner,hPi,hP,hPr,hinner,hsub⟩ :=
    aapJ L hL hLi hD hDT F R hRF hFR
      hβ τ hτ adp mJ abD
  refine ⟨side,m,P,inner,hPi,hP,hPr,hinner,hsub,lU,abY,?_⟩
  exact aapL hβ τ hτ
    (by intro x hx y hy; simpa only [and_comm] using abD x hx y hy)
    side (hPr ▸ hinner) (fun _ hx => hDT (hsub hx).1) adp
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem qWu {p : ℝ × ℝ}
    (hp : p ∈ frontier base) (hv : p ∉ vertices) :
    (p.1 = 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1) ∨
      (p.2 = 0 ∧ p.1 ∈ Ioo (0 : ℝ) 1) ∨
      (p.1 + p.2 = 1 ∧ p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1) := by
  have aVK := bNf.1 hp
  rw [bD3, aDv.b7C] at aVK
  have hz : avx p = 0 := cVA.subset hp
  have cGU : p ≠ (0, 0) := fun he => hv (by simp [vertices, he])
  have hne1 : p ≠ (1, 0) := fun he => hv (by simp [vertices, he])
  have hne2 : p ≠ (0, 1) := fun he => hv (by simp [vertices, he])
  by_cases hpx : p.1 = 0
  · refine Or.inl ⟨hpx, ?_, ?_⟩
    · exact lt_of_le_of_ne aVK.2.1 (fun he => cGU (Prod.ext hpx he.symm))
    · have hle : p.2 ≤ 1 := by linarith [aVK.2.2]
      exact lt_of_le_of_ne hle (fun he => hne2 (Prod.ext hpx he))
  by_cases hpy : p.2 = 0
  · refine Or.inr (Or.inl ⟨hpy, ?_, ?_⟩)
    · exact lt_of_le_of_ne aVK.1 (fun he => hpx he.symm)
    · have hle : p.1 ≤ 1 := by linarith [aVK.2.2]
      exact lt_of_le_of_ne hle (fun he => hne1 (Prod.ext he hpy))
  have hxpos := lt_of_le_of_ne aVK.1 (fun he => hpx he.symm)
  have hypos := lt_of_le_of_ne aVK.2.1 (fun he => hpy he.symm)
  have hsum : p.1 + p.2 = 1 := by
    apply le_antisymm aVK.2.2
    by_contra hn
    have hdiag : 0 < 1 - p.1 - p.2 := by linarith
    have aZf : 0 < avx p := lt_min hxpos (lt_min hypos hdiag)
    exact (hz ▸ aZf).false
  exact Or.inr (Or.inr ⟨hsum, ⟨hxpos, by linarith⟩, hypos, by linarith⟩)
private theorem gSU {p q p' q' : ℝ × ℝ} (hp : p = p') (hq : q = q') :
    ({p, q} : Set (ℝ × ℝ)) = {p', q'} := congrArg₂ (fun x y => ({x, y} : Set (ℝ × ℝ))) hp hq
theorem aaQa {p q : ℝ × ℝ}
    (hp : p ∈ frontier base) (hq : q ∈ frontier base)
    (hpv : p ∉ vertices) (hqv : q ∉ vertices)
    (hleft : ¬ ({p, q} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ¬ ({p, q} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ¬ ({p, q} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1}) :
    ∃! c : Fin 3, ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1,
      asg c '' ({p, q} : Set (ℝ × ℝ)) = {(0, b), (a, 0)} := by
  have hex : ∃ c : Fin 3, ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1,
      asg c '' ({p, q} : Set (ℝ × ℝ)) = {(0, b), (a, 0)} := by
    rcases qWu hp hpv with hp | hp | hp <;>
      rcases qWu hq hqv with hq | hq | hq
    · exfalso
      apply hleft
      rintro x (rfl | rfl)
      · exact ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
      · exact ⟨hq.1, hq.2.1.le, hq.2.2.le⟩
    · refine ⟨0, q.1, hq.2, p.2, hp.2, ?_⟩
      simp only [image_insert_eq, image_singleton, qWn]
      exact gSU (Prod.ext hp.1 rfl) (Prod.ext rfl hq.1)
    · refine ⟨2, q.1, hq.2.1, 1 - p.2, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩, ?_⟩
      simp only [image_insert_eq, image_singleton, qWp]
      apply gSU
      · exact Prod.ext hp.1 (by linarith [hp.1])
      · exact Prod.ext rfl (by linarith [hq.1])
    · refine ⟨0, p.1, hp.2, q.2, hq.2, ?_⟩
      simp only [image_insert_eq, image_singleton, qWn]
      rw [pair_comm]
      exact gSU (Prod.ext hq.1 rfl) (Prod.ext rfl hp.1)
    · exfalso
      apply acR
      rintro x (rfl | rfl)
      · exact ⟨⟨hp.2.1.le, hp.2.2.le⟩, hp.1⟩
      · exact ⟨⟨hq.2.1.le, hq.2.2.le⟩, hq.1⟩
    · refine ⟨1, 1 - p.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩, q.2, hq.2.2, ?_⟩
      simp only [image_insert_eq, image_singleton, qWo]
      rw [pair_comm]
      apply gSU
      · exact Prod.ext (by linarith [hq.1]) rfl
      · exact Prod.ext (by linarith [hp.1]) hp.1
    · refine ⟨2, p.1, hp.2.1, 1 - q.2, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, ?_⟩
      simp only [image_insert_eq, image_singleton, qWp]
      rw [pair_comm]
      apply gSU
      · exact Prod.ext hq.1 (by linarith [hq.1])
      · exact Prod.ext rfl (by linarith [hp.1])
    · refine ⟨1, 1 - q.1, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, p.2, hp.2.2, ?_⟩
      simp only [image_insert_eq, image_singleton, qWo]
      apply gSU
      · exact Prod.ext (by linarith [hp.1]) rfl
      · exact Prod.ext (by linarith [hq.1]) hq.1
    · exfalso
      apply hdiagonal
      rintro x (rfl | rfl)
      · exact ⟨bNf.1 (show x ∈ frontier base by assumption), hp.1⟩
      · exact ⟨bNf.1 (show x ∈ frontier base by assumption), hq.1⟩
  obtain ⟨c, a, ha, b, hb, hc⟩ := hex
  refine ⟨c, ⟨a, ha, b, hb, hc⟩, ?_⟩
  rintro d ⟨u, hu, v, hv, hd⟩
  exact (qWs ha hb hc hd).symm
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaP0
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1) (hd : d ≤ 1)
    {p q : ℝ × ℝ} (hsub : ({p, q} : Set (ℝ × ℝ)) ⊆ bKf a b c d)
    (hleft : ¬ ({p, q} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ¬ ({p, q} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0}) :
    ∃ x ∈ Icc a c, ∃ y ∈ Icc b d, ({p, q} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} := by
  have hp := hsub (show p ∈ ({p, q} : Set (ℝ × ℝ)) by simp)
  have hq := hsub (show q ∈ ({p, q} : Set (ℝ × ℝ)) by simp)
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · apply False.elim
    apply hleft
    rintro x (rfl | rfl)
    · exact ⟨hp.1, hb.trans hp.2.1, hp.2.2.trans hd⟩
    · exact ⟨hq.1, hb.trans hq.2.1, hq.2.2.trans hd⟩
  · refine ⟨q.1, hq.1, p.2, hp.2, ?_⟩
    have heP : p = (0, p.2) := Prod.ext hp.1 rfl
    have heQ : q = (q.1, 0) := Prod.ext rfl hq.2
    exact congrArg₂ (fun x y => ({x, y} : Set (ℝ × ℝ))) heP heQ
  · refine ⟨p.1, hp.1, q.2, hq.2, ?_⟩
    have heP : p = (p.1, 0) := Prod.ext rfl hp.2
    have heQ : q = (0, q.2) := Prod.ext hq.1 rfl
    rw [congrArg₂ (fun x y => ({x, y} : Set (ℝ × ℝ))) heP heQ, pair_comm]
  · apply False.elim
    apply acR
    rintro x (rfl | rfl)
    · exact ⟨⟨ha.trans hp.1.1, hp.1.2.trans hc⟩, hp.2⟩
    · exact ⟨⟨ha.trans hq.1.1, hq.1.2.trans hc⟩, hq.2⟩
theorem aaPZ
    {ι : Type*} (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (rP : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) ⊆ D k)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (i j : ι) {a b c d : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hi : ({p i, q i} : Set (ℝ × ℝ)) = {(0, b), (a, 0)})
    (hj : ({p j, q j} : Set (ℝ × ℝ)) = {(0, d), (c, 0)})
    (hadj : ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      ({p k, q k} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} →
      ¬ (a < x ∧ x < c)) :
    ∀ k, k ≠ i → k ≠ j → ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ bKf a b c d := by
  intro k hki hkj hsub
  obtain ⟨x, hx, y, hy, heq⟩ := aaP0 ha.1.le hb.1.le hc.2.le hd.2.le
    hsub (hleft k) (acR k)
  have hpoint : (x, (0 : ℝ)) ∈ D k := rP k (heq.symm.subset (by simp))
  have hxa : x ≠ a := by
    intro he
    exact disjoint_left.mp (hdis hki) hpoint (he.symm ▸ rP i (hi.symm.subset (by simp)))
  have hxc : x ≠ c := by
    intro he
    exact disjoint_left.mp (hdis hkj) hpoint (he.symm ▸ rP j (hj.symm.subset (by simp)))
  exact hadj k x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
    y ⟨hb.1.trans_le hy.1, hy.2.trans_lt hd.2⟩ heq
    ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxc⟩
noncomputable def kfQ (p q : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then p.1 else q.1
theorem kfN {p q : ℝ × ℝ} {x y : ℝ} (hy : y ≠ 0)
    (hpair : ({p, q} : Set (ℝ × ℝ)) = {(0, y), (x, 0)}) :
    kfQ p q = x := by
  have hp : p ∈ ({(0, y), (x, 0)} : Set (ℝ × ℝ)) := hpair.subset (by simp)
  rcases hp with hp | hp
  · have hpe : p = (0, y) := hp
    have hq : q = (x, 0) := by
      have hm := hpair.symm.subset (show (x, (0 : ℝ)) ∈ ({(0, y), (x, 0)} : Set (ℝ × ℝ)) by simp)
      rcases hm with he | he
      · exact False.elim (hy (congrArg Prod.snd (hpe.symm.trans he.symm)))
      · exact (mem_singleton_iff.mp he).symm
    simp only [kfQ, hpe, hy, if_false, hq]
  · have hpe : p = (x, 0) := mem_singleton_iff.mp hp
    simp only [kfQ, hpe, if_true]
theorem aaPY
    {ι : Type*} [Finite ι] (p q : ι → ℝ × ℝ) (a : ℝ)
    (hnext : ∃ k, ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      ({p k, q k} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} ∧ a < x) :
    ∃ j, ∃ c ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo (0 : ℝ) 1,
      ({p j, q j} : Set (ℝ × ℝ)) = {(0, d), (c, 0)} ∧ a < c ∧
      ∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        ({p k, q k} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} → ¬ (a < x ∧ x < c) := by
  classical
  let := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.filter fun k =>
    ∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      ({p k, q k} : Set (ℝ × ℝ)) = {(0, y), (x, 0)} ∧ a < x
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := hnext
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun k => kfQ (p k) (q k)) hs
  obtain ⟨c, hc, d, hd, hpair, hac⟩ := (Finset.mem_filter.mp hj).2
  refine ⟨j, c, hc, d, hd, hpair, hac, ?_⟩
  intro k x hx y hy hk aAb
  have hks : k ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x, hx, y, hy, hk, aAb.1⟩
  have hle := hmin k hks
  rw [kfN hd.1.ne' hpair, kfN hy.1.ne' hk] at hle
  exact (not_le_of_gt aAb.2) hle
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem aaIv
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3)
    {R S M : Set X} (he : j3 e R) (hS : Qe S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ ell (T y) = 0 ∧ psi (T y) = 0))
    (fq : (S ∩ M).Nonempty) [SimplyConnectedSpace S] :
    ∃ (H : D ≃ₜ S) (j : V2 → X), e5 e j D ∧
      Topology.IsEmbedding (fun z : D => j z) ∧
      (∀ z : D, j z = (H z : X)) ∧ j '' D = S ∧
      ∀ z : D, j z ∈ M ↔ (z : V2) ∈ Q := by
  classical
  obtain ⟨s, F, K, B, g, hFc, hFi, _, hK, hBK, _, hKs, hBs,
      abw, _, hFg, hgS, hpure, k9, abz, bYG⟩ :=
    aaPI
      e he hS (fq.mono inter_subset_left) hlocal
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let HS : S ≃ₜ K.space :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F S hFi)
      ((hFc.comp continuous_subtype_val).subtype_mk _)).trans
        (Homeomorph.setCongr hKs.symm)
  have hHS (x : S) : (HS x : s → ℝ × V3) = F x := rfl
  have dIr (z : K.space) : (HS.symm z : X) = g z := by
    apply hFi (HS.symm z).property (hgS.subset (mem_image_of_mem g z.property))
    exact ((hHS (HS.symm z)).symm.trans
      (congrArg Subtype.val (HS.apply_symm_apply z))).trans (hFg z z.property).symm
  let : SimplyConnectedSpace K.space := HS.symm.toHomotopyEquiv.simplyConnectedSpace
  have bu2 : B.space.Nonempty := by
    rw [hBs]
    exact fq.image F
  have hball := mLs
    K B hK hBK hpure (by convert! abz) k9 bYG bu2
  have hD : c8 (ℝ × ℝ) D Q :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨A, hA, hAB⟩ := hD.buh hball
  obtain ⟨a, a3w, haa⟩ := hA
  let H := A.trans HS.symm
  let j := g ∘ a
  have hjH (z : D) : j z = (H z : X) := by
    exact (congrArg g (haa z).symm).trans (dIr (A z)).symm
  have aFg : MapsTo a D K.space := by
    intro y hy
    rw [← haa ⟨y, hy⟩]
    exact (A ⟨y, hy⟩).property
  have bJ1 : e5 e j D := by
    obtain ⟨P, hP, hPs, hPa⟩ := a3w
    rw [← hPs]
    exact abw.afH P hP ⟨P, hP, rfl, hPa⟩
      (by simpa only [hPs] using aFg)
  have bQV : Topology.IsEmbedding (fun z : D => j z) := by
    have hemb := (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : S → X)).comp
      H.isEmbedding
    simpa only [Function.comp_def, hjH] using hemb
  refine ⟨H, j, bJ1, bQV, hjH, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hjH ⟨z, hz⟩]
      exact (H ⟨z, hz⟩).property
    · intro hx
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      rw [hjH, H.apply_symm_apply]
  · intro z
    have hmark : g (A z) ∈ M ↔ (A z : s → ℝ × V3) ∈ B.space := by
      rw [hBs]
      constructor
      · intro hM
        have hg : g (A z) ∈ S := hgS.subset (mem_image_of_mem g (A z).property)
        exact ⟨g (A z), ⟨hg, hM⟩, hFg (A z) (A z).property⟩
      · rintro ⟨x, hx, hFx⟩
        have heq := hFi hx.1 (hgS.subset (mem_image_of_mem g (A z).property))
          (hFx.trans (hFg (A z) (A z).property).symm)
        exact heq ▸ hx.2
    change g (a z) ∈ M ↔ (z : V2) ∈ Q
    rw [← haa z]
    exact hmark.trans (hAB z).symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNQ
    {ι κ α E : Type*} [Fintype ι] [Fintype κ] [Unique κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hdim : Fintype.card ι = 2)
    (F : lY ι κ L → E) (hF : Continuous F)
    (hfi : InjOn F (p7 ι κ L))
    (J B : SimplicialComplex ℝ E) (hB : B.faces.Finite)
    (cLZ : ∀ t ∈ B.faces, t.card ≤ 2)
    (a5X : J.space = F '' aCn ι κ L (3 / 2))
    (bBg : B.space = F '' (awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))) :
    ∃ (C : Bool → SimplicialComplex ℝ E)
      (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (C i).space),
      (∀ i, C i ≤ B ∧ (C i).faces.Finite ∧ (gamma i).f8 ∧
        (C i).space = F '' (awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ {fun _ : κ => if i then (3 / 2 : ℝ) else -(3 / 2 : ℝ)}))) ∧
      (∀ t, t ∈ B.faces ↔ ∃ i, t ∈ (C i).faces) := by
  classical
  obtain ⟨P,hP⟩ := b.kfz (by omega) F hF hfi
    (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)) subset_rfl J.space a5X
  obtain ⟨S,H,hS,hdis,hcover⟩ := aaNu hdim P
  have kL : (Subtype.val : J.space → E) ''
      (P '' {x | (x : (ι → ℝ) × (κ → ℝ)).2 ∈ sphere (0 : κ → ℝ) (3 / 2)}) = B.space := by
    rw [bBg]
    apply Subset.antisymm
    · rintro y ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,⟨x.property.1,hx⟩,rfl⟩,(hP x).symm⟩
    · rintro y ⟨_,⟨x,hx,rfl⟩,rfl⟩
      let z : sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2) :=
        ⟨x,hx.1,sphere_subset_closedBall hx.2⟩
      exact ⟨P z,⟨z,hx.2,rfl⟩,hP z⟩
  obtain ⟨C,gamma,hC,q7⟩ := B.qVH
    hB cLZ S H hdis (hcover.trans kL)
  refine ⟨C,gamma,?_,q7⟩
  intro i
  refine ⟨(hC i).1,(hC i).2.1,(hC i).2.2.2,?_⟩
  rw [(hC i).2.2.1,hS i]
  simp only [hP]
  apply Subset.antisymm
  · rintro y ⟨x,rfl⟩
    exact ⟨_,⟨((x : ι → ℝ),fun _ : κ => if i then (3 / 2 : ℝ) else -(3 / 2 : ℝ)),
      ⟨x.property,rfl⟩,rfl⟩,rfl⟩
  · rintro y ⟨_,⟨x,⟨hx,j6⟩,rfl⟩,rfl⟩
    refine ⟨⟨x.1,hx⟩,?_⟩
    apply congrArg (F ∘ awr ι κ L)
    exact Prod.ext rfl j6.symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaOW
    {κ : Type*} [Fintype κ] (hdim : Fintype.card κ = 2) :
    Nonempty (sphere (0 : κ → ℝ) (3 / 2) ≃ₜ Circle) := by
  let T : (κ → ℝ) ≃ₜ (κ → ℝ) := Homeomorph.smulOfNeZero (2 / 3 : ℝ) (by norm_num)
  let h : sphere (0 : κ → ℝ) (3 / 2) ≃ₜ sphere (0 : κ → ℝ) 1 :=
    T.subtype (fun x => by
      change x ∈ sphere 0 (3 / 2) ↔ (2 / 3 : ℝ) • x ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_smul]
      norm_num
      constructor <;> intro hx <;> linarith)
  obtain ⟨g⟩ := iPs hdim
  exact ⟨h.trans g⟩
theorem aaOX
    {ι κ E : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    [Qb E] [T2Space E] {T : Set E}
    (hdim : Fintype.card κ = 2)
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ T) :
    ∃ (S : Bool → Set E) (_H : ∀ side, S side ≃ₜ Circle),
      (∀ side, S side = range (fun x : sphere (0 : κ → ℝ) (3 / 2) =>
        (P ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
          (ciZ (ι := ι) side).property,
          sphere_subset_closedBall x.property⟩ : E))) ∧
      Pairwise (fun b c => Disjoint (S b) (S c)) ∧
      (⋃ side, S side) = (Subtype.val : T → E) ''
        (P '' {x | (x : (ι → ℝ) × (κ → ℝ)).2 ∈ sphere (0 : κ → ℝ) (3 / 2)}) := by
  classical
  let f (side : Bool) (x : sphere (0 : κ → ℝ) (3 / 2)) : E :=
    P ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
      (ciZ (ι := ι) side).property,
      sphere_subset_closedBall x.property⟩
  have hf (side) : Continuous (f side) := continuous_subtype_val.comp
    (P.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))
  have hfi (side) : Function.Injective (f side) := by
    intro x y hxy
    exact Subtype.ext (congrArg Prod.snd
      (congrArg Subtype.val (P.injective (Subtype.ext hxy))))
  obtain ⟨g⟩ := aaOW hdim
  let e (side) : sphere (0 : κ → ℝ) (3 / 2) ≃ₜ range (f side) :=
    (hf side).isClosedEmbedding (hfi side) |>.toHomeomorph
  refine ⟨fun side => range (f side), fun side => (e side).symm.trans g,
    fun _ => rfl, ?_, ?_⟩
  · intro b c hbc
    apply disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have heq := congrArg Prod.fst
      (congrArg Subtype.val (P.injective (Subtype.ext (hx.trans hy.symm))))
    exact hbc (ciZ.injective (Subtype.ext heq))
  · ext z
    constructor
    · intro hz
      obtain ⟨side, x, rfl⟩ := mem_iUnion.mp hz
      exact ⟨_, ⟨⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
        (ciZ (ι := ι) side).property, sphere_subset_closedBall x.property⟩,
        x.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨side, kH⟩ := (ciZ (ι := ι)).surjective
        ⟨x.val.1, x.property.1⟩
      apply mem_iUnion.mpr
      refine ⟨side, ⟨⟨x.val.2, hx⟩, ?_⟩⟩
      apply congrArg (fun z => (P z : E))
      exact Subtype.ext (Prod.ext (congrArg Subtype.val kH) rfl)
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaOv
    {ι κ α E : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hdim : Fintype.card κ = 2)
    (F : lY ι κ L → E) (hF : Continuous F)
    (hfi : InjOn F (p7 ι κ L))
    (J B : SimplicialComplex ℝ E) (hB : B.faces.Finite)
    (cLZ : ∀ t ∈ B.faces, t.card ≤ 2)
    (a5X : J.space = F '' aCn ι κ L (3 / 2))
    (bBg : B.space = F '' (awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))) :
    ∃ (C : Bool → SimplicialComplex ℝ E)
      (gamma : ∀ side, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (C side).space),
      (∀ side, C side ≤ B ∧ (C side).faces.Finite ∧ (gamma side).f8 ∧
        (C side).space = F '' (awr ι κ L ''
          ({fun _ : ι => if side then (1 : ℝ) else -1} ×ˢ
            sphere (0 : κ → ℝ) (3 / 2)))) ∧
      (∀ t, t ∈ B.faces ↔ ∃ side, t ∈ (C side).faces) := by
  classical
  obtain ⟨P, hP⟩ := b.kfz (by simp) F hF hfi
    (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2))
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)) subset_rfl J.space a5X
  obtain ⟨S, H, hS, hdis, hcover⟩ := aaOX hdim P
  have kL : (Subtype.val : J.space → E) ''
      (P '' {x | (x : (ι → ℝ) × (κ → ℝ)).2 ∈ sphere (0 : κ → ℝ) (3 / 2)}) = B.space := by
    rw [bBg]
    apply Subset.antisymm
    · rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, ⟨x.property.1, hx⟩, rfl⟩, (hP x).symm⟩
    · rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      let z : sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2) :=
        ⟨x, hx.1, sphere_subset_closedBall hx.2⟩
      exact ⟨P z, ⟨z, hx.2, rfl⟩, hP z⟩
  obtain ⟨C, gamma, hC, q7⟩ := B.qVH
    hB cLZ S H hdis (hcover.trans kL)
  refine ⟨C, gamma, ?_, q7⟩
  intro side
  refine ⟨(hC side).1, (hC side).2.1, (hC side).2.2.2, ?_⟩
  rw [(hC side).2.2.1, hS side]
  apply Subset.antisymm
  · rintro y ⟨x, rfl⟩
    refine ⟨_, ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
      ⟨?_, x.property⟩, rfl⟩, ?_⟩
    · exact f7s (ι := ι) side
    · exact (hP ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
        (ciZ (ι := ι) side).property,
        sphere_subset_closedBall x.property⟩).symm
  · rintro y ⟨_, ⟨x, ⟨kH, hx⟩, rfl⟩, rfl⟩
    refine ⟨⟨x.2, hx⟩, ?_⟩
    change (P ⟨((ciZ (ι := ι) side : ι → ℝ), x.2),
      (ciZ (ι := ι) side).property, sphere_subset_closedBall hx⟩ : E) = _
    rw [hP]
    apply congrArg (F ∘ awr ι κ L)
    exact Prod.ext ((f7s (ι := ι) side).trans kH.symm) rfl
end PoincareMT.aY
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
noncomputable def cEq
    {E X : Type*} [Qc E] [Qd ℝ E] [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (S : Set X) : ℕ := by
  classical
  exact ∑ t ∈ hK.toFinset.filter (fun t => t.card = 4),
    b3m S (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
theorem aaRU
    {E X : Type*} [Qc E] [Qd ℝ E] [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (S : Set X)
    (hne : cEq K hK g S ≠ 0) :
    ∃ t ∈ K.faces, t.card = 4 ∧ b3m S (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ≠ 0 := by
  classical
  by_contra! hn
  apply hne
  unfold cEq
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨ht,ht4⟩ := Finset.mem_filter.mp ht
  exact hn t (hK.mem_toFinset.mp ht) ht4
theorem aaRT
    {E X : Type*} [Qc E] [Qd ℝ E] [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (S : Set X)
    (hzero : cEq K hK g S = 0)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    b3m S (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) = 0 := by
  classical
  exact Finset.sum_eq_zero_iff.mp hzero t
    (Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr ht,ht4⟩)
theorem aaRM
    {E X ι κ η : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X]
    [Finite κ] [Finite η]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (N : η → Set X) (sN : ∀ j, oG e (N j))
    (coO : Pairwise fun j k => Disjoint (N j) (N k))
    (hsupport : (⋃ j, N j) \ interior (g '' convexHull ℝ (t : Set E)) =
      (⋃ i, S i) \ interior (g '' convexHull ℝ (t : Set E)))
    (selected : Set η)
    (hlt : b3m (⋃ j ∈ selected, N j) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) <
      b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))) :
    cEq K hK g (⋃ j ∈ selected, N j) <
      cEq K hK g (⋃ i, S i) := by
  classical
  have abZ {s : Finset E} (hs : s ∈ K.faces) (hs4 : s.card = 4) (hne : t ≠ s) :
      b3m (⋃ j ∈ selected, N j) (g '' convexHull ℝ (s : Set E))
        (g '' intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) ≤
      b3m (⋃ i, S i) (g '' convexHull ℝ (s : Set E))
        (g '' intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
    have foB := aaRh K hg hgi ht ht4 hs hs4 hne
    have c2M : (⋃ j, N j) ∩ g '' convexHull ℝ (s : Set E) =
        (⋃ i, S i) ∩ g '' convexHull ℝ (s : Set E) := by
      ext x
      constructor
      · rintro ⟨hx,hxB⟩
        exact ⟨(hsupport.subset ⟨hx,fun hin => disjoint_left.mp foB hin hxB⟩).1,hxB⟩
      · rintro ⟨hx,hxB⟩
        exact ⟨(hsupport.symm.subset ⟨hx,fun hin => disjoint_left.mp foB hin hxB⟩).1,hxB⟩
    exact aaRP he K hK g hg hgi Q A hmap hA
      S sS hS hdis kO arx hs hs4 N sN coO c2M selected
  unfold cEq
  apply Finset.sum_lt_sum
  · intro s hs
    obtain ⟨hs,hs4⟩ := Finset.mem_filter.mp hs
    have hsK : s ∈ K.faces := hK.mem_toFinset.mp hs
    by_cases heq : t = s
    · subst s
      exact hlt.le
    · exact abZ hsK hs4 heq
  · exact ⟨t,Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr ht,ht4⟩,hlt⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qWz
    {E X ι κ γ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X]
    [Finite κ] [Finite γ] {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (P : γ → Set X) (hP : ∀ c, IsClosed (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : (⋃ i, S i) ∩ (g '' convexHull ℝ (t : Set E)) ⊆ ⋃ c, P c)
    (c : γ) (i : κ) (hci : P c ⊆ S i)
    {C : Set E} (hCT : C ⊆ convexHull ℝ (t : Set E)) (hPc : P c = g '' C)
    {n : ℕ} (L : Polygon E (n + 3)) (hLi : Function.Injective L)
    (hL : L.vH)
    (hLT : L.boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (cW : P c ∩ (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) =
      g '' L.boundary ℝ) :
    c8 (ℝ × ℝ) C (L.boundary ℝ) := by
  have hLK : L.boundary ℝ ⊆ K.space := hLT.trans
    ((intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans
      (K.convexHull_subset_space ht))
  have hLS : g '' L.boundary ℝ ⊆ S i :=
    cW.symm.subset.trans (inter_subset_left.trans hci)
  obtain ⟨x,⟨hxr,aJB⟩,atQ⟩ := qWA
    K hK g hg hgi Q A hmap hA S sS hdis alO arx ht ht4 L hLi hLT i hLS
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  have qWB : S i ∩ (g '' convexHull ℝ (t : Set E)) ⊆ ⋃ c, P c := by
    rintro y ⟨hyS,hyT⟩
    exact hcover ⟨mem_iUnion.mpr ⟨i,hyS⟩,hyT⟩
  obtain ⟨y,hyc,e1J⟩ := aaQB
    P hP aLv qWB c (cW.symm.subset hxr).1 aJB
  have f7H : y ∉ g '' L.boundary ℝ := by
    intro hy
    have auv := (cW.symm.subset hy).2
    rw [←ball.frontier_eq] at auv
    exact auv.2 e1J
  have hout : ¬ S i ⊆ g '' convexHull ℝ (t : Set E) := by
    obtain ⟨z,hzS,byN⟩ := (show (closure (S i \ (g '' convexHull ℝ (t : Set E)))).Nonempty
      from ⟨x,atQ⟩).of_closure
    exact fun h => byN (h hzS)
  let J := L.aSn hL
  have hJ := L.bew hL
  have hJs : J.space = L.boundary ℝ := L.a69 hL
  have hgL : e5 e g (L.boundary ℝ) := by
    rw [←hJs]
    exact hg.restrict_finite J hJ (hJs.subset.trans hLK)
  obtain ⟨d,q,hd,hdS,iJs,hqL⟩ :=
    (sS i).aaQC he ball.isCompact.isClosed
      P hP aLv qWB c hci (by rw [hPc]; exact image_mono hCT)
      L hL hLi hgL (hgi.mono hLK) (by rw [ball.frontier_eq]; exact cW)
      ⟨y,hyc,f7H⟩ hout
  have hcopy := hd
  obtain ⟨_,_,_,_,_,_,⟨_,⟨D,hD,hDs,_⟩,_⟩,_⟩ := hcopy
  have iPG : e5 e (sS i).map d := by
    rw [←hDs]
    exact (sS i).afd.restrict_finite D hD (hDs.subset.trans hdS)
  have hsi : InjOn (sS i).map d := by
    intro a ha b hb hab
    rw [(sS i).map_eq ⟨a,hdS ha⟩,(sS i).map_eq ⟨b,hdS hb⟩] at hab
    exact congrArg Subtype.val ((sS i).parametrization.injective (Subtype.ext hab))
  exact mLU he K hK hg hgi
    (hCT.trans (K.convexHull_subset_space ht)) hLK hd iPG hsi
    (iJs.trans hPc) hqL
end PoincareMT.aY
end
section
set_option maxHeartbeats 600000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSH
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (s : K.acf 3) (hst : (s.1 : Set E) ⊆ t)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E)))
    (i : κ) (hxS : g x ∈ S i) {O : Set X} (hO : IsOpen O) (xQ : g x ∈ O) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ y, H y ∈ S i ↔ y ∈ S i) ∧
      (∀ y ∈ g '' convexHull ℝ (t : Set E),
        H y ∈ interior (g '' convexHull ℝ (t : Set E)) ∨ H y = y) ∧
      H (g x) ∈ interior (g '' convexHull ℝ (t : Set E)) := by
  classical
  have aGG := intrinsicInterior_subset hx
  have hxQ := hmap s aGG
  obtain ⟨W,hW,hxW,cvq⟩ := qXk
    K hK g hg.continuousOn hgi ht ht4 s hst hx
  obtain ⟨N,hN,hSN,hNS,_⟩ := eZ1 S sS hdis i
  obtain ⟨G,_,hGT,_,aar,_,_,_,mD,_,_⟩ := arx s
  have dXl : A s '' convexHull ℝ (s.1 : Set E) =
      convexHull ℝ (A s '' (s.1 : Set E)) := (A s).toAffineMap.image_convexHull _
  have mMp (y : X) (hy : y ∈ (Q s).source) :
      y ∈ g '' convexHull ℝ (s.1 : Set E) ↔
        Q s y ∈ convexHull ℝ (A s '' (s.1 : Set E)) := by
    rw [←dXl]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(hA s hz).symm⟩
    · rintro ⟨z,hz,hzy⟩
      exact ⟨z,hz,(Q s).injOn (hmap s hz) hy ((hA s hz).trans hzy)⟩
  have hxG : Q s (g x) ∈ G.space := by
    obtain ⟨z,hz,hzx⟩ := aar.symm.subset
      ⟨mem_iUnion.mpr ⟨i,hxS⟩,x,aGG,rfl⟩
    rw [←hzx,(Q s).right_inv (hGT hz).2]
    exact hz
  have hAi : InjOn (A s) (convexHull ℝ (s.1 : Set E)) := by
    intro z hz w hw heq
    exact hgi (K.convexHull_subset_space s.2.1 hz) (K.convexHull_subset_space s.2.1 hw)
      ((Q s).injOn (hmap s hz) (hmap s hw) ((hA s hz).trans (heq.trans (hA s hw).symm)))
  have cLJ := (A s).toAffineMap.bYI
    (convex_convexHull ℝ (s.1 : Set E))
    ((K.nonempty_of_mem_faces s.2.1).to_set.convexHull) hAi
  have aga : Q s (g x) ∈ intrinsicInterior ℝ (convexHull ℝ (A s '' (s.1 : Set E))) := by
    have hAx : Q s (g x) = A s x := hA s aGG
    have hInt : intrinsicInterior ℝ (A s '' convexHull ℝ (s.1 : Set E)) =
        A s '' intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E)) :=
      (A s).toAffineMap.eBJ _ cLJ
    rw [hAx,←dXl,hInt]
    exact ⟨x,hx,rfl⟩
  let U := (Q s).target ∩ (Q s).symm ⁻¹' (W ∩ N)
  have hU : IsOpen U := (Q s).symm.isOpen_inter_preimage (hW.inter hN)
  have hxU : Q s (g x) ∈ U := by
    refine ⟨(Q s).map_source hxQ,?_⟩
    change (Q s).symm (Q s (g x)) ∈ W ∩ N
    rw [(Q s).left_inv hxQ]
    exact ⟨hxW,hSN hxS⟩
  obtain ⟨B,hxB,hBU,hBx,aXD,mMq,hBS,hBF⟩ := mD _ ⟨hxG,aga⟩ U hU hxU
  let T := B.trans cLQ.toHomeomorph.toOpenPartialHomeomorph
  have hT : T ∈ jz V3 :=
    ⟨(adV cLQ.toContinuousAffineMap
        isOpen_univ).comp aXD,
      mMq.comp (adV
        cLQ.symm.toContinuousAffineMap isOpen_univ)⟩
  let C := (Q s).trans T
  have hxC : g x ∈ C.source := ⟨hxQ,hxB,mem_univ _⟩
  have hC (j : ι) : (e j).symm.trans C ∈ jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hQ s j) hT
  have hCx : C (g x) = 0 := by
    change cLQ (B (Q s (g x))) = 0
    rw [hBx]
    ext j
    fin_cases j <;> rfl
  have hlocal (y : X) (hy : y ∈ C.source) : y ∈ W ∩ N := by
    have hh := (hBU hy.2.1).2
    change (Q s).symm (Q s y) ∈ W ∩ N at hh
    rwa [(Q s).left_inv hy.1] at hh
  have hCS (y : X) (hy : y ∈ C.source) : y ∈ S i ↔ C y 1 = 0 := by
    have hmem : y ∈ S i ↔ y ∈ ⋃ j, S j :=
      ⟨fun h => mem_iUnion.mpr ⟨i,h⟩,fun h => hNS.subset ⟨(hlocal y hy).2,h⟩⟩
    have hh := hBS (Q s y) hy.2.1
    rw [(Q s).left_inv hy.1] at hh
    exact hmem.trans hh
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  have hCF (y : X) (hy : y ∈ C.source) :
      y ∈ frontier (g '' convexHull ℝ (t : Set E)) ↔ C y 0 = 0 := by
    rw [ball.frontier_eq]
    exact (cvq y (hlocal y hy).1).trans
      ((mMp y hy.1).trans (hBF (Q s y) hy.2.1))
  exact aaSI e he C hC ball.isCompact.isClosed
    ball.aJn hO hxC hCx xQ hCF hCS
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem rta
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other}))) :
    let S := R ∩ wM psi ⁻¹' {theta}
    ∀ x ∈ S, ∃ T : OpenPartialHomeomorph X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell height : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          height.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ height.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ height (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ height (T y) = 0) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hcompact (t : C0) : IsCompact (R ∩ wM psi ⁻¹' {t}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (wM psi).continuous))
      (subset_univ _)
  have hdis : Disjoint (R ∩ wM psi ⁻¹' {theta})
      (R ∩ wM psi ⁻¹' {other}) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (hx.2.symm.trans hy.2)
  exact kp3 hN isClosed_frontier
    (hcompact other).isClosed cW hdis hA.isClosed
    (disjoint_interior_frontier.mono_left hAR)
    (S := R ∩ wM phi ⁻¹' {theta})
    (by
      intro x hx
      have hq : wM psi x = wM phi x := by
        simp only [bnI, nT x hx]
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hq])
    (by
      intro x hx
      obtain ⟨T, hxT, lV, ayi⟩ := hreg.gdl x hx.1
      rcases ayi with ⟨_, _, _, _, hdis⟩ | ⟨ell, height, u, v, hu, hv, huv, hS, hB⟩
      · exact (disjoint_left.mp hdis hxT hx.2).elim
      · exact ⟨T, ell, height, u, v, hxT, lV, hu, hv, huv, hS, hB⟩)
open Classical in
theorem kqh
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other}))) :
    let S := R ∩ wM psi ⁻¹' {theta}
    ∃ (s : Finset (univ : Set X0)) (F : X0 → (s → ℝ × V3))
      (K B : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X0),
      Continuous F ∧ Function.Injective F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ B ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      K.space = F '' S ∧ B.space = F '' (S ∩ frontier R) ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ z ∈ K.space, F (g z) = z) ∧ g '' K.space = S ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, q.card = 3 ∧ t ⊆ q) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      ∃ (m : ℕ) (J : Fin m → SimplicialComplex ℝ (s → ℝ × V3))
        (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (J i).space),
        (∀ i, J i ≤ B ∧ J i ≤ K ∧ (J i).faces.Finite ∧ (gamma i).f8) ∧
        Pairwise (fun i j => Disjoint (J i).space (J j).space) ∧
        (⋃ i, (J i).space) = F '' (S ∩ frontier R) ∧
        ∀ t, t ∈ B.faces ↔ ∃ i, t ∈ (J i).faces := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hcompact (t : C0) : IsCompact (R ∩ wM psi ⁻¹' {t}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (wM psi).continuous))
      (subset_univ _)
  have hlocal := rta e phi psi heR
    hA hAR nT hne hreg hN cW
  exact ab7v e a09
    heR (hcompact theta) hlocal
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
open Classical in
theorem ab3v
    {X ι : Type*} [Qb X] [T2Space X] [Nonempty X]
    (e : ι → Qa X V3) (hX : Qe (univ : Set X))
    {R S M : Set X} (he : j3 e R) (hS : Qe S)
    (hlocal : ∀ x ∈ S, ∃ T : Qa X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0))
    (fq : (S ∩ M).Nonempty) [SimplyConnectedSpace S] :
    ∃ (H : D ≃ₜ S) (j : V2 → X), e5 e j D ∧
      Topology.IsEmbedding (fun z : D => j z) ∧
      (∀ z : D, j z = (H z : X)) ∧ j '' D = S ∧
      ∀ z : D, j z ∈ M ↔ (z : V2) ∈ Q := by
  classical
  obtain ⟨s, F, K, B, g, hFc, hFi, _, hK, hBK, _, hKs, hBs,
      abw, _, hFg, hgS, hpure, k9, abz, bYG⟩ :=
    kpX
      e hX he hS hlocal
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let HS : S ≃ₜ K.space :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F S hFi.injOn)
      ((hFc.comp continuous_subtype_val).subtype_mk _)).trans
        (Homeomorph.setCongr hKs.symm)
  have hHS (x : S) : (HS x : s → ℝ × V3) = F x := rfl
  have dIr (z : K.space) : (HS.symm z : X) = g z := by
    apply hFi
    exact ((hHS (HS.symm z)).symm.trans
      (congrArg Subtype.val (HS.apply_symm_apply z))).trans (hFg z z.property).symm
  let : SimplyConnectedSpace K.space := HS.symm.toHomotopyEquiv.simplyConnectedSpace
  have bu2 : B.space.Nonempty := by
    rw [hBs]
    exact fq.image F
  have hball := mLs
    K B hK hBK hpure (by convert! abz) k9 bYG bu2
  have hD : c8 (ℝ × ℝ) D Q :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨A, hA, hAB⟩ := hD.buh hball
  obtain ⟨a, a3w, haa⟩ := hA
  let H := A.trans HS.symm
  let j := g ∘ a
  have hjH (z : D) : j z = (H z : X) := by
    exact (congrArg g (haa z).symm).trans (dIr (A z)).symm
  have aFg : MapsTo a D K.space := by
    intro y hy
    rw [← haa ⟨y, hy⟩]
    exact (A ⟨y, hy⟩).property
  have bJ1 : e5 e j D := by
    obtain ⟨P, hP, hPs, hPa⟩ := a3w
    rw [← hPs]
    exact abw.afH P hP ⟨P, hP, rfl, hPa⟩
      (by simpa only [hPs] using aFg)
  have bQV : Topology.IsEmbedding (fun z : D => j z) := by
    have hemb := (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : S → X)).comp
      H.isEmbedding
    simpa only [Function.comp_def, hjH] using hemb
  refine ⟨H, j, bJ1, bQV, hjH, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hjH ⟨z, hz⟩]
      exact (H ⟨z, hz⟩).property
    · intro hx
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      rw [hjH, H.apply_symm_apply]
  · intro z
    have hmark : g (A z) ∈ M ↔ (A z : s → ℝ × V3) ∈ B.space := by
      rw [hBs]
      constructor
      · intro hM
        have hg : g (A z) ∈ S := hgS.subset (mem_image_of_mem g (A z).property)
        exact ⟨g (A z), ⟨hg, hM⟩, hFg (A z) (A z).property⟩
      · rintro ⟨x, hx, hFx⟩
        have heq := hFi (hFx.trans (hFg (A z) (A z).property).symm)
        exact heq ▸ hx.2
    change g (a z) ∈ M ↔ (z : V2) ∈ Q
    rw [← haa z]
    exact hmark.trans (hAB z).symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem kpY.gdl
    {X ι : Type*} [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X V3}
    {R : Set X} {period : ℝ} {q : C(X, AddCircle period)} {theta : AddCircle period}
    (hreg : kpY e R q theta)
    (x : X) (hx : x ∈ R ∩ q ⁻¹' {theta}) :
    let S := R ∩ q ⁻¹' {theta}
    ∃ T : OpenPartialHomeomorph X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) := by
  classical
  let x' : R := ⟨x, hx.1⟩
  by_cases hxB : x ∈ frontier R
  · obtain ⟨a, psi, ell, u, v, T, _, hu, hv, huv, hxT, _, _, lV,
      wD, hmark, _, oW⟩ := hreg.2 x' hxB hx.2
    refine ⟨T, hxT, lV, Or.inr ⟨ell, psi, u, v, hu, hv, huv, ?_, hmark⟩⟩
    intro y hy
    constructor
    · intro hyS
      exact ⟨(oW ⟨y, hyS.1⟩ hy).mp hyS.2, (wD y hy).mp hyS.1⟩
    · rintro ⟨hz, hpos⟩
      have hyR := (wD y hy).mpr hpos
      exact ⟨hyR, (oW ⟨y, hyR⟩ hy).mpr hz⟩
  · obtain ⟨a, ell, v, T, _, hv, hxT, _, lV, _, oW⟩ := hreg.1 x' hx.2
    let B := T.restrOpen (interior R) isOpen_interior
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr hxB
    refine ⟨B, ⟨hxT, aga⟩, ?_, Or.inl ⟨ell, v, hv, ?_, ?_⟩⟩
    · intro i
      apply (amL _).mpr
      exact ((amL _).mp (lV i)).mono
        ((e i).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
    · intro y hy
      have hyR := interior_subset hy.2
      exact ⟨fun hyS => (oW ⟨y, hyR⟩ hy.1).mp hyS.2,
        fun hz => ⟨hyR, (oW ⟨y, hyR⟩ hy.1).mpr hz⟩⟩
    · exact disjoint_interior_frontier.mono_left (fun _ hy => hy.2)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "Q2" => Metric.sphere (0 : V2) 1
open Classical in
theorem abZJ
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (J : Bool → SimplicialComplex ℝ (s → ℝ × V3))
      (aHC : K.space ≃ₜ v7 phi theta) (g : (s → ℝ × V3) → X)
      (j : ∀ side, Q2 ≃ₜ cp4 phi theta F0 (aQb side))
      (gamma : ∀ side, Q2 ≃ₜ (J side).space),
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      K.space = F '' v7 phi theta ∧
      A.space = F '' (v7 phi theta ∩ frontier R) ∧
      (∀ x : v7 phi theta, (aHC.symm x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (aHC z : X) = g z) ∧
      e5 e g K.space ∧
      (∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ A.space) ∧
      (∀ t ∈ K.faces, (∀ w ∈ t, w ∈ A.vertices) → t ∈ A.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset (s → ℝ × V3) | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if ∃ side, t ∈ (J side).faces then 1 else 2) ∧
      (∀ w ∈ K.vertices, IsConnected (K.link w).space) ∧
      (v7 phi theta).Nonempty ∧
      (∀ side, J side ≤ A ∧ J side ≤ K ∧ (J side).faces.Finite) ∧
      Pairwise (fun a b => Disjoint (J a).space (J b).space) ∧
      (⋃ side, (J side).space) = A.space ∧
      (∀ t, t ∈ A.faces ↔ ∃ side, t ∈ (J side).faces) ∧
      (∀ side, (J side).space = Set.range
        (fun z : cp4 phi theta F0 (aQb side) => F (z.val : X))) ∧
      (∀ side, (gamma side).f8 ∧ (gamma side).symm.f8) ∧
      ∀ side x, (gamma side x : s → ℝ × V3) = F ((j side x).val : X) := by
  classical
  obtain ⟨s, F, K, A, aHC, g, hFc, hF, hFi, hK, hAK, hA, hKs, hAs,
    hHF, hHg, abw, hmark, kL, hpure, aKZ, abz, hSne⟩ :=
    gXT e d phi jw F0 heN cW hAB aij
  obtain ⟨J, hJA, hdis, hcover, q7, hJs, j, gamma, kN, hval⟩ :=
    abZK
      hd phi jw theta F0 F hFc hF (hFi.mono (bw0 phi theta)) A hA hAs
  refine ⟨s, F, K, A, J, aHC, g, j, gamma, hFc, hF, hFi, hK, hAK, hA,
    hKs, hAs, hHF, hHg, abw, hmark, kL, hpure, ?_, abz, hSne, ?_,
    hdis, hcover, q7, hJs, kN, hval⟩
  · intro t ht htc
    rw [aKZ t ht htc, q7 t]
    split_ifs <;> rfl
  · intro side
    exact ⟨(hJA side).1, (hJA side).1.trans hAK, (hJA side).2⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
theorem bw9.i24 (P : bw9 st R F) :
    (∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, s ⊆ t ∧ t.card = 3) ∧
    (∀ s ∈ P.model.boundary.faces, s.card = 2 →
      (P.model.boundary.aaQ s).vertices.ncard = 2) ∧
    ∀ p ∈ P.model.boundary.vertices, IsConnected (P.model.boundary.aaQ {p}).space :=
  P.model.aciG
theorem bw9.ks1 (P : bw9 st R F) (O : aqA st.Carrier) :
    ∃ (number : (P.model.sample → ℝ × V3) → ℕ)
      (sign : Finset (P.model.sample → ℝ × V3) → ZMod 2),
      InjOn number P.model.boundary.vertices ∧
      ∀ t ∈ P.model.boundary.faces, t.card = 3 →
        ∀ u ∈ P.model.boundary.faces, u.card = 3 → t ≠ u →
          ∀ s : Finset (P.model.sample → ℝ × V3), s.card = 2 → s ⊆ t → s ⊆ u →
            (sign t + aqM number t s) +
              (sign u + aqM number u s) = 1 :=
  P.model.ks1 O
noncomputable def bw9.i25 (P : bw9 st R F)
    (b : Bool) : C(Q2, P.model.boundary.space) :=
  (ContinuousMap.inclusion (SimplicialComplex.zV (P.bwS b))).comp
    (P.parametrization b : C(Q2, (P.aia b).space))
theorem bw9.acBr (P : bw9 st R F)
    (b : Bool) : ¬ (P.i25 b).Nullhomotopic := by
  intro hn
  exact P.essential b (hn.comp_right P.model.originalProjection)
theorem bw9.acBo
    (P : bw9 st R F) (O : aqA st.Carrier) :
    ∃ C : P.model.boundary.lJ.pZ.ConnectedComponent,
      (∀ b, P.aia b ≤ P.model.boundary.abX C) ∧
      (P.model.boundary.abX C).aiu = 0 := by
  classical
  let K := P.model.boundary
  have hK : K.faces.Finite := P.model.finite.subset P.model.boundary_le
  obtain ⟨hpure, k9, abz⟩ := P.i24
  obtain ⟨number, sign, aBt, hsign⟩ := P.ks1 O
  obtain ⟨C, hC, hcount⟩ := K.aciJ hK
    (fun s hs ↦ by obtain ⟨t, ht, hst, hc⟩ := hpure s hs; exact ⟨t, ht, hc, hst⟩)
    (by intro v hv; simpa only [← K.aYo] using abz v hv)
    (by intro s hs hc
        have h := k9 s hs hc
        rw [K.a7d, hc] at h
        exact h)
    number aBt sign hsign P.i25
    P.acBr P.model.gUF.1
  refine ⟨C, ?_, hcount⟩
  intro b
  apply K.bYR (P.aia b) (K.abX C)
    (P.bwS b) (K.aqj C)
  intro x hx
  obtain ⟨u, hu⟩ := (P.parametrization b).surjective ⟨x, hx⟩
  have hv := hC b u
  change (P.parametrization b u : P.model.sample → ℝ × V3) ∈ _ at hv
  simpa only [hu] using hv
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyt
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (e : ι → Qa X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    {R : Set X} (period : Circle ≃ₜ Q) {l d : ℝ} (hd : 0 < d) (oT : 4 * d < l)
    (A : Fin 2 → Set P2) (B : ∀ k, azb l d (A k))
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (hdis : Disjoint (A 0) (A 1))
    (f₀ : P2 → X) (hf₀ : e5 e f₀ Ann)
    (hfR : MapsTo f₀ Ann R)
    (rim : C(Q, R)) (anv : ¬ rim.Nullhomotopic)
    (lW : ∀ u : Q, f₀ (ab3 false (period.symm u)) = (rim u : X))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU l d))
    (hτR : MapsTo τ (aeU l d) R)
    (abD : ∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qf (4 * l)) = (w.2 : Qf (4 * l)))
    (hvalue : ∀ (k : Fin 2) (t : ℝ) (_ht : t ∈ Icc 0 (4 * l)) (u : Icc (-d) d),
      f₀ ((B k).chart ⟨aen l (by linarith) ((t : Qf (4 * l)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, t)) :
    (∀ k, closure (B k).outer.inside ⊆
      {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1}) ∨
      ∃ j : Fin 2, aeD 8 1 ⊆ (B j.rev).outer.inside ∧
        closure (B j.rev).outer.inside ⊆ (B j).inner.inside := by
  have aIE (j : Fin 2)
      (he : aeD 8 1 ⊆ (B j).outer.inside)
      (hc : closure (B j.rev).outer.inside ⊆
        {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1}) : False :=
    anv (acyu e lV period hd oT
      A B j hA he hc f₀ hf₀ hfR rim lW τ hτ hτR abD hvalue)
  rcases (Annuli.ehW (B 0) (hA 0)).2.2.2 with he₀ | hc₀
  · have eSr : aeD 8 1 ⊆ (B 0).outer.inside :=
      fun x hx ↦ (B 0).nested (subset_closure (he₀ hx))
    rcases (Annuli.ehW (B 1) (hA 1)).2.2.2 with he₁ | hc₁
    · have he₁' : aeD 8 1 ⊆ (B 1).outer.inside :=
        fun x hx ↦ (B 1).nested (subset_closure (he₁ hx))
      rcases Annuli.mTP (B 0) (B 1) hdis with hn | hn | hh
      · exact Or.inr ⟨0, he₁', hn⟩
      · exact Or.inr ⟨1, eSr, hn⟩
      · have hx : (4, 4) ∈ aeD 8 1 := by norm_num [aeD]
        exact (disjoint_left.mp hh (subset_closure (eSr hx))
          (subset_closure (he₁' hx))).elim
    · exact (aIE 0 eSr hc₁).elim
  · rcases (Annuli.ehW (B 1) (hA 1)).2.2.2 with he₁ | hc₁
    · have he₁' : aeD 8 1 ⊆ (B 1).outer.inside :=
        fun x hx ↦ (B 1).nested (subset_closure (he₁ hx))
      exact (aIE 1 he₁' hc₀).elim
    · refine Or.inl ?_
      intro k
      fin_cases k
      · exact hc₀
      · exact hc₁
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
theorem aLz.mOY
    (D : aLz step K₀ A₀ j R wS)
    (fq : A₀.space = frontier K₀.space)
    (a b : D.K.space) (hab : a ≠ b) (hpair : D.projected a = D.projected b)
    (aRV : D.projected a ∈ interior (s.projection ⁻¹' R))
    {W : Set s.Carrier} (amu : IsOpen W) (haW : D.projected a ∈ W)
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : cjy step D.K D.endpoint R a b W ε) (Small : Set t.Carrier),
      Qe Small ∧ Qe (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W ∧
      D.projected a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      (∀ u, EqOn (N.ambient u) id (D.endpoint '' D.K.space \ Small)) ∧
      ∀ x y : D.K.space, x ≠ y →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) =
          (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint y)) →
        (step.projection ∘ step.inclusion) (N.ambient 1 (D.endpoint x)) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ N.ambient 1 '' Small) →
        ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
          (N.ambient 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ W := by
  have kZ : ∀ x ∈ D.K.space,
      D.endpoint x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ frontier D.K.space := by
    intro x hx
    rw [D.ayU, ← fq]
    exact (D.states D.length).proper x hx
  obtain ⟨N⟩ := step.acxI D.a9B
    (D.states D.length).bnz (D.states D.length).embedding kZ
    a b hab hpair aRV amu haW ε hε
  obtain ⟨Small, biS, aFL, dhk, hcenter, hfix, mD⟩ :=
    N.iTZ amu hW
  exact ⟨N, Small, biS, aFL, dhk, hcenter, hfix, mD⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
theorem acp5
    {X : Type*} {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (H : closure B₁.inner.inside ≃ₜ closure B₀.inner.inside)
    {f a v : P2 → X}
    (hfi : InjOn f (closure B₁.inner.inside))
    (hai : Function.Injective (fun x : m9 L d ↦ a x))
    (hvi : ∀ x : closure B₁.inner.inside, v (H x) = f x)
    (hva : ∀ p : m9 L d, v (B₀.chart p) = a p)
    (p8 : ∀ (p : m9 L d) (hp : depth L p = d),
      (H ⟨B₁.chart p, (B₁.inner.aK1
        B₁.aGu B₁.aGv).1 ((B₁.beE p).mpr hp)⟩ : P2) =
          B₀.chart p)
    (duk : ∀ p : m9 L d, depth L p = d → a p = f (B₁.chart p))
    (kS : ∀ p : m9 L d, a p ∈ f '' closure B₁.inner.inside → depth L p = d) :
    InjOn v (closure B₀.outer.inside) := by
  have hrep (x : P2) (hx : x ∈ closure B₀.outer.inside) :
      (∃ y : closure B₁.inner.inside, (H y : P2) = x) ∨
      (∃ p : m9 L d, (B₀.chart p : P2) = x) := by
    by_cases hin : x ∈ closure B₀.inner.inside
    · exact Or.inl ⟨H.symm ⟨x, hin⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩
    · have hxA : x ∈ A₀ := B₀.carrier.symm.subset ⟨hx, fun hh ↦ hin (subset_closure hh)⟩
      exact Or.inr ⟨B₀.chart.symm ⟨x, hxA⟩, congrArg Subtype.val (B₀.chart.apply_symm_apply _)⟩
  have mD (y : closure B₁.inner.inside) (p : m9 L d)
      (h : f y = a p) : (H y : P2) = B₀.chart p := by
    have hd := kS p ⟨y, y.property, h⟩
    let z : closure B₁.inner.inside := ⟨B₁.chart p,
      (B₁.inner.aK1 B₁.aGu B₁.aGv).1
        ((B₁.beE p).mpr hd)⟩
    have hyz : y = z := Subtype.ext (hfi y.property z.property (h.trans (duk p hd)))
    rw [hyz]
    exact p8 p hd
  intro x hx y hy hxy
  rcases hrep x hx with ⟨u, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases hrep y hy with ⟨w, rfl⟩ | ⟨q, rfl⟩
  · rw [hvi, hvi] at hxy
    exact congrArg (fun z : closure B₁.inner.inside ↦ (H z : P2))
      (Subtype.ext (hfi u.property w.property hxy))
  · rw [hvi, hva] at hxy
    exact mD u q hxy
  · rw [hva, hvi] at hxy
    exact (mD w p hxy.symm).symm
  · rw [hva, hva] at hxy
    exact congrArg (fun z : m9 L d ↦ (B₀.chart z : P2)) (hai hxy)
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acup
    {E X ι : Type} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X) (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K J : SimplicialComplex ℝ E) (hJK : J ≤ K) (hJ : J.faces.Finite)
    (g : E → X) (N : Set X) (hgi : InjOn g K.space)
    (hg : ContinuousOn g J.space) (cW : MapsTo g J.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y))) :
    ∃ (number : J.vertices ↪ ℕ)
      (sign : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
      ∀ t u : Triangle J.lJ.toPreAbstractSimplicialComplex, t ≠ u →
        ∀ a : Edge J.lJ.toPreAbstractSimplicialComplex,
          a.val ⊆ t.val → a.val ⊆ u.val →
          (sign t + aqM number t.val a.val) +
            (sign u + aqM number u.val a.val) = 1 := by
  let charts := {D : Qa X V3 |
    ∀ i, (e i).symm.trans D ∈ jz V3}
  let q : charts → Qa X V3 := Subtype.val
  have hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3 :=
    fun H D => e1u e hcover lV H D H.property D.property
  obtain ⟨label, agN⟩ := rAF O q hq
  let pull (D : charts) : C({z : J.space | g z ∈ D.val.source}, D.val.source) :=
    ⟨fun z => ⟨g z.val, z.property⟩,
      (hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.val.property)).subtype_mk _⟩
  let labels (D : charts) := LocallyConstant.comap (pull D) (label D)
  exact fvq e K J hJK hJ g N hgi cW ac6
    hq labels (fun H D z hH hD => agN H D (g z) hH hD)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem ackL
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X) {S : Set X} [Nonempty S]
    (A : amA.bBp P2 S ι)
    (hPL : ∀ i j, A.transition i j ∈ jz C3)
    (b : Qa S P2) (hb : b.source = univ)
    (coX : ∀ i, (bVj A i).symm.trans b ∈ jz P2) :
    ∃ a : ι → S → SignTypeˣ,
      (∀ i, ContinuousOn (a i) (A.baseSet i)) ∧
      ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
        a j x = A.dtc i j x * a i x := by
  obtain ⟨ambient, bpR⟩ := ackM O A hPL
  obtain ⟨label, agN⟩ := ackE (bVj A)
    (fun i j => ndJ A i j (hPL i j)) b hb coX
  let tangent (i : ι) : LocallyConstant (A.baseSet i) SignTypeˣ :=
    LocallyConstant.map (fun s => Units.mk0 s.val s.property) (label i)
  have aks : ∀ i j (x : S) (hi : x ∈ A.baseSet i) (hj : x ∈ A.baseSet j),
      (tangent j ⟨x, hj⟩ : SignType) =
        aIV (dKr A i j)
          (d0z _ (hPL i j) _)
          ⟨A.coordinate i x, A.cEY i j x ⟨hi, hj⟩⟩ *
            (tangent i ⟨x, hi⟩ : SignType) := by
    intro i j x hi hj
    exact (agN i j x hi hj).trans
      (congrArg (fun s => s * (tangent i ⟨x, hi⟩ : SignType))
        (ackN A hPL i j x ⟨hi, hj⟩))
  obtain ⟨a, ha, _, lV⟩ :=
    ackC A hPL ambient tangent bpR aks
  exact ⟨a, ha, lV⟩
theorem ackJ
    {X : Type} {ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X) {S : Set X} [Nonempty S]
    (A : amA.bBp P2 S ι)
    (hPL : ∀ i j, A.transition i j ∈ jz C3)
    (b : Qa S P2) (hb : b.source = univ)
    (coX : ∀ i, (bVj A i).symm.trans b ∈ jz P2) :
    ∃ E : S → Qa X C3,
      (∀ x : S, (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0)) ∧
      ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E j y).2) V := by
  obtain ⟨a, ha, lV⟩ := ackL O A hPL b hb coX
  exact A.rcQ a ha lV
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU.bY0
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciH
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3}
    {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → M}
    {r : M → ℝ} {C R : Set M} {st : Stage e S g r C}
    (N : bY0 st R) (hS : S.space = afx.source)
    (cW : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ frontier R)
    (f : C(afx.source, R))
    (hgf : ∀ x : afx.source, g x = (f x : M))
    (anv : ∀ b, ¬ (a8s f b).Nullhomotopic)
    (F : Bool → Set M) (hF : Disjoint (F false) (F true))
    (hmark : ∀ (b : Bool) (u : Q2), g (afx.endpoint b, u) ∈ F b) :
    ∃ (a : Bool → V2 → (N.sample → ℝ × V3)) (gamma : Bool → C(Q2, N.boundary.space)),
      (∀ b, fF (a b) Q2) ∧
      (∀ b, InjOn (a b) Q2) ∧
      (∀ (b : Bool) (u : Q2), (gamma b u : N.sample → ℝ × V3) = a b u) ∧
      (∀ b, ¬ (N.originalProjection.comp (gamma b)).Nullhomotopic) ∧
      (∀ b, a b '' Q2 ⊆ range (fun u =>
        (N.ejV hS cW b u : N.sample → ℝ × V3))) ∧
      Disjoint (a false '' Q2) (a true '' Q2) := by
  classical
  have hex (b : Bool) :
      ∃ (a : V2 → (N.sample → ℝ × V3)) (gamma : C(Q2, N.boundary.space)),
        fF a Q2 ∧ InjOn a Q2 ∧
        (∀ u : Q2, (gamma u : N.sample → ℝ × V3) = a u) ∧
        ¬ (N.originalProjection.comp gamma).Nullhomotopic ∧
        a '' Q2 ⊆ range (fun u =>
          (N.ejV hS cW b u : N.sample → ℝ × V3)) := by
    obtain ⟨n, P, hPB, hinj, hP, eP9, hnon⟩ :=
      N.acit hS cW f hgf anv b
    obtain ⟨H, hH, _, _⟩ := kia P hP hinj
    obtain ⟨a, ha, hHa⟩ := hH
    let inc : C(P.boundary ℝ, N.boundary.space) := ContinuousMap.inclusion hPB
    let gamma : C(Q2, N.boundary.space) := inc.comp ⟨H, H.continuous⟩
    have hai : InjOn a Q2 := by
      intro x hx y hy hxy
      have hval : H ⟨x, hx⟩ = H ⟨y, hy⟩ := by
        apply Subtype.ext
        rw [hHa, hHa]
        exact hxy
      exact congrArg Subtype.val (H.injective hval)
    have hg : ¬ (N.originalProjection.comp gamma).Nullhomotopic := by
      intro hn
      have heq : (N.originalProjection.comp gamma).comp ⟨H.symm, H.symm.continuous⟩ =
          N.originalProjection.comp inc := by
        ext x
        change (N.originalProjection (inc (H (H.symm x))) : M) =
          (N.originalProjection (inc x) : M)
        rw [H.apply_symm_apply]
      exact hnon (heq ▸ hn.comp_left ⟨H.symm, H.symm.continuous⟩)
    refine ⟨a, gamma, ha, hai, hHa, hg, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← hHa ⟨u, hu⟩]
    exact eP9 (H ⟨u, hu⟩).property
  choose a gamma ha hai kN hnon hsub using hex
  refine ⟨a, gamma, ha, hai, kN, hnon, hsub, ?_⟩
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu⟩ := hsub false hx
  obtain ⟨v, hv⟩ := hsub true hy
  have heq : N.ejV hS cW true v =
      N.ejV hS cW false u := Subtype.ext (hv.trans hu.symm)
  exact disjoint_left.mp (N.aciF hS cW F hF hmark)
    ⟨u, rfl⟩ ⟨v, heq⟩
end Geometry.aaU.bY0
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem acia :
    ∃ W : Set R, IsOpen W ∧
      (∀ (z : V2) (hz : z ∈ D), (⟨j z, T.dKe hz⟩ : R) ∈ W) ∧
      (Subtype.val : R → X) '' W ⊆ (fun x => (T.inverse x : X)) ''
        (⋃ p : (T.marked 2).vertices, T.ad3 {(p : T.index → ℝ × V3)}) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  obtain ⟨O, hO, hDO, hON⟩ := T.ambient.f5U (T.arG 2)
  let W : Set R := (fun x : R => T.graph x) ⁻¹' O
  have hW : IsOpen W := hO.preimage (T.b7Y.comp continuous_subtype_val)
  refine ⟨W, hW, ?_, ?_⟩
  · intro z hz
    apply hDO
    exact T.beI.symm.subset ⟨j z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hFx : T.graph x ∈ (T.marked 0).space :=
      T.dZX.symm.subset ⟨x, x.property, rfl⟩
    have rwQ := hON ⟨hx, SimplicialComplex.zV (T.arG 0) hFx⟩
    rw [T.ambient.cVy] at rwQ
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp rwQ
    refine ⟨T.graph x, mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxp, hFx⟩⟩, ?_⟩
    have hxC : (x : X) ∈ T.neighborhood := interior_subset (T.cWG x.property)
    change (T.inverse (T.graph x) : X) = (x : X)
    rw [← T.dFC ⟨x, hxC⟩, T.inverse_eq (T.model ⟨x, hxC⟩),
      T.model.symm_apply_apply]
theorem ab1B [T2Space X] :
    ∃ P : uY e R j, ∃ W : Set R, IsOpen W ∧
      (∀ (z : V2) (hz : z ∈ D), (⟨j z, T.dKe hz⟩ : R) ∈ W) ∧
      (Subtype.val : R → X) '' W ⊆ P.map '' (D ×ˢ I) := by
  obtain ⟨P, aZv⟩ := T.ab11
  obtain ⟨W, hW, hcenter, himage⟩ := T.acia
  exact ⟨P, W, hW, hcenter, aZv.symm ▸ himage⟩
end PoincareMT.aY.aoJ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
open PoincareMT.aY.aqa
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem acCW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hconn : IsConnected K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (hzero : K.aiu = 0)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (a1a : Finset E → ZMod 2)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1) :
    Nonempty (aGT 64 K) := by
  let : Fintype K.faces := hK.fintype
  let : Fintype K.vertices := (K.asy hK).fintype
  let : Fintype K.aaB.faces := K.buk.fintype
  obtain ⟨P, hP, D, hD, _, _, j8⟩ :=
    acCX K hconn hpure k9 abz hzero
  let : Fintype (ayD K P D) := Fintype.ofFinite _
  obtain ⟨labels, ⟨A⟩⟩ := j8
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, htc⟩ := hpure s hs
    exact htc ▸ Finset.card_le_card hst
  exact ⟨A.acCY hbound
    (A.acCZ hpure number aBt a1a hcancel)⟩
theorem acC0
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hconn : IsConnected K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (hzero : K.aiu = 0)
    (number : K.vertices ↪ ℕ)
    (sigma : PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex → ZMod 2)
    (hcancel : ∀ (t u : PreAbstractSimplicialComplex.afK.Triangle
        K.lJ.toPreAbstractSimplicialComplex), t ≠ u →
      ∀ s : Edge K.lJ.toPreAbstractSimplicialComplex,
        s.val ⊆ t.val → s.val ⊆ u.val →
        (sigma t + aqM number t.val s.val) +
          (sigma u + aqM number u.val s.val) = 1) :
    Nonempty (aGT 64 K) := by
  obtain ⟨label, sign, agN, hsign⟩ := dO.gUq K number sigma hcancel
  apply acCW K hK hconn hpure
    k9 abz hzero label agN sign
  intro T hT U hU hTc hUc hne a b hab ha hb
  exact hsign T hT hTc U hU hUc hne {a, b} (by simp [hab]) ha hb
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
open Classical in
theorem j3.rER
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {N : Set X0} (he : j3 e N) (hN : Qe N)
    (x : X0) (hx : x ∈ frontier N) :
    ∃ (s : Finset N) (phi : X0 → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X0)
      (H : J.space ≃ₜ _root_.connectedComponentIn (frontier N) x),
      Continuous phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ IsConnected J.space ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ J.vertices, IsConnected (J.aaQ {p}).space) ∧
      e5 e g J.space ∧
      (∀ z : J.space, (H z : X0) = g z) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧
      ∃ (number : J.vertices ↪ ℕ)
        (sigma : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
        ∀ t u : Triangle J.lJ.toPreAbstractSimplicialComplex,
          t ≠ u → ∀ a : Edge J.lJ.toPreAbstractSimplicialComplex,
          a.val ⊆ t.val → a.val ⊆ u.val →
          (sigma t + aqM number t.val a.val) +
            (sigma u + aqM number u.val a.val) = 1 := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have bg0 : N.Nonempty := ⟨x, he.closed.frontier_subset hx⟩
  obtain ⟨s, phi, K, A, H, g, HB, n, pick, S,
      jw, aDI, hK, hAK, hA, _, _, _, hH, hgc, hg, abw, hHB, _, fq,
      ac6, hpure, k9, abz, hn, hS, oL, hdisjoint, aqt, aaW⟩ :=
    he.gbK hN bg0 isClosed_empty isClosed_frontier
      (by simp) (empty_union _).symm ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (oL.symm ▸ hx)
  have hSi : S i = _root_.connectedComponentIn (frontier N) x :=
    ((aqt i).2.2.2.1 x hi).symm
  let J := A.abX (pick i)
  have hJA : J ≤ A := A.aqj (pick i)
  have hJK : J ≤ K := hJA.trans hAK
  have hJ : J.faces.Finite := hA.subset hJA
  have hJS : J.space ⊆ K.space := SimplicialComplex.zV hJK
  have hgi : InjOn (fun z ↦ (g z : X0)) K.space := by
    intro u hu v hv huv
    have hh : H.symm ⟨u, hu⟩ = H.symm ⟨v, hv⟩ :=
      Subtype.ext ((hg ⟨u, hu⟩).symm.trans (huv.trans (hg ⟨v, hv⟩)))
    exact congrArg Subtype.val (H.symm.injective hh)
  have cW : MapsTo (fun z ↦ (g z : X0)) J.space (frontier N) := by
    intro z hz
    exact (fq z (hJS hz)).mpr (SimplicialComplex.zV hJA hz)
  obtain ⟨number, sigma, hcancel⟩ := acCE
    e hcover lV K J hJK hJ (fun z ↦ (g z : X0)) N hgi
    (abw.continuousOn.mono hJS) cW ac6
  obtain ⟨HC, hHC⟩ := (aqt i).2.2.2.2.2
  refine ⟨s, phi, J, fun z ↦ g z, HC.trans (Homeomorph.setCongr hSi),
    jw, aDI, hJ, (A.bD4 (pick i)).isConnected,
    A.ehs (pick i) hpure, ?_, ?_,
    (aqt i).2.2.2.2.1, hHC, ?_, number, sigma, hcancel⟩
  · intro t ht htc
    rw [A.cEA (pick i) ht 3]
    exact k9 t (hJA ht) htc
  · intro p hp
    rw [A.cVQ (pick i) hp]
    exact abz p (hJA hp)
  · intro z hz
    change phi (g z) = z
    rw [hg ⟨z, hJS hz⟩, ← hH (H.symm ⟨z, hJS hz⟩), H.apply_symm_apply]
end PoincareMT.aY
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.a66
open M25.abJ
theorem iKi
    {A B C : l5.{u}} (S : a66 A B C)
    (hS : ca5) (hD : cgn)
    (hA : Nonempty (Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞))
    (hB : Nonempty (Diffeomorph (𝓡 3) (𝓡 3) B.carrier aBi ∞)) :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) C.carrier aBi ∞) := by
  obtain ⟨dA⟩ := hA
  obtain ⟨dB⟩ := hB
  obtain ⟨EA, bL6, agt, c9v, hEA⟩ :=
    S.aP1.qDO dA hS hD
  obtain ⟨EB, bPd, am1, j9P, hEB⟩ :=
    S.aYi.qDO dB hS hD
  exact S.z6r
    EA bL6 agt c9v hEA EB bPd am1 j9P hEB hD
end PoincareMT.a66
namespace PoincareMT.M74
open M25.abJ
theorem z44
    (hS : ca5) (hD : cgn) :
    j9w.{u} :=
  z6P
    (fun _ _ _ S hA hB => S.iKi hS hD hA hB)
end PoincareMT.M74
end
