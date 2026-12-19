/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part344
import PoincareCore.Part347
import PoincareCore.Part345
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => IsCompact
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => FundamentalGroup
local notation:max "Qg" => Continuous
local notation:max "Qh" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem qxE
    (data : ayn M P p e) (i : Fin 3)
    {v : E3} (hv : ‖v‖ = 1) {b : Real}
    (kH : (v = (M.v : E3) ∧ b = data.ends.adT) ∨
      (v = -(M.v : E3) ∧ b = -data.ends.adM))
    (fq : ∀ x ∈ sphere (0 : E2) 1,
      inner Real v (data.toalJ.aa7 (data.am9 i x)) = b)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (a4m : ∀ y, inner Real v (Q y) = inner Real v y)
    (bGq : ∃ K : Set E3, Qb K ∧ ∀ y ∉ K, Q y = y)
    {ε : Real} (hε : 0 < ε) (T : Qa (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      Q (data.toalJ.aa7 (T (q, t))) =
        (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = data.am9 i '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ data.am9 i '' ball 0 1) :
    ∃ l s : Real, ∃ hs : s < 0, l < b ∧
      ∃ B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v),
      ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, Qb K ∧ ∀ y ∉ K, F y = y) ∧
        (∃ τ : Real, 0 < τ ∧ ∀ y, b - τ ≤ inner Real v y → F y = Q y) ∧
        B '' sphere (0 : Hemisphere.Plane v) 1 = range γ ∧
        F '' ((fun q : S2 => data.toalJ.aa7 q) ''
          data.toalJ.a8e i) =
          (agE hv l s hs.ne B '' ah3 v) ∪
            aYk (range γ) l b := by
  let m : S2 → E3 := fun q => data.toalJ.aa7 q
  let m' : S2 → E3 := Q ∘ m
  obtain ⟨h, b₀, q, C, aAg, hh, hq, hqb, hB, hunique, xO,
    l7, hC0, hCq, hC, hCi, zF⟩ := qxs data i
  let x : E2 := EuclideanSpace.single 0 1
  have hx : x ∈ sphere (0 : E2) 1 := by simp [x]
  have ahw := data.ends.bwz
  have aRQ : b₀ = b ∧ h = (fun z => inner Real v (m z)) := by
    rcases kH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases aAg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · have hb₁ := hB x hx
        have hb₂ := fq x hx
        simp only [Pi.neg_apply] at hb₁
        linarith
    · rcases aAg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hb₁ := hB x hx
        have hb₂ := fq x hx
        rw [inner_neg_left] at hb₂
        dsimp only at hb₁
        linarith
      · refine ⟨rfl, ?_⟩
        funext z
        exact (inner_neg_left (M.v : E3) (m z)).symm
  obtain ⟨hb, zOM⟩ := aRQ
  subst b₀
  have dTT : h = (fun z => inner Real v (m' z)) := by
    rw [zOM]
    funext z
    exact (a4m (m z)).symm
  have hm' : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ m' := by
    let J := data.toalJ.aa7.trans Q
    have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q : S2 => (q : E3)) := contMDiff_coe_sphere
    apply bj0 (J.contMDiff.comp hcoe)
      (J.injective.comp Subtype.val_injective)
    intro z
    change Injective (mfderiv (𝓡 2) (𝓡 3) (J ∘ (fun q : S2 => (q : E3))) z)
    rw [mfderiv_comp z (J.contMDiff.mdifferentiable (by simp) _)
      (hcoe.mdifferentiable (by simp) z)]
    exact (J.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere z)
  rw [dTT] at hqb hunique xO l7 zF
  have hB' : ∀ x ∈ sphere (0 : E2) 1, inner Real v (m' (data.am9 i x)) = b := by
    intro x hx
    exact (a4m _).trans (fq x hx)
  obtain ⟨l, s, hs, hl, B, K, hK, N, mvo, efa, ⟨τ, hτ, c26⟩, dsp⟩ :=
    zOu hm' hv (data.am9 i)
      (data.cvS i) hq hqb hB' hunique (data.aZa i) xO
      l7 C hC0 hCq hC hCi zF hε T hTs γ cUA hTc bwA
  obtain ⟨KQ, hKQ, a16⟩ := bGq
  refine ⟨l, s, hs, hl, B, Q.trans N, ⟨KQ ∪ K, hKQ.union hK, ?_⟩, ?_, mvo, ?_⟩
  · intro y hy
    change N (Q y) = y
    rw [a16 y (fun hh => hy (Or.inl hh)), efa y (fun hh => hy (Or.inr hh))]
  · refine ⟨τ, hτ, ?_⟩
    intro y hy
    change N (Q y) = Q y
    exact c26 _ (by rw [a4m]; exact hy)
  · rw [← data.cir i]
    change (N ∘ Q) '' (m '' _) = _
    rw [eAr]
    simpa only [m', image_image, Function.comp_apply] using dsp
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem qru
    (d : alJ M P p e) (q : S2)
    (hq : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) q = 0) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun y : S2 => d.model y 2) q = 0 := by
  let h : S2 → Real := fun y => inner Real (M.v : E3) (d.aa7 y)
  let J : Real → Real := fun z =>
    (z - inner Real (M.v : E3) (g p)) / d.scale + d.model (d.ap8 0) 2
  have hJ : ContDiff Real ∞ J := by dsimp [J]; fun_prop
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (d.aa7.contMDiff.comp (contMDiff_coe_sphere (n := 2)))
  have hcomp : (fun y : S2 => d.model y 2) = J ∘ h := by
    funext y
    change d.model y 2 =
      (inner Real (M.v : E3) (d.transport (d.model y)) -
        inner Real (M.v : E3) (g p)) / d.scale + d.model (d.ap8 0) 2
    rw [d.bUz]
    field_simp [d.iO.ne']
    ring
  rw [hcomp, mfderiv_comp q ((hJ.contMDiff _).mdifferentiableAt (by simp))
    ((hh q).mdifferentiableAt (by simp)), hq]
  ext x
  simp
theorem zCk
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Icc (-ε) ε, t ≠ 0 → ∀ q : S2,
      inner Real (M.v : E3) (d.aa7 q) = inner Real (M.v : E3) (g p) + t →
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y : S2 => inner Real (M.v : E3) (d.aa7 y)) q ≠ 0 := by
  rcases d.aqJ with oq | oq
  · have hcenter := fq0 d oq zF
    refine ⟨d.scale / 8, div_pos d.iO (by norm_num), ?_⟩
    intro t ht hne q hq aqb
    have hc := qru d q aqb
    rw [oq] at hc
    have hh := d.bUz (d.model q)
    change inner Real (M.v : E3) (d.aa7 q) = _ at hh
    rw [hq, oq, hcenter] at hh
    change _ = _ + d.scale * (Saddle.height q - Saddle.height Saddle.bGI) at hh
    rw [Saddle.dWh] at hh
    rcases Saddle.mqR hc with h | h | h
    · rw [h] at hh
      linarith [ht.1, d.iO]
    · rw [h] at hh
      exact hne (by linarith)
    · rw [h] at hh
      linarith [ht.2, d.iO]
  · have hc := eeP d zF
    rw [oq] at hc
    have hz := f3b d oq zF
    obtain ⟨q₀, hqz, hqh, hqc, _⟩ := Saddle.Nested.f2Y
    have hqp : q₀ = d.ap8 0 := Saddle.Nested.gNP
      hqc hc (Ioo_subset_Icc_self hqz) (Ioo_subset_Icc_self hz)
    rw [hqp] at hqh
    let a := Saddle.Nested.height (d.ap8 0)
    let η := min (a - 1) (13 / 10 - a) / 2
    have hη : 0 < η := half_pos (lt_min (by dsimp [a]; linarith [hqh.1])
      (by dsimp [a]; linarith [hqh.2]))
    have hηl : η < a - 1 := by
      have := min_le_left (a - 1) (13 / 10 - a)
      dsimp [η] at hη ⊢
      linarith
    have hηu : η < 13 / 10 - a := by
      have := min_le_right (a - 1) (13 / 10 - a)
      dsimp [η] at hη ⊢
      linarith
    refine ⟨d.scale * η, mul_pos d.iO hη, ?_⟩
    intro t ht hne q hq aqb
    have z8 := qru d q aqb
    rw [oq] at z8
    have hh := d.bUz (d.model q)
    change inner Real (M.v : E3) (d.aa7 q) = _ at hh
    rw [hq, oq] at hh
    change _ = _ + d.scale * (Saddle.Nested.height q - a) at hh
    have sW : Saddle.Nested.height q ∈ Icc (1 : Real) (13 / 10) := by
      constructor <;> nlinarith [ht.1, ht.2, d.iO]
    have heq := (Saddle.Nested.gNO hc hz q sW).mp z8
    rw [heq] at hh
    change _ = _ + d.scale * (a - a) at hh
    exact hne (by linarith)
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem j3.abzg
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {K U : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qb K)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (e4a : MapsTo j D (interior K)ᶜ)
    (kZ : ∀ z : D, j z ∈ frontier K ↔ (z : V2) ∈ Q)
    (hU : IsOpen U) (hjU : j '' D ⊆ U) :
    ∃ H L : Set X,
      Qb H ∧ j3 e H ∧ K ∪ j '' D ⊆ interior H ∧
      L = H ∩ (interior K)ᶜ ∧ Qb L ∧ j3 e L ∧
      frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ) ∧
      ∃ P : uY e L j,
        MapsTo P.map (D ×ˢ I) (interior H ∩ U) ∧
        IsOpen ((Subtype.val : L → X) ⁻¹' P.acw) ∧
        j3 e P.vY ∧ Qb P.vY ∧
        interior P.vY = interior L \ P.wR ∧
        frontier P.vY = (frontier L \ P.acw) ∪ P.agy ∧
        P.wR ∩ P.vY = P.agy ∧
        P.wR ∪ P.vY = L ∧ (interior P.vY).Nonempty ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : L → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier L → X) ⁻¹'
          (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  let := ChartedSpace.cwj e he.cover
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V3 X
  have gPl : Qb (j '' D) :=
    (isCompact_closedBall (0 : V2) 1).image_of_continuousOn hj.continuousOn
  obtain ⟨H, hH, lP, _, abp⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (hK.union gPl) isOpen_univ (subset_univ _)
  have hPH : j3 e H := ⟨he.cover, he.compatible, hH.isClosed, abp⟩
  obtain ⟨hext, eiX⟩ := he.compl_interior
  have ffg : frontier (interior K)ᶜ ⊆ interior H := by
    rw [eiX]
    exact he.closed.frontier_subset.trans (fun _ hx => lP (Or.inl hx))
  let L := H ∩ (interior K)ᶜ
  have hL : Qb L := hH.inter_right hext.closed
  have hPL : j3 e L := hPH.kbS hext ffg
  have brD : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ) := by
    rw [Set.f5F hPH.closed hext.closed ffg,
      eiX]
  have hjH (z : D) : j z ∈ interior H := lP (Or.inr ⟨z, z.property, rfl⟩)
  have hjL : MapsTo j D L := fun z hz => ⟨interior_subset (hjH ⟨z, hz⟩), e4a hz⟩
  have brJ : ∀ z : D, j z ∈ frontier L ↔ (z : V2) ∈ Q := by
    intro z
    rw [brD]
    constructor
    · rintro (hz | hz)
      · exact (kZ z).mp hz
      · exact False.elim (hz.1.2 (hjH z))
    · exact fun hz => Or.inl ((kZ z).mpr hz)
  obtain ⟨P, cQ, hopen, b25, m2f, hint, cW, adq, hcover, hne, aMH⟩ :=
    iL9 hL hPL hj hemb hjL brJ
      (isOpen_interior.inter hU) (by
        rintro x ⟨z, hz, rfl⟩
        exact ⟨hjH ⟨z, hz⟩, hjU ⟨z, hz, rfl⟩⟩)
  exact ⟨H, L, hH, hPH, lP, rfl, hL, hPL, brD,
    P, cQ, hopen, b25, m2f, hint, cW, adq, hcover, hne, aMH⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem j3.aby5
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qb K) (hR : IsClosed R) (hKR : K ⊆ R)
    (hC : IsClosed C) (hBC : frontier R ⊆ C) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hjK : MapsTo j D K) (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q) :
    ∃ (P : uY e K j) (anW : Set X),
      MapsTo P.map (D ×ˢ I) (R \ C) ∧
      IsOpen ((Subtype.val : K → X) ⁻¹' P.acw) ∧
      j3 e P.vY ∧ Qb P.vY ∧ P.vY ⊆ K ∧
      anW = (F \ P.acw) ∪ P.agy ∧ Qb anW ∧
      anW ⊆ R \ C ∧ Disjoint (frontier R) anW ∧
      frontier P.vY = frontier R ∪ anW ∧
      frontier ((Subtype.val : R → X) ⁻¹' P.vY) =
        (Subtype.val : R → X) ⁻¹' anW ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆
        interior ((Subtype.val : R → X) ⁻¹' P.vY)) ∧
      ((Subtype.val : R → X) ⁻¹' frontier R ⊆
        interior ((Subtype.val : R → X) ⁻¹' P.vY)) ∧
      Disjoint P.wR C ∧ P.vY ∩ C = K ∩ C ∧
      interior P.vY = interior K \ P.wR ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = K ∧ (interior P.vY).Nonempty ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : K → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier K → X) ⁻¹'
          (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨hU, hFU, _⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have hjU : j '' D ⊆ R \ C := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨hKR (hjK hz), fun h => disjoint_left.mp hjC ⟨z, hz, rfl⟩ h⟩
  have brJ : ∀ z : D, j z ∈ frontier K ↔ (z : V2) ∈ Q := by
    intro z
    rw [cW]
    constructor
    · rintro (hzB | hzF)
      · exact False.elim ((hjU ⟨z, z.property, rfl⟩).2 (hBC hzB))
      · exact (kZ z).mp hzF
    · exact fun hz => Or.inr ((kZ z).mpr hz)
  obtain ⟨P, cQ, hopen, hPL, gbD, hint, bUH, adq, hcover, hne, aMH⟩ :=
    iL9 hK he hj hemb hjK brJ hU hjU
  let anW := (F \ P.acw) ∪ P.agy
  have abzT : IsClosed P.wR :=
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
  have kfi : P.wR ⊆ R \ C := by
    rintro x ⟨z, hz, rfl⟩
    exact cQ ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have fsH : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have m2k : P.agy ⊆ P.wR := fun _ hx => (adq.symm ▸ hx).1
  have eBx : Disjoint P.wR C := disjoint_left.mpr (fun _ hx => (kfi hx).2)
  have cWC : anW ⊆ R \ C := by
    rintro x (hx | hx)
    · exact hFU hx.1
    · exact kfi (m2k hx)
  have iXG : Disjoint (frontier R) anW :=
    disjoint_left.mpr (fun _ hxB hx => (cWC hx).2 (hBC hxB))
  have bjJ : frontier P.vY = frontier R ∪ anW := by
    rw [bUH, cW]
    ext x
    constructor
    · rintro (⟨hxB | hxF, hxnot⟩ | arW)
      · exact Or.inl hxB
      · exact Or.inr (Or.inl ⟨hxF, hxnot⟩)
      · exact Or.inr (Or.inr arW)
    · rintro (hxB | (hxF | arW))
      · exact Or.inl ⟨Or.inl hxB, fun h =>
          disjoint_left.mp eBx (fsH h) (hBC hxB)⟩
      · exact Or.inl ⟨Or.inr hxF.1, hxF.2⟩
      · exact Or.inr arW
  have e36 : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' P.vY) := by
    intro x hx
    let O := interior ((Subtype.val : R → X) ⁻¹' K) \
      (Subtype.val : R → X) ⁻¹' P.wR
    have hO : IsOpen O := isOpen_interior.sdiff (abzT.preimage continuous_subtype_val)
    have hsub : O ⊆ (Subtype.val : R → X) ⁻¹' P.vY := by
      intro y hy
      exact ⟨(show y ∈ (Subtype.val : R → X) ⁻¹' K from interior_subset hy.1),
        fun h => hy.2 (fsH h)⟩
    exact interior_maximal hsub hO ⟨aHb hx, fun h => disjoint_left.mp eBx h hx⟩
  have iXH : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' P.vY) := fun _ hx => e36 (hBC hx)
  have gO5 : P.vY ⊆ R := sdiff_subset.trans hKR
  have eip : anW ⊆ interior R := by
    intro x hx
    exact (mem_interior_iff_notMem_frontier (cWC hx).1).mpr
      (fun h => (cWC hx).2 (hBC h))
  have e35 := Set.kmu hR gbD.isClosed
    gO5 eip iXH bjJ
  have d8R : Qb ((Subtype.val : R → X) ⁻¹' P.vY) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' gbD
      (fun x hx => ⟨⟨x, gO5 hx⟩, rfl⟩)
  have gKL := d8R.of_isClosed_subset isClosed_frontier
    (gbD.isClosed.preimage continuous_subtype_val).frontier_subset
  have dZT : Qb anW := by
    have hh := gKL.image continuous_subtype_val
    have himage : (Subtype.val : R → X) ''
        frontier ((Subtype.val : R → X) ⁻¹' P.vY) = anW := by
      rw [e35]
      apply Subset.antisymm
      · rintro x ⟨y, hy, rfl⟩
        exact hy
      · intro x hx
        exact ⟨⟨x, (cWC hx).1⟩, hx, rfl⟩
    exact himage ▸ hh
  have nT : P.vY ∩ C = K ∩ C := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, fun h => disjoint_left.mp eBx (fsH h) hx.2⟩, hx.2⟩
  exact ⟨P, anW, cQ, hopen, hPL, gbD, sdiff_subset, rfl, dZT,
    cWC, iXG, bjJ, e35, e36, iXH, eBx, nT,
    hint, adq, hcover, hne, aMH⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
open PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {M ι : Type*} [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ A}
  {f : A → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abdj (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (hS : S.space = afx.source) (hSf : S.faces.Finite)
    {j : A → t.Carrier} (hj : e5 t.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim)
    (ae5 : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = t.aRB hS b u)
    (hinj : ∀ b : Bool, Function.Injective
      (fun u : sphere (0 : V2) 1 ↦ f (endpoint b, u)))
    (hdis : Disjoint (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint false, u)))
      (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint true, u)))) :
    ∃ g : A → t.Carrier,
      e5 t.charts g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧
      MapsTo g S.space (t.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, g x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      EqOn g j Rim ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1), g (endpoint b, u) = t.aRB hS b u) ∧
      let p := (step.projection ∘ step.inclusion) ∘ g
      e5 s.charts p S.space ∧ IsLocallyInjective (fun x : S.space ↦ p x) ∧
      MapsTo p S.space (s.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1), p (endpoint b, u) = s.aRB hS b u) ∧
      (∀ x y : S.space, x ≠ y → p x = p y →
        Nonempty (b3w s.charts (step.projection ∘ step.inclusion)
          g S.space (s.projection ⁻¹' R) x y)) ∧
      (∀ x ∈ S.space, ∀ y ∈ S.space, ∀ z ∈ S.space,
        x ≠ y → x ≠ z → p x = p y → p x = p z → y = z) ∧
      Nonempty (asJ p S.space) ∧
      ∃ (L : SimplicialComplex ℝ (A × A)) (G : SimplicialComplex ℝ A),
        L.faces.Finite ∧ G.faces.Finite ∧
        L.space = {z | z.1 ∈ S.space ∧ z.2 ∈ S.space ∧ p z.1 = p z.2 ∧ z.1 ≠ z.2} ∧
        G.space = Prod.fst '' L.space ∧ G.space = aac p S.space ∧
        IsCompact G.space ∧ G.space ⊆ S.space ∧ Disjoint G.space Rim ∧
        ∃ (O : Set s.Carrier) (δ : ℝ), IsOpen O ∧ p '' Rim ⊆ O ∧ 0 < δ ∧
          cthickening δ Rim ⊆ G.spaceᶜ ∧
          S.space ∩ p ⁻¹' O = S.space \ G.space ∧
          ∀ x ∈ S.space, x ∈ cthickening δ Rim →
            ∀ y ∈ S.space, p x = p y → x = y := by
  classical
  obtain ⟨g, hg, hgi, hgR, aQQ, hgb, iTB, hp, hlocal, hpR, ah0,
    abdk, mD, hunique, L, G, hL, hG, hLs, hGL, hGs, hGc, hGS, kjN,
    O, δ, hO, hRO, hδ, ad6, hpre, af9⟩ :=
    step.abdl he hS hSf hj hji hjR kZ ae5 hinj hdis
  let p := (step.projection ∘ step.inclusion) ∘ g
  have z8 : ∀ x ∈ S.space, ∀ y ∈ S.space, x ≠ y → p x = p y →
      Nonempty (arZ s.charts p S.space (s.projection ⁻¹' R) x y) := by
    intro x hx y hy hne hxy
    obtain ⟨C⟩ := mD ⟨x, hx⟩ ⟨y, hy⟩
      (fun h ↦ hne (congrArg Subtype.val h)) hxy
    exact mTU hgi hx hy hxy C
  have hclosed : IsClosed (aac p S.space) := hGs ▸ hGc.isClosed
  have fq : Disjoint (aac p S.space) Rim := hGs ▸ kjN
  have hinterior : MapsTo p (aac p S.space) (interior (s.projection ⁻¹' R)) :=
    eDk hpR ah0 fq
  have aqt := e2T s.compatible S hSf hp hpR
    hclosed hinterior z8 hunique
  exact ⟨g, hg, hgi, hgR, aQQ, hgb, iTB, hp, hlocal, hpR, ah0,
    abdk, mD, hunique, aqt, L, G, hL, hG, hLs, hGL, hGs, hGc, hGS,
    kjN, O, δ, hO, hRO, hδ, ad6, hpre, af9⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUE
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (alO : s false ≠ s true) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      c8 ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.f8 ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun j ↦ (D.complex.m6 (s j)).space
  let center := fun j ↦ (s j).centroid ℝ id
  obtain ⟨x, y, C, hC, n8, mJ, _⟩ := D.f9m v hv
  have hZ := (D.f9n lP v hv C hC n8 mJ).1
  change c8 ℝ Z (Z ∩ (V.link v).space) at hZ
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have dhb (j : Bool) : center j ∈ J j :=
    (D.complex.m6 (s j)).vertices_subset_space
      (D.complex.blJ (D.aKw (hs j)))
  have mUF (j : Bool) : center j ∈ D.axis.space := by
    let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
    have hm := (D.axis.m6 (s j)).vertices_subset_space
      (D.axis.blJ (hs j))
    exact D.axis.azA.aaN.subset
      (zV (D.axis.bbp (s j)) hm)
  have mUG (j : Bool) : center j ∈ Z ∩ (V.link v).space :=
    ⟨⟨hJV j (dhb j), mUF j⟩,
      D.f9o (s j) (hs j) (hcard j) v (hvs j) (dhb j)⟩
  have hne : center false ≠ center true := by
    intro he
    exact alO (congrArg Subtype.val (D.complex.aGt
      (a₁ := ⟨s false, D.aKw (hs false)⟩) (a₂ := ⟨s true, D.aKw (hs true)⟩) he))
  have fq : Z ∩ (V.link v).space = {center false, center true} := by
    obtain ⟨a, b, _, hp⟩ := hZ.brT
    have hm (j : Bool) : center j ∈ ({a, b} : Set (D.sample → ℝ × V3)) :=
      hp.subset (mUG j)
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = b from h₁]
    · rw [h₀, show center true = a from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  rw [fq] at hZ
  exact ⟨fq, hne, hZ, hZ.aDH hne⟩
open Classical in
theorem anD.mUH
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      c8 ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.f8 ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  apply D.mUE lP v hv s hs hcard hvs
  intro he
  have hc := (D.complex.m6 (s false)).vertices_subset_space
    (D.complex.blJ (D.aKw (hs false)))
  exact disjoint_left.mp hdisj hc (he ▸ hc)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUN
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qc X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) (signs : Fin 2 → Bool) :
    ∃ z ∈ (D.complex.m6 {v}).space,
      z ∈ ((D.complex.m6 {v}).link v).space ∧
      (∀ j, z ∉ (D.complex.m6 (s j)).space) ∧
      ∀ j : Fin 2, if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
  classical
  let V := D.complex.m6 {v}
  let J := fun j => (D.complex.m6 (s j)).space
  have oq := mUO D.complex D.homeomorph D.inverse
    D.aU4 v (D.aKw hv) (D.f9r v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _)
  obtain ⟨C0, L, theta, hcompact, hconvex, hzero, _, _, _, _, ace, hmarks⟩ := oq
  have e22 (z : V.space) : (z : D.sample → ℝ × V3) ∈ (V.link v).space ↔
      (theta z : V3) ∈ frontier C0 := by
    convert ace z using 1
    apply Iff.of_eq
    congr 4
    exact Subsingleton.elim _ _
  have c5v : v ∈ (D.complex.jZ v).space := by
    apply (D.complex.jZ v).vertices_subset_space
    exact ⟨D.aKw hv, by simpa using (show {v} ∈ D.complex.faces from D.aKw hv)⟩
  have aom := (mJ v c5v).mp (D.axis.vertices_subset_space hv)
  have cEO (j : Fin 2) (z : V.space) :
      ((theta z : V3) j.castSucc = 0 ↔ C.chart (D.inverse z) j.castSucc = 0) ∧
      (0 ≤ (theta z : V3) j.castSucc ↔ 0 ≤ C.chart (D.inverse z) j.castSucc) := by
    have hj : C.chart (D.inverse v) j.castSucc = 0 := by
      fin_cases j
      · exact aom.2.1
      · exact aom.2.2
    simpa only [Pi.sub_apply, hj, sub_zero] using hmarks j.castSucc z
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJ (j : Bool) : Qb (J j) :=
    (D.complex.m6 (s j)).adC
      (D.complex.cwl (s j))
  have nZ (b : Bool) : ∃ z : V.space, (z : D.sample → ℝ × V3) ∈ J b ∧
      (theta z : V3) ∈ frontier C0 ∧ (theta z : V3) ∈ cpI signs := by
    obtain ⟨a, b', hab, hQ, _, _, _, _, cw4⟩ := D.iTi lP (s b)
      (hs b) (hcard b) v (hvs b) C hC n8 mJ aer signs
    obtain ⟨z, hzQ, d8F⟩ := hQ.sdiff_nonempty
    have hstrict (j : Fin 2) : if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
      have hne : C.chart (D.inverse z) j.castSucc ≠ 0 := by
        intro he
        apply d8F
        right
        fin_cases j
        · exact Or.inl ⟨hzQ, he⟩
        · exact Or.inr ⟨hzQ, he⟩
      have hw := hzQ.2 j
      cases hj : signs j <;> simp only [ax3.side, hj, Bool.false_eq_true,
        if_false, if_true] at hw ⊢
      · exact lt_of_le_of_ne hw hne
      · exact lt_of_le_of_ne hw (Ne.symm hne)
    let zv : V.space := ⟨z, hJV b hzQ.1⟩
    refine ⟨zv, hzQ.1, (e22 zv).mp (cw4 hzQ), ?_⟩
    intro j
    have hj := hstrict j
    cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hj ((cEO j zv).2.mp h))
    · refine lt_of_le_of_ne ((cEO j zv).2.mpr hj.le) ?_
      intro heq
      exact hj.ne' ((cEO j zv).1.mp heq.symm)
  obtain ⟨z, avH, cV9, hzJ⟩ :=
    mUP theta hcompact hconvex hzero
      J hJ hJV hdisj signs nZ
  refine ⟨z, z.property, (e22 z).mpr avH, hzJ, ?_⟩
  intro j
  have hj := cV9 j
  cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
  · exact lt_of_not_ge (fun h => not_le_of_gt hj ((cEO j z).2.mpr h))
  · refine lt_of_le_of_ne ((cEO j z).2.mp hj.le) ?_
    intro heq
    exact hj.ne' ((cEO j z).1.mpr heq.symm)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUJ
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        ax3.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    let outer := fun j sign => face j sign ∩ (V.link v).space
    ∃ axis : Icc (0 : ℝ) 1 ≃ₜ Z, axis.f8 ∧
      (axis ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
      (axis ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id ∧
      ∀ j sign, ∃ map : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign,
        map.f8 ∧
        (∀ t : Icc (0 : ℝ) 1,
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
        (∀ b (z : afy j sign),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G b ⟨z, axu j sign z.property⟩) ∧
        (∀ z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ cpF 0 1 ↔ (map z : D.sample → ℝ × V3) ∈ Z) ∧
        (∀ z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ dJe j sign 0 1 ↔
            (map z : D.sample → ℝ × V3) ∈ outer j sign) ∧
        ∀ b (z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ) ∈ afy j sign ×ˢ {if b then 1 else 0} ↔
            (map z : D.sample → ℝ × V3) ∈ cw3
              (D.complex.m6 (s b)).space
              (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) j sign := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.m6 (s b)).space
  let center := fun b => (s b).centroid ℝ id
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ ax3.side sign (c j.rev z)}
  let outer := fun j sign => face j sign ∩ (V.link v).space
  let rad := fun b j sign => cw3 (J b) c (fun _ => true) j sign
  let corner := fun b j sign => (G b ⟨aoj j sign,
    axu j sign (right_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3)
  obtain ⟨_, q7⟩ := D.f9n lP v hv C hC n8 mJ
  obtain ⟨fq, hne, hZ, axis, aIK, f6V, iTh⟩ :=
    D.mUH lP v hv s hs hcard hvs hdisj
  have hJV (b : Bool) : J b ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs b)))
  have a2e (b : Bool) : J b ⊆ (V.link v).space :=
    D.f9o (s b) (hs b) (hcard b) v (hvs b)
  have e20 (b : Bool) (j : Fin 2) (sign : Bool) (z : oN) :
      (z : P2) ∈ afy j sign ↔ (G b z : D.sample → ℝ × V3) ∈ rad b j sign :=
    gUU (J b) c (G b) (hQ b) j sign z
  have cMy (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ J b :=
    fun _ hz => hz.1
  have hrad (b : Bool) (j : Fin 2) (sign : Bool) :
      c8 ℝ (rad b j sign) {center b, corner b j sign} := by
    have h := mUL (G b) (hG b) j sign
      (cMy b j sign) (e20 b j sign)
    simpa only [hcenter] using h
  have e21 (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ outer j sign := by
    intro z hz
    exact ⟨⟨hJV b hz.1, hz.2.1, hz.2.2⟩, a2e b hz.1⟩
  have aij (b : Bool) (j : Fin 2) (sign : Bool) : center b ≠ corner b j sign := by
    intro he
    have hx := (G b).injective (Subtype.ext ((hcenter b).trans he))
    exact dY1 j sign (congrArg Subtype.val hx).symm
  have o9 (j : Fin 2) (sign : Bool) :
      c8 ℝ (outer j sign) {center false, center true} := by
    have h := (q7 j sign).2
    rw [fq] at h
    exact h
  have kS (j : Fin 2) (sign : Bool) : Z ∩ outer j sign = {center false, center true} := by
    rw [← fq]
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (q7 j sign).1.1 (Or.inl h.1), h.2⟩⟩
  refine ⟨axis, aIK, f6V, iTh, ?_⟩
  intro j sign
  have iOl (b : Bool) := mUM (G b) (hG b)
    j sign (cMy b j sign) (e20 b j sign)
  choose radius czB br1 using iOl
  have hRa (b : Bool) : (radius b ⟨(0, 0), left_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
      center b := (br1 b _).trans (hcenter b)
  have hRc (b : Bool) :
      (radius b ⟨aoj j sign, right_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
        corner b j sign := br1 b _
  obtain ⟨H, hH, hHA, hHE, hHZ, hHO, hHD⟩ := iSl
    j sign 0 1 zero_lt_one (fun b => rad b j sign) center (fun b => corner b j sign)
    (q7 j sign).1 hZ (o9 j sign) (kS j sign) (fun b => hrad b j sign)
    (fun b => e21 b j sign) hne (fun b => aij b j sign)
    (hdisj.mono (cMy false j sign) (cMy true j sign))
    axis aIK f6V iTh radius czB hRa hRc
  exact ⟨H, hH, hHA, fun b z => (hHE b z).trans (br1 b z), hHZ, hHO, hHD⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
set_option maxHeartbeats 800000 in
theorem anD.mUK
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) (signs : Fin 2 → Bool) :
    let V := D.complex.m6 {v}
    let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
      ax3.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
    let Q := fun b => (D.complex.m6 (s b)).space ∩ cuts
    let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
    let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
      (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
    ∃ rim, c8 P2 prescribed rim ∧ prescribed ⊆ boundary ∧
      (boundary \ prescribed).Nonempty ∧ c8 V3 (V.space ∩ cuts) boundary ∧
      c8 P2 (boundary \ (prescribed \ rim)) rim ∧
      face 0 ∩ face 1 = V.space ∩ D.axis.space ∧
      (∀ b j, Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0}) ∧
      Disjoint (Q false) (Q true) := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let bZ := Z ∩ (V.link v).space
  let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
  let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
    ax3.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
  let outer := fun j => face j ∩ (V.link v).space
  let Q := fun b => (D.complex.m6 (s b)).space ∩ cuts
  let U := fun b => (Q b ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
    (Q b ∩ {z | C.chart (D.inverse z) 1 = 0})
  let O := fun b => Q b ∩
    ((D.complex.m6 (s b)).link ((s b).centroid ℝ id)).space
  let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
  obtain ⟨hZ, q7⟩ := D.f9n lP v hv C hC n8 mJ
  have apj (b : Bool) := D.iTi lP (s b) (hs b) (hcard b)
    v (hvs b) C hC n8 mJ aer signs
  choose a b hab bt4 bCl fTy hUO hQV cw4 using apj
  have hZF (j : Fin 2) : Z ⊆ face j := by
    rintro z ⟨hz, ha⟩
    have hzero := ((mJ z (D.cV5 v hv hz)).mp ha).2
    fin_cases j <;> cases he : signs (0 : Fin 2) <;> cases he' : signs (1 : Fin 2) <;>
      simp [face, ax3.side, hz, hzero.1, hzero.2]
  have hZO (j : Fin 2) : outer j ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF j h.1, h.2⟩, h.1⟩⟩
  have hFF : face 0 ∩ face 1 = Z := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (mJ z (D.cV5 v hv h0.1)).mpr
        ⟨interior_subset (lP (D.inverse z).property), h0.2.1, h1.2.1⟩⟩
    · exact fun hz => ⟨hZF 0 hz, hZF 1 hz⟩
  have f9s : c8 P2 (face 0 ∪ face 1) (outer 0 ∪ outer 1) := by
    apply c8.iRt (d := Z) (q := bZ)
    · simpa [face, outer, Z, V, ax3.side, union_comm] using (q7 0 (signs 1)).1
    · simpa [face, outer, Z, V, ax3.side, union_comm] using (q7 1 (signs 0)).1
    · exact (q7 0 (signs 1)).2
    · exact (q7 1 (signs 0)).2
    · exact hZ
    · exact hZO 0
    · exact hZO 1
    · exact hFF
  have kS (b : Bool) (j : Fin 2) :
      Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hQV b hz.1, hz.2, hz.1.2 j.rev⟩⟩
  have nZ (b : Bool) : (face 0 ∪ face 1) ∩ Q b = U b := by
    rw [inter_comm, inter_union_distrib_left, kS b 0, kS b 1]
    rfl
  have dX6 (b : Bool) : U b ⊆ outer 0 ∪ outer 1 := by
    rintro z (hz | hz)
    · exact Or.inl ⟨((kS b 0).superset hz).2, cw4 b hz.1⟩
    · exact Or.inr ⟨((kS b 1).superset hz).2, cw4 b hz.1⟩
  have fvH : Disjoint (Q false) (Q true) := hdisj.mono inter_subset_left inter_subset_left
  have c21 := mUQ Q O U a b f9s
    bt4 bCl hab dX6 nZ fvH
  obtain ⟨rim, aj9⟩ : ∃ rim, c8 P2 prescribed rim :=
    ⟨_, by simpa only [prescribed, union_assoc] using c21⟩
  have fvI (j : Fin 2) {z : D.sample → ℝ × V3} (hz : z ∈ face j) : z ∈ cuts := by
    intro k
    have hj := hz.2.1
    fin_cases j <;> fin_cases k
    · change ax3.side (signs 0) (C.chart (D.inverse z) 0)
      change C.chart (D.inverse z) 0 = 0 at hj
      rw [hj]
      cases signs 0 <;> exact le_rfl
    · exact hz.2.2
    · exact hz.2.2
    · change ax3.side (signs 1) (C.chart (D.inverse z) 1)
      change C.chart (D.inverse z) 1 = 0 at hj
      rw [hj]
      cases signs 1 <;> exact le_rfl
  have hsub : prescribed ⊆ boundary := by
    rintro z ((hz | hz) | hz | hz)
    · exact ⟨hz.1, fvI 0 hz, Or.inr ⟨0, hz.2.1⟩⟩
    · exact ⟨hz.1, fvI 1 hz, Or.inr ⟨1, hz.2.1⟩⟩
    · exact ⟨hQV false hz, hz.2, Or.inl (cw4 false hz)⟩
    · exact ⟨hQV true hz, hz.2, Or.inl (cw4 true hz)⟩
  have hout : (boundary \ prescribed).Nonempty := by
    obtain ⟨z, hzV, bps, hzJ, cV9⟩ := D.mUN
      lP v hv C hC n8 mJ aer s hs hcard hvs hdisj signs
    have aaj (j : Fin 2) : ax3.side (signs j)
        (C.chart (D.inverse z) j.castSucc) := by
      have hj := cV9 j
      cases he : signs j <;> simp only [ax3.side, he, Bool.false_eq_true,
        if_false, if_true] at hj ⊢ <;> exact hj.le
    have hn (j : Fin 2) : C.chart (D.inverse z) j.castSucc ≠ 0 := by
      intro he
      have hj := cV9 j
      cases signs j <;> simp [he] at hj
    refine ⟨z, ⟨hzV, aaj, Or.inl bps⟩, ?_⟩
    rintro ((hz | hz) | hz | hz)
    · exact hn 0 hz.2.1
    · exact hn 1 hz.2.1
    · exact hzJ false hz.1
    · exact hzJ true hz.1
  have c5v : v ∈ (D.complex.jZ v).space := by
    apply (D.complex.jZ v).vertices_subset_space
    exact ⟨D.aKw hv, by simpa using (show {v} ∈ D.complex.faces from D.aKw hv)⟩
  have aom := ((mJ v c5v).mp (D.axis.vertices_subset_space hv)).2
  have hball := mUR D.complex D.homeomorph
    D.inverse D.aU4 v (D.aKw hv) (D.f9r v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _)
    (by intro j; fin_cases j; exact aom.1; exact aom.2) signs
  have bkM : c8 V3 (V.space ∩ cuts) boundary := by
    dsimp only [V, cuts, boundary, ax3.side]
    convert hball using 1
    congr 8
    funext z
    congr 6
    exact Subsingleton.elim _ _
  exact ⟨rim, aj9, hsub, hout, bkM,
    bkM.cc1 (by simp) aj9 hsub hout, hFF, kS, fvH⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Cube" => closedBall (0 : V3) 1
local notation "atlas" => (fun _ : Unit => OpenPartialHomeomorph.refl V3)
theorem uY.kfV
    {R : Set V3} {j : V2 → V3} (P : uY atlas R j) :
    fF P.map (Disk ×ˢ Icc (-1 : ℝ) 1) := by
  have hD : c8 V2 Disk (sphere (0 : V2) 1) :=
    arl
  obtain ⟨K, _, hK, hKs, _, _⟩ := hD.aN8
  obtain ⟨L, _, hL, hLs, _, _⟩ :=
    (aa2 (by norm_num : (-1 : ℝ) < 1)).aN8
  obtain ⟨J, hJ, hJs, _⟩ := K.bwJ L hK hL
  rw [hKs, hLs] at hJs
  have hP : e5 atlas P.map J.space := hJs.symm ▸ P.polyhedral
  have jU : ∀ i : Unit, k7
      (id ∘ (atlas i).symm) (atlas i).target :=
    fun _ => adV (ContinuousAffineMap.id ℝ V3) isOpen_univ
  exact hJs ▸ hP.aQN J hJ jU
private theorem aaY0
    {f : V2 → V3} (hf : fF f Disk) :
    e5 atlas f Disk := by
  refine ⟨hf.continuousOn, ?_⟩
  obtain ⟨K, hK, hKs, hKf⟩ := hf
  intro x
  refine ⟨(), K, univ, hK, hKs.subset, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact hKs.symm ▸ z.property
  · exact fun _ _ => mem_univ _
  · exact ⟨K, hK, rfl, hKf⟩
private theorem aaY1 : j3 atlas Cube := by
  have hb : c8 V3 Cube (frontier Cube) := by
    rw [frontier_closedBall _ one_ne_zero]
    exact arl
  obtain ⟨K, _, hK, hKs, _, _⟩ := hb.aN8
  have hp : (1 : V3) ∈ frontier Cube := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  have hm : (-1 : V3) ∈ frontier Cube := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  exact K.iPk hK (isCompact_closedBall _ _)
    (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    hKs hp hm (by intro h; have hh := congrFun h 0; norm_num at hh)
theorem aaQq
    {E ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    {B r d b : Set E} (hB : c8 V3 B r)
    (hd : c8 V2 d b) (hdB : d ⊆ B) (hdr : d ∩ r = b)
    (a : ι → Set E) (ha : ∀ i, Qb (a i)) (haB : ∀ i, a i ⊆ B)
    (hda : ∀ i, Disjoint d (a i)) :
    ∃ (C : B ≃ₜ Cube) (f : E → V3) (j : V2 → V3),
      C.f8 ∧ fF f B ∧
      (∀ x : B, (C x : V3) = f x) ∧
      (∀ x : B, (x : E) ∈ r ↔ (C x : V3) ∈ frontier Cube) ∧
      j '' Disk = f '' d ∧ j '' sphere (0 : V2) 1 = f '' b ∧
      ∃ P : uY atlas Cube j,
        (∀ i, Disjoint (P.map '' (Disk ×ˢ Icc (-1 : ℝ) 1)) (f '' a i)) ∧
        IsOpen ((Subtype.val : Cube → V3) ⁻¹' P.acw) ∧
        j3 atlas P.vY ∧ Qb P.vY ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          IsOpen ((Subtype.val : Cube → V3) ⁻¹'
            (P.map '' (Disk ×ˢ Ioo (-ε) ε))) ∧
          IsOpen ((Subtype.val : frontier Cube → V3) ⁻¹'
            (P.map '' (sphere (0 : V2) 1 ×ˢ Ioo (-ε) ε))) := by
  classical
  obtain ⟨C, hC, hCr⟩ := hB.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨f, hf, hCf⟩ := hC
  have hC : C.f8 := ⟨f, hf, hCf⟩
  have hfi : InjOn f B := by
    intro x hx y hy hxy
    have hh : C ⟨x, hx⟩ = C ⟨y, hy⟩ :=
      Subtype.ext (by simpa only [hCf] using hxy)
    exact congrArg Subtype.val (C.injective hh)
  obtain ⟨D, hD, hDb⟩ := hd.aXz (ContinuousLinearEquiv.refl ℝ V2)
  obtain ⟨g, hg, hDg⟩ := hD.symm
  have hgd : MapsTo g Disk d := fun x hx => (hDg ⟨x, hx⟩) ▸ (D.symm ⟨x, hx⟩).property
  let j := f ∘ g
  have hj : fF j Disk := hf.comp hg (hgd.mono_right hdB)
  have hjC : MapsTo j Disk Cube := by
    intro x hx
    rw [show j x = f (g x) from rfl, ← hCf ⟨g x, hdB (hgd hx)⟩]
    exact (C ⟨g x, hdB (hgd hx)⟩).property
  have hgi : InjOn g Disk := by
    intro x hx y hy hxy
    have hh : D.symm ⟨x, hx⟩ = D.symm ⟨y, hy⟩ :=
      Subtype.ext (by simpa only [hDg] using hxy)
    exact congrArg Subtype.val (D.symm.injective hh)
  have hji : InjOn j Disk := hfi.comp hgi (hgd.mono_right hdB)
  have bQV : Topology.IsEmbedding (fun z : Disk => j z) :=
    ((hj.continuousOn.comp_continuous continuous_subtype_val
      (fun z => z.property)).isClosedEmbedding
      (fun x y h => Subtype.ext (hji x.property y.property h))).isEmbedding
  have kZ : ∀ z : Disk, j z ∈ frontier Cube ↔ (z : V2) ∈ sphere 0 1 := by
    intro z
    change f (g z) ∈ frontier Cube ↔ _
    rw [← hCf ⟨g z, hdB (hgd z.property)⟩, ← hCr]
    have hb : g z ∈ r ↔ g z ∈ b := by
      rw [← hdr]
      exact (and_iff_right (hgd z.property)).symm
    rw [hb, ← hDg z, hDb, D.apply_symm_apply, frontier_closedBall _ one_ne_zero]
  have mNZ : g '' Disk = d := by
    apply Subset.antisymm (image_subset_iff.mpr hgd)
    intro x hx
    refine ⟨D ⟨x, hx⟩, (D ⟨x, hx⟩).property, ?_⟩
    rw [← hDg, D.symm_apply_apply]
  have brG : j '' Disk = f '' d := by rw [image_comp, mNZ]
  have aaY2 : g '' sphere (0 : V2) 1 = b := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [← hDg ⟨z, sphere_subset_closedBall hz⟩, hDb, D.apply_symm_apply,
        frontier_closedBall _ one_ne_zero]
      exact hz
    · intro x hx
      refine ⟨D ⟨x, hd.1 hx⟩, ?_, ?_⟩
      · rw [← frontier_closedBall _ one_ne_zero]
        exact (hDb ⟨x, hd.1 hx⟩).mp hx
      · rw [← hDg, D.symm_apply_apply]
  have aaY3 : j '' sphere (0 : V2) 1 = f '' b := by rw [image_comp, aaY2]
  let U := (⋃ i, f '' a i)ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    ((ha i).image_of_continuousOn (hf.continuousOn.mono (haB i))).isClosed).isOpen_compl
  have hjU : j '' Disk ⊆ U := by
    rw [brG]
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨i, y, hy, heq⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hda i) hx (hfi (haB i hy) (hdB hx) heq ▸ hy)
  obtain ⟨P, hPU, hopen, hPL, hc, _, _, _, _, _, aMH⟩ :=
    iL9 (isCompact_closedBall _ _) aaY1
      (aaY0 hj) bQV hjC kZ hU hjU
  refine ⟨C, f, j, hC, hf, hCf, hCr, brG, aaY3, P, ?_, hopen, hPL, hc, aMH⟩
  intro i
  apply disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ hx
  exact hPU hz (mem_iUnion.mpr ⟨i, hx⟩)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Sphere" => Geometry.aSp.sphere
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.qLo
    (P : uY e R j) :
    ∃ C : (Disk × unitInterval) ≃ₜ P.wR,
      (∀ z, (C z : X) = P.map (z.1, (z.2 : ℝ) - 1 / 2)) ∧
      ∀ z, (C z : X) ∈ P.agy ↔ z.2 = 0 ∨ z.2 = 1 := by
  classical
  have kL (z : Disk × unitInterval) :
      ((z.1 : V2), (z.2 : ℝ) - 1 / 2) ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨z.1.property, by constructor <;> linarith [z.2.property.1, z.2.property.2]⟩
  let f : Disk × unitInterval → P.wR := fun z =>
    ⟨P.map (z.1, (z.2 : ℝ) - 1 / 2), ⟨((z.1 : V2), (z.2 : ℝ) - 1 / 2),
      ⟨z.1.property, by constructor <;> linarith [z.2.property.1, z.2.property.2]⟩, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z w h
      have hh := P.injective (kL z) (kL w) (congrArg Subtype.val h)
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst hh)
      · apply Subtype.ext
        have ht := congrArg Prod.snd hh
        dsimp at ht
        linarith
    · rintro ⟨x, p, hp, rfl⟩
      refine ⟨(⟨p.1, hp.1⟩, ⟨p.2 + 1 / 2,
        by constructor <;> linarith [hp.2.1, hp.2.2]⟩), ?_⟩
      apply Subtype.ext
      change P.map (p.1, p.2 + 1 / 2 - 1 / 2) = P.map p
      simp
  have hfc : Qg f := by
    apply Continuous.subtype_mk
    exact P.polyhedral.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)) kL
  let C : (Disk × unitInterval) ≃ₜ P.wR :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc
  refine ⟨C, fun _ => rfl, ?_⟩
  intro z
  change P.map ((z.1 : V2), (z.2 : ℝ) - 1 / 2) ∈ P.agy ↔ _
  constructor
  · rintro ⟨w, hw, hwz⟩
    have hwt : w.2 = -(1 / 2 : ℝ) ∨ w.2 = 1 / 2 := hw.2
    have bYA : w ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨hw.1, ?_⟩
      rcases hwt with h | h <;> rw [h] <;> norm_num
    have ht := congrArg Prod.snd (P.injective bYA (kL z) hwz)
    dsimp at ht
    rcases hwt with h | h
    · left
      apply Subtype.ext
      change (z.2 : ℝ) = 0
      linarith
    · right
      apply Subtype.ext
      change (z.2 : ℝ) = 1
      linarith
  · intro hz
    refine ⟨((z.1 : V2), (z.2 : ℝ) - 1 / 2), ⟨z.1.property, ?_⟩, rfl⟩
    rcases hz with h | h <;> rw [h] <;> norm_num
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "I" => Icc (0 : ℝ) 1
theorem aaX6
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R H K : Set X} {j : V2 → X}
    (P : uY e R j) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hdis : Disjoint (B false) (B true))
    (hR : R = H ∩ (interior K)ᶜ) (hK : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) (interior H)) :
    ∃ (owner : Bool) (g : P2 → V3) (k q : Bool → Set V3) (C : Bool → Set (V3 × ℝ)),
      (∀ d, P.map '' (Q ×ˢ J) ⊆ B d ↔ d = owner) ∧
      fF g Annulus ∧ MapsTo g Annulus Sphere ∧
      (sB owner).map '' (g '' Annulus) = P.map '' (Q ×ˢ J) ∧
      (∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
        k b ∩ (g '' Annulus) = q b ∧
        (sB owner).map '' q b = P.map '' (Q ×ˢ {if b then (1/2 : ℝ) else -(1/2)}) ∧
        ((sB owner).map '' k b) ∩ (P.map '' (Q ×ˢ J)) = (sB owner).map '' q b) ∧
      Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false) ∧
      (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
        (P.map '' (Q ×ˢ J)) = B owner ∧
      ∀ b,
        let A := Sphere \ (k b \ q b)
        c8 P2 A (q b) ∧ k (!b) ∪ (g '' Annulus) = A ∧
        c8 P2 (C b) (q b ×ˢ {(1 : ℝ)}) ∧
        c8 P2 (k (!b) ×ˢ {(1 : ℝ)}) (q (!b) ×ˢ {(1 : ℝ)}) ∧
        c8 P3 (A ×ˢ I)
          (((g '' Annulus) ×ˢ {(1 : ℝ)}) ∪ (C b ∪ (k (!b) ×ˢ {(1 : ℝ)}))) ∧
        C b ∩ ((g '' Annulus) ×ˢ {(1 : ℝ)}) = q b ×ˢ {(1 : ℝ)} ∧
        (k (!b) ×ˢ {(1 : ℝ)}) ∩ ((g '' Annulus) ×ˢ {(1 : ℝ)}) =
          q (!b) ×ˢ {(1 : ℝ)} ∧
        Disjoint (k (!b) ×ˢ {(1 : ℝ)}) (C b) := by
  have hclosed (b : Bool) : IsClosed (B b) := by
    have hsource : IsCompact Sphere := isCompact_sphere (0 : V3) 1
    have himage : (sB b).map '' Sphere = B b := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        rw [(sB b).map_eq ⟨z,hz⟩]
        exact ((sB b).parametrization ⟨z,hz⟩).property
      · intro hx
        exact ⟨(sB b).parametrization.symm ⟨x,hx⟩,
          ((sB b).parametrization.symm ⟨x,hx⟩).property,
          ((sB b).map_eq _).trans
            (congrArg Subtype.val ((sB b).parametrization.apply_symm_apply _))⟩
    rw [← himage]
    exact (hsource.image_of_continuousOn (sB b).afd.continuousOn).isClosed
  obtain ⟨owner,ayR,hunique,x,hx,bdt⟩ :=
    P.aaX5 B hclosed hdis hR hK cQ
  obtain ⟨f,hf,hfi,aNM,e1e⟩ := P.qXl
  have hfB : MapsTo f Annulus (B owner) := by
    intro z hz
    apply hunique owner |>.mpr rfl
    exact aNM.subset (mem_image_of_mem f hz)
  have aaYC : P.map ((x : V2),(3/4 : ℝ)) ∉ f '' Annulus := by
    rwa [aNM]
  obtain ⟨g,k,q,C,hg,hgS,_,ax9,hk,hkd,hcover,hprod⟩ :=
    (sB owner).qXm lV f hf hfi hfB
      ⟨P.map ((x : V2),(3/4 : ℝ)),hx⟩ aaYC
  refine ⟨owner,g,k,q,C,hunique,hg,hgS,ax9.trans aNM,?_,hkd,?_,hprod⟩
  · intro b
    exact ⟨(hk b).1,(hk b).2.1,(hk b).2.2.1,
      (hk b).2.2.2.1.trans (e1e b),by simpa only [aNM] using (hk b).2.2.2.2⟩
  · simpa only [aNM] using hcover
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.bc0
theorem aaQb
    {E : Type*} [Qc E] [T2Space E]
    {F : (ℝ × ℝ) → E} {R : E → ℝ × ℝ}
    (hF : Qg F) (hR : Qg R) (hRF : Function.LeftInverse R F)
    {T : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ T)
    (hcompact : Qb (closure (connectedComponentIn T x))) :
    closure (connectedComponentIn (F '' T) (F x)) =
      F '' closure (connectedComponentIn T x) := by
  rw [← qWt hF hR hRF hx]
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure) (hcompact.image hF).isClosed
  · exact image_closure_subset_closure_image hF
theorem aaQc
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (hFi : Function.Injective F) {M : Set (ℝ × ℝ)}
    (C : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M)
    (hC : C.f8) :
    ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ (F '' M),
      G.f8 ∧ ∀ x, (G x : E) = F (C x) := by
  obtain ⟨_, ⟨K, hK, hKM, _⟩, _⟩ := hC.symm
  have hF : fF F M :=
    ⟨K, hK, hKM, K.wY F⟩
  obtain ⟨H, hH, anh⟩ := hF.akI hFi.injOn
  exact ⟨C.trans H, hC.trans hH, fun x => anh (C x)⟩
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
private theorem aaQd {r : Set (ℝ × ℝ)}
    (h : ∀ t : Finset (ℝ × ℝ), (t : Set (ℝ × ℝ)) ⊆ vertices →
      t.card = 2 → ¬ r ⊆ convexHull ℝ (t : Set (ℝ × ℝ))) :
    (¬ r ⊆ {0} ×ˢ Icc (0 : ℝ) 1) ∧
    (¬ r ⊆ Icc (0 : ℝ) 1 ×ˢ {0}) ∧
    (¬ r ⊆ {x ∈ base | x.1 + x.2 = 1}) := by
  classical
  have hl : ({0} ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =
      convexHull ℝ ({(0, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    rw [convexHull_pair, segment_symm]
    ext x
    rw [aDv.mLS]
    rfl
  have hb : (Icc (0 : ℝ) 1 ×ˢ {0} : Set (ℝ × ℝ)) =
      convexHull ℝ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)) := by
    rw [convexHull_pair]
    ext x
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨1 - x.1, x.1, by linarith [hx.2], hx.1, by ring, ?_⟩
      ext <;> simp [show x.2 = 0 from hy]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      change (0 ≤ a * 0 + b * 1 ∧ a * 0 + b * 1 ≤ 1) ∧ a * 0 + b * 0 = 0
      exact ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩
  have hd : {x ∈ base | x.1 + x.2 = 1} =
      convexHull ℝ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    rw [convexHull_pair]
    ext x
    constructor
    · rintro ⟨hx, he⟩
      rw [bD3, aDv.b7C] at hx
      refine ⟨x.1, x.2, hx.1, hx.2.1, he, ?_⟩
      ext <;> simp
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      rw [mem_ofPred_eq, bD3, aDv.b7C]
      change (0 ≤ a * 1 + b * 0 ∧ 0 ≤ a * 0 + b * 1 ∧
        a * 1 + b * 0 + (a * 0 + b * 1) ≤ 1) ∧
        a * 1 + b * 0 + (a * 0 + b * 1) = 1
      simpa only [mul_one, mul_zero, add_zero, zero_add] using ⟨⟨ha, hb, hab.le⟩, hab⟩
  have h01 : ¬ r ⊆ convexHull ℝ ({(0, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      h {(0, 0), (0, 1)} (by simp [vertices]) (by norm_num)
  have h02 : ¬ r ⊆ convexHull ℝ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      h {(0, 0), (1, 0)} (by simp [vertices]) (by norm_num)
  have h12 : ¬ r ⊆ convexHull ℝ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      h {(1, 0), (0, 1)} (by simp [vertices]) (by norm_num)
  exact ⟨hl ▸ h01, hb ▸ h02, hd ▸ h12⟩
theorem aaQe
    {E ι : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ convexHull ℝ (s : Set E))
    (lW : ∀ i, r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (agu : ∀ i, Disjoint (d i) (s : Set E))
    (hnr : ∀ i, ∀ t : Finset E, t ⊆ s → t.card = 2 → ¬ r i ⊆ convexHull ℝ (t : Set E)) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ)) (p q : ι → ℝ × ℝ),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (convexHull ℝ (s : Set E)) ∧
      F '' base = convexHull ℝ (s : Set E) ∧ F '' vertices = (s : Set E) ∧
      F '' frontier base = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ∧
      (∀ i, F '' (R '' d i) = d i) ∧
      (∀ i, c8 ℝ (R '' d i) {p i, q i}) ∧
      (∀ i, p i ≠ q i) ∧ (∀ i, R '' d i ⊆ base) ∧
      (∀ i, ({p i, q i} : Set (ℝ × ℝ)) = (R '' d i) ∩ frontier base) ∧
      (Pairwise fun i j => Disjoint (R '' d i) (R '' d j)) ∧
      (∀ i, p i ∉ vertices) ∧ (∀ i, q i ∉ vertices) ∧
      (∀ i, ¬ ({p i, q i} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ i, ¬ ({p i, q i} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0}) ∧
      (∀ i, ¬ ({p i, q i} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1}) := by
  classical
  obtain ⟨F, R, hRF, hFR, n8, am4, cW⟩ := aaP8 K hs hs3
  choose u v huv mLT using fun i => (hd i).brT
  let p := fun i => R (u i)
  let q := fun i => R (v i)
  have e0G {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : F (R x) = x := hFR hx
  have hRi : InjOn R (convexHull ℝ (s : Set E)) := by
    intro x hx y hy he
    exact (e0G hx).symm.trans ((congrArg F he).trans (e0G hy))
  have b0v (i : ι) : F '' (R '' d i) = d i := by
    rw [image_image]
    exact (image_congr fun x hx => hFR (hsub i hx)).trans (image_id _)
  have hu (i : ι) : u i ∈ d i := (hd i).1 ((mLT i).symm.subset (by simp))
  have hv (i : ι) : v i ∈ d i := (hd i).1 ((mLT i).symm.subset (by simp))
  have hpair (i : ι) : R '' r i = ({p i, q i} : Set (ℝ × ℝ)) := by
    rw [mLT i]
    simp only [image_insert_eq, image_singleton, p, q]
  have aJ4 (i : ι) : R '' d i ⊆ base := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := n8.symm.subset (hsub i hx)
    rw [← he, hRF y]
    exact hy
  have gSV (i : ι) : ({p i, q i} : Set (ℝ × ℝ)) = (R '' d i) ∩ frontier base := by
    rw [← hpair i, lW i]
    ext x
    constructor
    · rintro ⟨y, ⟨hyd, hyf⟩, rfl⟩
      obtain ⟨z, hz, he⟩ := cW.symm.subset hyf
      exact ⟨mem_image_of_mem R hyd, by rwa [← he, hRF z]⟩
    · rintro ⟨⟨y, hy, rfl⟩, hrf⟩
      exact ⟨y, ⟨hy, e0G (hsub i hy) ▸ cW.subset (mem_image_of_mem F hrf)⟩, rfl⟩
  have kO (i : ι) : Disjoint (R '' d i) vertices := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hvx
    exact disjoint_left.mp (agu i) hx
      (e0G (hsub i hx) ▸ am4.subset (mem_image_of_mem F hvx))
  have gSW (i : ι) := aaQd (r := ({p i, q i} : Set (ℝ × ℝ)))
    (fun t ht ht2 hbad => by
      let a := t.image F
      have has : a ⊆ s := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact am4.subset (mem_image_of_mem F (ht hy))
      have ha2 : a.card = 2 := (Finset.card_image_of_injective _ hRF.injective).trans ht2
      apply hnr i a has ha2
      intro x hx
      have hxR := hpair i ▸ mem_image_of_mem R hx
      have hFx := (F.toAffineMap.image_convexHull (t : Set (ℝ × ℝ))).subset
        (mem_image_of_mem F (hbad hxR))
      rw [e0G (hsub i ((hd i).1 hx))] at hFx
      change x ∈ convexHull ℝ (F '' (t : Set (ℝ × ℝ))) at hFx
      simpa only [a, Finset.coe_image] using hFx)
  refine ⟨F, R, p, q, hRF, hFR, n8, am4, cW, b0v, ?_, ?_, aJ4,
    gSV, ?_, ?_, ?_, fun i => (gSW i).1,
    fun i => (gSW i).2.1, fun i => (gSW i).2.2⟩
  · intro i
    rw [← hpair i]
    exact (hd i).affine_image R (hRi.mono (hsub i))
  · intro i he
    exact huv i (hRi (hsub i (hu i)) (hsub i (hv i)) he)
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hyx := hRi (hsub j hy) (hsub i hx) he
    exact disjoint_left.mp (hdis hij) hx (hyx ▸ hy)
  · intro i hpi
    exact disjoint_left.mp (kO i) (mem_image_of_mem R (hu i)) hpi
  · intro i hqi
    exact disjoint_left.mp (kO i) (mem_image_of_mem R (hv i)) hqi
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
theorem aaOt {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ¬ SimplyConnectedSpace (m9 L d) := by
  intro h
  let := h
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨H, _⟩ := cEp hL hd.le oT
  let z : Icc (-d) d := ⟨0, by constructor <;> linarith⟩
  let s : C(Qh (4 * L), m9 L d) :=
    ⟨fun x => H (x, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let r : C(m9 L d, Qh (4 * L)) :=
    ⟨fun x => (H.symm x).1, continuous_fst.comp H.symm.continuous⟩
  have hcomp : r.comp s = ContinuousMap.id (Qh (4 * L)) := by
    ext x
    exact congrArg Prod.fst (H.symm_apply_apply (x, z))
  let gamma := (AddCircle.bGW (4 * L)).map s.continuous
  have aag := ((simply_connected_iff_loops_nullhomotopic.mp h).2 (s 0) gamma).map r
  change (((AddCircle.bGW (4 * L)).map s.continuous).map r.continuous).Homotopic
    (Path.refl (r (s 0))) at aag
  rw [Path.map_map] at aag
  change ((AddCircle.bGW (4 * L)).map (r.comp s).continuous).Homotopic
    (Path.refl ((r.comp s) 0)) at aag
  rw [hcomp] at aag
  exact AddCircle.f55 (4 * L) (by simpa using aag)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Ann" => m9 8 1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aiV.aaHL
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (Q : Qa (lY ι κ L) V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hDQ : D ⊆ Q.source) (hS : S ⊆ interior (p7 ι κ L))
    (hpres : asa (Q '' (S ∩ frontier D))) :
    ∃ (p : P2 → lY ι κ L)
      (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon P2 (n i + 3)),
      e5 e p Ann ∧ InjOn p Ann ∧
      p '' (⋃ i, (P i).boundary ℝ) = S ∩ frontier D ∧
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) ∧
      (∀ i x, x ∈ (P i).boundary ℝ → -1 < depth 8 x ∧ depth 8 x < 1) ∧
      p '' Ann ⊆ frontier D ∧
      frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann ∧
      p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
        interior (p7 ι κ L) ∧
      (∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) ∧
      ((∃ i, c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
          e5 e p (closure (P i).inside) ∧
          InjOn p (closure (P i).inside) ∧
          p '' closure (P i).inside ⊆ frontier D ∩ interior (p7 ι κ L) ∧
          p '' closure (P i).inside ∩ S = p '' (P i).boundary ℝ ∧
          Qb ((S ∩ frontier D) \ p '' (P i).boundary ℝ) ∧
          ∃ pole, pole ∈ frontier D ∩ frontier (p7 ι κ L) ∧
            pole ∉ p '' closure (P i).inside) ∨
        ((∀ i, dO.aeD (8 : ℝ) 1 ⊆ (P i).inside) ∧
          ∀ i j, i ≠ j → closure (P i).inside ⊆ (P j).inside ∨
            closure (P j).inside ⊆ (P i).inside)) := by
  classical
  obtain ⟨G,hG,hGs⟩ := hpres.aaO2
  have hSQ : S ∩ frontier D ⊆ Q.source :=
    inter_subset_right.trans (b.ball.aoY.trans hDQ)
  have hGQ : G.space ⊆ Q.target := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hGs.subset hz
    exact Q.map_source (hSQ hx)
  have aar : Q.symm '' G.space = S ∩ frontier D := by
    rw [hGs]
    exact Q.symm_image_image_of_subset_source hSQ
  have aaO3 : S ∩ frontier D ⊆ frontier D ∩ interior (p7 ι κ L) :=
    fun _ hx => ⟨hx.2,hS hx.1⟩
  obtain ⟨s,F,K,J,B,H,g,ann,f,C,q,hFc,hF,hFi,hK,hKs,hH,hgc,hg,abw,a5X,bBg,
    aT9,egV,hf,hfi,hC,hq,abR,ahb,am5,hval,himage⟩ :=
    b.aaMQ he hdim hi Q hQ G hG
      hGQ aar aaO3 (hGs.symm ▸ hpres)
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have hJ : J.space = F '' (D ∩ frontier (p7 ι κ L)) :=
    a5X.trans (congrArg (fun U => F '' U) hmark.symm)
  obtain ⟨p,m,n,P,hp,hpi,hpC,hP,hcover,hdis,hstrict,ah0,eAJ,aMk,cQU,hpF,halt⟩ :=
    aaO4 F hFi K hKs H hH g hg abw
      b.ball.aoY b.a0c (inter_subset_left.trans (hS.trans interior_subset))
      hJ ann aT9 egV ahb am5 himage
  refine ⟨p,m,n,P,hp,hpi,hcover ▸ hpC,hP,hdis,hstrict,ah0,eAJ,aMk,cQU,?_⟩
  rcases halt with ⟨i,hd,hpD,hpiD,hbody,kS,awd,pole,bdt,hout⟩ | aze
  · refine Or.inl ⟨i,hd,hpD,hpiD,hbody,?_,awd,pole,bdt,hout⟩
    have heq : p '' closure (P i).inside ∩ S =
        p '' closure (P i).inside ∩ (S ∩ frontier D) := by
      ext x
      exact ⟨fun hx => ⟨hx.1,hx.2,(hbody hx.1).1⟩,fun hx => ⟨hx.1,hx.2.1⟩⟩
    exact heq.trans kS
  · exact Or.inr aze
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.aavI
    {X E ι : Type*} [Qc X] [T2Space X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ I)) (hci : InjOn c (N.space ×ˢ I))
    (hzero : c '' (N.space ×ˢ {(0 : ℝ)}) = S) :
    ∃ F : V3 × ℝ → X,
      e5 e F (Sphere ×ˢ I) ∧ InjOn F (Sphere ×ˢ I) ∧
      (∀ x ∈ Sphere, F (x,0) = s.map x) ∧
      ∀ A : Set ℝ, F '' (Sphere ×ˢ A) = c '' (N.space ×ˢ A) := by
  classical
  let a : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have ha : fF a N.space :=
    ⟨N,hN,rfl,N.wY a⟩
  have hs : e5 e (fun x => c (x,0)) N.space :=
    hc.afH N hN ha (fun x hx => ⟨hx,by norm_num⟩)
  have hsi : InjOn (fun x => c (x,0)) N.space := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hci ⟨hx,by norm_num⟩ ⟨hy,by norm_num⟩ hxy)
  have bSy : (fun x => c (x,0)) '' N.space = S := by
    rw [←hzero]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(y,0),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,hval⟩
      exact ⟨y,hy,by simpa only [show t = 0 from ht] using hval⟩
  let : CompactSpace N.space := isCompact_iff_compactSpace.mp (N.adC hN)
  let H0 : N.space ≃ₜ ((fun x => c (x,0)) '' N.space) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (fun x => c (x,0)) N.space hsi)
      (hs.continuousOn.domRestrict.subtype_mk _)
  let H := H0.trans (Homeomorph.setCongr bSy)
  have anh (x : N.space) : (H x : X) = c ((x : E),0) := rfl
  let q : V3 → E := fun x =>
    if hx : x ∈ Sphere then H.symm (s.parametrization ⟨x,hx⟩) else 0
  have abR (x : Sphere) : q x = (H.symm (s.parametrization x) : E) := by
    simp only [q,dif_pos x.property]
  have hqN : MapsTo q Sphere N.space := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (H.symm (s.parametrization ⟨x,hx⟩)).property
  have aVd : ContinuousOn q Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp (H.symm.continuous.comp s.parametrization.continuous) using 1
    funext x
    exact abR x
  have ajO (x : V3) (hx : x ∈ Sphere) : c (q x,0) = s.map x := by
    rw [abR ⟨x,hx⟩,←anh,H.apply_symm_apply,s.map_eq ⟨x,hx⟩]
  obtain ⟨L,hL,hLS⟩ := a2d (ι := Fin 3)
  have hq : fF q Sphere := by
    have hcomp : e5 e ((fun x => c (x,0)) ∘ q) Sphere :=
      s.afd.congr (fun x hx => (ajO x hx).symm)
    exact hLS ▸ hs.a4T lV hsi L hL
      (aVd.mono hLS.subset) (fun x hx => hqN (hLS.subset hx)) (hLS.symm ▸ hcomp)
  have hqi : InjOn q Sphere := by
    intro x hx y hy hxy
    rw [abR ⟨x,hx⟩,abR ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (H.symm.injective (Subtype.ext hxy)))
  have kdo : q '' Sphere = N.space := by
    apply Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hqN hx)
    intro y hy
    let x := s.parametrization.symm (H ⟨y,hy⟩)
    refine ⟨x,x.property,?_⟩
    rw [abR x,s.parametrization.apply_symm_apply,H.symm_apply_apply]
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J,hJ,hJs,J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let F := c ∘ Prod.map q id
  have hF : e5 e F (Sphere ×ˢ I) := by
    obtain ⟨M,hM,hMs,q7⟩ := hq.prodMap hid
    rw [←hMs]
    exact hc.afH M hM ⟨M,hM,rfl,q7⟩
      (fun z hz => ⟨hqN (hMs.subset hz).1,(hMs.subset hz).2⟩)
  refine ⟨F,hF,?_,ajO,?_⟩
  · intro z hz w hw hzw
    have h := hci ⟨hqN hz.1,hz.2⟩ ⟨hqN hw.1,hw.2⟩ hzw
    exact Prod.ext (hqi hz.1 hw.1 (congrArg Prod.fst h)) (congrArg (fun p : E × ℝ => p.2) h)
  · intro A
    change (c ∘ Prod.map q id) '' (Sphere ×ˢ A) = _
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(q z.1,z.2),⟨hqN hz.1,hz.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,hy,hyq⟩ := kdo.symm.subset hz.1
      exact ⟨(y,z.2),⟨hy,hz.2⟩,by change c (q y,z.2) = c z; rw [hyq]⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem aauS
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : OpenPartialHomeomorph V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    (d : Bool → Set V3) (hd : ∀ b, c8 P2 (d b) (R.boundary ℝ))
    (dXO : d true ∪ d false = sphere (0 : V3) 1)
    (eBS : d true ∩ d false = R.boundary ℝ)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O)
    {D : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (hDT : D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (eBM : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (hDO : Q.symm '' D ⊆ O) :
    ∃ (p : Bool → V3) (U : Set X),
      IsOpen U ∧ Q.symm '' D ⊆ U ∧ U ⊆ O ∧
      (sS i).map (p true) ≠ (sS i).map (p false) ∧
      (∀ b, p b ∈ d b \ R.boundary ℝ ∧ (sS i).map (p b) ∈ S i ∧
        (sS i).map (p b) ∉ Q.symm '' D ∧ (sS i).map (p b) ∉ U) ∧
      (∀ j, j ≠ i → Disjoint U (S j)) ∧
      ∃ (H : V3 →ᴬ[ℝ] ℝ) (l : ℕ) (sigma : C3 → V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' U) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      (∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
        H (sigma x) = 0 ↔ x.1.1 = 0) ∧
      (((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → 0 < H (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → H (sigma x) < 0)) ∨
       ((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → H (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → 0 < H (sigma x)))) ∧
      ∃ caps : Bool → Set V3,
        (∀ b, c8 P2 (caps b)
          ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 (l + 3)) ∧
          caps b ⊆ Q.target ∧ Q.symm '' caps b ⊆ U ∧
          (Q.symm '' caps b) ∩ (⋃ j, S j) =
            Q.symm '' ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) ''
              Icc 0 (l + 3)) ∧
          Disjoint (caps b) (convexHull ℝ (A '' (s : Set E)))) ∧
        Disjoint (caps true) (caps false) ∧
        Disjoint (Q.symm '' caps true) (Q.symm '' caps false) ∧
        ∃ B bd : Set V3, c8 C3 B bd ∧ D ⊆ interior B ∧
          B ⊆ Q.target ∩ Q.symm ⁻¹' U ∧
          sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)) ⊆ interior B ∧
          (∀ b, caps b ⊆ interior B) ∧
          let rE := (fun z : P2 => sigma ((z.1, 0), z.2)) ''
            (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))
          let boundary := rE ∪ (caps true ∪ caps false)
          ∃ region : Set V3, c8 C3 region boundary ∧
            region ⊆ interior B ∧ frontier region = boundary ∧
            frontier region ∩ (Q.symm ⁻¹' (⋃ j, S j)) = rE ∧
            Q.symm '' region ⊆ U ∧
            (Q.symm '' region) ∩ (⋃ j, S j) = Q.symm '' rE ∧
            Disjoint (interior (Q.symm '' region)) (⋃ j, S j) ∧
            ∃ (φ : P2 → V3) (k : Bool → Set V3),
              fF φ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (l + 3)) ∧
              MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (l + 3)) Sphere ∧
              (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (l + 3),
                (sS i).map (φ z) = Q.symm (sigma ((z.1, 0), z.2))) ∧
              ((fun t : ℝ => φ (0, t)) '' Icc (0 : ℝ) (l + 3) = R.boundary ℝ) ∧
              (∀ b,
                let q := (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) ''
                  Icc (0 : ℝ) (l + 3)
                c8 P2 (k b) q ∧ k b ⊆ Sphere ∧
                c8 P2 (Sphere \ (k b \ q)) q ∧
                (sS i).map '' q = (fun t => Q.symm
                  (sigma ((if b then 1 / 4 else -1 / 4, 0), t))) '' Icc 0 (l + 3) ∧
                k b ∩ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))) = q ∧
                Disjoint (k b) (R.boundary ℝ) ∧
                (Q.symm '' region) ∩ ((sS i).map '' k b) = (sS i).map '' q) ∧
              Disjoint (k true) (k false) ∧
              (k true ∪ k false) ∪
                (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))) = Sphere := by
  classical
  have hdS (b : Bool) : d b ⊆ Sphere := by
    cases b
    · exact subset_union_right.trans dXO.subset
    · exact subset_union_left.trans dXO.subset
  have hrS : R.boundary ℝ ⊆ Sphere := (hd true).1.trans (hdS true)
  have aawY : (sS i).map '' R.boundary ℝ ⊆ S i := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(sS i).map_eq ⟨x, hrS hx⟩]
    exact ((sS i).parametrization ⟨x, hrS hx⟩).property
  obtain ⟨p, U₀, hU₀, cww, hU₀O, hpne, hp₀⟩ :=
    (sS i).qOB d hd dXO eBS
      (subset_iUnion S i) (eBM.trans aNN.symm) hO hDO
  let others := ⋃ j : {j : κ // j ≠ i}, S j.val
  have iNU : IsClosed others :=
    isClosed_iUnion_of_finite fun j => (sS j.val).isCompact.isClosed
  let U := U₀ \ others
  have hU : IsOpen U := hU₀.sdiff iNU
  have hUO : U ⊆ O := sdiff_subset.trans hU₀O
  have hDU : Q.symm '' D ⊆ U := by
    intro x hx
    refine ⟨cww hx, ?_⟩
    intro aaw0
    obtain ⟨j, hj⟩ := mem_iUnion.mp aaw0
    have aLw := eBM.subset ⟨hx, mem_iUnion.mpr ⟨j.val, hj⟩⟩
    have hxi := aawY (aNN.symm.subset aLw)
    exact disjoint_left.mp (hdis (Ne.symm j.property)) hxi hj
  have dHc (j : κ) (hji : j ≠ i) : Disjoint U (S j) := by
    apply disjoint_left.mpr
    intro x hx hxj
    exact hx.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)
  have hp (b : Bool) : p b ∈ d b \ R.boundary ℝ ∧ (sS i).map (p b) ∈ S i ∧
      (sS i).map (p b) ∉ Q.symm '' D ∧ (sS i).map (p b) ∉ U :=
    ⟨(hp₀ b).1, (hp₀ b).2.1, (hp₀ b).2.2.1, fun hx => (hp₀ b).2.2.2 hx.1⟩
  obtain ⟨H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
      dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, adJ,
      efj, f6e, B, bd, hB, hDB, hBV, iND, iNE,
      region, ccV, e0P, iNF, iNG, gRq⟩ :=
    aavS S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi (hd true) (hdS true) aNN hU
      ((image_mono hD.1).trans hDU) hD hDT eBM hDU
  let rE := (fun z : P2 => sigma ((z.1, 0), z.2)) ''
    (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) (l + 3))
  have cwu : region ⊆ Q.target := fun x hx =>
    (hBV (interior_subset (e0P hx))).1
  have e0Q : IsCompact (Q.symm '' region) :=
    ccV.isCompact.image_of_continuousOn (Q.continuousOn_symm.mono cwu)
  have f6v : Q.symm '' region ⊆ Q.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact Q.map_target (cwu hx)
  have f6w : frontier (Q.symm '' region) = Q.symm '' frontier region := by
    have hh := Q.symm.gRr
      (D := region) (by rwa [ccV.isCompact.isClosed.closure_eq])
    change Q.symm '' frontier region = Q.source ∩ frontier (Q.symm '' region) at hh
    rw [inter_eq_right.mpr (e0Q.isClosed.frontier_subset.trans f6v)] at hh
    exact hh.symm
  have qPI : frontier (Q.symm '' region) ∩ (⋃ j, S j) = Q.symm '' rE := by
    rw [f6w, ← image_inter_preimage, iNG]
  have qPJ : Q.symm '' rE ⊆ S i := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (l + 3) :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    have hdom : ((z.1, 0), z.2) ∈ oN ×ˢ Icc (0 : ℝ) (l + 3) := by
      simpa only [aVY, Fin.reduceEq, if_false] using
        aXB (1 : Fin 2) hz'
    exact (dte ⟨_, hdom⟩).mpr ((bBn _ hdom.1 1).mpr rfl)
  have aaw1 : frontier (Q.symm '' region) ∩ S i = Q.symm '' rE := by
    apply Subset.antisymm
    · intro x hx
      exact qPI.subset ⟨hx.1, (subset_iUnion S i) hx.2⟩
    · intro x hx
      exact ⟨(qPI.symm.subset hx).1, qPJ hx⟩
  have aaw2 : (sS i).map '' R.boundary ℝ =
      (fun t => Q.symm (sigma ((0, 0), t))) '' Icc (0 : ℝ) (l + 3) := by
    rw [aNN, ← a5l, image_image]
  obtain ⟨φ, k, hφ, hφS, egi, mF4, hk, hkdis, fs3, aaw3, aaw4⟩ :=
    (sS i).qPv Q hQ d hd dXO eBS p
      (fun b => (hp b).1) (fun b => (hp b).2.2.2)
      (by positivity : (0 : ℝ) < l + 3) sigma aUT bpw
      (fun z hz hz0 => (dte ⟨z, hz⟩).mpr
        ((bBn z.1 hz.1 1).mpr hz0))
      (by intro x hx y hy; simpa only [and_comm] using bYF ⟨x, hx⟩ ⟨y, hy⟩)
      aaw2 e0Q.isClosed gRq
      (by simpa only [rE, image_image] using aaw1)
  have qPK : (Q.symm '' region) ∩ S i = Q.symm '' rE := by
    simpa only [rE, image_image] using aaw3
  have aaw5 : (Q.symm '' region) ∩ (⋃ j, S j) = Q.symm '' rE := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxS⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxS
      by_cases hji : j = i
      · exact qPK.subset ⟨hx, hji ▸ hxj⟩
      · exact (disjoint_left.mp (dHc j hji) (gRq hx) hxj).elim
    · intro x hx
      exact ⟨(qPK.symm.subset hx).1, (subset_iUnion S i) (qPJ hx)⟩
  have e0T : Disjoint (interior (Q.symm '' region)) (⋃ j, S j) := by
    apply disjoint_left.mpr
    intro x hx hxS
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxS
    by_cases hji : j = i
    · exact disjoint_left.mp aaw4 hx (hji ▸ hxj)
    · exact disjoint_left.mp (dHc j hji) (gRq (interior_subset hx)) hxj
  exact ⟨p, U, hU, hDU, hUO, hpne, hp, dHc,
    H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
    dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, adJ,
    efj, f6e, B, bd, hB, hDB, hBV, iND, iNE,
    region, ccV, e0P, iNF, iNG, gRq, aaw5, e0T,
    φ, k, hφ, hφS, egi, mF4, hk, hkdis, fs3⟩
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaSV
    {X : Type*} [Qc X] [T2Space X]
    {D r : Set P2} (hD : Qb D) (hrD : r ⊆ D)
    {f : P2 → X} (hf : ContinuousOn f D)
    {S F : Set X} (hF : IsClosed F)
    (oL : (f '' D) ∪ F = S) (hinter : (f '' D) ∩ F = f '' r)
    (H : X ≃ₜ X) {a : P2 → X}
    (aM5 : a '' Ann = (f '' D) \ (H '' (f '' (D \ r))))
    (gSY : ∀ x ∈ Ann, a x ∈ f '' r ↔ depth 8 x = -1)
    (iPQ : ∀ x ∈ Ann, a x ∈ H '' (f '' r) ↔ depth 8 x = 1) :
    ∃ U : Set X, IsOpen U ∧ S ∩ U = a '' interior Ann ∧
      Disjoint U (f '' r) ∧ Disjoint U (H '' (f '' r)) := by
  let U := (F ∪ H '' (f '' D))ᶜ
  have hU : IsOpen U :=
    (hF.union ((hD.image_of_continuousOn hf).image H.continuous).isClosed).isOpen_compl
  have qXt : f '' r ⊆ F := hinter.symm.subset.trans inter_subset_right
  have gSZ : H '' (f '' r) ⊆ H '' (f '' D) := image_mono (image_mono hrD)
  refine ⟨U,hU,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro y ⟨hyS,hyU⟩
      have hyD : y ∈ f '' D := (oL.symm.subset hyS).resolve_right
        (fun h => hyU (Or.inl h))
      have hyA : y ∈ a '' Ann := aM5.symm.subset
        ⟨hyD,fun h => hyU (Or.inr ((image_mono (image_mono sdiff_subset)) h))⟩
      obtain ⟨x,hx,rfl⟩ := hyA
      have hbounds := arO.mp hx
      refine ⟨x,?_,rfl⟩
      rw [dYt (by norm_num : (2 : ℝ) * 1 < 8)]
      exact ⟨lt_of_le_of_ne hbounds.1 (fun h => hyU
        (Or.inl (qXt ((gSY x hx).mpr h.symm)))),
        lt_of_le_of_ne hbounds.2 (fun h => hyU
          (Or.inr (gSZ ((iPQ x hx).mpr h))))⟩
    · rintro _ ⟨x,hx,rfl⟩
      have hxA := interior_subset hx
      have fDt : depth 8 x ∈ Ioo (-1 : ℝ) 1 := by
        simpa only [dYt (by norm_num : (2 : ℝ) * 1 < 8),
          mem_preimage,mem_Ioo] using hx
      have aIa := aM5.subset (mem_image_of_mem a hxA)
      refine ⟨oL.subset (Or.inl aIa.1),?_⟩
      rintro (hF | hH)
      · have h := (gSY x hxA).mp (hinter.subset ⟨aIa.1,hF⟩)
        linarith [fDt.1]
      · obtain ⟨y,⟨z,hz,rfl⟩,hy⟩ := hH
        by_cases hzr : z ∈ r
        · have h := (iPQ x hxA).mp ⟨f z,⟨z,hzr,rfl⟩,hy⟩
          linarith [fDt.2]
        · exact aIa.2 ⟨f z,⟨z,⟨hz,hzr⟩,rfl⟩,hy⟩
  · exact disjoint_left.mpr (fun _ hx hr => hx (Or.inl (qXt hr)))
  · exact disjoint_left.mpr (fun _ hx hr => hx (Or.inr (gSZ hr)))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
private theorem rqx {aJY aYs u : ℝ}
    (hm : 0 < aJY) (hp : 0 < aYs) (hsum : aJY + aYs < 64)
    (hu : -aJY ≤ u ∧ u ≤ aYs) (theta : ℝ) :
    (theta : C0) + (u : C0) = theta ↔ u = 0 := by
  have huI : u ∈ Ico (-aJY) (-aJY + 4 * 16) := by
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hzI : (0 : ℝ) ∈ Ico (-aJY) (-aJY + 4 * 16) := by
    constructor <;> linarith
  constructor
  · intro h
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico huI hzI).mp
    apply add_left_cancel (a := (theta : C0))
    simpa using h
  · rintro rfl
    simp
private theorem ab2b {aJY aYs u theta beta : ℝ}
    (hm : 0 < aJY) (hu : -aJY ≤ u ∧ u ≤ aYs)
    (aeB : aYs < beta - theta) (aec : aJY < 64 - (beta - theta)) :
    (theta : C0) + (u : C0) ∈ AddCircle.nV (4 * 16) theta beta ↔ 0 ≤ u := by
  have huI : theta + u ∈ Ico (theta - aJY) (theta - aJY + 4 * (16 : ℝ)) := by
    constructor <;> linarith [hu.1, hu.2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have htI : t ∈ Ico (theta - aJY) (theta - aJY + 4 * (16 : ℝ)) := by
      constructor <;> linarith [ht.1, ht.2]
    rw [← AddCircle.coe_add] at htu
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI huI).mp htu
    linarith [ht.1]
  · intro h
    exact ⟨theta + u, ⟨by linarith, by linarith [hu.2]⟩, AddCircle.coe_add _ _ _⟩
theorem uY.ab2c {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {j : V2 → X0} (P : uY e R j)
    (hR : IsCompact R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hSU : P.wR ⊆ U)
    (theta : ℝ) {f : X0 → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, rG phi x = (theta : C0) + (f x : C0))
    (hpos : ∀ x ∈ U, x ∈ interior R ↔ 0 < f x)
    (hzero : ∀ x ∈ U, x ∈ frontier R ↔ f x = 0)
    {aJY aYs : ℝ} (hm : 0 < aJY) (hp : 0 < aYs)
    (hsum : aJY + aYs < 64)
    (hbound : ∀ x ∈ U, -aJY ≤ f x ∧ f x ≤ aYs) :
    ∃ (G : C(unitInterval × X0, X0)) (N : Set X0),
      IsCompact N ∧ j3 e N ∧ P.wR ⊆ interior N ∧ N ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior N → G (t, x) = q5 phi x) ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(theta : C0)} =
        (rG phi ⁻¹' {(theta : C0)} \ P.acw) ∪ P.agy ∧
      (∀ c : C0, c ∉ AddCircle.nV (4 * 16) (theta - aJY) (theta + aYs) →
        ∀ t : unitInterval, (fun x => (Q0 (G (t, x))).2) ⁻¹' {c} =
          rG phi ⁻¹' {c}) ∧
      (∀ beta : ℝ, aYs < beta - theta → aJY < 64 - (beta - theta) →
        R = rG phi ⁻¹' AddCircle.nV (4 * 16) theta beta →
        (fun x => (Q0 (G (1, x))).2) ⁻¹' AddCircle.nV (4 * 16) theta beta =
          P.vY) ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  obtain ⟨A, hA, hSA, hAU, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have heA : j3 e A := ⟨he.cover, he.compatible, hA.isClosed, kF⟩
  let r := max aJY aYs
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r := by
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans (hbound x hx).1
    · exact (hbound x hx).2.trans (le_max_right _ _)
  obtain ⟨a0, i0o, ha0, m9J, m9K, i0p⟩ :=
    he.rqy hR heA hA hU hAU hf asx
      (fun x hx => hpos x (hAU hx)) (fun x hx => hzero x (hAU hx))
      hr (fun x hx => aDS x (hAU hx))
  obtain ⟨b0, N, hN, heN, hSN, hNA, iqm, hb0, m9L, _, _, m9M, m9N⟩ :=
    P.rqj hR he hopen isOpen_interior hSA i0o ha0
      (fun x => (i0p x).2.1) (fun x => (i0p x).1) hr m9K
  let clip : ℝ → ℝ := fun u => min aYs (max (-aJY) u)
  have cdp (u : ℝ) (hu : -aJY ≤ u ∧ u ≤ aYs) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -aJY ≤ clip u ∧ clip u ≤ aYs := by
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => (dhX u).mpr hu |>.ne' h
      have hnn : ¬ u < 0 := fun hu => (cdq u).mpr hu |>.ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let a : X0 → ℝ := clip ∘ a0
  let b : X0 → ℝ := clip ∘ b0
  have hac : Continuous a := continuous_const.min (continuous_const.max i0o)
  have hbc : Continuous b := continuous_const.min (continuous_const.max iqm)
  have ha (i : ι) : k7 (a ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 aYs) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-aJY))
        (e i).open_target).max (ha0 i))
  have hb (i : ι) : k7 (b ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 aYs) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-aJY))
        (e i).open_target).max (hb0 i))
  have haf : EqOn a f A := by
    intro x hx
    change clip (a0 x) = f x
    rw [m9J hx]
    exact cdp _ (hbound x (hAU hx))
  have aHQ (x : X0) : -aJY ≤ a x ∧ a x ≤ aYs := cWX (a0 x)
  have e1a (x : X0) : -aJY ≤ b x ∧ b x ≤ aYs := cWX (b0 x)
  have hba : EqOn b a (interior N)ᶜ := fun _ hx => congrArg clip (m9L hx)
  have bl4 (x : X0) : x ∉ P.vY ↔ b x < 0 :=
    (m9M x).trans (cdq (b0 x)).symm
  have aDA : b ⁻¹' {0} = (frontier R \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (b0 x)).trans (Set.ext_iff.mp m9N x)
  let w : C(X0, ℝ) := ⟨fun x => b x - a x, hbc.sub hac⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((hb i).add (ha i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have ara (x : X0) (hx : x ∉ interior N) : w x = 0 := sub_eq_zero.mpr (hba hx)
  obtain ⟨G, eis, aoQ, a7m, i0q, dh4⟩ :=
    jw.rpI hd F w hw ara
  have hNU : N ⊆ U := hNA.trans (interior_subset.trans hAU)
  have hnormal (x : X0) (hx : x ∈ interior N) : (Q0 (G (1, x))).2 = (theta : C0) + (b x : C0) := by
    have hxA : x ∈ A := interior_subset (hNA (interior_subset hx))
    rw [i0q, zW x (hAU hxA)]
    change (theta : C0) + (f x : C0) + ((b x - a x : ℝ) : C0) = _
    rw [← haf hxA, AddCircle.coe_sub]
    abel
  have htime (t : unitInterval) (x : X0) (hx : x ∈ interior N) :
      (Q0 (G (t, x))).2 ∈ AddCircle.nV (4 * 16) (theta - aJY) (theta + aYs) := by
    let u := (1 - (t : ℝ)) * a x + (t : ℝ) * b x
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have fSA := aHQ x
    have m9O := e1a x
    have hu : -aJY ≤ u ∧ u ≤ aYs := by
      dsimp only [u]
      constructor
      · nlinarith [mul_nonneg ht1 (show 0 ≤ a x + aJY by linarith),
          mul_nonneg ht0 (show 0 ≤ b x + aJY by linarith)]
      · nlinarith [mul_nonneg ht1 (sub_nonneg.mpr fSA.2),
          mul_nonneg ht0 (sub_nonneg.mpr m9O.2)]
    refine ⟨theta + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [eis, fyi]
    change ((theta + u : ℝ) : C0) = rG phi x + (((t : ℝ) * (b x - a x) : ℝ) : C0)
    have hxA : x ∈ A := interior_subset (hNA (interior_subset hx))
    rw [zW x (hAU hxA), ← haf hxA, ← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 1
    dsimp only [u]
    ring
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR :=
    P.b7A.symm.subset.trans sdiff_subset
  refine ⟨G, N, hN, heN, hSN, hNU, aoQ, a7m, ?_, ?_, ?_, dh4⟩
  · ext x
    change (Q0 (G (1, x))).2 = (theta : C0) ↔
      (rG phi x = (theta : C0) ∧ x ∉ P.acw) ∨ x ∈ P.agy
    by_cases hx : x ∈ interior N
    · rw [hnormal x hx, rqx hm hp hsum (e1a x)]
      have hxU := hNU (interior_subset hx)
      have aCe : x ∈ frontier R ↔ rG phi x = (theta : C0) := by
        rw [zW x hxU, rqx hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      have hz : b x = 0 ↔ (x ∈ frontier R ∧ x ∉ P.acw) ∨ x ∈ P.agy :=
        Set.ext_iff.mp aDA x
      exact hz.trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · rw [a7m 1 x hx]
      have bcT : x ∉ P.acw := fun h => hx (hSN (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSN (hEC h))
      change rG phi x = (theta : C0) ↔ _
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · intro c hc t
    ext x
    change (Q0 (G (t, x))).2 = c ↔ rG phi x = c
    by_cases hx : x ∈ interior N
    · have hnew := htime t x hx
      have hold := htime 0 x hx
      rw [aoQ] at hold
      exact iff_of_false (fun h => hc (h ▸ hnew)) (fun h => hc (h ▸ hold))
    · rw [a7m t x hx]
      rfl
  · intro beta o8 eHC csn
    ext x
    change (Q0 (G (1, x))).2 ∈ AddCircle.nV (4 * 16) theta beta ↔ x ∈ P.vY
    by_cases hx : x ∈ interior N
    · rw [hnormal x hx, ab2b hm (e1a x) o8 eHC]
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge h) ((bl4 x).mp hn)
      · exact fun h => le_of_not_gt (fun hn => (bl4 x).mpr hn h)
    · rw [a7m 1 x hx]
      change rG phi x ∈ AddCircle.nV (4 * 16) theta beta ↔
        x ∈ R \ P.acw
      exact (Set.ext_iff.mp csn x).symm.trans
        (and_iff_left (fun h => hx (hSN (hUC h)))).symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
theorem ab8s
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (aJO : ∀ side : Bool,
      let N := R ∩ wM phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (bUb : ∀ s ∈ ({a, b} : Set ℝ),
      ∀ x : ↥(R ∩ wM phi ⁻¹' {(s : C0)}),
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(R ∩ wM phi ⁻¹' {(s : C0)}), X0)) x) ∧
        Function.Injective (FundamentalGroup.map (bnJ phi R s) x))
    {theta : ℝ} (lX : theta ∈ ({a, b} : Set ℝ))
    {S : Set X0} (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ wM phi ⁻¹' {(theta : C0)})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM phi ⁻¹' {(theta : C0)}) x = S)
    (lW : Disjoint S (frontier R)) :
    ∃ (psi : C(H0, H0)) (K : Set X0) (G : C(unitInterval × X0, X0)),
      IsCompact K ∧ K ⊆ interior R ∧ S ⊆ interior K ∧
      (∃ SK : Set X0, Nonempty (adW e K SK)) ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior K →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.1 = (Q0 (q5 phi x)).1.1) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel
        (q5 psi) (interior R)ᶜ) ∧
      rG psi = rG phi ∧
      Disjoint S (R ∩ wM psi ⁻¹' {(theta : C0)}) ∧
      Disjoint ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
        (R ∩ wM phi ⁻¹' {(b : C0)})) (frontier K) ∧
      (∀ s ∈ ({a, b} : Set ℝ),
        R ∩ wM psi ⁻¹' {(s : C0)} =
          (R ∩ wM phi ⁻¹' {(s : C0)}) \ K) ∧
      (∀ side : Bool,
        let N := R ∩ wM psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(b : C0)})) ∧
        ∀ s ∈ ({a, b} : Set ℝ),
          ∃ hSN : R ∩ wM psi ⁻¹' {(s : C0)} ⊆ N,
            ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
      ∀ s ∈ ({a, b} : Set ℝ),
        let P := R ∩ wM psi ⁻¹' {(s : C0)}
        ∃ hsub : P ⊆ R ∩ wM phi ⁻¹' {(s : C0)},
          (∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x)) ∧
          ∀ x : P,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) ∧
            Function.Injective (FundamentalGroup.map
              (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) x) ∧
            Function.Injective (FundamentalGroup.map (bnJ psi R s) x) ∧
            IsCyclic (FundamentalGroup P x) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hR : IsCompact R :=
    a09.of_isClosed_subset hI.1.closed (subset_univ _)
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := ⟨(ha.trans hab).le, by linarith⟩
  obtain ⟨other, hpair, fx9⟩ : ∃ other : C0,
      (((theta : C0) = (a : C0) ∧ other = (b : C0)) ∨
        ((theta : C0) = (b : C0) ∧ other = (a : C0))) ∧
      frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
        ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩
          frontier R) ∪
          ((R ∩ wM phi ⁻¹' {(theta : C0)}) ∪
            (R ∩ wM phi ⁻¹' {other})) := by
    rcases lX with rfl | rfl
    · exact ⟨(b : C0), Or.inl ⟨rfl, rfl⟩, (aJO false).2⟩
    · exact ⟨(a : C0), Or.inr ⟨rfl, rfl⟩, by
        simpa only [Bool.false_eq_true, if_false, union_comm] using (aJO false).2⟩
  have bFz (x : ↥(R ∩ wM phi ⁻¹' {(theta : C0)})) :
      IsCyclic (FundamentalGroup ↥(R ∩ wM phi ⁻¹' {(theta : C0)}) x) := by
    let : IsCyclic (FundamentalGroup C0 (bnJ phi R theta x)) :=
      acr.iZV p (by norm_num) _
    exact isCyclic_of_injective
      (FundamentalGroup.map (bnJ phi R theta) x)
      (bUb theta lX x).2
  obtain ⟨D, K, SK, _, ⟨ball⟩, _, hK, hKR, _, hSK, _, _, lower, upper,
      jG, horder, j4, dvm, cMX, fq⟩ :=
    ab8g e phi hI ha hab hb hpair
      (aJO false).1 fx9 bFz hSne hS xO lW isOpen_univ (subset_univ S)
  have dvn (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      (s : C0) ∉ AddCircle.nV p lower upper := by
    rintro ⟨z, hz, hzs⟩
    have hzI : z ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨(jG.trans_le hz.1).le, by linarith [hz.2]⟩
    rcases hs with rfl | rfl
    · exact dvm (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI haI).mp hzs) ▸ hz)
    · exact cMX (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI hbI).mp hzs) ▸ hz)
  obtain ⟨psi, G, hzero, hone, nT, hnormal, jU, aad, aXE, auY, hq,
      hrange, aQt⟩ := jw.ab8y hd F ball
    lower upper jG horder j4
    (by intro x hx; rw [← fq]; exact mem_image_of_mem _ hx)
  have gcY (x : X0) (hx : x ∉ K) :
      q5 psi x = q5 phi x :=
    (hone x).symm.trans (nT 1 x (fun hi => hx (interior_subset hi)))
  have kO (x : X0) (hx : x ∈ K) :
      wM psi x ≠ (a : C0) ∧
        wM psi x ≠ (b : C0) :=
    ⟨fun h => dvn a (Or.inl rfl) (h ▸ hrange x hx),
      fun h => dvn b (Or.inr rfl) (h ▸ hrange x hx)⟩
  have ana (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      R ∩ wM psi ⁻¹' {(s : C0)} =
        (R ∩ wM phi ⁻¹' {(s : C0)}) \ K := by
    rw [aQt (s : C0) (dvn s hs)]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have aHS (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      Disjoint (R ∩ wM phi ⁻¹' {(s : C0)}) (frontier K) := by
    apply disjoint_left.mpr
    intro x hx hxK
    rw [ball.frontier_eq] at hxK
    have cVE : wM phi x ∈ AddCircle.nV p lower upper := by
      rw [← fq]
      exact mem_image_of_mem _ hxK
    exact dvn s hs (hx.2 ▸ cVE)
  have c5X (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      ∀ x : ↥(R ∩ wM psi ⁻¹' {(s : C0)}),
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(R ∩ wM psi ⁻¹' {(s : C0)}), X0)) x) := by
    rw [ana s hs]
    exact FundamentalGroup.m8L
      hK.isClosed (aHS s hs) (fun x => (bUb s hs x).1)
  have cMc {P T : Set X0} (hPT : P ⊆ T)
      (hinj : ∀ x : P, Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) x)) :
      ∀ x : P, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hPT) x) := by
    intro x
    have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X0)).comp
          (ContinuousMap.inclusion hPT) := rfl
    have h := hinj x
    rw [heq, FundamentalGroup.map_comp] at h
    exact Function.Injective.of_comp h
  have naJ := ab8q phi psi
    hR ha hab (by simpa only [zero_add] using hb) aJO hK.isClosed hKR gcY kO
  refine ⟨psi, K, G, hK, hKR, hSK, ⟨SK, ⟨ball⟩⟩, hzero, hone, nT, hnormal, jU,
    aad, aXE, auY, ?_, hq, ?_, ?_, ana, ?_, ?_⟩
  · exact ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hzero
      map_one_left := hone
      prop' := by
        intro t x hx
        exact nT t x (fun hi => hx (hKR (interior_subset hi))) }⟩
  · rw [ana theta lX]
    exact disjoint_left.mpr fun x hx hy => hy.2 (interior_subset (hSK hx))
  · exact disjoint_union_left.mpr ⟨aHS a (Or.inl rfl), aHS b (Or.inr rfl)⟩
  · intro side
    obtain ⟨he, hf⟩ := naJ side
    refine ⟨he, hf, ?_⟩
    intro s hs
    have hSN : R ∩ wM psi ⁻¹' {(s : C0)} ⊆
        R ∩ wM psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b) := by
      intro x hx
      apply he.closed.frontier_subset
      rw [hf]
      apply Or.inr
      rcases hs with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    exact ⟨hSN, cMc hSN (c5X s hs)⟩
  · intro s hs
    have hsub : R ∩ wM psi ⁻¹' {(s : C0)} ⊆
        R ∩ wM phi ⁻¹' {(s : C0)} := by
      rw [ana s hs]
      exact sdiff_subset
    have hi := cMc hsub (c5X s hs)
    refine ⟨hsub, hi, fun x => ⟨cMc inter_subset_left (c5X s hs) x,
      c5X s hs x, ?_⟩⟩
    have xg : bnJ psi R s =
        (bnJ phi R s).comp (ContinuousMap.inclusion hsub) := by
      apply ContinuousMap.ext
      intro y
      rw [i1h, ContinuousMap.comp_apply,
        i1h, ← hone]
      exact jU 1 y
    have agL : Function.Injective
        (FundamentalGroup.map (bnJ psi R s) x) := by
      rw [xg, FundamentalGroup.map_comp]
      exact ((bUb s hs (ContinuousMap.inclusion hsub x)).2).comp (hi x)
    let : IsCyclic (FundamentalGroup C0 (bnJ psi R s x)) :=
      acr.iZV p (by norm_num) _
    exact ⟨agL, isCyclic_of_injective
      (FundamentalGroup.map (bnJ psi R s) x) agL⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rr4
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
    {R A : Set X0} (hI : alo e R)
    (hA : Qb A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bVg e R phi theta)
    {l r : ℝ}
    (hN : j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p l r))
    (cW : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p l r) =
      ((R ∩ aau psi ⁻¹' AddCircle.nV p l r) ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {theta}) ∪
          (R ∩ aau psi ⁻¹' {other})))
    {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM psi ⁻¹' AddCircle.nV p a b)
    (hinj : ∀ x : ↥(R ∩ aau psi ⁻¹' {theta}),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(R ∩ aau psi ⁻¹' {theta}), X0)) x))
    {S : Set X0} (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ aau psi ⁻¹' {theta})
    (xO : ∀ x ∈ S,
      connectedComponentIn (R ∩ aau psi ⁻¹' {theta}) x = S)
    (lW : Disjoint S (frontier R)) :
    Nonempty (oG e S) := by
  obtain ⟨n, T, hcover, _, aDX⟩ :=
    naa e phi psi auY hI
      hA hAR nT hne hreg hN cW aal aam ha hb fO kJ hinj
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset (hS hx))
  have hTi : T i = S := ((aDX i).2.2.1 x hxi).symm.trans (xO x hx)
  have csR := (aDX i).2.2.2
  rw [hTi] at csR
  rcases csR with ⟨H, j, _, _, _, hjH, _, kZ⟩ | ⟨_, aaW, _⟩
  · let z : D := ⟨dO.ajf, sphere_subset_closedBall dO.ajf.property⟩
    have hzR : j z ∈ frontier R := (kZ z).mpr dO.ajf.property
    have hzS : j z ∈ S := hjH z ▸ (H z).property
    exact (disjoint_left.mp lW hzS hzR).elim
  · exact aaW
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rr9
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qb A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bVg e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {theta}) ∪
          (R ∩ aau psi ⁻¹' {other}))) :
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = R ∩ aau psi ⁻¹' {theta} ∧
      ∀ i, IsConnected (T i) := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have hS : Qb (R ∩ aau psi ⁻¹' {theta}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (aau psi).continuous))
      (subset_univ _)
  have hlocal := rry
    e phi psi heR hA hAR nT hne hreg hN cW
  obtain ⟨s, F, K, B, g, _, _, _, hK, _, _, _, _, hg, _, _, hgs, _⟩ :=
    naf
      e a09 heR hS hlocal
  obtain ⟨n, T, hT, hc⟩ := K.rsa hK g hg.continuousOn
  exact ⟨n, T, hT.trans hgs, hc⟩
theorem ab5h
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qb A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (hne : (a : C0) ≠ (b : C0))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0))
    (hN : j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau psi ⁻¹' {(b : C0)}))) :
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = (R ∩ aau psi ⁻¹' {(a : C0)}) ∪
        (R ∩ aau psi ⁻¹' {(b : C0)}) ∧
      ∀ i, IsConnected (T i) := by
  obtain ⟨n, T, hT, hcT⟩ := rr9
    e phi psi heR hA hAR nT hne (hreg a (Or.inl rfl)) hN cW
  obtain ⟨m, U, hU, hcU⟩ := rr9
    e phi psi heR hA hAR nT hne.symm (hreg b (Or.inr rfl)) hN
      (by simpa only [union_comm] using cW)
  let index : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let V : Fin (n + m) → Set X0 := fun i => Sum.elim T U (index i)
  refine ⟨n + m, V, ?_, ?_⟩
  · rw [← hT, ← hU]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases h : index i with
      | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, by simpa [V, h] using hi⟩)
      | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by simpa [V, h] using hi⟩)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨index.symm (Sum.inl i), by simpa [V] using hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨index.symm (Sum.inr i), by simpa [V] using hi⟩
  · intro i
    cases h : index i with
    | inl j => simpa [V, h] using hcT j
    | inr j => simpa [V, h] using hcU j
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
private theorem abYW
    {X α : Type*} [Qc X]
    (e : α → Qa X V3) {K U : Set X}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f old : X → ℝ} (hf : Qg f) (ho : Qg old)
    (asx : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hoPL : ∀ i, k7 (old ∘ (e i).symm) (e i).target)
    (heq : EqOn f old (U \ K)) :
    ∃ g : X → ℝ, Qg g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g f U ∧ EqOn g old Kᶜ := by
  classical
  let g := U.piecewise f old
  have bU9 (x : X) (hx : x ∈ U) : g x = f x := piecewise_eq_of_mem U f old hx
  have b3C (x : X) (hx : x ∉ K) : g x = old x := by
    by_cases hxU : x ∈ U
    · exact (bU9 x hxU).trans (heq ⟨hxU, hx⟩)
    · exact piecewise_eq_of_notMem U f old hxU
  refine ⟨g, ?_, ?_, bU9, b3C⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · apply hf.continuousAt.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hx] with y hy
      exact bU9 y hy
    · apply ho.continuousAt.congr_of_eventuallyEq
      filter_upwards [hK.isOpen_compl.mem_nhds (show x ∉ K from fun h => hx (hKU h))]
        with y hy
      exact b3C y hy
  · intro i
    apply k7.locality
    intro y hy
    by_cases hyU : (e i).symm y ∈ U
    · let T := (e i).target ∩ (e i).symm ⁻¹' U
      have hT : IsOpen T :=
        (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
      have hg : k7 (g ∘ (e i).symm) T :=
        ((asx i).mono hT inter_subset_left).congr (fun z hz => (bU9 _ hz.2).symm)
      exact ⟨T, ⟨hy, hyU⟩, hg.mono ((e i).open_target.inter hT) inter_subset_right⟩
    · let T := (e i).target ∩ (e i).symm ⁻¹' Kᶜ
      have hT : IsOpen T :=
        (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hK.isOpen_compl
      have hg : k7 (g ∘ (e i).symm) T :=
        ((hoPL i).mono hT inter_subset_left).congr (fun z hz => (b3C _ hz.2).symm)
      exact ⟨T, ⟨hy, fun h => hyU (hKU h)⟩,
        hg.mono ((e i).open_target.inter hT) inter_subset_right⟩
theorem gXX
    {X α : Type*} [Qc X] [T2Space X] [LocallyCompactSpace X]
    {e : α → Qa X V3} {N : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e N j) (hN : Qb N) (he : j3 e N)
    (hopen : IsOpen ((Subtype.val : N → X) ⁻¹' P.acw))
    {U : Set X} (hU : IsOpen U) (hSU : P.wR ⊆ U)
    {old : X → ℝ} (hoc : Qg old)
    (ho : ∀ i, k7 (old ∘ (e i).symm) (e i).target)
    (hpos : ∀ x, x ∈ interior N ↔ 0 < old x)
    (hzero : ∀ x, x ∈ frontier N ↔ old x = 0)
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x, |old x| ≤ r) :
    ∃ (g : X → ℝ) (A : Set X), Qb A ∧ j3 e A ∧
      P.wR ⊆ interior A ∧ A ⊆ U ∧ Qg g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g old (interior A)ᶜ ∧ (∀ x, |g x| ≤ r) ∧
      (∀ x, x ∈ interior P.vY ↔ 0 < g x) ∧
      (∀ x, x ∉ P.vY ↔ g x < 0) ∧
      g ⁻¹' {0} = (frontier N \ P.acw) ∪ P.agy := by
  obtain ⟨j8, hint, cW, adq, _, _⟩ := P.a9y hN hopen
  have kpz := P.efY hN he hopen
  obtain ⟨f, hfc, hf, hsign⟩ := rpf kpz j8
  obtain ⟨A, hA, hSA, hAU, cm5⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have heA : j3 e A := ⟨he.cover, he.compatible, hA.isClosed, cm5⟩
  obtain ⟨W, hW, hAW, _, kpA⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      hA isOpen_univ (subset_univ A)
  have heW : j3 e W := ⟨he.cover, he.compatible, hW.isClosed, kpA⟩
  have hdis : Disjoint (frontier W) (frontier (interior A)ᶜ) := by
    rw [heA.cLC]
    apply disjoint_left.mpr
    intro x hxW hxA
    exact disjoint_left.mp disjoint_interior_frontier (hAW (heA.closed.frontier_subset hxA)) hxW
  have abYY := heW.mDq heA.dHL hdis
  have abYZ : Qb (W ∩ (interior A)ᶜ) := hW.inter_right isOpen_interior.isClosed_compl
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := adq.symm.subset.trans inter_subset_left
  have hnot (x : X) (hx : x ∉ interior A) : x ∉ P.wR := fun h => hx (hSA h)
  have dVK (x : X) (hx : x ∉ interior A) :
      x ∈ interior P.vY ↔ x ∈ interior N := by
    rw [hint]
    exact and_iff_left (hnot x hx)
  have c9G (x : X) (hx : x ∉ interior A) :
      x ∈ frontier P.vY ↔ x ∈ frontier N := by
    rw [cW]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact (hnot x hx (hEC h)).elim
    · exact fun h => Or.inl ⟨h, fun hs => hnot x hx (hUC hs)⟩
  obtain ⟨g0, fIb, hg0, heq0, gvr⟩ := abYY.kpy
    abYZ hfc hoc hf ho
    (fun x hx => (hpos x).symm.trans ((dVK x hx.2).symm.trans (hsign x).2.2.1))
    (fun x hx => (hzero x).symm.trans ((c9G x hx.2).symm.trans (hsign x).2.1))
    hr (fun x _ => hbound x)
  obtain ⟨g, hgc, hg, bU9, b3C⟩ := abYW e hA.isClosed isOpen_interior hAW
    fIb hoc hg0 ho (fun x hx => heq0 ⟨interior_subset hx.1,
      fun h => hx.2 (interior_subset h)⟩)
  have nT : EqOn g old (interior A)ᶜ := by
    intro x hx
    by_cases hxW : x ∈ interior W
    · exact (bU9 hxW).trans (heq0 ⟨interior_subset hxW, hx⟩)
    · exact b3C (fun h => hxW (hAW h))
  have hsg (x : X) : (x ∈ frontier P.vY ↔ g x = 0) ∧
      (x ∈ interior P.vY ↔ 0 < g x) ∧ (x ∉ P.vY ↔ g x < 0) := by
    by_cases hxW : x ∈ interior W
    · rw [bU9 hxW]
      exact ⟨(hsign x).2.1.trans (gvr x).2.2.1.symm,
        (hsign x).2.2.1.trans (gvr x).2.1.symm,
        (hsign x).2.2.2.trans (gvr x).2.2.2.symm⟩
    · have hxA : x ∉ interior A := fun h => hxW (hAW (interior_subset h))
      rw [nT hxA]
      have hz := (c9G x hxA).trans (hzero x)
      have hp := (dVK x hxA).trans (hpos x)
      refine ⟨hz, hp, ?_⟩
      rw [← kpz.closed.closure_eq, closure_eq_interior_union_frontier]
      simp only [mem_union, not_or]
      rw [hp, hz]
      constructor
      · rintro ⟨hp, hz⟩
        exact lt_of_le_of_ne (le_of_not_gt hp) hz
      · intro hn
        exact ⟨not_lt_of_ge hn.le, hn.ne⟩
  refine ⟨g, A, hA, heA, hSA, hAU, hgc, hg, nT, ?_,
    fun x => (hsg x).2.1, fun x => (hsg x).2.2, ?_⟩
  · intro x
    by_cases hxW : x ∈ interior W
    · rw [bU9 hxW]
      exact (gvr x).1
    · rw [b3C (fun h => hxW (hAW h))]
      exact hbound x
  · ext x
    exact (hsg x).1.symm.trans (Set.ext_iff.mp cW x)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
variable {X ι : Type} [Qc X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
set_option maxHeartbeats 1600000 in
theorem bw9.acBp
    (P : bw9 st R F) (O : aqA st.Carrier) :
    ∃ (T : Set (P.model.sample → ℝ × V3)) (F : Ann ≃ₜ T),
      T ⊆ P.model.boundary.space ∧ F.f8 ∧
      (∀ b, (P.aia b).space ⊆ T) ∧
      ∀ (b : Bool) (x : Ann),
        depth 8 x = (if b then 1 else -1) ↔
          (F x : P.model.sample → ℝ × V3) ∈ (P.aia b).space := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, hzero, lW, hC, hpure, abz, hconn, c, B, gamma,
    hc, lP, j8, hBK, kN, hdis, q7, k9, hBN, oW⟩ :=
    P.acBq O
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  let ccP := fun b ↦ (P.model.boundary.ai9 (P.aia b)).space
  have hcount : C.aiu = 0 :=
    (P.acBm C₀ lW c hc B gamma kN hdis q7).trans hzero
  have e2N : C.space ⊆ P.model.boundary.space := by
    intro x hx
    exact SimplicialComplex.zV (P.model.boundary.aqj C₀)
      (A.azA.aaN.subset
        (SimplicialComplex.zV (A.aaB.egW N) hx))
  have iSE (b : Bool) : ccP b ⊆ P.model.boundary.space := by
    intro x hx
    exact P.model.boundary.azA.aaN.subset
      (SimplicialComplex.zV (P.model.boundary.bJ4 (P.aia b)) hx)
  have hclosed (b : Bool) : IsClosed (ccP b) :=
    ((P.model.boundary.ai9 (P.aia b)).adC
      (P.model.boundary.kiK (P.aia b))).isClosed
  have iSF (i : Bool × Bool) (T : Set (P.model.sample → ℝ × V3))
      (hT : T ⊆ C.space) : ¬ c8 (ℝ × ℝ) T (B i).space :=
    P.acBl i.1 i.2 (c i.1) (lP i.1) (hBN i) (oW i)
      (hT.trans e2N)
  have hdec : (fun a b : P.model.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
      (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  change ∀ v ∈ C.vertices, IsConnected (C.link v).space at abz
  rw [hdec] at abz
  obtain ⟨r, D, s, t, H, hr, aeG, hH, hH0, hH1⟩ :=
    Annuli.q5b C hC hpure abz ccP hclosed
      P.gZy hconn c j8 B hBK gamma kN hdis k9 oW
      (by rw [hcount]) iSF
  have hMN (b : Bool) : (P.aia b).space ⊆ ccP b := by
    let : Fintype (P.aia b).faces :=
      (P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)).fintype
    exact P.model.boundary.c4t (P.bwS b)
  obtain ⟨T, F, hF, hT, hT0, hT1, hF0, hF1⟩ := Annuli.q5c
    C ccP (fun b ↦ (P.aia b).space) c hc P.gZy hMN lP j8
    B hBN oW r D s t hr aeG H hH hH0 hH1
  refine ⟨T, F, hT.trans ?_, hF, ?_, ?_⟩
  · exact union_subset (union_subset (iSE false) e2N) (iSE true)
  · intro b
    cases b
    · exact hT0
    · exact hT1
  · intro b x
    cases b
    · exact (hF0 x).symm
    · exact (hF1 x).symm
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => (Set.ofPred fun x : P2 => depth 8 x = -1 ∨ depth 8 x = 1)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem bVl.acyE
    {s t : Stage e S f r C} (step : Step s t)
    {R : Set M} {F : Bool → Set M}
    (A : bVl t R F)
    (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    ∃ (p : P2 → s.Carrier) (original : C(Ann, R)),
      e5 s.charts p Ann ∧
      (∀ x : Ann, (original x : M) = s.projection (p x)) ∧
      MapsTo p Ann (s.projection ⁻¹' R) ∧
      (∀ x ∈ Ann, p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      (∀ b z, s.projection (p (ab3 b z)) ∈ F b) ∧
      (∀ b, ¬ (a2h original b).Nullhomotopic) ∧
      IsLocallyInjective (fun x : Ann => p x) ∧
      Qb (aac p Ann) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → p x = p y →
        Nonempty (arZ s.charts p Ann (s.projection ⁻¹' R) x y)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
        x ≠ y → x ≠ z → p x = p y → p x = p z → y = z) ∧
      Nonempty (aH5 s.charts p Ann Rim (s.projection ⁻¹' R)) := by
  obtain ⟨B, mD⟩ := A.exists_normalized step he hF hopen hdis
  obtain ⟨K, hK, hKs⟩ := duB
  have aXD : e5 t.charts B.map K.space := hKs.symm ▸ B.afd
  have hBi : IsEmbedding (fun x : K.space => B.map x) :=
    B.embedding.comp (Homeomorph.setCongr hKs).isEmbedding
  let p := (step.projection ∘ step.inclusion) ∘ B.map
  obtain ⟨hp, hlocal, _, G, _, _, _, _, hGs, hcompact, _⟩ :=
    step.kj3 K hK aXD hBi
  have dgw : e5 s.charts p Ann := hKs ▸ hp
  have hvalue (x : P2) : s.projection (p x) = t.projection (B.map x) :=
    (step.bKi (B.map x)).symm
  have hpR : MapsTo p Ann (s.projection ⁻¹' R) := by
    intro x hx
    change s.projection (p x) ∈ R
    rw [hvalue]
    exact B.region hx
  have kZ (x : P2) (hx : x ∈ Ann) :
      p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim := by
    rw [s.bNu]
    change s.projection (p x) ∈ frontier R ↔ _
    rw [hvalue]
    have hh := B.proper ⟨x, hx⟩
    rw [t.bNu] at hh
    exact hh
  have z8 : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → p x = p y →
      Nonempty (arZ s.charts p Ann (s.projection ⁻¹' R) x y) := by
    intro x hx y hy hne hxy
    obtain ⟨T⟩ := mD ⟨x, hx⟩ ⟨y, hy⟩
      (fun h => hne (congrArg Subtype.val h)) hxy
    exact mTU B.embedding hx hy hxy T
  have hunique : ∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
      x ≠ y → x ≠ z → p x = p y → p x = p z → y = z := by
    intro x hx y hy z hz hxy hxz hpy hpz
    exact step.q7j
      (fun a ha b hb hab => congrArg Subtype.val (B.embedding.injective
        (show B.map (⟨a, ha⟩ : Ann) = B.map (⟨b, hb⟩ : Ann) from hab)))
      hx hy hz hxy hxz hpy hpz
  have hc : Qb (aac p Ann) := by
    simpa only [hGs, hKs] using hcompact
  have aqt : Nonempty (aH5 s.charts p Ann Rim
      (s.projection ⁻¹' R)) := by
    have hh := krY s.compatible K hK Rim hp
      (fun x hx => hpR (hKs.subset hx))
      (show IsClosed (aac p K.space) by simpa only [hKs] using hc.isClosed)
      (fun x hx => kZ x (hKs.subset hx))
      (by simpa only [hKs] using z8)
      (by simpa only [hKs] using hunique)
    simpa only [hKs] using hh
  refine ⟨p, B.original, dgw, fun x => (B.bKi x).trans (hvalue x).symm,
    hpR, kZ, ?_, B.essential, ?_, hc, z8, hunique, aqt⟩
  · intro b z
    rw [hvalue]
    exact B.mark b z
  · exact hlocal.comp_right (Homeomorph.setCongr hKs.symm).continuous
      (Homeomorph.setCongr hKs.symm).injective
end Geometry.aaU
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (0 : ℝ) 1
theorem qSF
    {X ι E : Type*} [Qc X] [T2Space X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R : Set X}
    {d q : Set E} (hd : c8 P2 d q)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hfR : MapsTo f d R) (kZ : ∀ x ∈ d, f x ∈ frontier R ↔ x ∈ q) :
    ∃ j : V2 → X, e5 e j Disk ∧ InjOn j Disk ∧
      MapsTo j Disk R ∧ (∀ x ∈ Disk, j x ∈ frontier R ↔ x ∈ Rim) ∧
      j '' Disk = f '' d := by
  have aSZ : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨H, hH, aRy⟩ := aSZ.buh hd
  obtain ⟨u, hu, aw6⟩ := hH
  have azI : MapsTo u Disk d := by
    intro x hx
    rw [← aw6 ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hui : InjOn u Disk := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x, hx⟩).trans (hxy.trans (aw6 ⟨y, hy⟩).symm))))
  have hju : e5 e (f ∘ u) Disk := by
    obtain ⟨K, hK, hKs, hKf⟩ := hu
    rw [← hKs]
    exact hf.afH K hK ⟨K, hK, rfl, hKf⟩
      (fun _ hx ↦ azI (hKs.subset hx))
  refine ⟨f ∘ u, hju, hfi.comp hui azI, fun x hx ↦ hfR (azI hx), ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, kZ _ (azI hx), ← aw6 ⟨x, hx⟩]
    exact (aRy ⟨x, hx⟩).symm
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨u x, azI hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x, x.property, congrArg f ((aw6 x).symm.trans (congrArg Subtype.val hx))⟩
theorem acwy
    {X ι E F B : Type*} [Qc X] [T2Space X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Qc B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qa X V3} {R A T Z O : Set X}
    (hR : Qb R) (he : j3 e R)
    {D Q : Set F} (hD : c8 P2 D Q)
    {g : F → X} (hg : e5 e g D) (hgi : InjOn g D)
    (hgR : MapsTo g D R) (aQQ : ∀ x ∈ D, g x ∈ frontier R ↔ x ∈ Q)
    (hO : IsOpen O) (hgO : g '' D ⊆ O)
    {d q W : Set E} {a b : E}
    (hd : c8 P2 d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hsubset : f '' d ⊆ g '' D)
    (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hWA : Disjoint (f '' W) A) (hfZ : Disjoint (f '' d) Z)
    (hfT : ∀ x ∈ d, f x ∈ T ↔ x ∈ W)
    (p : B × J → X) (hp : Qg p) (hpR : ∀ z, p z ∈ R)
    (hp0 : ∀ b, p (b, ⟨0, by norm_num⟩) ∈ g '' D)
    (hpzero : ∀ z, p z ∈ g '' D ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ (g '' D) ∪ range p ∪ Z) :
    ∃ k : E → X, e5 e k d ∧ InjOn k d ∧
      MapsTo k d R ∧ MapsTo k d O ∧ EqOn k f W ∧
      Disjoint (k '' d) A ∧ (∀ x ∈ d, k x ∈ T ↔ x ∈ W) ∧
      ∀ x ∈ d, k x ∈ frontier R ↔ f x ∈ frontier R := by
  obtain ⟨j, hj, hji, hjR, brJ, himage⟩ :=
    qSF hD hg hgi hgR aQQ
  apply acwx hR he hj hji hjR brJ hO
    (himage.subset.trans hgO) hd hW hWq hab hf hfi (hsubset.trans himage.superset)
    hA hT hZ hWA hfZ hfT p hp hpR
  · exact fun b ↦ himage.superset (hp0 b)
  · exact fun z ↦ by rw [himage]; exact hpzero z
  · simpa only [himage] using hcover
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem qTs
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qb R) (he : j3 e R)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ S₁ : Set P2} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (f₀ f₁ : P2 → X) (hS₁ : Qb S₁)
    (hf₀ : e5 e f₀ J.space) (hf₁ : e5 e f₁ S₁)
    (bZb : InjOn f₀ J.space) (hf₁i : InjOn f₁ S₁)
    (b3l : MapsTo f₀ J.space R)
    (kZ : ∀ x ∈ J.space, f₀ x ∈ frontier R ↔ x ∈ frontier J.space)
    (bjM : closure B₀.outer.inside ⊆ interior J.space)
    (bKd : closure B₁.outer.inside ⊆ S₁)
    (b7M : MapsTo f₁ (closure B₁.inner.inside) (interior R))
    (τ : C3 → X) (hτ : e5 e τ (_root_.dO.aeU L d))
    (hτR : MapsTo τ (_root_.dO.aeU L d) (interior R))
    (abD : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : Qh (4 * L)) = (w.2 : Qh (4 * L)))
    (gZc : Disjoint (f₁ '' closure B₁.inner.inside) (f₀ '' J.space))
    (hA : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (hB : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ f₀ '' J.space ↔ z.1.2 = -z.1.1)
    (f7h : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
      (p : m9 L d), (p : P2) = aen L (by linarith) ((s : Qh (4 * L)), u) →
        f₀ (B₀.chart p) = τ ((u, -u), s))
    (dYc : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
      (p : m9 L d), (p : P2) = aen L (by linarith) ((s : Qh (4 * L)), u) →
        f₁ (B₁.chart p) = τ ((u, u), s))
    (pieces : κ → Set P2) (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hcover : ⋃ i, pieces i = J.space ∩ f₀ ⁻¹' (f₁ '' S₁))
    (hconn : ∀ i, IsConnected (pieces i)) :
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space => k x) ∧ MapsTo k J.space R ∧
      EqOn k f₀ (J.space \ B₀.outer.inside) ∧ EqOn k f₀ (frontier J.space) ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      J.space ∩ k ⁻¹' (f₁ '' S₁) = (J.space ∩ f₀ ⁻¹' (f₁ '' S₁)) \ B₀.outer.inside ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (f₁ '' S₁) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f₀ ⁻¹' (f₁ '' S₁) : Set P2)) ∧
      ∀ (y : X) (boundary : Bool), y ∈ (f₁ '' S₁) ∩ (k '' J.space) →
        aes e (f₁ '' S₁) (f₀ '' J.space) y boundary →
        Nonempty (aes e (f₁ '' S₁) (k '' J.space) y boundary) := by
  classical
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hD := B₀.outer.aK1 B₀.aN9 B₀.aOa
  have fXg : MapsTo f₀ (closure B₀.outer.inside) (interior R) := by
    intro x hx
    rw [←self_sdiff_frontier]
    exact ⟨b3l (interior_subset (bjM hx)),fun hh =>
      ((kZ x (interior_subset (bjM hx))).mp hh).2 (bjM hx)⟩
  obtain ⟨g,hg,hgi,hgR,hgr,hgA,hgB⟩ := acpF
    hR he hd oT B₀ B₁ f₀ f₁ (J.adC hJ) hS₁
    hf₀ hf₁ bZb hf₁i (bjM.trans interior_subset) bKd fXg b7M
    τ hτ hτR abD gZc hA hB
    (fun p _ s hs hp => by
      simpa only [neg_neg] using (f7h s hs ⟨-d,le_rfl,by linarith⟩ p hp)) dYc
  have lW : f₀ '' B₀.outer.boundary ℝ = g '' B₀.outer.boundary ℝ :=
    (image_congr hgr).symm
  have kS : (g '' closure B₀.outer.inside) ∩
      (f₀ '' (J.space \ B₀.outer.inside)) = f₀ '' B₀.outer.boundary ℝ := by
    apply Subset.antisymm
    · rintro y ⟨⟨x,hx,rfl⟩,hy⟩
      have hxr := (hgB x hx).mp (image_mono sdiff_subset hy)
      exact ⟨x,hxr,(hgr hxr).symm⟩
    · rintro y ⟨x,hx,rfl⟩
      refine ⟨⟨x,hD.1 hx,hgr hx⟩,⟨x,⟨interior_subset (bjM (hD.1 hx)),?_⟩,rfl⟩⟩
      have hh : x ∈ frontier B₀.outer.inside :=
        (B₀.outer.aDc B₀.aN9 B₀.aOa).symm ▸ hx
      exact fun hin => hh.2 ((B₀.outer.aP6 B₀.aN9
        B₀.aOa).interior_eq.symm ▸ hin)
  let p0 : m9 L d := ⟨aen L (by linarith) ((0 : Qh (4 * L)),0),
    ax1 hd oT _ ⟨0,by linarith,by linarith⟩⟩
  let x : P2 := B₀.chart p0
  have bty : x ∈ closure B₀.outer.inside :=
    (B₀.carrier.subset (B₀.chart p0).property).1
  have acpG : x ∈ B₀.outer.inside := by
    rw [←B₀.outer.bF3 B₀.aN9 B₀.aOa,
      ←self_sdiff_frontier]
    refine ⟨bty,?_⟩
    rw [B₀.outer.bJb B₀.aN9 B₀.aOa]
    intro hx
    have hh := (B₀.dug p0).mp hx
    have ht : depth L (p0 : P2) = 0 := bpu (by linarith)
      (by simp; linarith) _
    linarith
  have hxA : f₀ x ∈ f₁ '' S₁ := by
    have hv := f7h 0 ⟨le_rfl,by linarith⟩ ⟨0,by linarith,by linarith⟩ p0 rfl
    change f₀ x = τ ((0,-0),0) at hv
    rw [hv]
    apply (hA _ ?_).mpr (by norm_num)
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by simp; linarith,by simp; linarith⟩⟩,
      ⟨le_rfl,by linarith⟩⟩
  obtain ⟨k,hk,hki,aas,cW,aj9,himage,hsource,hcount⟩ :=
    acpH he.compatible J hJ B₀.outer
      B₀.aN9 B₀.aOa bjM hf₀ bZb hD hg hgi lW kS
      hgA pieces hclosed hdis hcover hconn
      ⟨x,⟨interior_subset (bjM bty),hxA⟩,acpG⟩
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp (J.adC hJ)
  have hemb : IsEmbedding (fun x : J.space => k x) :=
    (hk.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hki x.property y.property hxy))).isEmbedding
  have hkR : MapsTo k J.space R := by
    intro x hx
    rcases himage.subset ⟨x,hx,rfl⟩ with ⟨y,hy,hyx⟩ | ⟨y,hy,hyx⟩
    · exact hyx ▸ b3l hy.1
    · exact hyx ▸ interior_subset (hgR hy)
  refine ⟨k,hk,hemb,hkR,aas,cW,?_,hsource,hcount,?_⟩
  · intro x hx
    by_cases hD' : x ∈ closure B₀.outer.inside
    · have bFi : k x ∈ interior R := by
        obtain ⟨y,hy,hyx⟩ := aj9.subset ⟨x,hD',rfl⟩
        exact hyx ▸ hgR hy
      exact ⟨fun h => (h.2 bFi).elim,fun h => (h.2 (bjM hD')).elim⟩
    · rw [aas ⟨hx,fun h => hD' (subset_closure h)⟩]
      exact kZ x hx
  · intro y boundary hy C
    have hold : f₀ '' J.space = f₀ '' (J.space \ B₀.outer.inside) ∪
        f₀ '' closure B₀.outer.inside := by
      rw [←image_union]
      congr 1
      apply Subset.antisymm
      · intro z hz
        by_cases hi : z ∈ B₀.outer.inside
        · exact Or.inr (subset_closure hi)
        · exact Or.inl ⟨hz,hi⟩
      · exact union_subset sdiff_subset (bjM.trans interior_subset)
    have ajN : (f₀ '' (J.space \ B₀.outer.inside)) ∩
        (f₀ '' closure B₀.outer.inside) ⊆ g '' closure B₀.outer.inside := by
      rintro z ⟨⟨x,⟨hxJ,atQ⟩,rfl⟩,w,hw,hwx⟩
      have hwx' := bZb (interior_subset (bjM hw)) hxJ hwx
      subst w
      have hxr : x ∈ B₀.outer.boundary ℝ := by
        rw [←B₀.outer.aDc B₀.aN9 B₀.aOa]
        exact ⟨hw,fun hi => atQ (interior_subset hi)⟩
      exact ⟨x,hD.1 hxr,hgr hxr⟩
    exact C.acpI
      (hD.isCompact.image_of_continuousOn
        (hf₀.continuousOn.mono (bjM.trans interior_subset))).isClosed
      (hD.isCompact.image_of_continuousOn hg.continuousOn).isClosed
      hold himage ajN hgA hy
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
open aqa
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem j3.acuq
    {ι : Type*} {e : ι → Qa X0 V3} {R S : Set X0}
    (he : j3 e R) (hR : Qb R) (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) (x : X0) = S)
    (hnt : Nontrivial (Qf S x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    ∃ (h : (Qh (64 : ℝ) × Qh (64 : ℝ)) ≃ₜ S) (v : ℝ × ℝ → X0),
      e5 e v (aMN 64) ∧
      ∀ z : Square 64, v (z.1, z.2) = (h (projection 64 z) : X0) := by
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨_, s, K, F, H, M, h, _, hF, aos, hvalue⟩ :=
    he.act8 hR hS x xO hnt hinj
  obtain ⟨v, hv, hval⟩ := M.acuo H F hF aos h hvalue
  exact ⟨h, v, hv, hval⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem uY.acl2
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (j8 : Qb P.vY) :
    IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) := by
  have heq : ((Subtype.val : R → X) ⁻¹' P.acw) =
      ((Subtype.val : R → X) ⁻¹' P.vY)ᶜ := by
    ext x
    simp [uY.vY, x.property]
  rw [heq]
  exact (j8.isClosed.preimage continuous_subtype_val).isOpen_compl
theorem uY.ryb
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qb R) (j8 : Qb P.vY)
    (hI : alo e R) : alo e P.vY :=
  P.ab18 hR hI (P.acl2 j8)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
open Classical in
theorem j3.acGe
    {E ι : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    {e : ι → Qa X0 V3} {R S : Set X0}
    (he : j3 e R) (hR : Qb R) (hS : S ⊆ frontier R)
    (oL : ∀ x ∈ S, _root_.connectedComponentIn S x = _root_.connectedComponentIn (frontier R) x)
    (hnt : ∀ x : S, Nontrivial (Qf (_root_.connectedComponentIn S x)
      ⟨x, mem_connectedComponentIn x.property⟩))
    (hinj : ∀ x : frontier R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier R, X0)) x))
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (f : E → X0) (hf : e5 e f J.space)
    (H : J.space ≃ₜ S) (hH : ∀ z : J.space, f z = (H z : X0))
    (D : J.lJ.pZ.ConnectedComponent) :
    Nonempty (aqa.aGT 64 (J.abX D)) := by
  obtain ⟨T, G, hTS, xO, hG⟩ :=
    acGf J hJ H D
  obtain ⟨z, hz⟩ := (J.bD4 D).nonempty
  let x : S := ⟨G ⟨z, hz⟩, hTS (G ⟨z, hz⟩).property⟩
  have hxT : (x : X0) ∈ T := (G ⟨z, hz⟩).property
  have hT : T = _root_.connectedComponentIn (frontier R) x :=
    (xO x hxT).symm.trans (oL x x.property)
  have ejO : Nontrivial (Qf (_root_.connectedComponentIn (frontier R) x)
      ⟨x, mem_connectedComponentIn (hS x.property)⟩) := by
    let C := Homeomorph.setCongr (oL x x.property)
    let b : _root_.connectedComponentIn S (x : X0) := ⟨x, mem_connectedComponentIn x.property⟩
    let : Nontrivial (Qf (_root_.connectedComponentIn S (x : X0)) b) := hnt x
    exact (C.bjn b).injective.nontrivial
  have hinj' : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier R) x, X0))
      ⟨x, mem_connectedComponentIn (hS x.property)⟩) := by
    let inclusion := ContinuousMap.inclusion (connectedComponentIn_subset (frontier R) x)
    change Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier R, X0)).comp inclusion) _)
    rw [FundamentalGroup.map_comp]
    apply (hinj _).comp
    exact FundamentalGroup.e4S
      (connectedComponentIn_subset (frontier R) x)
      (fun y hy => (connectedComponentIn_eq hy).symm) _
  have hK : (J.abX D).faces.Finite :=
    hJ.subset (J.aqj D)
  apply he.acGb hR x (hS x.property)
    ejO hinj' (J.abX D) hK f
    (hf.restrict_finite _ hK (SimplicialComplex.zV (J.aqj D)))
    (G.trans (Homeomorph.setCongr hT))
  intro w
  exact (hH (Set.inclusion
    (SimplicialComplex.zV (J.aqj D)) w)).trans (hG w).symm
open Classical in
theorem j3.rqF
    {E ι : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    {e : ι → Qa X0 V3} {R S T N : Set X0}
    (he : j3 e R) (hR : Qb R)
    (hS : IsClosed S) (hT : IsClosed T) (hdis : Disjoint S T)
    (cW : frontier R = S ∪ T)
    (model : arQ e N S)
    (hnt : ∀ i (x : model.components i), Nontrivial (Qf (model.components i) x))
    (hinj : ∀ x : frontier R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier R, X0)) x))
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {r : ℝ} (hr : 0 ≤ r) (c : E × ℝ → X0)
    (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (H : J.space ≃ₜ S) (hzero : ∀ z : J.space, c (z, 0) = (H z : X0)) :
    ∃ u : J.lJ.pZ.ConnectedComponent → (ℝ × ℝ) → E,
      ∀ D, fF (u D) (Icc 0 64 ×ˢ Icc 0 64) ∧
        u D '' (Icc 0 64 ×ˢ Icc 0 64) = (J.abX D).space ∧
        ∀ z w : aqa.Square 64,
          u D (z.1, z.2) = u D (w.1, w.2) ↔
            aqa.projection 64 z = aqa.projection 64 w := by
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  have b24 : S ⊆ frontier R := cW.symm ▸ subset_union_left
  have hntS (x : S) : Nontrivial (Qf (_root_.connectedComponentIn S x)
      ⟨x, mem_connectedComponentIn x.property⟩) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (model.cover.symm.subset x.property)
    have hall : ∀ y : _root_.connectedComponentIn S (x : X0),
        Nontrivial (Qf (_root_.connectedComponentIn S (x : X0)) y) := by
      rw [(model.component i).2.2.2 x hi]
      exact hnt i
    exact hall _
  let a : E →ᴬ[ℝ] (E × ℝ) :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have ha : fF a J.space :=
    ⟨J, hJ, rfl, J.wY a⟩
  have gdt : e5 e (fun z => c (z, 0)) J.space :=
    hc.afH J hJ ha
      (fun z hz => ⟨hz, neg_nonpos.mpr hr, hr⟩)
  have hex (D : J.lJ.pZ.ConnectedComponent) :=
    he.acGe hR b24
      (fun x hx => acGh hS hT hdis cW hx)
      hntS hinj J hJ (fun z => c (z, 0)) gdt H hzero D
  let M (D : J.lJ.pZ.ConnectedComponent) := (hex D).some
  choose u hu hvalue using fun D => (M D).d0s
  refine ⟨u, fun D => ⟨hu D, ?_, ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      let w : aqa.Square 64 := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
      rw [show u D z = ((M D).map w : E) from hvalue D w]
      exact ((M D).map w).property
    · intro hy
      obtain ⟨z, hz⟩ := (M D).surjective ⟨y, hy⟩
      exact ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩,
        (hvalue D z).trans (congrArg Subtype.val hz)⟩
  · intro z w
    rw [hvalue D z, hvalue D w, Subtype.val_inj]
    rw [(M D).fibers, aqa.eED]
end PoincareMT.aY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT
set_option linter.style.haveILetI false in
theorem aakh : aaki.{u} := by
  intro M _ _ _ _ _ _ _ _ _ N I C
  letI : SimplyConnectedSpace (I.global.certificate.flow.slice 0).carrier :=
    qK5 I
  have ayi := aakj I C
    (fun B hc => aYj.aakk B hc)
  refine ⟨{ zt9 := ayi, iGB := ?_ }⟩
  intro j
  have hconn : IsConnected (Set.univ : Set (C.pieces j).carrier) := by
    rw [C.gNz j]
    exact (a13 I C.cil (C.cim j).1).conclusion.dGD
      (C.cim j).2.1
  letI : SimplyConnectedSpace (C.pieces j).carrier :=
    C.assembly.qK6 j hconn
  have hs : Nonempty (a4J (C.pieces j)) := by
    rw [C.gNz j]
    exact (a13 I C.cil (C.cim j).1).conclusion.fqz
      (C.cim j).2.1 (ayi j)
  exact Classical.choice (Classical.choice hs).iKi
end PoincareMT
end
