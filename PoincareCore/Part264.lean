/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import PoincareCore.Part260
import PoincareCore.Part261
import PoincareCore.Part262
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContDiffOn
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => AffineBasis
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => Continuous
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => IsCompact
local notation:max "Qq" => ContDiff
local notation:max "Qr" => IntervalIntegrable
local notation:max "Qs" => TangentBundle
local notation:max "Qt" => HasDerivWithinAt
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => MeasurableSpace
local notation:max "Qx" => MDifferentiableAt
local notation:max "Qy" => PreconnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace ODE
variable {E : Type*} [Qf E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
private noncomputable local instance cIM : Qf (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qf (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qf (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem oZO {a b : ℝ} (hab : a < b) {S : Set E}
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Qi ℝ ∞ B (Icc a b ×ˢ S)) (hV : Ql V (Icc a b ×ˢ S))
    (hDB : Qi ℝ ∞ DB (Icc a b ×ˢ S))
    (hDV : Qi ℝ ∞ DV (Icc a b ×ˢ S))
    (hBd : ∀ z ∈ Icc a b ×ˢ S, Qu (fun x => B (z.1, x)) (DB z) z.2)
    (hVd : ∀ z ∈ Icc a b ×ˢ S, Qu (fun x => V (z.1, x)) (DV z) z.2)
    (hsym : ∀ z ∈ Icc a b ×ˢ S, ∀ v w : E, B z v w = B z w v)
    (hpos : ∀ z ∈ Icc a b ×ˢ S, ∀ v : E, v ≠ 0 → 0 < B z v v)
    (u : ℝ → E) (hu : Qi ℝ 1 u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (hmin : ∀ η : ℝ → E, Qq ℝ ∞ η → tsupport η ⊆ Ioo a b →
      ∃ r : ℝ, 0 < r ∧
        (∀ s ∈ Icc a b, ∀ v ∈ Ioo (-r) r, u s + v • η s ∈ S) ∧
        IsLocalMin (fun v : ℝ => ∫ s in a..b,
          B (s, u s + v • η s)
            (derivWithin u (Icc a b) s + v • deriv η s)
            (derivWithin u (Icc a b) s + v • deriv η s) / 2 +
              V (s, u s + v • η s)) 0) :
    Qi ℝ ∞ u (Icc a b) ∧ ∀ s ∈ Icc a b,
      Qt
        (fun t => PoincareMT.M08.aPc (B (t, u t)) (derivWithin u (Icc a b) t))
        (PoincareMT.M08.aQC (DB (s, u s)) (DV (s, u s))
          (derivWithin u (Icc a b) s)) (Icc a b) s := by
  let C := Icc a b
  let q := derivWithin u C
  let A := fun z : ℝ × E => InnerProductSpace.continuousLinearMapOfBilin (B z)
  let F := fun t (z : E × E) => PoincareMT.M08.aQC (DB (t, z.1)) (DV (t, z.1)) z.2
  have hA : Qi ℝ ∞ A (C ×ˢ S) :=
    contDiffOn_const.clm_comp hB
  have hunit : ∀ z ∈ C ×ˢ S, IsUnit (A z) :=
    fun z hz => PoincareMT.M08.dkt (B z) (hpos z hz)
  let Ω := C ×ˢ (S ×ˢ (univ : Set E))
  let k := fun z : ℝ × (E × E) => (z.1, z.2.1)
  have hk : Qi ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have a29 : MapsTo k Ω (C ×ˢ S) := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hargs : Qi ℝ ∞
      (fun z : ℝ × (E × E) => ((DB (z.1, z.2.1), DV (z.1, z.2.1)), z.2.2)) Ω :=
    ((hDB.comp hk a29).prodMk (hDV.comp hk a29)).prodMk contDiffOn_snd.snd
  have ayH := (PoincareMT.M08.fQu (E := E)).comp_contDiffOn hargs
  have hF : Qi ℝ ∞ (Function.uncurry F) Ω := by
    apply ayH.congr
    intro z _
    rfl
  have hq : Ql q C := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  let P := fun s => A (s, u s) (q s)
  let Q := fun s => F s (u s, q s)
  have r7 : Ql (fun s => (s, u s)) C :=
    continuousOn_id.prodMk hu.continuousOn
  have cA9 : MapsTo (fun s => (s, u s)) C (C ×ˢ S) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hP : Ql P C := (hA.continuousOn.comp r7 cA9).clm_apply hq
  have lvV := PoincareMT.M08.fQt
    (hDB.continuousOn.comp r7 cA9) (hDV.continuousOn.comp r7 cA9) hq
  have hQ : Ql Q C := by
    apply lvV.congr
    intro s _
    rfl
  have bLk : Qr P volume a b := hP.intervalIntegrable_of_Icc hab.le
  have bCh : Qr Q volume a b := hQ.intervalIntegrable_of_Icc hab.le
  have aaj : ∀ φ : ℝ → ℝ, Qq ℝ ∞ φ → Qn φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • P s) =
        -(∫ s in a..b, φ s • Q s) := by
    intro φ hφ _ hsupp
    apply PoincareMT.M08.gAi P Q bLk bCh φ hφ
    intro z
    let η := fun s => φ s • z
    have hη : Qq ℝ ∞ η := hφ.smul contDiff_const
    have dNa : tsupport η ⊆ Ioo a b :=
      (tsupport_smul_subset_left φ (fun _ : ℝ => z)).trans hsupp
    obtain ⟨r, hr, hshift, hlocal⟩ := hmin η hη dNa
    have hd := intervalIntegral.vDZ hab.le isOpen_Ioo
      (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩)
      B V DB DV hB.continuousOn hV hDB.continuousOn hDV.continuousOn hBd hVd hsym
      u q η (deriv η) hu.continuousOn hq hη.continuous.continuousOn
      (hη.continuous_deriv (by simp)).continuousOn
      (fun s hs v hv => ⟨hs, hshift s hs v hv⟩)
    have hz : (∫ s in a..b, DB (s, u s) (η s) (q s) (q s) / 2 +
        B (s, u s) (q s) (deriv η s) + DV (s, u s) (η s)) = 0 :=
      hd.2.deriv.symm.trans hlocal.deriv_eq_zero
    rw [← hz]
    apply intervalIntegral.integral_congr
    intro s _
    have hηd : deriv η s = deriv φ s • z := deriv_smul_const ((hφ.differentiable (by simp)) s) z
    change deriv φ s * inner ℝ z (PoincareMT.M08.aPc (B (s, u s)) (q s)) +
      φ s * inner ℝ z (PoincareMT.M08.aQC (DB (s, u s)) (DV (s, u s)) (q s)) = _
    dsimp only
    rw [PoincareMT.M08.dbM, PoincareMT.M08.dbN, hηd]
    simp only [η, map_smul, smul_apply, smul_eq_mul]
    ring
  exact vD0 hab A F hA hunit hF u hu hmem aaj
end ODE
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {E : Type*} [Qf E] [Qj ℝ E]
  {J C : Set ℝ} (F : bY n M J) (T : ℝ) (x₀ : M)
  {U : Set E} (hU : IsOpen U) (hC : UniqueDiffOn ℝ C)
  (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
  (q : E × ℝ → Qa ℝ (Fin n)) (hq : Qi ℝ ∞ q (U ×ˢ C))
  (hmap : MapsTo q (U ×ˢ C) (extChartAt (𝓡 n) x₀).target)
include hU hC htime hq hmap
theorem vFP :
    Qi ℝ ∞ (fun z => (q z,
      M08.aPc (M08.ac9 F T x₀ (z.2, q z))
        (derivWithin (fun s => q (z.1, s)) C z.2))) (U ×ˢ C) := by
  have hv := vEJ hU hC q hq
  have hB := (M08.btE F T x₀ htime).comp
    (contDiffOn_snd.prodMk hq) (fun z hz => ⟨hz.2, hmap hz⟩)
  let L := (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm.toContinuousLinearEquiv
  exact hq.prodMk (L.contDiff.comp_contDiffOn (hB.clm_apply hv))
theorem vFQ {r : ℝ} (hr : r ∈ C) :
    Qi ℝ ∞ (fun z => (q (z, r),
      M08.aPc (M08.ac9 F T x₀ (r, q (z, r)))
        (derivWithin (fun s => q (z, s)) C r))) U :=
  (vFP F T x₀ hU hC htime q hq hmap).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hz => ⟨hz, hr⟩)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
  [T3Space C] [Qv C] [SecondCountableTopology C]
  [Qw C] [BorelSpace C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include v8
theorem o2h (t : (G.oZ.interval K).Point)
    {A : Set (G.slices t.val).Point}
    (a1K : (fun q => q.val) '' A ⊆ range e.tol9) :
    (dCF D v8 t) ⁻¹' A =
      D.point_map '' ((fun q => q.val) '' A) := by
  let f := dCF D v8 t
  ext c
  constructor
  · intro hc
    refine ⟨(f c).val, ⟨f c, hc, rfl⟩, ?_⟩
    exact D.cIc t c
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    change f (f.symm r) ∈ A
    rw [f.right_inv (a1K ⟨r, hr, rfl⟩)]
    exact hr
theorem lxR (t : (G.oZ.interval K).Point)
    {A : Set (G.slices t.val).Point} (hA : MeasurableSet A)
    (a1K : (fun q => q.val) '' A ⊆ range e.tol9) :
    m7 (G.slices t.val).abN A =
      m7 (F.metric t.val) (D.point_map '' ((fun q => q.val) '' A)) := by
  let f := dCF D v8 t
  have bzP : A ⊆ f.target := fun q hq => a1K ⟨q, hq, rfl⟩
  have hf : Qo (𝓡 n) (𝓡 n) ∞ f := jGv D v8 t
  have hmap := o2c (F.metric t.val)
    (G.slices t.val).abN f rfl hf
    (o2e D v8 t)
    (o2f D v8 t)
  have h := congrArg (fun μ : Measure (G.slices t.val).Point => μ A) hmap
  rw [Measure.map_apply hf.continuous.measurable hA, Measure.restrict_apply hA,
    inter_eq_left.mpr bzP] at h
  rw [← h, o2h D v8 t a1K]
theorem vKk
    (ko : Icc (T - iE) T ⊆ K.domain)
    {τ : ℝ} {x : G.Point} {E : acB G T x}
    (H : alT G T τ x E) (hmax : τ ≤ iE)
    (hx : x ∈ range e.tol9) :
    m7 (G.slices (T - τ)).abN
        (H.ahe '' H.carrier) =
      m7 (F.metric (T - τ))
        (D.point_map '' ((fun q => q.val) '' (H.ahe '' H.carrier))) := by
  have ht : T - τ ∈ K.domain :=
    ko ⟨sub_le_sub_left hmax T, sub_le_self T H.ai5.le⟩
  exact lxR D v8 ⟨T - τ, ht⟩
    (d9f H).open_target.measurableSet
    (lxQ D H hmax hx)
theorem vKj
    (ko : Icc (T - iE) T ⊆ K.domain)
    {τ : ℝ} {x : G.Point} {E : acB G T x}
    (H : alT G T τ x E) (hmax : τ ≤ iE)
    (hx : x ∈ range e.tol9) :
    eQu G T x τ H =
      gzz F T (D.point_map x) τ
        (D.point_map '' ((fun q => q.val) '' (H.ahe '' H.carrier))) := by
  have ht : T - τ ∈ K.domain :=
    ko ⟨sub_le_sub_left hmax T, sub_le_self T H.ai5.le⟩
  let t : (G.oZ.interval K).Point := ⟨T - τ, ht⟩
  let f := dCF D v8 t
  let A := H.ahe '' H.carrier
  have hA : MeasurableSet A := (d9f H).open_target.measurableSet
  have a1K := lxQ D H hmax hx
  have bzP : A ⊆ f.target := fun q hq => a1K ⟨q, hq, rfl⟩
  let φ : (G.slices (T - τ)).Point → ℝ := fun q =>
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-aQx G T 0 τ x q.val)
  have aeF := vJ5 (F.metric t.val)
    (G.slices t.val).abN f rfl (jGv D v8 t)
    (o2e D v8 t)
    (o2f D v8 t) hA bzP φ
  change (∫ q in A, φ q ∂m7 (G.slices (T - τ)).abN) = _
  rw [aeF]
  unfold gzz
  rw [← o2h D v8 t a1K]
  apply setIntegral_congr_fun (hA.preimage
    (jGv D v8 t).continuous.measurable)
  intro c hc
  have hpoint : D.point_map (f c).val = c := D.cIc t c
  have uj := o18 D v8 H.ai5 hmax
    E.a0H (f c).property hx (a1K ⟨f c, hc, rfl⟩)
  change φ (f c) = cbp F T (D.point_map x) τ c
  simp only [φ, cbp, if_pos H.ai5, uj, hpoint]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
noncomputable def doH (p : zH G T τ₁ τ₂ x y)
    (H : ℝ × ℝ → G.Point) (τ v : ℝ) : G.Point := by
  classical
  exact if τ ∈ Icc τ₁ τ₂ then H (Real.sqrt τ, v) else p.curve τ
variable {p : zH G T τ₁ τ₂ x y}
theorem dCE (H : ℝ × ℝ → G.Point)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ₂) (v : ℝ) :
    doH p H τ v = H (Real.sqrt τ, v) := by
  simp only [doH, if_pos hτ]
theorem vIS (H : ℝ × ℝ → G.Point)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) (v : ℝ) :
    H (s, v) = doH p H (s ^ 2) v := by
  have hs0 := (Real.sqrt_nonneg τ₁).trans hs.1
  have hτ : s ^ 2 ∈ Icc τ₁ τ₂ := by
    constructor
    · nlinarith [Real.sq_sqrt p.akW, Real.sqrt_nonneg τ₁, hs.1]
    · nlinarith [Real.sq_sqrt (p.akW.trans p.ad4.le), hs.2,
        Real.sqrt_nonneg τ₂]
  rw [dCE H hτ, Real.sqrt_sq hs0]
private theorem o1K {H : ℝ × ℝ → G.Point} {P : Set ℝ}
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU τ₁ τ₂ ×ˢ P)) {v : ℝ} (hv : v ∈ P) :
    Qc (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => H (s, v))
      (nU τ₁ τ₂) :=
  hH.comp (contMDiff_id.prodMk (contMDiff_const (c := v))).contMDiffOn
    (fun _ hs => ⟨hs, hv⟩)
theorem vIT {H : ℝ × ℝ → G.Point} {P : Set ℝ}
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU τ₁ τ₂ ×ˢ P)) {v : ℝ} (hv : v ∈ P) :
    Qc (𝓘(ℝ, ℝ)) (gI n) ∞
      (fun τ => doH p H τ v) (Ioo τ₁ τ₂) :=
  (jGo p.akW (o1K hH hv)).congr
    (fun _ hτ => dCE H (Ioo_subset_Icc_self hτ) v)
theorem o1L {H : ℝ × ℝ → G.Point} {P : Set ℝ}
    (lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ P,
      G.e9.rW (H (s, v)) = T - s ^ 2)
    {τ v : ℝ} (hτ : τ ∈ Icc τ₁ τ₂) (hv : v ∈ P) :
    G.e9.rW (doH p H τ v) = T - τ := by
  rw [dCE H hτ, lB _
    ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩ v hv,
    Real.sq_sqrt (p.akW.trans hτ.1)]
theorem vIU
    (j5 : aaM.{u} n) {H : ℝ × ℝ → G.Point} {P : Set ℝ}
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU τ₁ τ₂ ×ˢ P)) {v : ℝ} (hv : v ∈ P) :
    Qr (aD5 G (fun τ => doH p H τ v)
      (aEb G (fun τ => doH p H τ v)))
      MeasureTheory.volume τ₁ τ₂ := by
  have hint := o1M j5 p.akW p.ad4
    (o1K hH hv)
  apply hint.congr_uIoo
  intro τ hτ
  rw [uIoo_of_le p.ad4.le] at hτ
  apply d86
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
  exact (dCE H (Ioo_subset_Icc_self ht) v).symm
noncomputable def gzQ (j5 : aaM.{u} n)
    (R : agU G p) (H : ℝ × ℝ → G.Point) (r : ℝ) (hr : 0 < r)
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU τ₁ τ₂ ×ˢ Ioo (-r) r))
    (lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (H (s, v)) = T - s ^ 2)
    (hzero : ∀ s, H (s, 0) = R.curve s) : aoo G p R := by
  classical
  let family := doH p H
  let velocity := fun v => aEb G (fun τ => family τ v)
  have aek (s : ℝ) (hs : s ∈ nU τ₁ τ₂) (v : ℝ) :
      H (s, v) = family (s ^ 2) v := vIS H hs v
  refine {
    family := family
    dbK := velocity
    gzL := ?_
    radius := r
    radius_pos := hr
    afZ := Ioo (-r) r
    afZ_eq := rfl
    afZ_nonempty := ⟨0, neg_lt_zero.mpr hr, hr⟩
    fh9 := fun _ hv _ hτ => o1L lB hτ hv
    fP4 := ?_
    wJ := fun s v => H (s, v)
    awH := nU τ₁ τ₂ ×ˢ Ioo (-r) r
    aA2 := Subset.rfl
    azM := hH
    azL := fun s hs v _ => aek s hs v
    a0M := hzero
    jE1 := fun s v => if hs : s ∈ nU τ₁ τ₂
      then (aek s hs v).symm ▸ ((2 * s) • velocity v (s ^ 2)) else 0
    lux := ?_
    cms := ∀ v ∈ Ioo (-r) r, family τ₁ v = p.curve τ₁
    dbI := Iff.rfl
    iip := ∀ v ∈ Ioo (-r) r, family τ₂ v = p.curve τ₂
    fia := Iff.rfl
    a7U := fun _ hv => vIU j5 hH hv }
  · intro τ
    by_cases hτ : τ ∈ Icc τ₁ τ₂
    · rw [show family τ 0 = H (Real.sqrt τ, 0) from dCE H hτ 0,
        hzero, R.agrees _ ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩,
        Real.sq_sqrt (p.akW.trans hτ.1)]
    · simp only [family, doH, if_neg hτ]
  · intro v hv τ hτ
    apply iiy (T := T)
      (((vIT hH hv τ hτ).contMDiffAt
        (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt (by simp))
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
    exact o1L lB (Ioo_subset_Icc_self ht) hv
  · intro s hs v _
    rw [dif_pos hs]
theorem oYv (j5 : aaM.{u} n)
    (R : agU G p) (H : ℝ × ℝ → G.Point) (r : ℝ) (hr : 0 < r)
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU τ₁ τ₂ ×ˢ Ioo (-r) r))
    (lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (H (s, v)) = T - s ^ 2)
    (hzero : ∀ s, H (s, 0) = R.curve s)
    (hleft : ∀ v ∈ Ioo (-r) r, H (Real.sqrt τ₁, v) = p.curve τ₁)
    (hright : ∀ v ∈ Ioo (-r) r, H (Real.sqrt τ₂, v) = p.curve τ₂) :
    b1C (gzQ j5 R H r hr hH lB hzero) := by
  constructor
  · intro v hv
    exact (dCE H ⟨le_rfl, p.ad4.le⟩ v).trans (hleft v hv)
  · intro v hv
    exact (dCE H ⟨p.ad4.le, le_rfl⟩ v).trans (hright v hv)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point}
theorem vyr
    (j5 : aaM.{u} n) (p : zH G T a b x y)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hrec : ∀ q ∈ U, (G.jN.cylinder j).tol9 (lift q) = q)
    {l c r : ℝ} (hal : a < l) (hlc : l < c) (hcr : c < r) (hrb : r < b)
    (hsrc : ∀ s ∈ Ioo l r, p.curve s ∈ U) (q : G.Point) (hq : q ∈ U)
    (lB : G.e9.rW q = T - c)
    (hshift : ∀ s ∈ Ioo l r, ∀ v ∈ Icc (0 : ℝ) 1,
      (lift (p.curve s)).2.val +
        v • ((lift q).2.val - (lift (p.curve c)).2.val) ∈ G.jN.wA j) :
    ∃ r : zH G T a b x y, r.curve c = q := by
  obtain ⟨χ, bZE, _, hχ, bn7, hχc⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (isOpen_Ioo.mem_nhds ⟨hlc, hcr⟩)
  let d := (lift q).2.val - (lift (p.curve c)).2.val
  let η : ℝ → Qa ℝ (Fin n) := fun s => χ s • d
  have hη : Qq ℝ ∞ η := hχ.smul contDiff_const
  have hsupport : tsupport η ⊆ Ioo l r :=
    (tsupport_smul_subset_left χ (fun _ => d)).trans bZE
  have cZy (s : ℝ) (hs : s ∈ tsupport η) :
      (lift (p.curve s)).2.val + (1 : ℝ) • η s ∈ G.jN.wA j := by
    simpa only [one_smul, η, d] using hshift s (hsupport hs) (χ s) (bn7 ⟨s, rfl⟩)
  let r := vys p j lift η j5 hU hlift hrec
    hal (hlc.trans hcr) hrb hη hsupport (fun s hs => hsrc s (hsupport hs)) 1 cZy
  have hcU := hsrc c ⟨hlc, hcr⟩
  have htime : (lift (p.curve c)).1 = (lift q).1 := by
    apply Subtype.ext
    have vyt := p.ay6 c ⟨(hal.trans hlc).le, (hcr.trans hrb).le⟩
    have hleft := ((G.jN.cylinder j).asE (lift (p.curve c))).symm.trans
      ((congrArg G.e9.rW (hrec _ hcU)).trans vyt)
    have hright := ((G.jN.cylinder j).asE (lift q)).symm.trans
      ((congrArg G.e9.rW (hrec q hq)).trans lB)
    exact hleft.trans hright.symm
  have hpoint : (G.jN.wA j).bCZ (lift (p.curve c)).2
      ((1 : ℝ) • η c) = (lift q).2 := by
    apply Subtype.ext
    have hmem : (lift (p.curve c)).2.val + (1 : ℝ) • η c ∈ G.jN.wA j := by
      simpa only [η, hχc, one_smul, d, add_sub_cancel] using (lift q).2.property
    rw [(G.jN.wA j).dCm hmem]
    simp only [η, hχc, one_smul, d, add_sub_cancel]
  refine ⟨r, ?_⟩
  change bhw p j lift η 1 c = q
  rw [fh6 p j lift η (hrec _ hcU)]
  change (G.jN.cylinder j).tol9
    ((lift (p.curve c)).1, (G.jN.wA j).bCZ
      (lift (p.curve c)).2 ((1 : ℝ) • η c)) = q
  rw [htime, hpoint]
  exact hrec q hq
theorem vyg
    (j5 : aaM.{u} n) (p : zH G T a b x y) :
    ∃ N : Set G.Point, IsOpen N ∧ y ∈ N ∧
      N ⊆ {q | a < T - G.e9.rW q} ∧
      ∀ q ∈ N, T - G.e9.rW q < b →
        ∃ r : zH G T a b x y,
          r.curve (T - G.e9.rW q) = q := by
  obtain ⟨j, U, lift, hU, hyU, hlift, hrec, _⟩ := cbj G y
  let z := (lift y).2.val
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (G.jN.wA j).isOpen
    z (lift y).2.property
  let W := U ∩ (fun q : G.Point => (lift q).2.val) ⁻¹' Metric.ball z (ε / 4)
  have hW : IsOpen W :=
    (continuous_subtype_val.comp_continuousOn hlift.continuousOn.snd).isOpen_inter_preimage
      hU Metric.isOpen_ball
  have hyW : y ∈ W := ⟨hyU, Metric.mem_ball_self (by positivity)⟩
  have hpW : p.curve ⁻¹' W ∈ 𝓝[Icc a b] b :=
    (p.bqM b ⟨p.ad4.le, le_rfl⟩).preimage_mem_nhdsWithin
      (hW.mem_nhds (by rw [p.aQy]; exact hyW))
  rw [nhdsWithin_Icc_eq_nhdsLE p.ad4] at hpW
  obtain ⟨c₁, hc₁, hpre⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hpW
  obtain ⟨c₀, oX4, vyu⟩ := exists_between (max_lt p.ad4 hc₁)
  have hac₀ : a < c₀ := (le_max_left a c₁).trans_lt oX4
  have hpN (s : ℝ) (hs : s ∈ Icc c₀ b) : p.curve s ∈ W :=
    hpre ⟨(le_max_right a c₁).trans (oX4.le.trans hs.1), hs.2⟩
  let N := W ∩ {q : G.Point | c₀ < T - G.e9.rW q}
  have ht : Qm (fun q : G.Point => G.e9.rW q) :=
    (show ContMDiff (gI n) (𝓘(ℝ, ℝ)) ∞
      (fun q : G.Point => G.e9.rW q) from G.e9.bdJ).continuous
  have hN : IsOpen N := hW.inter (isOpen_lt continuous_const
    (continuous_const.sub ht))
  have hyN : y ∈ N := ⟨hyW, by
    change c₀ < T - G.e9.rW y
    rw [p.bhl, sub_sub_cancel]
    exact vyu⟩
  refine ⟨N, hN, hyN, (fun _ hq => hac₀.trans hq.2), ?_⟩
  intro q hq hqb
  let c := T - G.e9.rW q
  have vyv : c₀ < c := hq.2
  obtain ⟨l, luj, hlc⟩ := exists_between vyv
  obtain ⟨r, hcr, hrb⟩ := exists_between hqb
  have hcN : p.curve c ∈ W := hpN c ⟨hq.2.le, hqb.le⟩
  have hd : ‖(lift q).2.val - (lift (p.curve c)).2.val‖ < ε / 2 := by
    have hqz : ‖(lift q).2.val - z‖ < ε / 4 := by
      simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hq.1.2
    have hcz : ‖(lift (p.curve c)).2.val - z‖ < ε / 4 := by
      simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hcN.2
    have htri := norm_sub_le ((lift q).2.val - z) ((lift (p.curve c)).2.val - z)
    have heq : ((lift q).2.val - z) - ((lift (p.curve c)).2.val - z) =
        (lift q).2.val - (lift (p.curve c)).2.val := by abel
    rw [heq] at htri
    linarith
  apply vyr j5 p j lift hU hlift hrec
    (hac₀.trans luj) hlc hcr hrb
    (fun s hs => (hpN s ⟨(luj.trans hs.1).le, (hs.2.trans hrb).le⟩).1) q hq.1.1
    (by dsimp only [c]; ring)
  intro s hs v hv
  apply hball
  have hsN := hpN s ⟨(luj.trans hs.1).le, (hs.2.trans hrb).le⟩
  have hsz : ‖(lift (p.curve s)).2.val - z‖ < ε / 4 := by
    simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hsN.2
  have hsmul : ‖v • ((lift q).2.val - (lift (p.curve c)).2.val)‖ ≤
      ‖(lift q).2.val - (lift (p.curve c)).2.val‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hv.2
  rw [Metric.mem_ball, dist_eq_norm]
  have hsum := norm_add_le ((lift (p.curve s)).2.val - z)
    (v • ((lift q).2.val - (lift (p.curve c)).2.val))
  have heq : (lift (p.curve s)).2.val +
      v • ((lift q).2.val - (lift (p.curve c)).2.val) - z =
      ((lift (p.curve s)).2.val - z) +
        v • ((lift q).2.val - (lift (p.curve c)).2.val) := by abel
  rw [heq]
  linarith
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
noncomputable def oYL (C : Set ℝ)
    (q : ℝ → Qa ℝ (Fin n)) (s : ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  -M08.aEa F T x C (s, q s) (derivWithin q C s) -
    (1 / 2 : ℝ) • ((M08.dow F T x (s, q s)).comp
      (M08.aYK C (extChartAt (𝓡 n) x).target
        (M08.ac9 F T x) (s, q s)))
theorem vAD
    {C : Set ℝ} (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {q : ℝ → Qa ℝ (Fin n)} (hq : Qi ℝ ∞ q C)
    (hmem : MapsTo q C (extChartAt (𝓡 n) x).target) :
    Qi ℝ ∞ (oYL F T x C q) C := by
  have hpoint := contDiffOn_id.prodMk hq
  have hmap : MapsTo (fun s => (s, q s)) C (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hA := hq.derivWithin hC (m := ∞) (by simp)
  have hB := (M08.jFf F T x htime).comp hpoint hmap
  have hΓ := ((M08.d88 F T x hC htime).comp hpoint hmap).clm_apply hA
  have hH := (M08.dOY hC (isOpen_extChartAt_target (I := 𝓡 n) x)
    (M08.ac9 F T x) (M08.btE F T x htime)).comp
    hpoint hmap
  exact hΓ.neg.sub ((contDiffOn_const (c := (1 / 2 : ℝ))).smul (hB.clm_comp hH))
theorem vAt
    {a b t₀ : ℝ} (hab : a < b) (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    {q : ℝ → Qa ℝ (Fin n)} (hq : Qi ℝ ∞ q (Icc a b))
    (hmem : MapsTo q (Icc a b) (extChartAt (𝓡 n) x).target)
    (ht₀ : t₀ ∈ Icc a b) (v₀ : Qa ℝ (Fin n)) :
    ∃ v : ℝ → Qa ℝ (Fin n), v t₀ = v₀ ∧ Qi ℝ ∞ v (Icc a b) ∧
      ∀ s ∈ Icc a b, Qt v
        (oYL F T x (Icc a b) q s (v s)) (Icc a b) s := by
  have hL := vAD F T x (uniqueDiffOn_Icc hab)
    htime hq hmem
  obtain ⟨v, hv₀, hvd⟩ := M08.jFg _ hL.continuousOn ht₀ v₀
  exact ⟨v, hv₀, M08.jFh _ hL hvd, hvd⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
  (x₀ : G.jN.wA b)
theorem lvA {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qq ℝ ∞ η) {t v : ℝ} (ht : t ∈ Ioo τ₁ τ₂) (hsrc : p.curve t ∈ U)
    (hshift : (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    aD5 G (cA3 p b lift η v)
      (aEb G (cA3 p b lift η v)) t =
      bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
        (t, (lift (p.curve t)).2.val + v • η t)
        (deriv (fun s => (lift (p.curve s)).2.val) t + v • deriv η t)
        (deriv (fun s => (lift (p.curve s)).2.val) t + v • deriv η t) / 2 +
      cgH b (fun s => (lift (p.curve s)).1) x₀
        (t, (lift (p.curve t)).2.val + v • η t) := by
  have hp := (p.a2Y t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)
  have hL := (((hlift _ hsrc).contMDiffAt (hU.mem_nhds hsrc)).of_le (by simp)).comp t hp
  have hv : Qo (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) := contMDiff_subtype_val
  have hu := ((hv.of_le (by simp)).contMDiffAt.comp t hL.snd).contDiffAt
  have hS := (G.jN.wA b).vCc
    (fun s => (lift (p.curve s)).2) η hL.snd (hη.contDiffAt.of_le (by simp)) hshift
  have hd := (G.jN.wA b).vCd
    (fun s => (lift (p.curve s)).2) η (hu.differentiableAt (by simp))
      (hη.differentiable (by simp) t) hshift
  have lB := c1u p b lift hright (Ioo_subset_Icc_self ht) hsrc
  have hdensity := oYw b (fun s => (lift (p.curve s)).1) x₀
    (fun s => (G.jN.wA b).bCZ (lift (p.curve s)).2 (v • η s))
    (hL.fst.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)) lB
  change aD5 G (cA3 p b lift η v)
    (aEb G (cA3 p b lift η v)) t = _ at hdensity
  simpa only [hd.deriv,
    (G.jN.wA b).dCm hshift] using hdensity
theorem vCe
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (ha : τ₁ < a) (hac : a < c) (hc : c < τ₂)
    (hη : Qq ℝ ∞ η) (hsrc : ∀ t ∈ Icc a c, p.curve t ∈ U) {v : ℝ}
    (hshift : ∀ t ∈ Icc a c,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    (∫ t in a..c, aD5 G (bhw p b lift η v)
      (aEb G (bhw p b lift η v)) t) =
      ∫ t in a..c,
        bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
          (t, (lift (p.curve t)).2.val + v • η t)
          (derivWithin (fun s => (lift (p.curve s)).2.val) (Icc a c) t + v • deriv η t)
          (derivWithin (fun s => (lift (p.curve s)).2.val) (Icc a c) t + v • deriv η t) / 2 +
        cgH b (fun s => (lift (p.curve s)).1) x₀
          (t, (lift (p.curve t)).2.val + v • η t) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hac.le
  intro t ht
  have htp : t ∈ Ioo τ₁ τ₂ := ⟨ha.trans ht.1, ht.2.trans hc⟩
  have htc := Ioo_subset_Icc_self ht
  have hp := (p.a2Y t htp).contMDiffAt (isOpen_Ioo.mem_nhds htp)
  have heq : bhw p b lift η v =ᶠ[𝓝 t]
      cA3 p b lift η v := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsrc t htc))] with s hs
    exact fh6 p b lift η (hright _ hs) v
  rw [d86 heq,
    lvA p b lift η x₀ hU hlift hright hη htp
      (hsrc t htc) (hshift t htc)]
  dsimp only
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
theorem vCf
    (j5 : aaM.{u} n) (hmin : ajV p)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (ha : τ₁ < a) (hac : a < c) (hc : c < τ₂)
    (hη : Qq ℝ ∞ η) (hsupport : tsupport η ⊆ Ioo a c)
    (hsrc : ∀ t ∈ Icc a c, p.curve t ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Icc a c, ∀ v ∈ Ioo (-r) r,
        (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) ∧
      IsLocalMin (fun v : ℝ => ∫ t in a..c,
        bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
          (t, (lift (p.curve t)).2.val + v • η t)
          (derivWithin (fun s => (lift (p.curve s)).2.val) (Icc a c) t + v • deriv η t)
          (derivWithin (fun s => (lift (p.curve s)).2.val) (Icc a c) t + v • deriv η t) / 2 +
        cgH b (fun s => (lift (p.curve s)).1) x₀
          (t, (lift (p.curve t)).2.val + v • η t)) 0 := by
  have hsupp : tsupport η ⊆ Ioo τ₁ τ₂ :=
    fun _ ht => ⟨ha.trans (hsupport ht).1, (hsupport ht).2.trans hc⟩
  have hsource : ∀ t ∈ tsupport η, p.curve t ∈ U :=
    fun t ht => hsrc t (Ioo_subset_Icc_self (hsupport ht))
  obtain ⟨r, hr, hshift⟩ := jFw p b lift η hU hlift hη
    hsupp hsource
  have hadm : ∀ t ∈ Icc a c, ∀ v ∈ Ioo (-r) r,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b := by
    intro t _ v hv
    by_cases ht : t ∈ tsupport η
    · exact hshift t ht v hv
    · simpa only [image_eq_zero_of_notMem_tsupport ht, smul_zero, add_zero] using
        (lift (p.curve t)).2.property
  refine ⟨r, hr, hadm, ?_⟩
  apply (vBW p b lift η j5 hmin hU hlift hright
    ha hac hc hη hsupport hsource).congr
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with v hv
  exact vCe p b lift η x₀ hU hlift hright
    ha hac hc hη hsrc (fun t ht => hadm t ht v hv)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b} {J : Set ℝ}
private theorem vBP {s : ℝ}
    (hβ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) β J s)
    (hJ : UniqueDiffWithinAt ℝ J s) :
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) β J s (1 : ℝ)).2 =
      derivWithin (fun r => (β r).2.val) J s := by
  have hd := congrArg (fun L => (L (1 : ℝ)).2)
    (mfderivWithin_prodMk hβ.fst hβ.snd hJ.uniqueMDiffWithinAt)
  change (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) β J s (1 : ℝ)).2 =
    mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) (fun r => (β r).2) J s (1 : ℝ) at hd
  exact hd.trans ((G.jN.wA b).oZo hβ.snd hJ)
theorem oZp
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (T : ℝ) (x : G.jN.wA b) {C : Set ℝ}
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ (G.jN.interval b).domain)
    {Y : ∀ r, G.Horizontal ((G.jN.cylinder b).tol9 (β r))}
    (E : ahK G (fun r => (G.jN.cylinder b).tol9 (β r)) J Y)
    {s σ : ℝ} (hs : s ∈ J) (hJ : UniqueDiffWithinAt ℝ J s)
    (hβ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) β J s)
    (hσ : σ ∈ C) (lB : (β s).1.val = T - σ ^ 2) :
    (show EuclideanSpace ℝ (Fin n) from
      ((G.jN.metric b).abS (β s).1 (β s).2).symm
        (as7 G
          (fun r => (G.jN.cylinder b).tol9 (β r)) J Y E s)) =
      derivWithin (fun r => (show EuclideanSpace ℝ (Fin n) from
        ((G.jN.metric b).abS (β r).1 (β r).2).symm (Y r))) J s +
      M08.aEa W.flow T x C (σ, (β s).2.val)
        (derivWithin (fun r => (β r).2.val) J s)
        (((G.jN.metric b).abS (β s).1 (β s).2).symm (Y s)) := by
  have h := vBQ
    (G.jN.cylinder b).toaFv (dCo b W)
    (dop b v8 W) (vBR b v8 W)
    E hs hJ hβ
  dsimp only [dCo] at h
  rw [lB, oYs (G.jN.wA b) W.flow T htime x
    (β s).2 hσ, vBP b hβ hJ] at h
  exact h
theorem lvr
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (T : ℝ) (x : G.jN.wA b)
    (lB : ∀ r ∈ J, (β r).1.val = T - r ^ 2)
    {Y : ∀ r, G.Horizontal ((G.jN.cylinder b).tol9 (β r))}
    (E : ahK G (fun r => (G.jN.cylinder b).tol9 (β r)) J Y)
    {s : ℝ} (hs : s ∈ J) (hJ : UniqueDiffWithinAt ℝ J s)
    (hβ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) β J s) :
    (show EuclideanSpace ℝ (Fin n) from
      ((G.jN.metric b).abS (β s).1 (β s).2).symm
        (as7 G
          (fun r => (G.jN.cylinder b).tol9 (β r)) J Y E s)) =
      derivWithin (fun r => (show EuclideanSpace ℝ (Fin n) from
        ((G.jN.metric b).abS (β r).1 (β r).2).symm (Y r))) J s +
      M08.aEa W.flow T x J (s, (β s).2.val)
        (derivWithin (fun r => (β r).2.val) J s)
        (((G.jN.metric b).abS (β s).1 (β s).2).symm (Y s)) := by
  have htime (r : ℝ) (hr : r ∈ J) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  exact oZp b v8 W T x htime
    E hs hJ hβ hs (lB s hs)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vCl (q : G.Point) (U V W : G.Horizontal q) :
    cA0 G q U V W =
      cA0 G q U W V := by
  let D := G.wC.at1 (G.e9.rW q)
  exact D.cPG
    D.dBG _ _ _ _
theorem vCm
    {K : mO} {T : ayA K}
    {C : Type v} [Qb C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    {e : aFv G.e9 T C} {g : aX3 e}
    {c : a82 g.metric} (H : c0J G.wC g c)
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (t : T.Point) (x : C) (v : Qd (𝓡 n) x) :
    mvfderiv (𝓡 n) (c t.val).aF x v =
      aKR G (e.tol9 (t, x))
        (g.abS t x v).val := by
  have he : Qo (𝓡 n) (gI n) ∞
      (fun y : C => e.tol9 (t, y)) :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have heq : (c t.val).aF =
      afA G.wC ∘ (fun y : C => e.tol9 (t, y)) :=
    funext (H.scalar_eq t)
  rw [heq, mvfderiv_comp_apply x (hscalar.mdifferentiable (by simp) _)
    (he.mdifferentiable (by simp) _), ← g.abS_eq]
  rfl
theorem oYY (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun z => M08.ay9 W.flow T x (s, z)) y.val v =
      2 * s ^ 2 * aKR G
        ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v).val := by
  have hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    rw [(G.jN.wA b).bAE]
    exact mem_univ y
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by
    simpa only [extChartAt_source] using hy
  have hval : extChartAt (𝓡 n) x y = y.val := by
    rw [extChartAt_coe]
    rfl
  have hd := M08.bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (M08.cRW W.flow jo T x htime) hs
    ((extChartAt (𝓡 n) x).map_source hy')
  have h := M08.jFG W.flow jo T htime hy hs v
  rw [← hd.fderiv, ht, vCm
    (dop b v8 W) hscalar] at h
  simpa only [hval, d9b, dCo,
    auf.toaFv] using h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J C : Set ℝ} (F : bY n M J) (T : ℝ) (x₀ : M)
  (hC : UniqueDiffOn ℝ C) {q P : ℝ → Qa ℝ (Fin n)}
  (hmap : MapsTo q C (extChartAt (𝓡 n) x₀).target)
  (zW : ∀ s ∈ C, Qt (fun r => (q r, P r))
    (M08.aSd F T x₀ C s (q s, P s)) C s)
include hC hmap zW
theorem vAO :
    EqOn (fun s => M08.aPc (M08.ac9 F T x₀ (s, q s))
      (derivWithin q C s)) P C := by
  intro s hs
  have hd : Qt q
      (Ring.inverse (M08.aGl F T x₀ (s, q s)) (P s)) C s := (zW s hs).fst
  have hq : derivWithin q C s =
      Ring.inverse (M08.aGl F T x₀ (s, q s)) (P s) :=
    hd.derivWithin (hC s hs)
  change M08.aGl F T x₀ (s, q s) (derivWithin q C s) = P s
  rw [hq]
  exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A (P s))
    (Ring.mul_inverse_cancel _ (M08.dbL F T x₀ (hmap hs)))
theorem vAP :
    ∀ s ∈ C, Qt
      (fun r => M08.aPc (M08.ac9 F T x₀ (r, q r))
        (derivWithin q C r))
      (M08.aQC
        (M08.auF C (extChartAt (𝓡 n) x₀).target
          (M08.ac9 F T x₀) (s, q s))
        (M08.auF C (extChartAt (𝓡 n) x₀).target
          (M08.ay9 F T x₀) (s, q s)) (derivWithin q C s)) C s := by
  intro s hs
  have hd : Qt q
      (Ring.inverse (M08.aGl F T x₀ (s, q s)) (P s)) C s := (zW s hs).fst
  have hq : derivWithin q C s =
      Ring.inverse (M08.aGl F T x₀ (s, q s)) (P s) :=
    hd.derivWithin (hC s hs)
  have hP : Qt P
      (M08.aSd F T x₀ C s (q s, P s)).2 C s := (zW s hs).snd
  dsimp only [M08.aSd] at hP
  rw [← hq] at hP
  exact hP.congr_of_mem (vAO F T x₀ hC hmap zW) hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {Y : ∀ s, G.Horizontal (γ s)}
theorem vz0 {a b : ℝ} (hab : a < b)
    (hγ : Ql γ (Set.Icc a b))
    (hY : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.e9.Horizontal) (γ s) (Y s)) (Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      Nonempty (ahK G γ (Set.Icc a b ∩ U) Y) := by
  let e := trivializationAt (Qa ℝ (Fin n)) G.Horizontal (γ s)
  have iJ : γ ⁻¹' e.baseSet ∈ 𝓝[Set.Icc a b] s :=
    (hγ s hs).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Qa ℝ (Fin n)) G.Horizontal (γ s)))
  obtain ⟨N, hN, lC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp iJ
  obtain ⟨l, r, ⟨hls, hsr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  let l' := (l + s) / 2
  let r' := (s + r) / 2
  let c := max a l'
  let d := min b r'
  have hll : l < l' := by dsimp only [l']; linarith
  have cRU : l' < s := by dsimp only [l']; linarith
  have hsr' : s < r' := by dsimp only [r']; linarith
  have hrr : r' < r := by dsimp only [r']; linarith
  have hcd : c < d := max_lt
    (lt_min hab (hs.1.trans_lt hsr'))
    (lt_min (cRU.trans_le hs.2) (cRU.trans hsr'))
  have hsub : Set.Icc c d ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsrc : ∀ t ∈ Set.Icc c d, γ t ∈ e.baseSet := by
    intro t ht
    exact lC ⟨hlr ⟨hll.trans_le ((le_max_right _ _).trans ht.1),
      (ht.2.trans (min_le_right _ _)).trans_lt hrr⟩, hsub ht⟩
  let y := fun t => (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
    (E := G.e9.Horizontal) (γ t) (Y t))).2
  have hpair := e.contMDiffOn.comp (hY.mono hsub)
    (fun t ht => e.mem_source.mpr (hsrc t ht))
  have hy : Qi ℝ ∞ y (Set.Icc c d) :=
    ContMDiffOn.contDiffOn (fun t ht => (hpair t ht).snd)
  obtain ⟨g, hg, hgy⟩ := M08.fic hcd y hy
  let U := Set.Ioo l' r'
  have hUsub : Set.Icc a b ∩ U ⊆ Set.Icc c d := fun _ ht =>
    ⟨max_le ht.1.1 ht.2.1.le, le_min ht.1.2 ht.2.2.le⟩
  refine ⟨U, isOpen_Ioo, ⟨cRU, hsr'⟩,
    ⟨vzQ e isOpen_univ (Set.subset_univ _) g hg.contDiffOn
      (fun t ht => hsrc t (hUsub ht)) ?_⟩⟩
  intro t ht
  rw [hgy (hUsub ht)]
  exact e.symm_apply_apply_mk (hsrc t (hUsub ht)) (Y t)
theorem dok {a b : ℝ} (hab : a < b)
    (hY : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.e9.Horizontal) (γ s) (Y s)) (Set.Icc a b)) :
    Nonempty (ahK G γ (Set.Icc a b) Y) := by
  have hγ := (FiberBundle.continuous_proj
    (Qa ℝ (Fin n)) G.Horizontal).comp_continuousOn hY.continuousOn
  exact vz1 isClosed_Icc hγ
    (fun _ hs => vz0 hab hγ hY hs)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (jo : kD.{0}) (T : ℝ) {a c : ℝ} (hac : a < c)
  (htime : ∀ s ∈ Icc a c, T - s ^ 2 ∈ (G.jN.interval b).domain)
  (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ Icc a c)
  (t : (G.oZ.interval (G.jN.interval b)).Point)
  (ht : T - s ^ 2 = t.val)
private theorem oZ4 : extChartAt (𝓡 n) x y = y.val := by
  rw [extChartAt_coe]
  rfl
private theorem d9c : y ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
  rw [(G.jN.wA b).bAE]
  exact mem_univ y
include v8 jo hac htime hs ht
theorem oZb
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC)) (A v w : Qa ℝ (Fin n)) :
    M08.cgI W.flow T x (Icc a c) (s, y.val) A v w =
      -byg G.wC ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y A)
        ((G.jN.metric b).abS t y w)
        ((G.jN.metric b).abS t y A) +
      2 * s * dRX G ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y A)
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) +
      2 * s ^ 2 * dRY G
        ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) -
      4 * s * cA0 G
        ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y A)
        ((G.jN.metric b).abS t y w) := by
  have hy := (extChartAt (𝓡 n) x).map_source
    (show y ∈ (extChartAt (𝓡 n) x).source from by
      simpa only [extChartAt_source] using d9c b x y)
  have h := M08.gAf W.flow jo T
    (uniqueDiffOn_Icc hac) htime (d9c b x y) hs
    (M08.fim hac (isOpen_extChartAt_target (I := 𝓡 n) x) hs hy)
    A v w
  rw [ht, (dop b v8 W).dNA,
    oZm (dop b v8 W),
    oZl (dop b v8 W) hscalar,
    oZC (dop b v8 W)] at h
  simpa only [d9b, oZ4, dCo,
    auf.toaFv] using h
theorem luQ (v w : Qa ℝ (Fin n)) :
    M08.aYK (Icc a c) (extChartAt (𝓡 n) x).target
        (M08.ac9 W.flow T x) (s, y.val) v w =
      4 * s * arB G.wC ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) := by
  have hy := (extChartAt (𝓡 n) x).map_source
    (show y ∈ (extChartAt (𝓡 n) x).source from by
      simpa only [extChartAt_source] using d9c b x y)
  have h := congrArg (fun L => L v w)
    (M08.gAg W.flow jo T x (uniqueDiffOn_Icc hac) htime hs hy)
  simp only [smul_apply, smul_eq_mul, M08.fQs jo _ (d9c b x y)] at h
  rw [ht, (dop b v8 W).b86] at h
  simpa only [d9b, oZ4, dCo,
    auf.toaFv] using h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {α : ℝ × ℝ → G.Point} {J P : Set ℝ}
theorem vDg (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P)) :
    Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (α z) (bfR α z.1 z.2)) (J ×ˢ P) := by
  have aks := hα.gzO hJ.uniqueDiffOn hP.uniqueDiffOn
    (1 : ℝ) (k := ∞) (by simp)
  have r8 : Qo (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qs (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  apply (r8.comp_contMDiffOn aks).congr
  intro z hz
  simp only [Function.comp_apply, bfR,
    mfderivWithin_of_mem_nhds (hJ.mem_nhds hz.1)]
theorem vDh (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P)) :
    Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (α z) (bq3 α z.1 z.2)) (J ×ˢ P) := by
  have aks := hα.luy hJ.uniqueDiffOn hP
    (1 : ℝ) (k := ∞) (by simp)
  have r8 : Qo (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qs (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
theorem oYP (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    {v : ℝ} (hv : v ∈ P) :
    Nonempty (ahK G (fun s => α (s, v)) J
      (fun s => bq3 α s v)) := by
  apply gzN hJ
  exact (vDh hJ hP hα).comp
    (contMDiff_id.prodMk (contMDiff_const (c := v))).contMDiffOn (fun _ hs => ⟨hs, hv⟩)
theorem oYQ (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    {s : ℝ} (hs : s ∈ J) :
    Nonempty (ahK G (fun v => α (s, v)) P
      (fun v => bfR α s v)) := by
  apply gzN hP
  exact (vDg hJ hP hα).comp
    ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn (fun _ hv => ⟨hs, hv⟩)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ac5.k7I
    {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : ac5 F circumference) {K0 K1 K2 : ℝ}
    (af6 : awg F K0 K1 K2) :
    awg P.flow K0 K1 K2 := by
  let := P.charts.chartedSpace
  have hnorm (t : ℝ) (q : P.charts.Point) (V : Qd (𝓡 (n + 1)) q) :
      (F.metric t).cV q.1 (P.charts.split q V).1 ≤
        (P.flow.metric t).cV q V := by
    apply Real.sqrt_le_sqrt
    rw [P.ahN]
    have hc : 0 ≤ P.circle.abN.inner q.2
        (P.charts.split q V).2 (P.charts.split q V).2 := by
      by_cases hz : (P.charts.split q V).2 = 0
      · simp only [hz, map_zero, le_refl]
      · exact (P.circle.abN.pos q.2 _ hz).le
    exact le_add_of_nonneg_right hc
  have hP := ck1 P
  constructor
  · intro t ht q v hv
    rw [hP.okU]
    exact af6.cPK t ht q.1 (fun i => (P.charts.split q (v i)).1)
      (fun i => (hnorm t q (v i)).trans (hv i))
  · intro t ht q v hv
    have heq : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [heq, hP.e4_derivative_split]
    apply af6.e4_derivative t ht q.1
    intro i
    fin_cases i
    · exact (hnorm t q (v 0)).trans (hv 0)
    · exact (hnorm t q (v 1)).trans (hv 1)
    · exact (hnorm t q (v 2)).trans (hv 2)
  · intro t ht q V W hV hW
    rw [hP.e4_split]
    exact af6.e4 t ht q.1 _ _ ((hnorm t q V).trans hV) ((hnorm t q W).trans hW)
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ac5.k11
    {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : ac5 F circumference) (G : aRX P.flow) :
    okW P G := by
  let := P.charts.chartedSpace
  let := G.charts.chartedSpace
  let B : ℝ → (p : P.charts.Point) → Qd (𝓡 (n + 1)) p :=
    fun _ => P.charts.aWi
  have hP := ck1 P
  have hB : G.charts.d5T (G.charts.a1y B) :=
    (G.charts.p7w B).mpr
      (hP.c8V.comp contMDiff_fst)
  have nT (p : P.charts.Point) (t : ℝ) : fdx B p t = 0 := by
    simp only [fdx, B, deriv_const, map_zero]
  have oD (q : G.charts.Point) (V : Qd (𝓡 (n + 1)) q.1) :
      G.connection.connection (G.charts.a1y B) q
        (G.charts.horizontal q V) = 0 := by
    apply (G.charts.split q).injective
    rw [G.jrA B hB, map_zero]
    exact Prod.ext (hP.fHz q.2 q.1 V) (hP.jrE q.2 q.1 V)
  have htime (q : G.charts.Point) :
      G.connection.connection (G.charts.a1y B) q (G.charts.ajt q) = 0 := by
    let N := G.connection.connection (G.charts.a1y B) q (G.charts.ajt q)
    have hv : (G.charts.split q N).2 = 0 := G.jrB B hB q
    have hh : G.charts.horizontal q (G.charts.split q N).1 = N := by
      simpa only [hv, zero_smul, add_zero] using G.charts.mfc q N
    have hp := G.jrC B hB q (G.charts.split q N).1
    rw [nT, map_zero, zero_apply, zero_sub] at hp
    have hr : (P.flow.connection q.2).e4 q.1 (B q.2 q.1) (G.charts.split q N).1 = 0 := by
      rw [aaH.ricci_symm]
      exact hP.jrE q.2 q.1 _
    rw [hr, neg_zero, hh] at hp
    change G.metric.inner q N N = 0 at hp
    change N = 0
    by_contra hne
    exact (ne_of_gt (G.metric.pos q N hne)) hp
  intro q V
  change G.connection.connection (G.charts.a1y B) q V = 0
  rw [← G.charts.mfc q V, map_add, map_smul,
    oD, htime, smul_zero, add_zero]
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qv M] [T3Space M] [SecondCountableTopology M]
set_option maxHeartbeats 1400000 in
theorem yYi {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₂ ≤ iE)
    (p : adA F T τ₁ τ₂) (R : bGh p) :
    ∃ α : ℝ → M,
      Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc 0 (Real.sqrt τ₂)) ∧
      bf7 F T α (Ioo 0 (Real.sqrt τ₂)) ∧
      EqOn α R.path.curve (abF τ₁ τ₂) := by
  classical
  let A := Real.sqrt τ₁
  let B := Real.sqrt τ₂
  have hA : 0 < A := Real.sqrt_pos.mpr hτ₁
  have hAB : A < B := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hB : 0 < B := hA.trans hAB
  obtain ⟨c, hAc, hcB⟩ := exists_between hAB
  obtain ⟨b, hcb, hbB⟩ := exists_between hcB
  have hc : 0 < c := hA.trans hAc
  have hb : 0 < b := hc.trans hcb
  have hcm : c ^ 2 < iE := by
    have hsq := (sq_lt_sq₀ hc.le hB.le).mpr hcB
    have b9g : B ^ 2 = τ₂ := Real.sq_sqrt (hτ₁.trans p.ordered).le
    rw [b9g] at hsq
    exact hsq.trans_le hτ₂
  have foQ (s : ℝ) (hs : s ∈ Ioo 0 B) : T - s ^ 2 ∈ interior J := by
    apply eyZ ko (τ₁ := 0) le_rfl
      (hτ₁.trans p.ordered) hτ₂
    simpa only [Real.sqrt_zero, B] using hs
  have hR : bf7 F T R.path.curve (Ioo A B) :=
    qcm jo ko hτ₂ p R
  obtain ⟨β, hβ, hβ0, eef⟩ := yYj F jo T iE hA.le hAc
    hcb hcm ko acn (fun s hs ↦ foQ s ⟨hs.1, hs.2.trans hbB⟩)
    R.path.curve (hR.mono (Ioo_subset_Ioo le_rfl hbB.le))
  have hβR : EqOn β R.path.curve (Ioo A b) := by
    have h := qcq F jo T (d := 0) (e := A)
      le_rfl hA.le hc hAc hcb (fun s hs ↦ interior_subset (foQ s ⟨hs.1, hs.2.trans hbB⟩))
      hβ (hR.mono (Ioo_subset_Ioo le_rfl hbB.le)) eef (fun _ _ ↦ rfl)
    simpa only [max_eq_right hA.le] using h
  let t := (c + b) / 2
  have hct : c < t := by dsimp only [t]; linarith
  have htb : t < b := by dsimp only [t]; linarith
  let α : ℝ → M := fun s ↦ if s ≤ t then β s else R.path.curve s
  have hαβ : EqOn α β (Iio b) := by
    intro s hs
    dsimp only [α]
    split_ifs with hst
    · rfl
    · exact (eef ⟨hct.trans (lt_of_not_ge hst), hs⟩).symm
  have hαR : EqOn α R.path.curve (Ioi c) := by
    intro s hs
    dsimp only [α]
    split_ifs with hst
    · exact eef ⟨hs, hst.trans_lt htb⟩
    · rfl
  have hαL : bf7 F T α (Ioo 0 b) :=
    hβ.congr isOpen_Ioo (fun s hs ↦ hαβ hs.2)
  have hαU : bf7 F T α (Ioo c B) :=
    (hR.mono (Ioo_subset_Ioo hAc.le le_rfl)).congr isOpen_Ioo (fun s hs ↦ hαR hs.1)
  have hαI : bf7 F T α (Ioo 0 B) := by
    apply (hαL.union isOpen_Ioo isOpen_Ioo hαU).mono
    intro s hs
    by_cases hsb : s < b
    · exact Or.inl ⟨hs.1, hsb⟩
    · exact Or.inr ⟨hcb.trans_le (le_of_not_gt hsb), hs.2⟩
  have hαC : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc 0 B) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      have iJ : α =ᶠ[𝓝 (0 : ℝ)] β := eventuallyEq_of_mem (Iio_mem_nhds hb) hαβ
      exact (hβ0.congr_of_eventuallyEq (iJ.filter_mono nhdsWithin_le_nhds)
        iJ.self_of_nhds).mono Icc_subset_Ici_self
    · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      rcases eq_or_lt_of_le hs.2 with hseq | hsB
      · subst s
        have hBC : B ∈ abF τ₁ τ₂ := ⟨hAB.le, le_rfl⟩
        exact (((R.path.smooth B (R.path.adn hBC)).contMDiffAt
          (R.path.acq.mem_nhds (R.path.adn hBC))).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioi_mem_nhds hcB) hαR)).contMDiffWithinAt
      · exact ((hαI.smooth s ⟨agR, hsB⟩).contMDiffAt
          (isOpen_Ioo.mem_nhds ⟨agR, hsB⟩)).contMDiffWithinAt
  have yYk : EqOn α R.path.curve (Ioo A B) := by
    intro s hs
    by_cases hsb : s < b
    · exact (hαβ hsb).trans (hβR ⟨hs.1, hsb⟩)
    · exact hαR (hcb.trans_le (le_of_not_gt hsb))
  have yYl : EqOn α R.path.curve (Icc A B) := yYk.of_subset_closure
    (hαC.continuousOn.mono (Icc_subset_Icc hA.le le_rfl))
    (R.path.smooth.continuousOn.mono R.path.adn) Ioo_subset_Icc_self
    (by rw [closure_Ioo hAB.ne])
  exact ⟨α, hαC, hαI, yYl⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
theorem yWQ (jo : kD.{u})
    (V : dey F T τ₁ τ₂ p) (D : aHY V.toaqx)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Qq ℝ ∞ η)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.toaqx.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hleft : η (Real.sqrt τ₁) = 0) (hright : η (Real.sqrt τ₂) = 0) :
    Nonempty (agB (abF τ₁ τ₂)
      V.toaqx.ac1
        (fun s ↦ oX x (η s) (V.toaqx.ac1 s))) := by
  let A := ed4 V.toaqx
  exact iEj (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    A.acq A.adn A.curve A.smooth _
    (qbI A.acq A.adn A.curve A.smooth x η hη hsrc)
set_option maxHeartbeats 1200000 in
theorem lvn (jo : kD.{u})
    (V W : aqx F T τ₁ τ₂ p)
    (DV : aHY V) (DW : aHY W)
    (Z : ∀ s, Qd (𝓡 n) (V.ac1 s))
    (EZ : agB (abF τ₁ τ₂) V.ac1 Z)
    (c : ℝ)
    (aaL : ∀ s ∈ abF τ₁ τ₂,
      atq W s = atq V s + c • Z s)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    bDB W DW s = bDB V DV s +
      2 * c * aIn F T DV.aD9 EZ s +
      c ^ 2 * aIn F T EZ EZ s := by
  let C := abF τ₁ τ₂
  have aak : EqOn W.ac1 V.ac1 C :=
    f1t (ed4 W) (ed4 V)
  have hab : Real.sqrt τ₁ < Real.sqrt τ₂ := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hderiv : ajM F (fun r ↦ T - r ^ 2) W.ac1
      (atq W) C DW.aD9 s =
    ajM F (fun r ↦ T - r ^ 2) V.ac1
      (atq V) C DV.aD9 s +
      c • ajM F (fun r ↦ T - r ^ 2) V.ac1 Z C EZ s := by
    rw [f1u F (fun r ↦ T - r ^ 2) aak aaL
      DW.aD9 (qbJ DV.aD9 EZ c) hs
      (uniqueDiffOn_Icc hab s hs) (eXg V hs)]
    exact yWR F _ DV.aD9 EZ c hs
  have aev := drx (n := n) aak hs
  have hpair : cKz F T W.ac1 C s
        (atq W s) (atq W s)
        (ajM F (fun r ↦ T - r ^ 2) W.ac1
          (atq W) C DW.aD9 s)
        (ajM F (fun r ↦ T - r ^ 2) W.ac1
          (atq W) C DW.aD9 s) =
      cKz F T V.ac1 C s
        (atq V s + c • Z s) (atq V s + c • Z s)
        (ajM F (fun r ↦ T - r ^ 2) V.ac1
          (atq V) C DV.aD9 s +
          c • ajM F (fun r ↦ T - r ^ 2) V.ac1 Z C EZ s)
        (ajM F (fun r ↦ T - r ^ 2) V.ac1
          (atq V) C DV.aD9 s +
          c • ajM F (fun r ↦ T - r ^ 2) V.ac1 Z C EZ s) := by
    unfold cKz cvF
    rw [hderiv, aaL s hs, aev, aak hs]
  rw [euh jo W DW hs, hpair,
    euh jo V DV hs]
  exact yWS F jo T hab
    (fun r hr ↦ p.agF _ (deC p hr)) V.ac1 hs
    (eXg V hs) (atq V s) (Z s)
    (ajM F (fun r ↦ T - r ^ 2) V.ac1
      (atq V) C DV.aD9 s)
    (ajM F (fun r ↦ T - r ^ 2) V.ac1 Z C EZ s) c
theorem lvo (jo : kD.{u})
    (V W : aqx F T τ₁ τ₂ p)
    (DV : aHY V) (DW : aHY W)
    (Z : ∀ s, Qd (𝓡 n) (V.ac1 s))
    (EZ : agB (abF τ₁ τ₂) V.ac1 Z)
    (c : ℝ)
    (aaL : ∀ s ∈ abF τ₁ τ₂,
      atq W s = atq V s + c • Z s) :
    by1 W DW = by1 V DV +
      2 * c * (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aIn F T DV.aD9 EZ s) +
      c ^ 2 * (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aIn F T EZ EZ s) := by
  let R := ed4 V
  have hab : Real.sqrt τ₁ < Real.sqrt τ₂ := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have htime (r : ℝ) (hr : r ∈ abF τ₁ τ₂) : T - r ^ 2 ∈ J :=
    p.agF _ (deC p hr)
  have hI (A B : ∀ s, Qd (𝓡 n) (V.ac1 s))
      (EA : agB (abF τ₁ τ₂) V.ac1 A)
      (EB : agB (abF τ₁ τ₂) V.ac1 B) :
      Qr (aIn F T EA EB) volume
        (Real.sqrt τ₁) (Real.sqrt τ₂) :=
    (fPQ F jo T hab htime R.acq R.adn
      R.curve R.smooth A B EA EB).continuousOn.intervalIntegrable_of_Icc hab.le
  have hVV := hI _ _ DV.aD9 DV.aD9
  have hVZ := hI _ _ DV.aD9 EZ
  have hZZ := hI _ _ EZ EZ
  have hidx : Qr (bDB V DV) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply hVV.congr_uIoo
    intro s hs
    rw [uIoo_of_le hab.le] at hs
    exact (euh jo V DV (Ioo_subset_Icc_self hs)).symm
  unfold by1
  calc
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, bDB W DW s) =
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
          bDB V DV s +
            2 * c * aIn F T DV.aD9 EZ s +
            c ^ 2 * aIn F T EZ EZ s :=
      intervalIntegral.integral_congr_Ioo_of_le hab.le (fun s hs ↦
        lvn jo V W DV DW Z EZ c aaL (Ioo_subset_Icc_self hs))
    _ = _ := by
      rw [intervalIntegral.integral_add (hidx.add (hVZ.const_mul _)) (hZZ.const_mul _),
        intervalIntegral.integral_add hidx (hVZ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
theorem yWT (jo : kD.{u})
    (hmin : aEx F T τ₁ τ₂ p)
    (R : bGh p)
    (V : dey F T τ₁ τ₂ p) (D : aHY V.toaqx)
    (hzero : by1 V.toaqx D = 0)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Qq ℝ ∞ η)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.toaqx.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hleft : η (Real.sqrt τ₁) = 0) (hright : η (Real.sqrt τ₂) = 0)
    (Eη : agB (abF τ₁ τ₂)
      V.toaqx.ac1
      (fun s ↦ oX x (η s) (V.toaqx.ac1 s))) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      aIn F T D.aD9 Eη s) = 0 := by
  apply jEO
    (C := ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aIn F T Eη Eη s)
  intro c
  obtain ⟨W, _, acg, _⟩ := yWO jo V x η hη c hsrc hleft hright
  obtain ⟨DW⟩ := cgG W.toaqx
  have hnonneg := iEk jo hmin W
    (iEl jo W.toaqx DW R)
  rw [fQm W DW, zero_add] at hnonneg
  rw [lvo jo V.toaqx W.toaqx D DW _ Eη c
    (fun s hs ↦ yWJ V.toaqx W.toaqx x η hη c
      acg hsrc hs), hzero, zero_add] at hnonneg
  exact hnonneg
end PoincareMT.acL
end
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem fp4 {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (τ : ℝ) (hτ : 0 < τ) (hmax : τ < iE) :
    A.action Z τ = ∫ s in 0..Real.sqrt τ,
      iFr F T (fun z ↦ A.wJ z.1 z.2) (Z, s) := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qd (𝓡 n) p
  have hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hα : ∀ s ∈ Set.Ioo 0 (Real.sqrt τ),
      Qx (𝓘(ℝ, ℝ)) (𝓡 n) (A.wJ Z) s := by
    intro s hs
    have hmem : (Z, s) ∈ A.awH := A.aA2
      ⟨Set.mem_univ _, hs.1.le, hs.2.trans (Real.sqrt_lt_sqrt hτ.le hmax)⟩
    have hpair : Qo (𝓘(ℝ, ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (fun r : ℝ ↦ (Z, r)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact ((hf.contMDiffAt (A.aKW.mem_nhds hmem)).comp s
      hpair.contMDiffAt).mdifferentiableAt (by simp)
  have heq : Set.EqOn (A.gamma Z) (fun r ↦ A.wJ Z (Real.sqrt r))
      (Set.Ioo 0 τ) := by
    intro r hr
    have h := A.azL Z (Real.sqrt r)
      ⟨Real.sqrt_nonneg r, Real.sqrt_lt_sqrt hr.1.le (hr.2.trans hmax)⟩
    simpa only [Real.sq_sqrt hr.1.le] using h.symm
  exact (dEu F T 0 τ hτ.le _ _ heq).trans
    (j3j F T τ hτ (A.wJ Z) hα)
set_option backward.isDefEq.respectTransparency false in
theorem j25 {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ContDiffOn ℝ ∞ (fun z : TangentSpace (𝓡 n) p × ℝ ↦ A.action z.1 z.2)
      (Set.univ ×ˢ Set.Ioo 0 iE) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := TangentSpace (𝓡 n) p
  letI : FiniteDimensional ℝ E :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) p
  let f : E × ℝ → M := fun z ↦ A.wJ z.1 z.2
  let U := A.awH ∩ (Set.univ ×ˢ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
  let H := iFr F T f
  have hU : IsOpen U := A.aKW.inter (isOpen_univ.prod isOpen_Ioo)
  have hf : ContMDiffOn (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hH : ContDiffOn ℝ ∞ H U :=
    mk8 F jo T iE aaJ ko f U hU
      (hf.mono Set.inter_subset_left) (fun z hz ↦ hz.2.2)
  intro z hz
  have ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (z.1, Real.sqrt z.2 * r) ∈ U := by
    intro r hr
    have h0 : 0 ≤ Real.sqrt z.2 * r := mul_nonneg (Real.sqrt_nonneg z.2) hr.1
    have hlt : Real.sqrt z.2 * r < Real.sqrt iE :=
      (mul_le_of_le_one_right (Real.sqrt_nonneg z.2) hr.2).trans_lt
        (Real.sqrt_lt_sqrt hz.2.1.le hz.2.2)
    exact ⟨A.aA2 ⟨Set.mem_univ _, h0, hlt⟩,
      Set.mem_univ _, (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le h0, hlt⟩
  have anz := qgk H U hU hH (z.1, Real.sqrt z.2) ahG
  have yT : ContDiffAt ℝ ∞ (fun w : E × ℝ ↦ (w.1, Real.sqrt w.2)) z :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sqrt hz.2.1.ne')
  have hsmooth := anz.comp z yT
  have heq : (fun w : E × ℝ ↦ A.action w.1 w.2) =ᶠ[nhds z]
      (fun w : E × ℝ ↦ ∫ s in 0..Real.sqrt w.2, H (w.1, s)) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz] with w hw
    exact fp4 A w.1 w.2 hw.2.1 hw.2.2
  exact (hsmooth.congr_of_eventuallyEq heq).contDiffWithinAt
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b : ℝ}
theorem j26 (q r : adA F T a b)
    (heq : Set.EqOn q.curve r.curve (Set.Icc a b)) :
    aEx F T a b q ↔ aEx F T a b r := by
  have hleft := heq (show a ∈ Set.Icc a b from ⟨le_rfl, q.ordered.le⟩)
  have hright := heq (show b ∈ Set.Icc a b from ⟨q.ordered.le, le_rfl⟩)
  have afT := dEu F T a b q.ordered.le q.curve r.curve
    (heq.mono Set.Ioo_subset_Icc_self)
  constructor
  · intro hq c hca hcb
    rw [← afT]
    exact hq c (hca.trans hleft.symm) (hcb.trans hright.symm)
  · intro hr c hca hcb
    rw [afT]
    exact hr c (hca.trans hleft) (hcb.trans hright)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology intervalIntegral
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {E : Type} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
theorem f1Y {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (z0 : E × ℝ) (hz0 : z0.2 ∈ Set.Ioo 0 iE)
    (ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (z0.1, Real.sqrt z0.2 * r) ∈ U) :
    ContDiffAt ℝ ∞
      (fun z : E × ℝ ↦ ag4 F T 0 z.2 (fun τ ↦ f (z.1, Real.sqrt τ))) z0 := by
  let W := U ∩ (Set.univ ×ˢ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
  let H := iFr F T f
  have hW : IsOpen W := hU.inter (isOpen_univ.prod isOpen_Ioo)
  have hH : Qi ℝ ∞ H W := mk8 F jo T iE
    aaJ ko f W hW (hf.mono Set.inter_subset_left) (fun z hz ↦ hz.2.2)
  have acW : ∀ r ∈ Set.Icc (0 : ℝ) 1, (z0.1, Real.sqrt z0.2 * r) ∈ W := by
    intro r hr
    have h0 : 0 ≤ Real.sqrt z0.2 * r := mul_nonneg (Real.sqrt_nonneg _) hr.1
    have hlt : Real.sqrt z0.2 * r < Real.sqrt iE :=
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr.2).trans_lt
        (Real.sqrt_lt_sqrt hz0.1.le hz0.2)
    exact ⟨ahG r hr, Set.mem_univ _,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le h0, hlt⟩
  have iJ : ∀ᶠ z : E × ℝ in 𝓝 z0,
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (z.1, Real.sqrt z.2 * r) ∈ W := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hc : Qm (fun w : (E × ℝ) × ℝ ↦
        (w.1.1, Real.sqrt w.1.2 * w.2)) :=
      continuous_fst.fst.prodMk ((Real.continuous_sqrt.comp continuous_fst.snd).mul continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (acW r hr))
  have heq : (fun z : E × ℝ ↦ ag4 F T 0 z.2 (fun τ ↦ f (z.1, Real.sqrt τ)))
      =ᶠ[𝓝 z0] (fun z : E × ℝ ↦ ∫ s in 0..Real.sqrt z.2, H (z.1, s)) := by
    filter_upwards [iJ, (isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z0 ∈ Set.univ ×ˢ Set.Ioo 0 iE from ⟨Set.mem_univ _, hz0⟩)] with z y9e hz
    apply j3j F T z.2 hz.2.1 (fun s ↦ f (z.1, s))
    intro s hs
    have hpos : 0 < Real.sqrt z.2 := Real.sqrt_pos.mpr hz.2.1
    have hr : s / Real.sqrt z.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1.le hpos.le, (div_le_one hpos).mpr hs.2.le⟩
    have hmem : (z.1, s) ∈ U := by
      have hm := (y9e (s / Real.sqrt z.2) hr).1
      simpa only [mul_div_cancel₀ s hpos.ne'] using hm
    have hi : Qo (𝓘(ℝ, ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (fun r : ℝ ↦ (z.1, r)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact ((hf.contMDiffAt (hU.mem_nhds hmem)).comp s hi.contMDiffAt).mdifferentiableAt (by simp)
  have hp : ContDiffAt ℝ ∞ (fun z : E × ℝ ↦ ∫ s in 0..z.2, H (z.1, s))
      (z0.1, Real.sqrt z0.2) :=
    qgk H W hW hH (z0.1, Real.sqrt z0.2) acW
  have yT : ContDiffAt ℝ ∞ (fun z : E × ℝ ↦ (z.1, Real.sqrt z.2)) z0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sqrt hz0.1.ne')
  have hsmooth : ContDiffAt ℝ ∞
      (fun z : E × ℝ ↦ ∫ s in 0..Real.sqrt z.2, H (z.1, s)) z0 :=
    ContDiffAt.comp (g := fun z : E × ℝ ↦ ∫ s in 0..z.2, H (z.1, s)) z0 hp yT
  exact hsmooth.congr_of_eventuallyEq heq
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def aM7 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (s : ℝ) : ℝ :=
  2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
    (1 / 2 : ℝ) * blb F T α s
noncomputable def mlE {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (z : (ℝ × E) × E) : ℝ :=
  2 * z.1.1 ^ 2 * a3n F T p z.1 +
    (1 / 2 : ℝ) * aqy F T p z.1 z.2 z.2
theorem ix1 {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (α : ℝ → M) (D : Set ℝ) (hD : IsOpen D)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (htime : D ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)) :
    Qi ℝ ∞ (aM7 F T α) D := by
  obtain ⟨hR, hE⟩ := qf9 F jo T iE aaJ ko
    α D hD hα htime
  exact ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hR).add (contDiffOn_const.mul hE)
set_option backward.isDefEq.respectTransparency false in
theorem gIx {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α β : ℝ → M) (s : ℝ) (heq : α =ᶠ[𝓝 s] β) :
    aM7 F T α s = aM7 F T β s := by
  have hb := heq.self_of_nhds
  have hv : (jV (n := n) α s : E) = jV (n := n) β s :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L 1)
      (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n))
  let Q : M → E → ℝ := fun q v ↦
    2 * s ^ 2 * (F.connection (T - s ^ 2)).aF q +
      (1 / 2 : ℝ) * (F.metric (T - s ^ 2)).inner q v v
  change Q (α s) (jV (n := n) α s) = Q (β s) (jV (n := n) β s)
  exact congrArg₂ Q hb hv
set_option backward.isDefEq.respectTransparency false in
theorem y8t {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (a : ℝ → E) (s : ℝ) (v : E)
    (ha : HasDerivAt a v s) (hy : a s ∈ (chartAt E p).target) :
    aM7 F T (fun t ↦ (chartAt E p).symm (a t)) s =
      mlE F T p ((s, a s), v) := by
  have hv := ep9 p a Set.univ s v
    uniqueDiffWithinAt_univ ha hy
  simp only [acy, mfderivWithin_univ] at hv
  change 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF ((chartAt E p).symm (a s)) +
      (1 / 2 : ℝ) * (F.metric (T - s ^ 2)).inner ((chartAt E p).symm (a s))
        (jV (fun t ↦ (chartAt E p).symm (a t)) s)
        (jV (fun t ↦ (chartAt E p).symm (a t)) s) = _
  change jV (fun t ↦ (chartAt E p).symm (a t)) s = _ at hv
  rw [hv]
  rfl
theorem y8u {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (p : M) :
    Qi ℝ ∞ (mlE F T p)
      ((Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E p).target) ×ˢ Set.univ) := by
  let S := (Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E p).target) ×ˢ
    (Set.univ : Set E)
  have hG := (bGy F T iE aaJ ko p).comp
    contDiffOn_fst (fun z (hz : z ∈ S) ↦ hz.1)
  have hR := (dGm F jo T iE aaJ ko p).comp
    contDiffOn_fst (fun z (hz : z ∈ S) ↦ hz.1)
  have ht : Qi ℝ ∞ (fun z : (ℝ × E) × E ↦ z.1.1)
      ((Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E p).target) ×ˢ Set.univ) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  exact ((contDiffOn_const.mul (ht.pow 2)).mul hR).add
    (contDiffOn_const.mul ((hG.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd))
theorem y8q {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (p : M)
    (I : Set ℝ) (K : Set E) (hI : Qp I) (hK : Qp K)
    (hIt : I ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hKt : K ⊆ (chartAt E p).target) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ I, ∀ y ∈ K, ∀ v : E, ‖v‖ ≤ R →
      |mlE F T p ((s, y), v)| ≤ C := by
  have hcompact := (hI.prod hK).prod (isCompact_closedBall (0 : E) R)
  have hsub : (I ×ˢ K) ×ˢ Metric.closedBall (0 : E) R ⊆
      (Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E p).target) ×ˢ Set.univ :=
    fun z hz ↦ ⟨⟨hIt hz.1.1, hKt hz.1.2⟩, Set.mem_univ _⟩
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    ((y8u F jo T iE aaJ ko p).continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s hs y hy v hv
  have hm : ((s, y), v) ∈ (I ×ˢ K) ×ˢ Metric.closedBall (0 : E) R :=
    ⟨⟨hs, hy⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact (hC _ hm).trans (le_max_left _ _)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {P : Type v} [Qf P] [Qj ℝ P]
  {J : Set ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def mlj (F : bY n M J) (T : ℝ) (p : M)
    (C : (P × E) × ℝ → ℝ) (z : (P × E) × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  j3c C z -
    ((ContinuousLinearMap.compL ℝ E E ℝ) (eXG C z)).comp
      (a36 (aqy F T p) (Real.sqrt z.2, z.1.2))
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y65 (F : bY n M J) (T iE : ℝ)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J) (p : M)
    (C : (P × E) × ℝ → ℝ) (U : Set ((P × E) × ℝ))
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U)
    (a : P) (y : E) (t : ℝ) (hy : y ∈ (chartAt E p).target)
    (ht : 0 < t) (hmax : t < iE) (hz : ((a, y), t) ∈ U) :
    let e := chartAt E p
    let f : M × ℝ → ℝ := fun w ↦ C ((a, e w.1), w.2)
    (∀ u : E, mvfderiv (𝓡 n) (fun q ↦ f (q, t)) (e.symm y)
      (aaf p u (e.symm y)) = eXG C ((a, y), t) u) ∧
    (∀ u v : E, (F.connection (T - t)).k8 (fun q ↦ f (q, t))
      (e.symm y) (aaf p u (e.symm y)) (aaf p v (e.symm y)) =
        mlj F T p C ((a, y), t) u v) ∧
    deriv (fun s ↦ f (e.symm y, s)) t = fderiv ℝ C ((a, y), t) ((0, 0), 1) := by
  dsimp only
  let e := chartAt E p
  let q := e.symm y
  let f : M → ℝ := fun x ↦ C ((a, e x), t)
  let c : M → (P × E) × ℝ := fun x ↦ ((a, e x), t)
  let O := e.source ∩ c ⁻¹' U
  have hc : ContMDiffOn (𝓡 n) (𝓘(ℝ, (P × E) × ℝ)) ∞ c e.source :=
    (contMDiffOn_const.prodMk_space contMDiffOn_chart).prodMk_space contMDiffOn_const
  have hO : IsOpen O := hc.continuousOn.isOpen_inter_preimage e.open_source hU
  have hqO : q ∈ O := ⟨e.map_target hy, by
    change ((a, e (e.symm y)), t) ∈ U
    rwa [e.right_inv hy]⟩
  have hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O :=
    hC.contMDiffOn.comp (hc.mono Set.inter_subset_left) (fun x hx ↦ hx.2)
  have hfd := (hf.contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp)
  let φ : E → ℝ := fun v ↦ f (e.symm v)
  let g : E → ℝ := fun v ↦ C ((a, v), t)
  have heq : φ =ᶠ[𝓝 y] g := by
    filter_upwards [e.open_target.mem_nhds hy] with v hv
    exact congrArg (fun w ↦ C ((a, w), t)) (e.right_inv hv)
  have fD2 : fderiv ℝ φ =ᶠ[𝓝 y] fderiv ℝ g :=
    heq.eventuallyEq_nhds.mono (fun _ hh ↦ hh.fderiv_eq)
  have hCd := (hC.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have fO : fderiv ℝ φ y = eXG C ((a, y), t) :=
    heq.fderiv_eq.trans (qfz C a y t hCd)
  have kJ : fderiv ℝ (fderiv ℝ φ) y = j3c C ((a, y), t) :=
    fD2.fderiv_eq.trans (y66 C U hU hC a y t hz)
  have hs : Real.sqrt t ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_neg_of_pos (Real.sqrt_pos.mpr aaJ)).trans_le (Real.sqrt_nonneg _),
      Real.sqrt_lt_sqrt ht.le hmax⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact (gMD p f y u hy hfd).trans
      (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) fO)
  · intro u v
    let A := a36 (aqy F T p) (Real.sqrt t, y) u
    have hA (w : E) : (F.connection (T - t)).connection (aaf p w)
        q (aaf p u q) = aaf p (A w) q := by
      have h := (een F T iE aaJ ko p (Real.sqrt t)
        hs y hy u w).symm
      have aek : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      rw [aek] at h
      exact h
    have h := kYY (F.connection (T - t)) f p q (e.map_target hy)
      O hO hqO hf u v A hA
    change _ = fderiv ℝ (fderiv ℝ φ) (e q) u v - fderiv ℝ φ (e q) (A v) at h
    rw [show e q = y from e.right_inv hy, fO, kJ] at h
    exact h
  · change deriv (fun s ↦ C ((a, e (e.symm y)), s)) t = _
    rw [e.right_inv hy]
    exact y67 C a y t hCd
theorem y68 (F : bY n M J) (T iE : ℝ)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J) (p : M)
    (C : (P × E) × ℝ → ℝ) (U : Set ((P × E) × ℝ))
    (hU : IsOpen U) (hC : Qi ℝ ∞ C U) :
    Qi ℝ ∞ (mlj F T p C)
      (U ∩ ((Set.univ ×ˢ (chartAt E p).target) ×ˢ Set.Ioo 0 iE)) := by
  let S := U ∩ ((Set.univ ×ˢ (chartAt E p).target) ×ˢ Set.Ioo 0 iE)
  let V := Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E p).target
  have hV : IsOpen V := isOpen_Ioo.prod (chartAt E p).open_target
  have hG := bGy F T iE aaJ ko p
  have hK := dCx (aqy F T p) V hV hG
    (fun z hz u hu ↦ bUs F T p z hz.2 u hu)
  have hi : Qi ℝ ∞ (fun z : (P × E) × ℝ ↦ (Real.sqrt z.2, z.1.2)) S :=
    (contDiffOn_snd.sqrt (fun z hz ↦ hz.2.2.1.ne')).prodMk contDiff_fst.snd.contDiffOn
  have hK' := hK.comp hi (fun z hz ↦
    ⟨⟨(neg_neg_of_pos (Real.sqrt_pos.mpr aaJ)).trans_le (Real.sqrt_nonneg _),
      Real.sqrt_lt_sqrt hz.2.2.1.le hz.2.2.2⟩, hz.2.1.2⟩)
  have hL : Qi ℝ ∞ (eXG C) S :=
    (j3d C U hU hC).mono Set.inter_subset_left
  exact ((y69 C U hU hC).mono Set.inter_subset_left).sub
    ((contDiffOn_const.clm_apply hL).clm_comp hK')
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def qeZ (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    a1F (A.path Z b hb hmax) where
  curve := A.wJ Z
  domain := (fun r : ℝ ↦ (Z, r)) ⁻¹' A.awH
  acq := A.aKW.preimage (continuous_const.prodMk continuous_id)
  adn := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    exact A.aA2 ⟨Set.mem_univ _, hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  smooth := eTZ A Z
  agrees := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    exact (A.azL Z s ⟨hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩).trans
        (congrFun (A.aFA Z b hb hmax) (s ^ 2)).symm
noncomputable def j2U
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    bGh (A.path Z b hb hmax) := by
  let R := qeZ A Z b hb hmax
  let K := abF 0 b
  have hKd : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (by norm_num) hb)
  let E := Classical.choice (mkk R.curve R.domain K
    R.acq R.adn isCompact_Icc hKd R.smooth)
  refine { path := R, aNZ := E, equation := ?_ }
  intro s hs
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  exact (f17 F jo T iE aaJ ko
    R.curve R.domain K R.acq R.adn hKd R.smooth E s hs htime).mpr
      (y9y jo aaJ ko A Z b hb hmax s hs)
theorem mkl
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : TangentSpace (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (x0 : M) (s : ℝ) (hs : s ∈ abF 0 b)
    (hx : A.wJ Z s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x0).source) :
    let a : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun r ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x0) (A.wJ Z r)
    HasDerivAt (fun r ↦ (a r, deriv a r))
      (aWu (aqy F T x0) (a3n F T x0)
        (s, (a s, deriv a s))) s := by
  let R := j2U jo aaJ ko A Z b hb hmax
  let K := abF 0 b
  have hKd : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (by norm_num) hb)
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  exact (iFB F jo T iE aaJ ko x0
    R.path.curve R.path.domain K R.path.acq R.path.adn hKd
    R.path.smooth R.aNZ s hs htime hx).mp (R.equation s hs)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y8A {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (A : apa F T iE p)
    (Z : TangentSpace (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    let e := chartAt E (A.gamma Z b)
    ∃ (f : E × ℝ → M) (U : Set (E × ℝ)) (V : Set E),
      IsOpen U ∧ IsOpen V ∧ e (A.gamma Z b) ∈ V ∧ V ⊆ e.target ∧
      V ×ˢ Set.Icc 0 (Real.sqrt b) ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U ∧
      (∀ y, f (y, 0) = p) ∧ (∀ y, f (y, Real.sqrt b) = e.symm y) ∧
      ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (e (A.gamma Z b), s) = A.wJ Z s := by
  let H := Real.sqrt b
  have hH : 0 < H := Real.sqrt_pos.mpr hb
  let D := (fun r : ℝ ↦ (Z, H * r)) ⁻¹' A.awH
  let γ : ℝ → M := fun r ↦ A.wJ Z (H * r)
  have hi : ContDiff ℝ ∞ (fun r : ℝ ↦ H * r) := contDiff_const.mul contDiff_id
  have hD : IsOpen D := A.aKW.preimage (continuous_const.prodMk hi.continuous)
  have hI : Set.Icc (0 : ℝ) 1 ⊆ D := by
    intro r hr
    exact A.aA2 ⟨Set.mem_univ _, mul_nonneg hH.le hr.1,
      (mul_le_of_le_one_right hH.le hr.2).trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ D :=
    (eTZ A Z).comp hi.contMDiff.contMDiffOn
      (fun r hr ↦ hr)
  have hγ0 : γ 0 = p := by simp only [γ, mul_zero, A.bFX]
  have hγ1 : γ 1 = A.gamma Z b := by
    dsimp only [γ]
    rw [mul_one, A.azL Z H ⟨hH.le, Real.sqrt_lt_sqrt hb.le hmax⟩]
    rw [Real.sq_sqrt hb.le]
  obtain ⟨f, U, V, hU, hV, hyV, hVe, hVU, hf, hstart, j6, hcenter⟩ :=
    qf7 γ D hD hI hγ
  rw [hγ0] at hstart
  rw [hγ1] at hyV hVe j6 hcenter
  let k : E × ℝ → E × ℝ := fun z ↦ (z.1, z.2 / H)
  have hk : ContDiff ℝ ∞ k := contDiff_fst.prodMk (contDiff_snd.div_const _)
  refine ⟨f ∘ k, k ⁻¹' U, V, hU.preimage hk.continuous, hV, hyV, hVe, ?_,
    hf.comp hk.contMDiff.contMDiffOn (fun z hz ↦ hz), ?_, ?_, ?_⟩
  · intro z hz
    exact hVU ⟨hz.1, div_nonneg hz.2.1 hH.le, (div_le_one hH).mpr hz.2.2⟩
  · intro y
    simpa only [Function.comp_apply, k, zero_div] using hstart y
  · intro y
    change f (y, H / H) = _
    simpa only [div_self hH.ne'] using j6 y
  · intro s hs
    have hr : s / H ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hH.le, (div_le_one hH).mpr hs.2⟩
    simpa only [Function.comp_apply, k, γ, mul_div_cancel₀ _ hH.ne'] using hcenter (s / H) hr
end PoincareMT.xT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
structure bGA {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) where
  domain : Set ℝ
  acq : IsOpen domain
  blx : IsPreconnected domain
  bbc : s₀ ∈ domain
  aIH : domain ⊆ U
  field : ∀ s, Qd (𝓡 n) (γ s)
  adapted : aL5 F T γ field domain
  cn8 : field s₀ = v₀
theorem iFm {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (s₀ : ℝ) (hs₀ : s₀ ∈ U) (v₀ : Qd (𝓡 n) (γ s₀)) :
    Nonempty (bGA F T γ U s₀ v₀) := by
  obtain ⟨W, d, _, hsW, _, hd, dCK⟩ :=
    iFn F T γ U hU htime hγ s₀ hs₀
  obtain ⟨P, hIU, hP₀, hP⟩ := dCK s₀ hsW v₀
  exact ⟨{
    domain := Ioo (s₀ - d) (s₀ + d)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith, by linarith⟩
    aIH := hIU
    field := P
    adapted := hP
    cn8 := hP₀ }⟩
theorem bGA.eqOn {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {γ : ℝ → M} {U : Set ℝ} {s₀ : ℝ} {v₀ : Qd (𝓡 n) (γ s₀)}
    (A B : bGA F T γ U s₀ v₀)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U) :
    ∀ s ∈ A.domain ∩ B.domain, A.field s = B.field s :=
  iFo F T γ A.field B.field (A.domain ∩ B.domain)
    (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun s hs ↦ htime s (A.aIH hs.1))
    (hγ.mono (fun _ hs ↦ A.aIH hs.1))
    (A.adapted.mono inter_subset_left) (B.adapted.mono inter_subset_right)
    s₀ ⟨A.bbc, B.bbc⟩ (A.cn8.trans B.cn8.symm)
def cC0 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) : Set ℝ :=
  ⋃ A : bGA F T γ U s₀ v₀, A.domain
def dVV {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀))
    (s : ℝ) : Qd (𝓡 n) (γ s) := by
  classical
  exact if hs : s ∈ cC0 F T γ U s₀ v₀ then
    (Classical.choose (mem_iUnion.mp hs)).field s else 0
theorem mky {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) :
    IsOpen (cC0 F T γ U s₀ v₀) := isOpen_iUnion fun A ↦ A.acq
theorem mkz {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) :
    IsPreconnected (cC0 F T γ U s₀ v₀) :=
  isPreconnected_iUnion ⟨s₀, mem_iInter.mpr (fun A ↦ A.bbc)⟩
    (fun A ↦ A.blx)
theorem mkA {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) :
    cC0 F T γ U s₀ v₀ ⊆ U := by
  intro s hs
  obtain ⟨A, hsA⟩ := mem_iUnion.mp hs
  exact A.aIH hsA
theorem bGA.eep {J : Set ℝ}
    {F : bY n M J} {T : ℝ} {γ : ℝ → M} {U : Set ℝ} {s₀ : ℝ}
    {v₀ : Qd (𝓡 n) (γ s₀)} (A : bGA F T γ U s₀ v₀) :
    A.domain ⊆ cC0 F T γ U s₀ v₀ :=
  fun _ hs ↦ mem_iUnion.mpr ⟨A, hs⟩
theorem iFk {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀))
    (A : bGA F T γ U s₀ v₀) :
    ∀ s ∈ A.domain, dVV F T γ U s₀ v₀ s = A.field s := by
  intro s hs
  have hsD := A.eep hs
  let B := Classical.choose (mem_iUnion.mp hsD)
  have hsB : s ∈ B.domain := Classical.choose_spec (mem_iUnion.mp hsD)
  unfold dVV
  rw [dif_pos hsD]
  exact B.eqOn A htime hγ s ⟨hsB, hs⟩
theorem mkB {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (s₀ : ℝ) (v₀ : Qd (𝓡 n) (γ s₀)) :
    aL5 F T γ (dVV F T γ U s₀ v₀)
      (cC0 F T γ U s₀ v₀) := by
  apply aL5.fp8
  intro s hs
  obtain ⟨A, hsA⟩ := mem_iUnion.mp hs
  refine ⟨A.field, A.domain, A.acq, hsA, A.adapted, ?_⟩
  filter_upwards [A.acq.mem_nhds hsA] with t ht
  exact iFk F T γ U htime hγ s₀ v₀ A t ht
def iFl {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (s₀ : ℝ) (hs₀ : s₀ ∈ U) (v₀ : Qd (𝓡 n) (γ s₀)) :
    bGA F T γ U s₀ v₀ where
  domain := cC0 F T γ U s₀ v₀
  acq := mky F T γ U s₀ v₀
  blx := mkz F T γ U s₀ v₀
  bbc := by
    obtain ⟨A⟩ := iFm F T γ U hU htime hγ s₀ hs₀ v₀
    exact A.eep A.bbc
  aIH := mkA F T γ U s₀ v₀
  field := dVV F T γ U s₀ v₀
  adapted := mkB F T γ U htime hγ s₀ v₀
  cn8 := by
    obtain ⟨A⟩ := iFm F T γ U hU htime hγ s₀ hs₀ v₀
    exact (iFk F T γ U htime hγ s₀ v₀ A s₀
      A.bbc).trans A.cn8
theorem mkJ {J : Set ℝ} {F : bY n M J}
    {T : ℝ} {γ : ℝ → M} {U : Set ℝ} {s₀ : ℝ} {v₀ : Qd (𝓡 n) (γ s₀)}
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (A : bGA F T γ U s₀ v₀) (s : ℝ) (hs : s ∈ A.domain)
    (B : bGA F T γ U s (A.field s)) :
    ∃ C : bGA F T γ U s₀ v₀,
      C.domain = A.domain ∪ B.domain := by
  classical
  have hp := iFo F T γ A.field B.field
    (A.domain ∩ B.domain) (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun r hr ↦ htime r (A.aIH hr.1))
    (hγ.mono (fun _ hr ↦ A.aIH hr.1))
    (A.adapted.mono inter_subset_left) (B.adapted.mono inter_subset_right)
    s ⟨hs, B.bbc⟩ B.cn8.symm
  let P : ∀ t, Qd (𝓡 n) (γ t) :=
    fun t ↦ if t ∈ A.domain then A.field t else B.field t
  have heA : ∀ t ∈ A.domain, P t = A.field t := fun _ ht ↦ if_pos ht
  have heB : ∀ t ∈ B.domain, P t = B.field t := by
    intro t ht
    by_cases htA : t ∈ A.domain
    · exact (heA t htA).trans (hp t ⟨htA, ht⟩)
    · exact if_neg htA
  have hP : aL5 F T γ P (A.domain ∪ B.domain) := by
    apply aL5.fp8
    intro t ht
    rcases ht with ht | ht
    · refine ⟨A.field, A.domain, A.acq, ht, A.adapted, ?_⟩
      filter_upwards [A.acq.mem_nhds ht] with r hr using heA r hr
    · refine ⟨B.field, B.domain, B.acq, ht, B.adapted, ?_⟩
      filter_upwards [B.acq.mem_nhds ht] with r hr using heB r hr
  exact ⟨{
    domain := A.domain ∪ B.domain
    acq := A.acq.union B.acq
    blx := A.blx.union s hs B.bbc B.blx
    bbc := Or.inl A.bbc
    aIH := fun _ ht ↦ ht.elim (fun h ↦ A.aIH h)
      (fun h ↦ B.aIH h)
    field := P
    adapted := hP
    cn8 := (heA s₀ A.bbc).trans A.cn8 }, rfl⟩
theorem mkK {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (s₀ : ℝ) (hs₀ : s₀ ∈ U) (v₀ : Qd (𝓡 n) (γ s₀))
    (s : ℝ) (hs : s ∈ cC0 F T γ U s₀ v₀)
    (B : bGA F T γ U s (dVV F T γ U s₀ v₀ s)) :
    B.domain ⊆ cC0 F T γ U s₀ v₀ := by
  let A := iFl F T γ U hU htime hγ s₀ hs₀ v₀
  obtain ⟨C, hC⟩ := mkJ htime hγ A s hs B
  intro t ht
  exact C.eep (hC.symm ▸ Or.inr ht)
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  {J : Set ℝ} {F : bY 2 M J} {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
theorem mhZ (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    dCt (ac9 F T x) (ay9 F T x)
      (aDu V x) z = aME V z := by
  unfold dCt
  change ac9 F T x (z.1, extChartAt (𝓡 2) x (V.wJ z.1 z.2))
      (aue (aDu V x) z) (aue (aDu V x) z) / 2 +
    ay9 F T x (z.1, extChartAt (𝓡 2) x (V.wJ z.1 z.2)) = _
  rw [a5H F T hz.2, fQn F T hz.2,
    iEd V hz]
  unfold aME axb
  ring
theorem mh0 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin 2)) x).source)
    (ht : T - s ^ 2 ∈ interior J) :
    dSc (ac9 F T x)
        (Frame.cif (ac9 F T x))
        (aDu V x) (s, 0) = bC0 V D s := by
  unfold dSc a71
  change ac9 F T x (s, extChartAt (𝓡 2) x (V.ac1 s))
    (aue (aDu V x) (s, 0))
    (apJ (apJ (aDu V x)) (s, 0) +
      Frame.bly (ac9 F T x)
        (s, aDu V x (s, 0))
        (apJ (aDu V x) (s, 0))
        (apJ (aDu V x) (s, 0))) = _
  rw [a5H F T hx, eXe V hs hx,
    ← f1r V D hs hx (cUd ht)]
  unfold bC0
  rw [c1q V D hs]
set_option maxHeartbeats 1800000 in
theorem mh1
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hx : V.ac1 s ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (ht : T - s ^ 2 ∈ interior J) :
    let C := abF τ₁ τ₂
    let G := ac9 F T x
    let Γ := Frame.cif (ac9 F T x)
    let q := aDu V x
    let z := (s, q (s, 0))
    let A := aue q (s, 0)
    let Y := apJ q (s, 0)
    let DY := bcu Γ q (apJ q) (s, 0)
    let P₀ := fun r ↦ ay9 F T x (s, r)
    G z DY DY + G z (be2 Γ z Y A Y) A -
        G z (fderiv ℝ Γ z (1, 0) Y Y) A +
        (fderiv ℝ (fderiv ℝ P₀) (q (s, 0)) Y Y -
          fderiv ℝ P₀ (q (s, 0)) (Γ z Y Y)) = bDB V D s := by
  let C := abF τ₁ τ₂
  let q := aDu V x
  let A := aue q (s, 0)
  let Y := apJ q (s, 0)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hDY := mh2 V D hsC hx (cUd ht)
  have hY := gMd V hsC hx
  have hA := eXe V hsC hx
  dsimp only
  change ac9 F T x (s, extChartAt (𝓡 2) x (V.ac1 s))
      (bcu (Frame.cif (ac9 F T x)) q (apJ q) (s, 0))
      (bcu (Frame.cif (ac9 F T x)) q (apJ q) (s, 0)) +
    ac9 F T x (s, extChartAt (𝓡 2) x (V.ac1 s))
      (be2 (Frame.cif (ac9 F T x))
        (s, extChartAt (𝓡 2) x (V.ac1 s)) Y A Y) A -
    ac9 F T x (s, extChartAt (𝓡 2) x (V.ac1 s))
      (fderiv ℝ (Frame.cif (ac9 F T x))
        (s, extChartAt (𝓡 2) x (V.ac1 s)) (1, 0) Y Y) A +
    (fderiv ℝ (fderiv ℝ (fun r ↦ ay9 F T x (s, r)))
        (extChartAt (𝓡 2) x (V.ac1 s)) Y Y -
      fderiv ℝ (fun r ↦ ay9 F T x (s, r))
        (extChartAt (𝓡 2) x (V.ac1 s))
        (Frame.cif (ac9 F T x) (s, extChartAt (𝓡 2) x (V.ac1 s)) Y Y)) = _
  rw [iiR F T s x _ hx ht,
    zaC F T s x _ hx ht]
  simp only [Frame.qgS]
  rw [iiS F T s hx ht, a5H F T hx]
  unfold cuc
  have ikx (u v w : TangentSpace (𝓡 2) (V.ac1 s)) :
      aOD (F.connection (T - s ^ 2)) (V.ac1 s) u v w =
        aOD (F.connection (T - s ^ 2)) (V.ac1 s) u w v := by
    rw [(F.connection (T - s ^ 2)).gL4,
      (F.connection (T - s ^ 2)).gL4,
      (F.metric (T - s ^ 2)).symm]
  rw [ikx (oX x Y (V.ac1 s))
    (oX x Y (V.ac1 s)) (oX x A (V.ac1 s))]
  change ajM F (fun r ↦ T - r ^ 2) V.ac1
      (atq V) C D.aD9 s =
    oX x (bcu (Frame.cif (ac9 F T x)) q
      (apJ q) (s, 0)) (V.ac1 s) at hDY
  rw [← hDY]
  dsimp only [A, Y, q]
  rw [hA, hY]
  unfold bDB
  ring
set_option maxHeartbeats 1800000 in
theorem mh3
    (aoS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hx : V.ac1 s ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (ht : T - s ^ 2 ∈ interior J) :
    let C := abF τ₁ τ₂
    let G := ac9 F T x
    let Γ := Frame.cif (ac9 F T x)
    let q := aDu V x
    let z := (s, q (s, 0))
    let A := aue q (s, 0)
    let Z := a71 Γ q (apJ q) (s, 0)
    let DA := bcu Γ q (aue q) (s, 0)
    let P₀ := fun r ↦ ay9 F T x (s, r)
    G z DA Z - fderiv ℝ P₀ (q (s, 0)) Z + fderiv ℝ G z (1, 0) A Z =
      aUN F T V.ac1 C D.aNZ s
        (b6f V D s) := by
  let C := abF τ₁ τ₂
  let q := aDu V x
  let Γ := Frame.cif (ac9 F T x)
  let Z := a71 Γ q (apJ q) (s, 0)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hq := (extChartAt (𝓡 2) x).map_source
    (show V.ac1 s ∈ (extChartAt (𝓡 2) x).source by
      simpa only [extChartAt_source] using hx)
  have aQh := (bPA (aTO F T x) _
    (cKA F T aoS x)
      ⟨cUd ht, hq⟩).fderiv
  have hDA := mh4 V D hsC hx (cUd ht)
  have hZ : oX x Z (V.ac1 s) = b6f V D s := by
    rw [c1q V D hsC]
    exact (f1r V D hsC hx (cUd ht)).symm
  dsimp only
  change ac9 F T x (s, extChartAt (𝓡 2) x (V.ac1 s))
      (bcu Γ q (aue q) (s, 0)) Z -
    fderiv ℝ (fun r ↦ ay9 F T x (s, r))
      (extChartAt (𝓡 2) x (V.ac1 s)) Z +
    fderiv ℝ (ac9 F T x) (s, extChartAt (𝓡 2) x (V.ac1 s))
      (1, 0) (aue q (s, 0)) Z = _
  rw [Frame.zaD F T s x _ hx ht,
    aQh, f1l F T aoS hx ht,
    a5H F T hx]
  change ajM F (fun r ↦ T - r ^ 2) V.ac1
      (acy (n := 2) V.ac1 C) C D.aNZ s =
    oX x (bcu Γ q (aue q) (s, 0))
      (V.ac1 s) at hDA
  rw [← hDA, hZ, eXe V hsC hx]
  rfl
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qv M] [T3Space M] [SecondCountableTopology M]
theorem y7B {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (p : M) (b deM : ℝ) (hb : 0 < b) (hbmax : b < iE) (fqb : 0 ≤ deM) :
    ∃ K : Set (ℝ × Qs (𝓡 n) M), Qp K ∧
      ∀ (γ : ℝ → M) (U : Set ℝ), IsOpen U → IsPreconnected U → 0 ∈ U →
      cC1 F T γ U → γ 0 = p →
      blb F T γ 0 ≤ deM →
      ∀ s ∈ U, 0 ≤ s → s < Real.sqrt b → (s, aQr (n := n) γ s) ∈ K := by
  obtain ⟨K, hK, hbound⟩ := y7t F jo T iE aaJ
    ko acn p b deM hb hbmax fqb
  refine ⟨K, hK, ?_⟩
  intro γ U hU hconn h0 hγ hstart zQ s hs hs0 hsb
  obtain ⟨a, c, doA, hac⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hU.inter isOpen_Iio).mem_nhds ⟨hs, hsb⟩)
  obtain ⟨h, hsh, hhc⟩ := exists_between doA.2
  have hh : h ∈ U ∩ Set.Iio (Real.sqrt b) := hac ⟨doA.1.trans hsh, hhc⟩
  have hh0 : 0 < h := hs0.trans_lt hsh
  have hIU : Set.Icc 0 h ⊆ U := hconn.ordConnected.out h0 hh.1
  have htime : Set.Icc 0 h ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le ht.1,
      ht.2.trans_lt (hh.2.trans (Real.sqrt_lt_sqrt hb.le hbmax))⟩
  obtain ⟨E, heq⟩ := j3f F jo T iE aaJ ko
    γ U (Set.Icc 0 h) hU hIU isCompact_Icc (uniqueDiffOn_Icc hh0) htime hγ.smooth
    (fun t ht ↦ hγ.equation t (hIU ht))
  exact hbound γ U h hh0.le hh.2 hU hIU hγ.smooth hstart E heq zQ s ⟨hs0, hsh.le⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Z" => ℝ × (V × V)
structure cKF {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qs (𝓡 n) M) where
  domain : Set ℝ
  acq : IsOpen domain
  blx : IsPreconnected domain
  bbc : s0 ∈ domain
  agF : domain ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b)
  curve : ℝ → M
  isLocal : cC1 F T curve domain
  cT9 : aQr (n := n) curve s0 = q0
theorem j3g.mlw {J : Set ℝ}
    {F : bY n M J} {T b : ℝ} {p : M} {z0 : Z}
    (A : j3g F T b p z0)
    (jo : kD.{u}) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (z : Z) (hz : z ∈ A.neighborhood) :
    cC1 F T (A.curve z)
      (Set.Ioo (z.1 - A.radius) (z.1 + A.radius)) := by
  let I := Set.Ioo (z.1 - A.radius) (z.1 + A.radius)
  have hmap : Qo (𝓘(ℝ, ℝ)) ((𝓘(ℝ, Z)).prod (𝓘(ℝ, ℝ))) ∞
      (fun s : ℝ ↦ (z, s)) := contMDiff_const.prodMk contMDiff_id
  have hsmooth : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.curve z) I := by
    apply A.f18.comp hmap.contMDiffOn
    intro s hs
    refine ⟨hz, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
  refine ⟨hsmooth, ?_⟩
  intro s hs
  exact (f17 F jo T b hb ko (A.curve z)
    I I isOpen_Ioo (Set.Subset.refl _) isOpen_Ioo.uniqueDiffOn hsmooth
    (A.aNZ z hz) s hs (A.agF z hz s hs)).mp (A.equation z hz s hs)
set_option backward.isDefEq.respectTransparency false in
theorem qfK {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (s0 : ℝ)
    (hs0 : s0 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (q0 : Qs (𝓡 n) M) :
    Nonempty (cKF F T b s0 q0) := by
  rcases q0 with ⟨p, v⟩
  let e := chartAt V p
  let z0 : Z := (s0, (e p, (mfderiv (𝓡 n) (𝓡 n) e p) v))
  obtain ⟨A⟩ := mlv F jo T b hb ko p z0
    ⟨hs0, e.map_source (mem_chart_source V p)⟩
  refine ⟨{
    domain := Set.Ioo (s0 - A.radius) (s0 + A.radius)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith [A.radius_pos], by linarith [A.radius_pos]⟩
    agF := fun s hs ↦ A.agF z0 A.aCc s hs
    curve := A.curve z0
    isLocal := A.mlw jo hb ko z0 A.aCc
    cT9 := ?_
  }⟩
  rw [A.cT9 z0 A.aCc]
  apply Bundle.TotalSpace.ext (e.left_inv (mem_chart_source V p))
  apply heq_of_eq
  exact congrArg (fun L : Qd (𝓡 n) p →L[ℝ] Qd (𝓡 n) p ↦ L v)
    ((mdifferentiable_chart (I := 𝓡 n) p).symm_comp_deriv (mem_chart_source V p))
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators RealInnerProductSpace
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def cmz (jo : kD.{u})
    (D : aO g) (p : M) : Qd (𝓡 n) p →L[ℝ] Qd (𝓡 n) p := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qd (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (Qd (𝓡 n) : M → Type _) p
  exact bf8 (dCn g D.v9 (jo.acO n M g D).2.1 p)
theorem gzU (jo : kD.{u})
    (D : aO g) (p : M) (v w : Qd (𝓡 n) p) :
    g.inner p (cmz jo D p v) w = D.e4 p v w := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qd (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (Qd (𝓡 n) : M → Type _) p
  exact (eXM _ v w).trans
    (d82 g D.v9 (jo.acO n M g D).2.1 p v w)
variable {ι : Type*} [Fintype ι]
theorem jFi (jo : kD.{u})
    (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, D.e4 p (e i) (e i)) = D.aF p := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  intro e
  have h := fiu
    (dCn g D.v9 (jo.acO n M g D).2.1 p)
    e (g.orthonormalBasis p)
  simpa only [d82, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one, aO.aF] using h
theorem luW (jo : kD.{u})
    (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, g.inner p (cmz jo D p (e i)) (cmz jo D p (e i))) =
        D.z6 p := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  intro e
  let B := dCn g D.v9 (jo.acO n M g D).2.1 p
  have h := lut B e (g.orthonormalBasis p)
  simp_rw [qhj B e] at h
  simpa only [B, d82, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one, aO.z6,
    cmz] using! h
theorem luX (jo : kD.{u})
    (D : aO g) (p : M) (A : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, D.jW p (e i) A A (e i)) = -D.e4 p A A := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  intro e
  have h := fiu
    (f1X D (jo.acO n M g D).1 p A A)
    e (g.orthonormalBasis p)
  simp only [gMG] at h
  calc
    _ = ∑ i, -D.jW p A (e i) A (e i) :=
      Finset.sum_congr rfl fun i _ ↦ fp5 jo D p (e i) A A (e i)
    _ = -D.e4 p A A := by rw [Finset.sum_neg_distrib, h]; rfl
theorem luZ (jo : kD.{u})
    (D : aO g) (p : M) (A : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, aOD D p A (e i) (e i)) =
        mvfderiv (𝓡 n) D.aF p A := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  intro e
  have m5 := (jo.acO n M g D).2.1
  have hD := (jo.acO n M g D).2.2.1 2 D.v9 m5
  let B := fpL ((hD.1 p).choose.curryLeft A)
  have hB (v w : TangentSpace (𝓡 n) p) : B v w = aOD D p A v w := by
    dsimp only [B]
    rw [iFO]
    change (hD.1 p).choose ![A, v, w] = _
    exact ((hD.1 p).choose_spec ![A, v, w]).symm
  have he := fiu B e (g.orthonormalBasis p)
  simp only [hB] at he
  have h := qhm D D.v9 m5 p A
  exact he.trans h.symm
theorem luU (jo : kD.{u})
    (D : aO g) (p : M) (A : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, aOD D p (e i) A (e i)) =
        ∑ j, aOD D p (g.orthonormalBasis p j) A (g.orthonormalBasis p j) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  intro e
  have m5 := (jo.acO n M g D).2.1
  have hD := (jo.acO n M g D).2.2.1 2 D.v9 m5
  let B := fpL ((hD.1 p).choose.curryMid (1 : Fin 3) A)
  have hB (v w : TangentSpace (𝓡 n) p) : B v w = aOD D p v A w := by
    dsimp only [B]
    rw [iFO]
    change (hD.1 p).choose ((1 : Fin 3).insertNth A ![v, w]) = _
    have heq : (1 : Fin 3).insertNth A ![v, w] = ![v, A, w] := by
      funext i
      fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]
    rw [heq]
    exact ((hD.1 p).choose_spec ![v, A, w]).symm
  have h := fiu B e (g.orthonormalBasis p)
  simpa only [hB] using h
theorem y5k
    {J : Set ℝ} (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (A : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, aOD (F.connection (T - s ^ 2)) p (e i) A (e i)) =
        mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF p A / 2 := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  intro e
  rw [luU jo (F.connection (T - s ^ 2)) p A e]
  have h := zcg F jo T b hb ko p s hs A
  dsimp only at h
  linarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem mkO {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P Q : ∀ t, Qd (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s0 : ℝ) (hs0 : s0 ∈ U) (heq : P s0 = Q s0) :
    ∀ᶠ t in 𝓝 s0, P t = Q t := by
  let p := γ s0
  let e := chartAt E p
  let D := U ∩ γ ⁻¹' e.source
  have hD : IsOpen D := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsD : s0 ∈ D := ⟨hs0, mem_chart_source E p⟩
  let y : ℝ → E := fun t ↦ e (γ t)
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (P t)
  let w : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (Q t)
  have hy : Qi ℝ ∞ y D :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn
  have hdy : ContDiffOn ℝ ∞ (deriv y) D := hy.deriv_of_isOpen hD (by simp)
  let S := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target
  have hS : IsOpen S := isOpen_Ioo.prod e.open_target
  have hL := qfb (aqy F T p) S hS
    (bGy F T b hb ko p)
    (fun z hz a ha ↦ bUs F T p z hz.2 a ha)
  let A : ℝ → E →L[ℝ] E := fun t ↦
    c3C (aqy F T p) (t, y t) (deriv y t)
  have u7 : Qi ℝ ∞ (fun t : ℝ ↦ ((t, y t), deriv y t)) D :=
    (contDiffOn_id.prodMk hy).prodMk hdy
  have hA := hL.comp (f := fun t : ℝ ↦ ((t, y t), deriv y t)) u7
    (fun t ht ↦ ⟨⟨htime ht.1, e.map_source ht.2⟩, Set.mem_univ _⟩)
  let B : ℝ × E → E := fun z ↦ A z.1 z.2
  have hB : Qi ℝ 1 B (D ×ˢ Set.univ) :=
    ((hA.comp contDiffOn_fst (fun _ hz ↦ hz.1)).clm_apply contDiffOn_snd).of_le (by simp)
  have hv : ∀ t ∈ D, (t, v t) ∈ D ×ˢ Set.univ ∧ HasDerivAt v (B (t, v t)) t := by
    intro t ht
    exact ⟨⟨ht, Set.mem_univ _⟩, hP.equation t ht.1 p ht.2⟩
  have hw : ∀ t ∈ D, (t, w t) ∈ D ×ˢ Set.univ ∧ HasDerivAt w (B (t, w t)) t := by
    intro t ht
    exact ⟨⟨ht, Set.mem_univ _⟩, hQ.equation t ht.1 p ht.2⟩
  have h0 : v s0 = w s0 := congrArg (mfderiv (𝓡 n) (𝓡 n) e (γ s0)) heq
  have aap := jsl (D ×ˢ Set.univ) (hD.prod isOpen_univ) B hB
    v w s0 (hv s0 hsD).1 h0
    (Filter.Eventually.mono (hD.mem_nhds hsD) (fun t ht ↦ hv t ht))
    (Filter.Eventually.mono (hD.mem_nhds hsD) (fun t ht ↦ hw t ht))
  filter_upwards [hD.mem_nhds hsD, aap] with t ht htw
  calc
    P t = aaf p (v t) (γ t) :=
      (bms p (γ t) (P t) ht.2).symm
    _ = aaf p (w t) (γ t) := by rw [htw]
    _ = Q t := bms p (γ t) (Q t) ht.2
theorem iFo {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P Q : ∀ t, Qd (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s0 : ℝ) (hs0 : s0 ∈ U) (heq : P s0 = Q s0) : ∀ t ∈ U, P t = Q t := by
  letI : T2Space (Qs (𝓡 n) M) := h5a
  letI : Qy U := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set U := {t | (⟨γ t, P t⟩ : Qs (𝓡 n) M) = ⟨γ t, Q t⟩}
  have hclosed : IsClosed A := isClosed_eq hP.smooth.continuousOn.domRestrict
    hQ.smooth.continuousOn.domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ht' : P t = Q t := congrArg (fun z : Qs (𝓡 n) M ↦ (z.2 : E)) ht
    have hlocal := mkO F T b hb ko γ P Q U hU htime
      hγ hP hQ t t.property ht'
    have iJ : ∀ᶠ r : U in 𝓝 t, P r = Q r :=
      continuousAt_subtype_val.tendsto.eventually hlocal
    filter_upwards [iJ] with r hr
    change (⟨γ r, P r⟩ : TangentBundle (𝓡 n) M) = ⟨γ r, Q r⟩
    rw [hr]
  have h0 : (⟨s0, hs0⟩ : U) ∈ A := by
    change (⟨γ s0, P s0⟩ : TangentBundle (𝓡 n) M) = ⟨γ s0, Q s0⟩
    rw [heq]
  have bFk : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨s0, hs0⟩, h0⟩
  intro t ht
  have hm : (⟨t, ht⟩ : U) ∈ A := by rw [bFk]; trivial
  exact congrArg (fun z : Qs (𝓡 n) M ↦ (z.2 : E)) hm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem aL5.y57 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P Q : ∀ t, Qd (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s : ℝ) (hs : s ∈ U) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    HasDerivAt (fun t ↦ (F.metric (T - t ^ 2)).inner (γ t) (P t) (Q t)) 0 s := by
  let p := γ s
  let e := chartAt E p
  let V := U ∩ γ ⁻¹' e.source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsV : s ∈ V := ⟨hs, mem_chart_source E p⟩
  let y : ℝ → E := fun t ↦ e (γ t)
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (P t)
  let w : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (Q t)
  have hy : Qi ℝ ∞ y V :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn
  have hyd : HasDerivAt y (deriv y s) s :=
    ((hy.contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)).hasDerivAt
  have hG : DifferentiableAt ℝ (aqy F T p) (s, y s) :=
    ((bGy F T b hb ko p).contDiffAt
      ((isOpen_Ioo.prod e.open_target).mem_nhds ⟨htime, e.map_source hsV.2⟩)).differentiableAt
      (by simp)
  have hd := y58 (aqy F T p) y v w s
    (deriv y s) hG
    (Filter.Eventually.of_forall (fun z a c ↦ f1Z F T p z a c))
    (fun a ha ↦ bUs F T p (s, y s) (e.map_source hsV.2) a ha)
    hyd (hP.equation s hs p hsV.2) (hQ.equation s hs p hsV.2)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hsV] with t ht
  have hv' := aUn p (v t) (y t) (e.map_source ht.2)
  have hw' := aUn p (w t) (y t) (e.map_source ht.2)
  dsimp only [y] at hv' hw'
  rw [e.left_inv ht.2, bms p (γ t) (P t) ht.2] at hv'
  rw [e.left_inv ht.2, bms p (γ t) (Q t) ht.2] at hw'
  change (F.metric (T - t ^ 2)).inner (γ t) (P t) (Q t) =
    (F.metric (T - t ^ 2)).inner (e.symm (e (γ t))) _ _
  rw [e.left_inv ht.2]
  let a : E := mfderiv (𝓡 n) (𝓡 n) e.symm (e (γ t)) (v t)
  let b : E := mfderiv (𝓡 n) (𝓡 n) e.symm (e (γ t)) (w t)
  have hva : (P t : E) = a := hv'
  have hwb : (Q t : E) = b := hw'
  exact congrArg₂ (fun a b : E ↦ (F.metric (T - t ^ 2)).inner (γ t) a b) hva hwb
theorem aL5.mkE {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P Q : ∀ t, Qd (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s t : ℝ) (hs : s ∈ U) (ht : t ∈ U) :
    (F.metric (T - s ^ 2)).inner (γ s) (P s) (Q s) =
      (F.metric (T - t ^ 2)).inner (γ t) (P t) (Q t) := by
  have hd := fun r hr ↦ aL5.y57 F T b hb ko γ P Q U
    hU hγ hP hQ r hr (htime hr)
  exact hU.is_const_of_deriv_eq_zero hconn
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) hs ht
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem j2Z
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f U)
    (ρ : ℝ) (hρ : 0 < ρ) (hI : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ U)
    (hcenter : ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (s, 0) = A.wJ Z s) :
    ∃ V : aqx F T 0 b (A.path Z b hb hmax),
      V.radius = ρ ∧ (∀ s u, V.wJ s u = f (s, u)) ∧
      (∀ u, Set.EqOn (fun t ↦ V.family t u) (fun t ↦ f (Real.sqrt t, u)) (Set.Icc 0 b)) ∧
      ∀ u, brw V u = ag4 F T 0 b (fun t ↦ f (Real.sqrt t, u)) := by
  classical
  let P := A.path Z b hb hmax
  let family : ℝ → ℝ → M := fun t u ↦ if u = 0 then P.curve t else f (Real.sqrt t, u)
  have heq (u : ℝ) : Set.EqOn (fun t ↦ family t u) (fun t ↦ f (Real.sqrt t, u)) (Set.Icc 0 b) := by
    intro t ht
    by_cases hu : u = 0
    · subst u
      simp only [family, if_pos rfl]
      have hs : Real.sqrt t ∈ Set.Icc 0 (Real.sqrt b) :=
        ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
      have h := (hcenter (Real.sqrt t) hs).trans (A.azL Z (Real.sqrt t)
        ⟨hs.1, hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩)
      rw [Real.sq_sqrt ht.1] at h
      exact (congrFun (A.aFA Z b hb hmax) t).trans h.symm
    · simp only [family, if_neg hu]
  let V : aqx F T 0 b P := {
    family := family
    at_zero := fun t ↦ by simp only [family, if_pos rfl]
    radius := ρ
    radius_pos := hρ
    wJ := fun s u ↦ f (s, u)
    awH := U
    aKW := hU
    aA2 := by simpa only [abF, Real.sqrt_zero] using hI
    azM := hf
    azL := by
      intro s hs u _
      have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
      have hsB : s ^ 2 ≤ b := by
        have h := mul_self_le_mul_self hs0 hs.2
        simpa only [← pow_two, Real.sq_sqrt hb.le] using h
      have h := heq u (show s ^ 2 ∈ Set.Icc 0 b from ⟨sq_nonneg s, hsB⟩)
      simpa only [Real.sqrt_sq hs0] using h.symm
    a1G := by
      intro u hu
      by_cases hu0 : u = 0
      · subst u
        simpa only [family, if_pos rfl] using P.a1G
      · let D := (fun s : ℝ ↦ (s, u)) ⁻¹' U
        have hD : IsOpen D := hU.preimage (continuous_id.prodMk continuous_const)
        have hDI : Set.Icc 0 (Real.sqrt b) ⊆ D := fun s hs ↦ hI ⟨hs, hu⟩
        have hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ f (s, u)) D :=
          hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
        obtain ⟨Q, hQ, _⟩ := fND F jo T iE aaJ ko
          b hb hmax (fun s ↦ f (s, u)) D hD hDI hα
        have hi := Q.a1G
        rw [hQ] at hi
        simpa only [family, if_neg hu0] using hi
  }
  refine ⟨V, rfl, fun _ _ ↦ rfl, heq, ?_⟩
  intro u
  exact dEu F T 0 b hb.le _ _ ((heq u).mono Set.Ioo_subset_Icc_self)
theorem j20
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f U)
    (ρ : ℝ) (hρ : 0 < ρ) (hI : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ U)
    (hcenter : ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (s, 0) = A.wJ Z s)
    (hleft : ∀ u ∈ Set.Ioo (-ρ) ρ, f (0, u) = f (0, 0)) :
    ∃ V : b2D F T 0 b (A.path Z b hb hmax),
      V.radius = ρ ∧ (∀ s u, V.wJ s u = f (s, u)) ∧
      (∀ u, Set.EqOn (fun t ↦ V.family t u) (fun t ↦ f (Real.sqrt t, u)) (Set.Icc 0 b)) ∧
      ∀ u, brw V.toaqx u = ag4 F T 0 b (fun t ↦ f (Real.sqrt t, u)) := by
  obtain ⟨V, hVr, hVf, hVeq, hVa⟩ := j2Z
    jo aaJ ko A Z b hb hmax f U hU hf ρ hρ hI hcenter
  have hfix : ∀ u ∈ Set.Ioo (-V.radius) V.radius, V.family 0 u = (A.path Z b hb hmax).curve 0 := by
    intro u hu
    have hu' : u ∈ Set.Ioo (-ρ) ρ := by simpa only [hVr] using hu
    have h1 := hVeq u (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb.le⟩)
    have h0 := hVeq 0 (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb.le⟩)
    dsimp only at h1 h0
    rw [Real.sqrt_zero, hleft u hu'] at h1
    rw [Real.sqrt_zero, V.at_zero] at h0
    exact h1.trans h0.symm
  exact ⟨{ toaqx := V, cPC := hfix }, hVr, hVf, hVeq, hVa⟩
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace PoincareMT.je
open aaI
noncomputable local instance afe3 :
    Qf (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afe4 : Qj ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afe5 : Qf (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance afe6 : Qj ℝ (afh 3) :=
  Prod.normedSpace
theorem xF3
    (P : aqZ.{u})
    {g0 : k5} {A K0 K1 H Z k : ℝ}
    (hA : 0 < A) (hK0 : 0 < K0) (hK1 : 0 ≤ K1) (hZ : 0 < Z) (hk : 0 < k)
    {F : kW.{u}} (ab5 : ai7 F)
    (O : adG F)
    {constants : agd} (setup : a76 constants)
    {start nO aKn : ℝ}
    (aSb : cbR setup F O start nO aKn)
    (hdelta : aKn ≤ rH.flv.{u} hK0
      (rH.gE1 g0 (K := K1) (H := H) hA hZ) hk)
    {origin h c : ℝ} {U V : Set (F.slice origin).carrier} (hh : 0 < h)
    (e : rJ F (F.slice origin) origin (h⁻¹ ^ 2) (Ico 0 c) U)
    (awG : rJ F (F.slice origin) origin (h⁻¹ ^ 2) (Icc 0 c) V)
    (hc : 0 < c) (hcH : c ≤ H)
    (q : PartialDiffeomorph (𝓡 3) (𝓡 3) cZ (F.slice origin).carrier ∞)
    (hsource : q.source = g0.metric.ball 0 A) (htarget : q.target = U)
    (G : rH.a6X e q)
    (p : (⟨q.target, q.open_target⟩ : Opens (F.slice origin).carrier))
    (hscalar : ∀ s (hs : s ∈ Ico 0 c) x, x ∈ U → h ^ 2 *
      (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤ K0)
    (kq : ∀ s ∈ Ico 0 c, ∀ y, (G.flow.connection s).iQ y ≤ K1)
    (ahL : ∀ x ∈ q.source,
      ‖(G.flow.metric 0).c7 (rH.atK q p) x‖ ≤ Z)
    {length : ℝ} {center : cZ} (N : ah5 length center)
    (hball : ∀ z : aZ,
      rH.ah5.azv N z ∈ g0.metric.ball 0 A)
    (J : aZ → afh 3) {d s0 : ℝ} (hs0 : s0 < c)
    (aby : ∀ z J', ‖J' - J z‖ ≤ d →
      (z, J') ∈ rH.dpQ (rH.ah5.azv N) k)
    (iJ : ∀ s ∈ Ico 0 c, s0 ≤ s → ∀ z : aZ,
      ‖aax ((G.flow.metric s).c7 (rH.atK q p))
        (rH.ah5.azv N z) - J z‖ ≤ d)
    (hT : origin + c / (h⁻¹ ^ 2) ∈ F.lG)
    [Nonempty (F.slice (origin + c / (h⁻¹ ^ 2))).carrier]
    (htime : origin + c / (h⁻¹ ^ 2) ∈ abg O ∩ Ici start)
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / (h⁻¹ ^ 2) ∈
      Ico (F.event (origin + c / (h⁻¹ ^ 2)) hT).kQ (origin + c / (h⁻¹ ^ 2)))
    (based : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (gH4 : ∀ hs x, x ∈ V → HEq (awG.forward 0 hs x) x)
    (y : (F.slice origin).carrier) (hyU : y ∈ U) (hyV : y ∈ V) :
    ∀ x ∈ U, ((F.event (origin + c / (h⁻¹ ^ 2)) hT).abr
      ⟨origin + r / (h⁻¹ ^ 2), hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / (h⁻¹ ^ 2)) hT).acu := by
  have hU : IsOpen U := htarget ▸ q.open_target
  have hconnected : IsPreconnected U := by
    have hpre : IsPreconnected q.source := hsource.symm ▸ g0.metric.isPreconnected_ball 0 A
    have himage := hpre.image q q.contMDiffOn.continuousOn
    rwa [q.toPartialEquiv.image_source_eq_target, htarget] at himage
  have aar (s : ℝ) (hs : s ∈ Ico 0 c) (x) (hx : x ∈ U) :
      (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤ K0 / h ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hh)).mpr
    simpa only [mul_comm] using hscalar s hs x hx
  have w8 : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico 0 c),
      (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤ K :=
    fun x hx => ⟨K0 / h ^ 2, fun s hs => aar s hs x hx⟩
  apply xzC P ab5 hK0
    (rH.gE1 g0 (K := K1) (H := H) hA hZ) hk O setup aSb hdelta
    e awG hc hU hconnected hT htime r hr hr' based gH4 y hyU hyV g0 hA hh
    (rH.ah5.iqX N g0 A hball)
    (rH.flu P ab5 e hU hT r hr hr' q hsource htarget w8)
    (rH.pp7 P ab5 e hU hT r hr hr' q hsource htarget w8)
  · intro x
    change (F.event (origin + c / (h⁻¹ ^ 2)) hT).aZZ.aF
      (rH.b6L e hU hT r hr hr' (q x)) ≤ K0 / h ^ 2
    exact rH.ppZ P ab5 e hU hT r hr hr'
      (htarget ▸ q.map_source (hsource.symm ▸ x.property))
      (fun s hs => aar s hs (q x) (htarget ▸ q.map_source (hsource.symm ▸ x.property)))
  · exact rH.pp3 P ab5 e hU hT r hr hr'
      q hA hsource htarget w8 G p hK1 hcH hZ hh rfl kq ahL
  · exact rH.pp8 P ab5 e hU hT r hr hr'
      q hsource htarget w8 N hball
  · exact rH.pp9 P ab5 e hU hT r hr hr'
      q hsource htarget w8 N hball
  · intro z u v
    simpa only [div_eq_mul_inv, inv_pow] using
      rH.pp4 P ab5 e hU hT r hr hr'
        q hA hsource htarget w8 G p N hball J hs0 aby iJ z u v
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xz5
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {A kappa : ℝ} (hA : 0 < A) (pI6 : A < kappa⁻¹)
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) kappa)
    (hdelta : ((F.event t hT).vP i).b9.epsilon ≤
      F.aj5.cBN kappa)
    (hball : Q.map '' F.n5.metric.ball 0 A =
      ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
        (((F.event t hT).vP i).b9.scale * A)) :
    ∃ initial : asT F t hT i A,
      initial.chart '' F.n5.metric.ball 0 A =
        (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) ∧
      ∀ x ∈ F.n5.metric.ball 0 A,
        initial.chart x = (F.event t hT).atJ i (Q.map x) := by
  classical
  obtain ⟨q, hsource, hmap, htarget, _hconnected⟩ :=
    rH.jNK F t hT i hA pI6 Q hball
  let B := F.n5.metric.ball 0 A
  have hzero : (0 : cZ) ∈ B := by
    change F.n5.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have cZu : (0 : cZ) ∈ q.source := hsource.symm ▸ hzero
  let chart : cZ → (F.slice t).carrier :=
    fun x => if x ∈ B then q x else q 0
  have lC (x : cZ) (hx : x ∈ B) : chart x = q x := if_pos hx
  have wL (y : (F.slice t).carrier) (hy : y ∈ q.target) : q.symm y ∈ B := by
    change q.symm y ∈ F.n5.metric.ball 0 A
    rw [← hsource]
    exact q.symm.map_source hy
  have hrange : range chart = q.target := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ B
      · rw [lC x hx]
        exact q.map_source (hsource.symm ▸ hx)
      · change (if x ∈ B then q x else q 0) ∈ q.target
        rw [if_neg hx]
        exact q.map_source cZu
    · intro hy
      exact ⟨q.symm y, (lC _ (wL y hy)).trans (q.right_inv hy)⟩
  have hleft : LeftInvOn q.symm chart B := by
    intro x hx
    rw [lC x hx]
    exact q.left_inv (hsource.symm ▸ hx)
  have hright : LeftInvOn chart q.symm (range chart) := by
    intro y hy
    have hyq : y ∈ q.target := hrange ▸ hy
    rw [lC _ (wL y hyq)]
    exact q.right_inv hyq
  have himage : chart '' B = q.target := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [lC x hx]
      exact q.map_source (hsource.symm ▸ hx)
    · intro hy
      exact ⟨q.symm y, wL y hy,
        (lC _ (wL y hy)).trans (q.right_inv hy)⟩
  let initial : asT F t hT i A := {
    A_pos := hA
    chart := chart
    inverse := q.symm
    a4n := (hsource ▸ q.contMDiffOn).congr lC
    yF := hrange.symm ▸ q.symm.contMDiffOn
    tA := hleft
    z7 := hright
    dEb := by
      rw [lC 0 hzero, hmap, Q.cuI]
      exact (F.event t hT).cSN i
    fk7 := by
      refine ⟨kappa, Q.aIP, Q, hdelta, ?_, ?_⟩
      · intro x hx
        exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [pI6]))
      · intro x hx
        exact (lC x hx).trans (hmap x) }
  refine ⟨initial, ?_, ?_⟩
  · change chart '' B = _
    rw [himage, htarget, mul_comm]
  · intro x hx
    exact (lC x hx).trans (hmap x)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dkt)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (p0e)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (aQC)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eQV)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBm)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBn)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (cyC)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qf E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
private noncomputable local instance : Qf (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qf (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qf (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem yon {a b : ℝ} (hab : a < b)
    {S : Set E} (hS : IsOpen S)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Ql B (Icc a b ×ˢ S)) (hV : Ql V (Icc a b ×ˢ S))
    (hDB : Ql DB (Icc a b ×ˢ S)) (hDV : Ql DV (Icc a b ×ˢ S))
    (hBd : ∀ z ∈ Icc a b ×ˢ S, Qu (fun x => B (z.1, x)) (DB z) z.2)
    (hVd : ∀ z ∈ Icc a b ×ˢ S, Qu (fun x => V (z.1, x)) (DV z) z.2)
    (hsym : ∀ z ∈ Icc a b ×ˢ S, ∀ v w : E, B z v w = B z w v)
    (hpos : ∀ z ∈ Icc a b ×ˢ S, ∀ v : E, v ≠ 0 → 0 < B z v v)
    (u : ℝ → E) (hu : Ql u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (w : M08.axc E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (hmin : ∀ eta : ℝ → E, Qq ℝ ∞ eta → tsupport eta ⊆ Ioo a b →
      IsLocalMin (fun e : ℝ => ∫ s in a..b,
        B (s, u s + e • eta s) (w s + e • deriv eta s) (w s + e • deriv eta s) / 2 +
          V (s, u s + e • eta s)) 0) :
    Qi ℝ 1 u (Icc a b) := by
  let graph (s : ℝ) := (s, u s)
  have r7 : Ql graph (Icc a b) := continuousOn_id.prodMk hu
  have cA9 : MapsTo graph (Icc a b) (Icc a b ×ˢ S) :=
    fun _ hs => ⟨hs, hmem hs⟩
  let G := B ∘ graph
  let DG := DB ∘ graph
  let D := DV ∘ graph
  have hG : Ql G (Icc a b) := hB.comp r7 cA9
  have hDG : Ql DG (Icc a b) := hDB.comp r7 cA9
  have hD : Ql D (Icc a b) := hDV.comp r7 cA9
  obtain ⟨C, hC, hbound⟩ := mah isCompact_Icc G DG D hG hDG hD
  let A (s : ℝ) := InnerProductSpace.continuousLinearMapOfBilin (G s)
  let inverse (s : ℝ) := Ring.inverse (A s)
  have hA : Ql A (Icc a b) := continuousOn_const.clm_comp hG
  have hunit (s : ℝ) (hs : s ∈ Icc a b) : IsUnit (A s) :=
    M08.dkt _ (hpos (graph s) (cA9 hs))
  have yQ : Ql inverse (Icc a b) := M08.p0e A hA hunit
  let Q (s : ℝ) := M08.aQC (DG s) (D s) (w s)
  obtain ⟨hP, hQ⟩ := M08.eQV hab.le hC w (Lp.memLp w)
    G DG D hG hDG hD hbound
  have aaj : ∀ phi : ℝ → ℝ, Qq ℝ ∞ phi → Qn phi →
      tsupport phi ⊆ Ioo a b → (∫ s in a..b, deriv phi s • A s (w s)) =
        -(∫ s in a..b, phi s • Q s) := by
    intro phi jw _ hsupp
    have aX7 (z : E) :
        (∫ s in a..b, DG s (phi s • z) (w s) (w s) / 2 +
          G s (w s) (deriv phi s • z) + D s (phi s • z)) = 0 := by
      let eta (s : ℝ) := phi s • z
      have jh : Qq ℝ ∞ eta := jw.smul contDiff_const
      have yoy : tsupport eta ⊆ Ioo a b :=
        (tsupport_smul_subset_left phi (fun _ : ℝ => z)).trans hsupp
      have fLl : deriv eta = fun s => deriv phi s • z := by
        ext s
        exact deriv_smul_const ((jw.differentiable (by simp)) s) z
      have h := yoq hab.le hS B V DB DV hB hV hDB hDV
        hBd hVd hsym u w hu hmem (Lp.memLp w) eta (deriv eta)
        jh.continuous.continuousOn (jh.continuous_deriv (by simp)).continuousOn
        (hmin eta jh yoy)
      simpa only [fLl, eta, G, DG, D, Function.comp_apply, graph] using h
    exact (M08.iBm hab.le hC w (Lp.memLp w)
      G DG D hG hDG hD hbound phi jw aX7).2.2
  obtain ⟨_, _, _, _, _, _, _, _, hreg⟩ := M08.iBn hab u w anz
    A inverse hA yQ (fun s hs v => M08.cyC _ (hunit s hs) v)
    Q hQ hP aaj
  exact hreg
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bX3)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (drd)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M] [T3Space M]
omit [T3Space M] in
theorem pYM (g : RiemannianMetric n M)
    {gamma eta : ℝ → M} {r : ℝ} (h : gamma =ᶠ[𝓝 r] eta) :
    M08.apu g gamma r = M08.apu g eta r := by
  unfold M08.apu jV
  rw [h.mfderiv_eq, h.eq_of_nhds]
theorem pYA [CompactSpace M]
    (g : RiemannianMetric n M) {gamma : ℝ → M} {a b : ℝ} (hab : a < b)
    (kN : Qc 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (zQ : Qr (M08.apu g gamma) volume a b) :
    ∃ eta : ℝ → M, Qm eta ∧ EqOn eta gamma (Ioo a b) ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 n) 1 eta (Ioo a b) ∧
      Qr (M08.apu g eta) volume a b ∧
      (∫ t in a..b, M08.apu g eta t) =
        ∫ t in a..b, M08.apu g gamma t := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let E := ∫ t in a..b, M08.apu g gamma t
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hab.le
    (fun t _ => M08.bX3 g gamma t)
  have aj4 {s t C : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
      (hst : s ≤ t) (hC : 0 < C) :
      edist (gamma s) (gamma t) ≤ ENNReal.ofReal ((E + (t - s) * C ^ 2) / (2 * C)) := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have oM : Ql (fun r =>
        g.cV (gamma r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma r 1)) (Icc s t) :=
      Real.continuous_sqrt.comp_continuousOn
        ((M08.drd g isOpen_Ioo kN).mono hsub)
    have h := g.kU2 hst hC (kN.mono hsub) oM
    have hsq (r : ℝ) :
        (g.cV (gamma r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma r 1)) ^ 2 =
          M08.apu g gamma r :=
      Real.sq_sqrt (M08.bX3 g gamma r)
    simp only [hsq] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
      (ae_of_all _ (M08.bX3 g gamma)) zQ) le_rfl
  have huniform : UniformContinuousOn gamma (Ioo a b) := by
    apply EMetric.uniformContinuousOn_iff.mpr
    intro epsilon hepsilon
    obtain ⟨eps, _, bfj, oQ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hepsilon
    have jYw : 0 < eps := ENNReal.ofReal_pos.mp bfj
    let C := (E + 1) / eps
    have hC : 0 < C := div_pos (by linarith) jYw
    let delta := eps / C
    have hdelta : 0 < delta := div_pos jYw hC
    have hEC : E < eps * C := by
      dsimp only [C]
      field_simp [jYw.ne']
      linarith
    have cQ {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
        (hst : s ≤ t) (hdt : t - s < delta) : edist (gamma s) (gamma t) < epsilon := by
      have yjv : (t - s) * C < eps := (lt_div_iff₀ hC).mp hdt
      have afl8 : (t - s) * C ^ 2 < eps * C := by
        nlinarith [mul_lt_mul_of_pos_right yjv hC]
      have hreal : (E + (t - s) * C ^ 2) / (2 * C) < eps := by
        apply (div_lt_iff₀ (by positivity : 0 < 2 * C)).mpr
        nlinarith
      exact ((aj4 hs ht hst hC).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff jYw).mpr hreal)).trans oQ
    refine ⟨ENNReal.ofReal delta, ENNReal.ofReal_pos.mpr hdelta, ?_⟩
    intro s hs t ht hdist
    have hd : |s - t| < delta := by simpa only [Real.dist_eq] using edist_lt_ofReal.mp hdist
    rcases le_total s t with hst | hts
    · exact cQ hs ht hst (by linarith [neg_le_abs (s - t)])
    · rw [edist_comm]
      exact cQ ht hs hts (by linarith [le_abs_self (s - t)])
  let inclusion : Ioo a b → Icc a b := Set.inclusion Ioo_subset_Icc_self
  have hui : IsUniformInducing inclusion :=
    (isUniformEmbedding_set_inclusion Ioo_subset_Icc_self).isUniformInducing
  have hdi : DenseRange inclusion := by
    apply (denseRange_inclusion_iff Ioo_subset_Icc_self).mpr
    simpa only [closure_Ioo hab.ne] using (Subset.rfl : Icc a b ⊆ Icc a b)
  let f : Ioo a b → M := fun t => gamma t.val
  have huf : UniformContinuous f := uniformContinuousOn_iff_restrict.mp huniform
  let extension := (hui.isDenseInducing hdi).extend f
  have hext : UniformContinuous extension := uniformContinuous_uniformly_extend hui hdi huf
  let eta : ℝ → M := fun t => extension (projIcc a b hab.le t)
  have jh : Qm eta := hext.continuous.comp continuous_projIcc
  have heq : EqOn eta gamma (Ioo a b) := by
    intro t ht
    have h := (hui.isDenseInducing hdi).extend_eq huf.continuous (⟨t, ht⟩ : Ioo a b)
    simpa only [eta, extension, f, inclusion, projIcc_of_mem hab.le
      (Ioo_subset_Icc_self ht)] using h
  have hdensity : ∀ t ∈ Ioo a b,
      M08.apu g eta t = M08.apu g gamma t := by
    intro t ht
    apply pYM g
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact heq hr
  refine ⟨eta, jh, heq, kN.congr heq, ?_, ?_⟩
  · apply zQ.congr_uIoo
    intro t ht
    rw [uIoo_of_le hab.le] at ht
    exact (hdensity t ht).symm
  · exact intervalIntegral.integral_congr_Ioo_of_le hab.le hdensity
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yjF
    {F : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 F))
    {K : mO} {B : Set ℝ}
    {gamma : ℝ → R.e9.Point}
    (theta : ℝ → (R.oZ.interval K).Point)
    (kN : Qc 𝓘(ℝ, ℝ) (gI 3) 1 gamma B)
    (lB : ∀ t ∈ B, (theta t).val = R.e9.rW (gamma t)) :
    Qc 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 theta B := by
  let : Qg
      (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin 3))) F.point :=
    R.e9.chartedSpace
  let T := R.oZ.interval K
  have htime : Qc 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (R.e9.rW ∘ gamma) B :=
    (R.e9.bdJ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn kN
  have hmaps : MapsTo (R.e9.rW ∘ gamma) B K.domain := by
    intro t ht
    change R.e9.rW (gamma t) ∈ K.domain
    rw [← lB t ht]
    exact (theta t).property
  have u7 := (T.dBt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp htime hmaps
  apply u7.congr
  intro t ht
  apply Subtype.ext
  change (theta t).val = (T.aD4 (R.e9.rW (gamma t))).val
  exact (lB t ht).trans (T.cgb (hmaps ht)).symm
theorem pYz
    {F : uO.{u}} (G : boH F)
    {C : l5.{u}} {a q : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C a q J.domain U)
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) (mu : ℝ)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (x : U)
      (v : Qd (𝓡 3) x.val),
      q * (mu * aMI.inner x.val v v) ≤ e.abL s hs x.val v v)
    {gamma : ℝ → G.realization.e9.Point} {B : Set ℝ}
    (hB : B.Nonempty) (hopen : IsOpen B)
    (kN : Qc 𝓘(ℝ, ℝ) (gI 3) 1 gamma B)
    (himage : MapsTo gamma B (range (ato G.realization e))) :
    ∃ beta : ℝ → (G.realization.oZ.interval
        (ap5 a q e.iO J)).Point × U,
      EqOn (ato G.realization e ∘ beta) gamma B ∧ Ql beta B ∧
        Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => (beta t).2.val) B ∧
          (∀ t ∈ B, (beta t).1.val = G.realization.e9.rW (gamma t)) ∧
          ∀ t ∈ B, mu * M08.apu aMI (fun r => (beta r).2.val) t ≤
            dre G.realization (gamma t)
              (mfderiv 𝓘(ℝ, ℝ) (gI 3) gamma t 1)
              (mfderiv 𝓘(ℝ, ℝ) (gI 3) gamma t 1) := by
  obtain ⟨beta, heq, hcont, ag1, lB⟩ :=
    yjG G.realization e hI hB kN himage
  have htime := yjF G.realization
    (fun t => (beta t).1) kN lB
  have hz : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => (beta t).2) B := by
    intro t ht
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) (𝓡 3) 1) (fun t => (beta t).2) B t).mp
        (ag1 t ht)
  refine ⟨beta, heq, hcont, ag1, lB, ?_⟩
  intro t ht
  have zQ := yjH G e hI aMI mu hbound
    (fun r => (beta r).1) (fun r => (beta r).2)
    (((htime t ht).contMDiffAt (hopen.mem_nhds ht)).mdifferentiableAt (by simp))
    (((hz t ht).contMDiffAt (hopen.mem_nhds ht)).mdifferentiableAt (by simp))
  have abf : (ato G.realization e ∘ beta) =ᶠ[𝓝 t] gamma := by
    filter_upwards [hopen.mem_nhds ht] with r hr
    exact heq hr
  have aap := yjI G abf
  exact zQ.trans_eq aap
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}} (G : boH F)
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
include hI in
theorem yma
    (gSource : RiemannianMetric 3 C.carrier) (factor : ℝ)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (x : U)
      (v : Qd (𝓡 3) x.val),
      e.abL s hs x.val v v ≤ q * (factor * gSource.inner x.val v v))
    (theta : ℝ → (G.realization.oZ.interval
      (ap5 a q e.iO J)).Point)
    (z : ℝ → U) {r : ℝ}
    (lX : Qx 𝓘(ℝ, ℝ) (𝓡∂ 1) theta r)
    (hz : Qx 𝓘(ℝ, ℝ) (𝓡 3) z r) :
    dre G.realization (ato G.realization e (theta r, z r))
      (mfderiv 𝓘(ℝ, ℝ) (gI 3)
        (fun t => ato G.realization e (theta t, z t)) r 1)
      (mfderiv 𝓘(ℝ, ℝ) (gI 3)
        (fun t => ato G.realization e (theta t, z t)) r 1) ≤
      factor * M08.apu gSource (fun t => (z t).val) r := by
  let M := eO3 G.realization e hI
  let s := bCH a q e.iO J (theta r)
  have lB : a + s.val / q = (theta r).val :=
    caW q e.iO a (theta r).val
  have aev := k6.lxS (G := G.toacL)
    (e := clZ G.realization e hI) (g := M) theta z lX hz
  change k6.aEb G.toacL
      (fun t => ato G.realization e (theta t, z t)) r =
    M.abS (theta r) (z r) (jV z r) at aev
  change G.toacL.e9.q8.inner
      (ato G.realization e (theta r, z r))
      (k6.aEb G.toacL
        (fun t => ato G.realization e (theta t, z t)) r)
      (k6.aEb G.toacL
        (fun t => ato G.realization e (theta t, z t)) r) ≤ _
  rw [aev]
  change G.realization.e9.q8.inner
      ((clZ G.realization e hI).tol9 (theta r, z r))
      (M.abS (theta r) (z r) (jV z r))
      (M.abS (theta r) (z r) (jV z r)) ≤ _
  rw [← M.ahN]
  have hm := eO4 G.realization e hI M s
    (G.ag2 (a + s.val / q)) (z r) (jV z r) (jV z r)
  rw [lB] at hm
  rw [hm]
  have hv : jV (fun t => (z t).val) r =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (z r) (jV z r) :=
    mfderiv_comp_apply r
      ((contMDiff_subtype_val (n := ∞) (z r)).mdifferentiableAt (by simp)) hz 1
  unfold M08.apu
  rw [hv]
  exact (div_le_iff₀ e.iO).mpr (by
    simpa only [mul_comm] using hbound s.val s.property (z r)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (z r) (jV z r)))
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem lNI
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (M₀ M₁ : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ {ι : Type*} {J J' K : Set ℝ}
      (F : ι → bY n U J) (F' : ι → bY n U J') (p : U),
      (∀ i t, t ∈ K → ∀ x ∈ tsupport φ,
        let A := ((F i).metric t).c7 (extChartAt (𝓡 n) p).symm
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j A x‖ ≤ M₀) ∧
          ∀ v, a₀ * ‖v‖ ^ 2 ≤ A x v v) →
      (∀ i t, t ∈ K → ∀ x ∈ tsupport φ,
        let A := ((F' i).metric t).c7 (extChartAt (𝓡 n) p).symm
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j A x‖ ≤ M₁) ∧
          ∀ v, a₁ * ‖v‖ ^ 2 ≤ A x v v) →
      (∀ i t, t ∈ K → t ∈ J ∩ J' →
        cJE U hU qH qA qS φ (F i) (F' i) p t ≤ B) ∧
      (∀ i t, t ∈ K → t ∈ interior (J ∩ J') →
        deriv (cJE U hU qH qA qS φ (F i) (F' i) p) t ≤
          C * ∫ x in tsupport φ,
            bP1 U hU qH qA qS (F i) (F' i) p t x) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  have ha : 0 < min a₀ a₁ := lt_min ha₀ ha₁
  obtain ⟨B, hB, hb⟩ := wQC U hU qH qA qS
    hφ.continuous hφc hφU ha (max M₀ M₁)
  obtain ⟨C, hC, hc⟩ := wQD U hU qH qA qS
    hφ hφc hφU ha (max M₀ M₁)
  refine ⟨B, C, hB, hC, ?_⟩
  intro ι J J' K F F' p h₀ h₁
  have hj₀ (i) (t) (ht : t ∈ K) (x) (hx : x ∈ tsupport φ) (j) (hj : j ≤ 3) :=
    ((h₀ i t ht x hx).1 j hj).trans (le_max_left M₀ M₁)
  have hj₁ (i) (t) (ht : t ∈ K) (x) (hx : x ∈ tsupport φ) (j) (hj : j ≤ 3) :=
    ((h₁ i t ht x hx).1 j hj).trans (le_max_right M₀ M₁)
  have he₀ (i) (t) (ht : t ∈ K) (x) (hx : x ∈ tsupport φ) (v : V n) :=
    (mul_le_mul_of_nonneg_right (min_le_left a₀ a₁) (sq_nonneg ‖v‖)).trans
      ((h₀ i t ht x hx).2 v)
  have he₁ (i) (t) (ht : t ∈ K) (x) (hx : x ∈ tsupport φ) (v : V n) :=
    (mul_le_mul_of_nonneg_right (min_le_right a₀ a₁) (sq_nonneg ‖v‖)).trans
      ((h₁ i t ht x hx).2 v)
  exact ⟨fun i t ht htJ => hb (F i) (F' i) p htJ
      (hj₀ i t ht) (hj₁ i t ht) (he₀ i t ht) (he₁ i t ht),
    fun i t ht htJ => hc (F i) (F' i) p htJ
      (hj₀ i t ht) (hj₁ i t ht) (he₀ i t ht) (he₁ i t ht)⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
theorem wNF (E0 : aHV g0)
    {T0 B : ℝ} (hT0 : T0 ∈ Ioo 0 F.base.lifetime) {X : Set cZ}
    (kq : ∀ t ∈ Ico T0 F.base.lifetime, ∀ x ∉ X,
      (F.connection t).iQ x ≤ 2 * B) (dpV : ℝ) :
    ∃ p : ℕ → (G).point,
      (∀ k : ℕ, T0 < (p k).1 ∧ bwa R (p k) ∈ X ∧
        dpV < (G).scalar (p k) ∧ (k : ℝ) + 1 < (G).scalar (p k)) ∧
      Tendsto (fun k => (G).scalar (p k)) atTop atTop := by
  classical
  have hchoose (k : ℕ) : ∃ p : (G).point,
      T0 < p.1 ∧ bwa R p ∈ X ∧
        dpV < (G).scalar p ∧ (k : ℝ) + 1 < (G).scalar p := by
    obtain ⟨t, ht, x, tW⟩ := wOg P E0 F
      ⟨hT0.1.le, hT0.2⟩ (max (2 * B) (max dpV ((k : ℝ) + 1)))
    have htime : t ∈ Ico 0 F.base.lifetime := ⟨hT0.1.le.trans ht.1.le, ht.2⟩
    have hx : x ∈ X := by
      by_contra hx
      exact (not_lt_of_ge ((kq t ⟨ht.1.le, ht.2⟩ x hx).trans
        (le_max_left _ _))) tW
    have hnorm := (F.base.flow.connection t).prS
      x (fU0 P.curvature E0 F.base t htime x)
    let p : (G).point := ⟨t, R.product.ag2 ⟨t, htime⟩ x⟩
    have r8 : bwa R p = x :=
      wOh (I := aST F.base)
        (F := F.base.flow) R ⟨t, htime⟩ x
    have hscalar : (G).scalar p = (F.connection t).aF x := by
      have he := lMV (I := aST F.base)
        (F := F.base.flow) R (flF F.base P R) p
      simpa only [r8, p, anL.connection] using he
    refine ⟨p, ht.1, r8 ▸ hx, ?_, ?_⟩
    · rw [hscalar]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (tW.trans_le hnorm)
    · rw [hscalar]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (tW.trans_le hnorm)
  choose p hp using hchoose
  refine ⟨p, hp, ?_⟩
  apply tendsto_atTop_mono (g := fun k : ℕ => (G).scalar (p k))
    (f := fun k : ℕ => (k : ℝ)) _ tendsto_natCast_atTop_atTop
  intro k
  linarith [(hp k).2.2.2]
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {origin scale : ℝ} {I : Set ℝ}
  {U : Set (F.slice origin).carrier}
  {e : rJ F (F.slice origin) origin scale I U}
  {f : PartialDiffeomorph (𝓡 3) (𝓡 3) E (F.slice origin).carrier ∞}
theorem a6X.jOC
    (G : a6X e f) (hzero : (0 : ℝ) ∈ I) (hmap : f.target ⊆ U)
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (y : (⟨f.target, f.open_target⟩ : Opens (F.slice origin).carrier))
    (v w : Qd (𝓡 3) y) :
    (G.flow.metric 0).inner y v w = scale * (F.metric origin).inner y.1
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val y v)
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w) := by
  have hm := G.iqk 0 hzero
  have hf : ∀ z : (⟨f.target, f.open_target⟩ : Opens (F.slice origin).carrier),
      HEq (a4x e f 0 hzero z) z.1 :=
    fun z => z5 hzero z.1 (hmap z.2)
  have aeF (t : ℝ) (ht : t = origin)
      (k : (⟨f.target, f.open_target⟩ : Opens (F.slice origin).carrier) →
        (F.slice t).carrier)
      (hk : ∀ z, HEq (k z) z.1)
      (hm : ∀ z a b, (G.flow.metric 0).inner z a b = scale * (F.metric t).inner (k z)
        (mfderiv (𝓡 3) (𝓡 3) k z a) (mfderiv (𝓡 3) (𝓡 3) k z b)) :
      (G.flow.metric 0).inner y v w = scale * (F.metric origin).inner y.1
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val y v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w) := by
    subst t
    have heq : k = Subtype.val := funext (fun z => eq_of_heq (hk z))
    subst k
    exact hm y v w
  exact aeF _ (by simp) _ hf hm
theorem a6X.iqW
    (G : a6X e f) (hzero : (0 : ℝ) ∈ I) (hmap : f.target ⊆ U)
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (g : RiemannianMetric 3 (F.slice origin).carrier)
    (hg : ∀ y v w, g.inner y v w = scale * (F.metric origin).inner y v w)
    (p : (⟨f.target, f.open_target⟩ : Opens (F.slice origin).carrier)) :
    EqOn ((G.flow.metric 0).c7 (atK f p))
      (g.c7 f) f.source := by
  intro x hx
  symm
  apply fUR (G.flow.metric 0) g
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    (((ebk f p).contMDiffAt
      (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  · exact eventually_of_mem (f.open_source.mem_nhds hx)
      (fun z hz => (cBQ f p hz).symm)
  · intro v w
    rw [G.jOC hzero hmap z5, hg]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
private theorem lMv {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g h : RiemannianMetric n M)
    (heq : ∀ x v w, g.inner x v w = h.inner x v w) : g = h := by
  have hi : g.inner = h.inner := by
    funext x
    ext v w
    exact heq x v w
  cases g
  cases h
  cases hi
  rfl
theorem wLy {M : Type*} [Qb M]
    [Qg cZ M] [Qh (𝓡 3) ∞ M]
    [T3Space M]
    (g lMw : RiemannianMetric 3 M) {h : ℝ} (hh : 0 < h)
    (d7 : ∀ y v w, lMw.inner y v w = h⁻¹ ^ 2 * g.inner y v w)
    (p : M) (R : ℝ) : lMw.ball p R = g.ball p (h * R) := by
  let : Qw M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have heq : lMw = aEY g (h⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hh)) :=
    lMv _ _ d7
  rw [heq, ppH, Real.sqrt_sq (inv_pos.mpr hh).le,
    div_inv_eq_mul, mul_comm R h]
theorem lMl
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {r eta : ℝ} (hr : 0 < r) (fd1 : r < eta⁻¹)
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) eta)
    (hball : Q.map '' F.n5.metric.ball 0 r =
      ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
        (((F.event t hT).vP i).b9.scale * r))
    (g : RiemannianMetric 3 (F.slice t).carrier)
    (hg : ∀ y v w, g.inner y v w = (F.parameters.h t)⁻¹ ^ 2 * (F.metric t).inner y v w)
    (f : cZ → (F.slice t).carrier)
    (hf : ∀ x ∈ F.n5.metric.ball 0 r,
      f x = (F.event t hT).atJ i (Q.map x)) :
    f '' F.n5.metric.ball 0 r = g.ball ((F.event t hT).caps i).tip r := by
  obtain ⟨e, hsource, hmap, htarget, _⟩ := jNK F t hT i hr fd1 Q hball
  have hh := F.parameters.h_pos t (F.ao7 (F.aiI hT))
  rw [wLy (F.metric t) g hh hg, ← htarget, ← e.image_source_eq_target, hsource]
  exact image_congr (fun x hx => (hf x hx).trans (hmap x).symm)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qy M] {g : RiemannianMetric n M}
theorem tii (D : aO g)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → M → ℝ} {f : M → ℝ}
    {C : ℝ≥0} (hC : 0 < C)
    (hu : ∀ᶠ i in l, Qo (𝓡 n) 𝓘(ℝ, ℝ) 1 (u i))
    (oR : ∀ᶠ i in l, ∀ x, g.cV x (D.gradient (u i) x) ≤ C)
    (hlim : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x)))
    {x : M} (hf : Qx (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    g.cV x (D.gradient f x) ≤ C := by
  apply D.g8v C.coe_nonneg _ hf
  intro x y
  apply le_of_tendsto ((hlim x).sub (hlim y)).abs
  filter_upwards [hu, oR] with i hi hgi
  exact g.dyE hi hC
    (fun z => (D.cq9 (u i) z C.coe_nonneg).mp (hgi z)) x y
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric.bke
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qw M] [BorelSpace M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tij
    (H : bke g) {f : M → ℝ} (hf : Qm f)
    {L : ℝ} (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {u : ℕ → M → ℝ} (hu : ∀ j, Qm (u j))
    (hb : ∀ j x, |u j x| ≤ |f x|)
    (hl : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x)))
    (x : M) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => ∫ y, u j y * H.kernel x y t ∂g.e6) atTop
      (𝓝 (∫ y, f y * H.kernel x y t ∂g.e6)) := by
  have hk := H.fGv x ht
  apply tendsto_integral_of_dominated_convergence (fun y => |f y * H.kernel x y t|)
    (fun j => (hu j).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    (H.fGw hf zO x ht).norm
  · intro j
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
      mul_le_mul_of_nonneg_right (hb j y) (abs_nonneg (H.kernel x y t))
  · filter_upwards [] with y
    exact (hl y).mul_const (H.kernel x y t)
theorem thR [Qy M]
    (H : bke g) (hcomplete : mC g) (O : M)
    {f : M → ℝ} (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (H.connection.gradient f x) ≤ 2)
    {C : ℝ≥0} (hC : 0 < C) {t : ℝ} (ht : 0 < t)
    (hcompact : ∀ u : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      Qn u →
      (∀ x, g.cV x (H.connection.gradient u x) ≤ 2 + 6 * bOC) →
      Qo (𝓡 n) 𝓘(ℝ, ℝ) 1
        (fun x => ∫ y, u y * H.kernel x y t ∂g.e6) ∧
      ∀ x, g.cV x (H.connection.gradient
        (fun z => ∫ y, u y * H.kernel z y t ∂g.e6) x) ≤ C)
    {x : M} (hF : Qx (𝓡 n) 𝓘(ℝ, ℝ)
      (fun z => ∫ y, f y * H.kernel z y t ∂g.e6) x) :
    g.cV x (H.connection.gradient
      (fun z => ∫ y, f y * H.kernel z y t ∂g.e6) x) ≤ C := by
  obtain ⟨u, hu, hc, hb, hg, he⟩ :=
    H.connection.n7G hcomplete O hf akM oR
  have zO : ∀ x y, |f y - f x| ≤ 2 * (g.edist x y).toReal := by
    intro x y
    rw [abs_sub_comm]
    exact g.dyE
      (hf.of_le (by simp)) (K := 2) (by norm_num)
      (fun z => (H.connection.cq9 f z (by norm_num)).mp (oR z)) x y
  apply H.connection.tii (l := atTop)
    (u := fun j z => ∫ y, u j y * H.kernel z y t ∂g.e6) hC
    (Eventually.of_forall (fun j => (hcompact (u j) (hu j) (hc j) (hg j)).1))
    (Eventually.of_forall (fun j => (hcompact (u j) (hu j) (hc j) (hg j)).2)) _ hF
  intro z
  apply H.tij hf.continuous zO
    (fun j => (hu j).continuous) hb _ z ht
  intro y
  apply tendsto_const_nhds.congr'
  filter_upwards [he y] with j hj
  exact hj.self_of_nhds.symm
end PoincareMT.RiemannianMetric.bke
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.bke
open aO
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qw M] [BorelSpace M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qy M] {g : RiemannianMetric n M}
theorem tiR
    (H : bke g) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qd (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aDy
      (fun q => Dirichlet.aC1 D (S q)) t x y)
    {f : M → ℝ} (hf : Qm f) {L : ℝ}
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {u : ℕ → M → ℝ} (hu : ∀ j, Qm (u j))
    (hb : ∀ j x, |u j x| ≤ |f x|)
    (hl : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x)))
    (O : M) {R : ℝ} (hR : 1 ≤ R) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    TendstoUniformlyOn
      (fun (j : ℕ) (p : ℝ × M) => ∫ y, u j y * H.kernel p.2 y p.1 ∂g.e6)
      (fun p : ℝ × M => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6)
      atTop (Icc a b ×ˢ {x | (g.edist O x).toReal ≤ R}) := by
  obtain ⟨C, hC, hbound⟩ := D.n7V
    (NeZero.pos n) hc hk m5 (fun q => (S q).isOpen) amW hcover
    (fun q => Dirichlet.crM D (S q))
    (fun _ ht x y => D.dlb S amW ht x y)
    O hR ha hab
  have ht : 0 < b + 1 := by linarith
  have he := (H.thW hf zO hu hb hl O ht).const_mul C
  simp only [mul_zero] at he
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with j hj
  intro p hp
  have hp0 : 0 < p.1 := ha.trans_le hp.1.1
  have hfi := H.fGw hf zO p.2 hp0
  have hui : Integrable (fun y => u j y * H.kernel p.2 y p.1) g.e6 := by
    apply hfi.mono ((hu j).aestronglyMeasurable.mul
      (H.fGv p.2 hp0).aestronglyMeasurable)
    filter_upwards [] with y
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hb j y) (abs_nonneg (H.kernel p.2 y p.1))
  have zL : Integrable (fun y => |u j y - f y| * H.kernel O y (b + 1)) g.e6 := by
    have hfi' := H.fGw hf zO O ht
    apply (hfi'.norm.const_mul 2).mono'
      (((hu j).sub hf).abs.aestronglyMeasurable.mul (H.fGv O ht).aestronglyMeasurable)
    filter_upwards [] with y
    simp only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul,
      abs_abs, abs_of_pos (H.positive O y (b + 1) ht)]
    have habs : |u j y - f y| ≤ 2 * |f y| := (abs_sub _ _).trans (by linarith [hb j y])
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right habs (H.positive O y (b + 1) ht).le
  rw [dist_comm, dist_eq_norm, ← integral_sub hui hfi]
  have aWf : ‖∫ y, u j y * H.kernel p.2 y p.1 - f y * H.kernel p.2 y p.1
      ∂g.e6‖ ≤ C * ∫ y, |u j y - f y| * H.kernel O y (b + 1) ∂g.e6 := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (zL.const_mul C)
    filter_upwards [] with y
    rw [← sub_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (H.positive p.2 y p.1 hp0)]
    have hk' : H.kernel p.2 y p.1 ≤ C * H.kernel O y (b + 1) := by
      simpa only [aNB] using hbound p.1 hp.1 p.2 hp.2 y
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hk' (abs_nonneg (u j y - f y))
  exact aWf.trans_lt hj
theorem tiS
    (H : bke g) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qd (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aDy
      (fun q => Dirichlet.aC1 D (S q)) t x y)
    {f : M → ℝ} (hf : Qm f) {L : ℝ}
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {u : ℕ → M → ℝ} (hu : ∀ j, Qm (u j))
    (hb : ∀ j x, |u j x| ≤ |f x|)
    (hl : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    TendstoLocallyUniformlyOn
      (fun (j : ℕ) (p : ℝ × M) => ∫ y, u j y * H.kernel p.2 y p.1 ∂g.e6)
      (fun p : ℝ × M => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6)
      atTop (Ioi 0 ×ˢ univ) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  refine ⟨Icc (p.1 / 2) (p.1 + 1) ×ˢ {x | (g.edist p.2 x).toReal ≤ 1}, ?_, ?_⟩
  · apply mem_nhdsWithin_of_mem_nhds
    apply Filter.mem_of_superset
      ((isOpen_Ioo.prod (isOpen_lt (g.aSv p.2) continuous_const)).mem_nhds
        (show p ∈ Ioo (p.1 / 2) (p.1 + 1) ×ˢ {x | (g.edist p.2 x).toReal < 1} from ?_))
    · intro q hq
      exact ⟨Ioo_subset_Icc_self hq.1,
        (show (g.edist p.2 q.2).toReal < 1 from hq.2).le⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have heq : g.edist p.2 p.2 = 0 := Manifold.riemannianEDist_self
      simp only [mem_ofPred_eq, heq, ENNReal.toReal_zero]
      norm_num
  · exact H.tiR D hc hk m5 S amW hcover
      aNB hf zO hu hb hl p.2 le_rfl (half_pos hp0) (by linarith)
end PoincareMT.RiemannianMetric.bke
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.ceD
open aO Poincare.acI.Interior
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qw M] [BorelSpace M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qy M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ti6
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (hr : 0 < r) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (H : bke g) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qd (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aDy
      (fun q => Dirichlet.aC1 D (S q)) t x y)
    {f : M → ℝ} (hf : Qm f) {L : ℝ}
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal) :
    Qi ℝ ∞
      (fun p : E × ℝ => ∫ y, f y * H.kernel (F.e p.1) y p.2 ∂g.e6)
      (Metric.ball 0 r ×ˢ Ioi 0) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let U : Set (E × ℝ) := Metric.ball 0 r ×ˢ Ioi 0
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have cQ : Metric.ball (0 : E) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hH := Dirichlet.fbQ D hc hk m5 S amW hcover
  have u7 : Qc (𝓘(ℝ, E × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : (E × ℝ) × M => H.kernel (F.e q.1.1) q.2 q.1.2) (U ×ˢ univ) := by
    intro q hq
    have he := F.he.contMDiffAt (Metric.isOpen_ball.mem_nhds (cQ hq.1.1))
    have ht : ContMDiffAt (𝓘(ℝ, E × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun w : (E × ℝ) × M => w.1.2) q :=
      contDiffAt_snd.contMDiffAt.comp q contMDiffAt_fst
    have hx : ContMDiffAt (𝓘(ℝ, E × ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun w : (E × ℝ) × M => w.1.1) q :=
      contDiffAt_fst.contMDiffAt.comp q contMDiffAt_fst
    have hm := (ht.prodMk (he.comp q hx)).prodMk contMDiffAt_snd
    have hs := hH.contMDiffAt
      (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
        (show ((q.1.2, F.e q.1.1), q.2) ∈ ((Ioi 0 ×ˢ univ) ×ˢ univ) from
          ⟨⟨hq.1.2, mem_univ _⟩, mem_univ _⟩))
    have hh := (hs.comp q hm).contMDiffWithinAt (s := U ×ˢ univ)
    simpa only [Function.comp_def, aNB] using hh
  apply (H.tiq hf zO hU ?_ ?_ ?_).1
  · intro y
    have hs := F.kSB D hc hk m5 S amW hcover y
    simpa only [aNB] using hs.mono (prod_mono cQ (subset_refl _))
  · intro m z hz
    have hj := (Poincare.Analysis.bkf.kSz hU u7 m).continuousOn
    have hjc : Qm (fun y => iteratedFDeriv ℝ m
        (fun w : E × ℝ => H.kernel (F.e w.1) y w.2) z) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hh := hj.continuousAt (x := (z, y))
        ((hU.prod isOpen_univ).mem_nhds (show (z, y) ∈ U ×ˢ univ from ⟨hz, mem_univ y⟩))
      exact hh.comp (f := fun y : M => (z, y)) (continuousAt_const.prodMk continuousAt_id)
    exact hjc.aestronglyMeasurable
  · intro z hz m
    have hz0 : 0 < z.2 := hz.2
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    let G : ℝ := (A * Real.sqrt (2 * (2 * r))) / (C⁻¹) ^ 2
    have hG : 0 ≤ G := by dsimp [G]; positivity
    have hinv : (1 : ℝ) / C ≤ C :=
      (one_div_le_one_div_of_le zero_lt_one hC).trans (by simpa using hC)
    obtain ⟨J, hJ, nQ⟩ := tjd
      (lam := 1 / C) (Λ := C) (H := G) (by positivity) hinv hG
      (r := r) (R := 2 * r) (α := z.2 / 4) (β := z.2 + 2)
      (a := z.2 / 2) (b := z.2 + 1) hr.le (by linarith) (by linarith)
      (by linarith) (by linarith) F.h.bCa
      F.h.nZp.contDiffOn
      (fun x _ => F.h.nZq x)
      (fun x hx => F.tje hC0 hx)
      (fun x hx y hy => F.tjf hC0 hA hx hy) m
    obtain ⟨B, hB, hvalue⟩ := F.tiU
      D hc hk m5 S amW hcover (a := z.2 / 4) (b := z.2 + 2)
      (by linarith) (by linarith)
    let V : Set (E × ℝ) := univ ×ˢ Ioo (z.2 / 2) (z.2 + 1)
    have hV : V ∈ 𝓝 z := (isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by constructor <;> linarith⟩
    refine ⟨V, hV, J * B, O, (z.2 + 2) + 1, by linarith, ?_⟩
    intro y w hw
    have ht : 0 < (z.2 + 2) + 1 := by linarith
    have dyH : 0 ≤ B * aDy
        (fun q => Dirichlet.aC1 D (S q)) ((z.2 + 2) + 1) O y := by
      rw [← aNB]
      exact mul_nonneg hB.le (H.positive O y _ ht).le
    have hs := F.kSB D hc hk m5 S amW hcover y
    have he := nQ _ dyH
      (fun p : E × ℝ => aDy
        (fun q => Dirichlet.aC1 D (S q)) p.2 (F.e p.1) y)
      (hs.mono (prod_mono (subset_refl _) (fun t ht => by
        have hα : 0 < z.2 / 4 := by linarith
        exact hα.trans ht.1)))
      (fun x hx t ht => F.tjg
        D hc hk m5 S amW hcover y hx (by
          have hα : 0 < z.2 / 4 := by linarith
          exact hα.trans ht.1))
      (fun x hx t ht => hvalue t ⟨ht.1.le, ht.2.le⟩ x hx y)
      w ⟨Metric.ball_subset_closedBall hw.2.1, hw.1.2.1.le, hw.1.2.2.le⟩
    simpa only [aNB, mul_assoc] using he
end PoincareMT.RiemannianMetric.ceD
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem sKe :
    ∃ (χ : Plane → ℝ) (N : ℝ), 0 ≤ N ∧ Qq ℝ ∞ χ ∧ Qn χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ Metric.ball (0 : Plane) (3 / 2) ∧
      (∀ x ∈ Metric.ball (0 : Plane) 1, χ x = 1) ∧
      (∀ i : Fin 2, ∀ x, ‖fderiv ℝ χ x (EuclideanSpace.single i 1)‖ ≤ N) ∧
      ∀ i j : Fin 2, ∀ x,
        ‖fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ N := by
  obtain ⟨χ, hχ, hc, hr, hone, hs⟩ := apg.bzR
    (isCompact_closedBall (0 : Plane) 1) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2))
  have hd (i : Fin 2) : Qq ℝ ∞
      (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1)) :=
    hχ.fderiv_right (by simp) |>.clm_apply contDiff_const
  have hdc (i : Fin 2) := hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hex (i : Fin 2) := (hdc i).exists_bound_of_continuous (hd i).continuous
  choose A hA using hex
  have sKf (i j : Fin 2) :=
    ((hdc i).fderiv_apply ℝ (EuclideanSpace.single j 1)).exists_bound_of_continuous
      (((hd i).continuous_fderiv (by simp)).clm_apply continuous_const)
  choose B hB using sKf
  let N := (∑ i : Fin 2, |A i|) + ∑ i : Fin 2, ∑ j : Fin 2, |B i j|
  have gmF : 0 ≤ ∑ i : Fin 2, |A i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have enF : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, |B i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨χ, N, add_nonneg gmF enF, hχ, hc, fun x => hr ⟨x, rfl⟩,
    hs, fun x hx => hone x (Metric.ball_subset_closedBall hx), ?_, ?_⟩
  · intro i x
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => abs_nonneg (A j)) (Finset.mem_univ i)
    exact (hA i x).trans ((le_abs_self _).trans (hi.trans (le_add_of_nonneg_right enF)))
  · intro i j x
    have hj := Finset.single_le_sum (s := Finset.univ)
      (fun k _ => abs_nonneg (B i k)) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (s := Finset.univ)
      (fun k _ => Finset.sum_nonneg (s := Finset.univ)
        fun l _ => abs_nonneg (B k l)) (Finset.mem_univ i)
    exact (hB i j x).trans ((le_abs_self _).trans
      ((hj.trans hi).trans (le_add_of_nonneg_left gmF)))
theorem sJL :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {p : Fin 2 → Plane → Qa ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
      {f : Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2),
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      aJ5 H (Metric.ball 0 1) ≤ C *
        ((∫ x in Metric.ball 0 2, ∑ i : Fin 2, ‖p i x‖ ^ 2) +
          (∫ x in Metric.ball 0 2, ‖u x‖ ^ 2) + ∫ x in Metric.ball 0 2, ‖f x‖ ^ 2) := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := sJ3
  obtain ⟨χ, N, hN, hχ, hc, hr, hs, hone, hd, hdd⟩ := sKe
  refine ⟨δ, C * (1 + N ^ 2), hδ, by positivity, ?_⟩
  intro m u p H f hu hp hw hH hwH hf hres
  exact hb m χ N hN hχ hc hr hs hone hd hdd hu hp hw hH hwH hf hres
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sMs {O : Set Plane} (hO : MeasurableSet O)
    {u p : Plane → ℝ} {i : Fin 2} (hw : aaK i p u O)
    {φ : Plane → ℝ} (hφ : Qq ℝ ∞ φ) (hc : Qn φ)
    (x : Plane) (hs : tsupport (fun y => φ (x - y)) ⊆ O) :
    ((fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) ⋆[lsmul ℝ ℝ, volume]
      O.indicator u) x = (φ ⋆[lsmul ℝ ℝ, volume] O.indicator p) x := by
  classical
  let ψ : Plane → ℝ := fun y => φ (x - y)
  let T : Plane ≃ₜ Plane := (Homeomorph.neg Plane).trans (Homeomorph.addLeft x)
  have hψ : Qq ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : Qn ψ := by
    simpa [ψ, T, Function.comp_def, sub_eq_add_neg] using hc.comp_homeomorph T
  have hd (y : Plane) : fderiv ℝ ψ y (EuclideanSpace.single i 1) =
      -fderiv ℝ φ (x - y) (EuclideanSpace.single i 1) := by
    have h := (hφ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change HasFDerivAt ψ _ y at h
    rw [h.fderiv]
    simp
  have ht := hw ψ hψ hψc hs
  simp_rw [hd, mul_neg] at ht
  rw [integral_neg] at ht
  have heq := neg_injective ht
  have hind (v k : Plane → ℝ) :
      (∫ y, k y * O.indicator v y) = ∫ y in O, k y * v y := by
    rw [← integral_indicator hO]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by by_cases hy : y ∈ O <;> simp [hy]
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  rw [hind, hind]
  simpa only [ψ, mul_comm] using heq
theorem kK6 {E F : Type*}
    [Qf E] [Qj ℝ E] [CompleteSpace E]
    [Qf F] [Qj ℝ F] [CompleteSpace F]
    {φ : Plane → ℝ} (hφ : Qm φ) (hc : Qn φ)
    {u : Plane → E} (hu : LocallyIntegrable u volume) (B : E →L[ℝ] F) (x : Plane) :
    B ((φ ⋆[lsmul ℝ ℝ, volume] u) x) =
      (φ ⋆[lsmul ℝ ℝ, volume] (B ∘ u)) x := by
  have hi := (hc.convolutionExists_left (lsmul ℝ ℝ) hφ hu x).integrable
  change Integrable (fun t => φ t • u (x - t)) volume at hi
  change B (∫ t, φ t • u (x - t)) = ∫ t, φ t • B (u (x - t))
  rw [← B.integral_comp_comm hi]
  simp only [map_smul]
theorem sMt {E : Type*}
    [Qf E] [Qj ℝ E] [CompleteSpace E]
    {φ : Plane → ℝ} (hφ : Qq ℝ ∞ φ) (hc : Qn φ)
    {u : Plane → E} (hu : LocallyIntegrable u volume) (x e : Plane) :
    fderiv ℝ (φ ⋆[lsmul ℝ ℝ, volume] u) x e =
      ((fun y => fderiv ℝ φ y e) ⋆[lsmul ℝ ℝ, volume] u) x := by
  have hd := hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hφ.of_le (by simp)) hu x
  rw [hd.fderiv]
  have hi := ((hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL Plane)
    (hφ.continuous_fderiv (by simp)) hu x).integrable
  change (∫ t, ((lsmul ℝ ℝ).precompL Plane) (fderiv ℝ φ t) (u (x - t))) e = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl
theorem gmy {m : ℕ} {O : Set Plane} (hO : MeasurableSet O)
    {u p : Plane → Qa ℝ (Fin m)} {i : Fin 2}
    (hw : ∀ b, aaK i (fun y => p y b) (fun y => u y b) O)
    (hu : LocallyIntegrable (O.indicator u) volume)
    (hp : LocallyIntegrable (O.indicator p) volume)
    {φ : Plane → ℝ} (hφ : Qq ℝ ∞ φ) (hc : Qn φ)
    (x : Plane) (hs : tsupport (fun y => φ (x - y)) ⊆ O) :
    fderiv ℝ (φ ⋆[lsmul ℝ ℝ, volume] O.indicator u) x (EuclideanSpace.single i 1) =
      (φ ⋆[lsmul ℝ ℝ, volume] O.indicator p) x := by
  classical
  rw [sMt hφ hc hu]
  ext b
  let B : Qa ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj b
  change B (_) = B (_)
  rw [kK6 ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) hu B,
    kK6 hφ.continuous hc hp B]
  have hid (v : Plane → Qa ℝ (Fin m)) :
      B ∘ O.indicator v = O.indicator (fun y => v y b) := by
    ext y
    by_cases hy : y ∈ O <;> simp [B, hy]
  rw [hid, hid]
  exact sMs hO (hw b) hφ hc x hs
end PoincareMT.q6
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qv M] [Nonempty M] [NoncompactSpace M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qw M] [BorelSpace M] {g : RiemannianMetric 3 M}
theorem aHG.sDu
    (P : aHG g) (D : aO g) (hc : mC g)
    (N₁ : d9 g) (hN₁ : N₁.epsilon ≤ buV)
    (cQ : ¬ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ N : d9 g, N.epsilon = N₁.epsilon → ρ ≤ N.scale) :
    ∃ A₁ B₁ : Set M,
      IsOpen A₁ ∧ IsOpen B₁ ∧ IsConnected A₁ ∧ IsConnected B₁ ∧
      Disjoint A₁ B₁ ∧ A₁ ∪ B₁ = N₁.lKᶜ ∧
      frontier A₁ = N₁.lK ∧ frontier B₁ = N₁.lK ∧
      Qp (closure A₁) ∧ P.center ∈ A₁ ∧
      ¬Bornology.IsBounded (P.euclidean.symm.toHomeomorph '' B₁) ∧
      ((N₁.region (-N₁.epsilon⁻¹) 0 ⊆ A₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ B₁) ∨
        (N₁.region (-N₁.epsilon⁻¹) 0 ⊆ B₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ A₁)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ (N₂ : d9 g) (A₂ B₂ : Set M),
        N₂.epsilon = N₁.epsilon ∧ N₂.scale < δ ∧
        Disjoint N₂.carrier (closure N₁.carrier ∪ closure A₁) ∧
        IsOpen A₂ ∧ IsOpen B₂ ∧ IsConnected A₂ ∧ IsConnected B₂ ∧
        Disjoint A₂ B₂ ∧ A₂ ∪ B₂ = N₂.lKᶜ ∧
        frontier A₂ = N₂.lK ∧ frontier B₂ = N₂.lK ∧
        Qp (closure A₂) ∧ P.center ∈ A₂ ∧
        ¬Bornology.IsBounded (P.euclidean.symm.toHomeomorph '' B₂) ∧
        ((N₂.region (-N₂.epsilon⁻¹) 0 ⊆ A₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ B₂) ∨
          (N₂.region (-N₂.epsilon⁻¹) 0 ⊆ B₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ A₂)) ∧
        Disjoint N₁.carrier N₂.carrier ∧ closure A₁ ⊆ A₂ ∧
        N₁.carrier ⊆ A₂ ∧ Disjoint A₁ N₂.carrier ∧ A₁ ⊆ A₂ := by
  obtain ⟨A₁, B₁, hA₁, hB₁, jgc, jgd, cq4, a8F, eHP, fDo,
      c7t, hp₁, nQF, bHG⟩ := P.g7W hc N₁ hN₁
  refine ⟨A₁, B₁, hA₁, hB₁, jgc, jgd, cq4, a8F, eHP, fDo,
    c7t, hp₁, nQF, bHG, ?_⟩
  intro δ hδ
  obtain ⟨N₂, hε₂, kJb, alQ⟩ :=
    d9.sDv
      D N₁.epsilon cQ ((N₁.djY hc).union c7t) hδ
  have hN₂ : N₂.epsilon ≤ buV := hε₂ ▸ hN₁
  obtain ⟨A₂, B₂, hA₂, hB₂, sDw, glP, cyp, cOr, nQG, fDp,
      d3e, hp₂, nQH, fDq⟩ := P.g7W hc N₂ hN₂
  have jge := disjoint_union_right.mp alQ
  have aHH : Disjoint N₁.carrier N₂.carrier :=
    (jge.1.mono_right subset_closure).symm
  have sDx : Bornology.IsBounded (P.euclidean.symm.toHomeomorph '' A₁) :=
    (c7t.image P.euclidean.symm.toHomeomorph.continuous).isBounded.subset
      (image_mono subset_closure)
  have sDy : Bornology.IsBounded (P.euclidean.symm.toHomeomorph '' A₂) :=
    (d3e.image P.euclidean.symm.toHomeomorph.continuous).isBounded.subset
      (image_mono subset_closure)
  have ake : closure A₁ ⊆ A₂ := by
    have aF5 := Poincare.Topology.sDz
      P.euclidean.symm.toHomeomorph N₁.e9t
      N₂.e9t jgc.isPreconnected hA₁ hB₁ hA₂ hB₂
      jgd.isPreconnected glP.isPreconnected cq4 cyp a8F cOr
      eHP fDo fDp sDx sDy nQF nQH
      (aHH.mono N₁.abQ N₂.abQ)
      ⟨P.center, hp₁, hp₂⟩
    rcases aF5 with yI | ano
    · exact yI
    · have kJc : N₂.center ∈ closure A₂ :=
        frontier_subset_closure (nQG.symm ▸ N₂.aay)
      exact False.elim (Set.disjoint_left.mp jge.2
        (N₂.abQ N₂.aay)
        (subset_closure (ano kJc)))
  obtain ⟨o7, sDA, sDB⟩ :=
    N₁.sDC N₂ hA₁ hB₁ hA₂ hB₂ cq4 cyp
      a8F cOr eHP aHH ake
  exact ⟨N₂, A₂, B₂, hε₂, kJb, alQ, hA₂, hB₂, sDw, glP, cyp,
    cOr, nQG, fDp, d3e, hp₂, nQH, fDq, aHH, ake,
    o7, sDA, sDB⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qg Plane S] [Qh (𝓡 2) ∞ S]
theorem n24
    (g : RiemannianMetric 2 S) (x : S) (c : Qk (Fin 3) ℝ Plane)
    (L : Plane →L[ℝ] Qd (𝓡 2) x) (w : Plane)
    (h1 : (c.coord 1).linear w < 0) (h2 : (c.coord 2).linear w < 0)
    (hne : L w ≠ 0) :
    g.agT x (L w) (L (c 1 - c 0)) +
      g.agT x (L w) (L (c 2 - c 0)) =
      2 * Real.pi - g.agT x (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  have hs := fFT g x c L (-w)
    (by simpa only [map_neg] using neg_pos.mpr h1)
    (by simpa only [map_neg] using neg_pos.mpr h2)
    (by simpa only [map_neg, neg_ne_zero] using hne)
  rw [map_neg, g.cPh, g.cPh] at hs
  linarith
namespace aeO.aqm
variable {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
private theorem n25
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true)) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akN i) (B.cyS i)
      (B.crB i j)) =
      g.agT (B.akN i) (L (B.bOu i v)) (L (c 1 - c 0)) +
      g.agT (B.akN i) (L (B.bOu i v)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.s71 g i v lC, hc0, hc1, hc2]
  simp only [Fintype.sum_bool, add_comm]
private theorem n26
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true)) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akO i) (B.cyT i)
      (B.crC i j)) =
      g.agT (B.akO i) (L (B.bOv i v)) (L (c 1 - c 0)) +
      g.agT (B.akO i) (L (B.bOv i v)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.s72 g i v lC, hc0, hc1, hc2]
  simp only [Fintype.sum_bool, add_comm]
theorem s73
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true))
    (h1 : 0 < (c.coord 1).linear (B.bOu i v))
    (h2 : 0 < (c.coord 2).linear (B.bOu i v)) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akN i) (B.cyS i)
      (B.crB i j)) =
      g.agT (B.akN i) (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.n25 g i v lC c hc0 hc1 hc2]
  symm
  apply fFT g _ c _ _ h1 h2
  intro hzero
  apply B.n27 i
  have hv : B.akN i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jle i true
  let A : Plane → Plane := fun z =>
    (mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm z : Plane →L[ℝ] Plane)
      (B.bOu i v)
  exact (B.kQA i v hv).trans
    ((congrArg A hc0).symm.trans hzero)
theorem s74
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true))
    (h1 : (c.coord 1).linear (B.bOu i v) < 0)
    (h2 : (c.coord 2).linear (B.bOu i v) < 0) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akN i) (B.cyS i)
      (B.crB i j)) =
      2 * Real.pi - g.agT (B.akN i) (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.n25 g i v lC c hc0 hc1 hc2]
  apply n24 g _ c _ _ h1 h2
  intro hzero
  apply B.n27 i
  have hv : B.akN i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jle i true
  let A : Plane → Plane := fun z =>
    (mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm z : Plane →L[ℝ] Plane)
      (B.bOu i v)
  exact (B.kQA i v hv).trans
    ((congrArg A hc0).symm.trans hzero)
theorem s75
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true))
    (h1 : 0 < (c.coord 1).linear (B.bOv i v))
    (h2 : 0 < (c.coord 2).linear (B.bOv i v)) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akO i) (B.cyT i)
      (B.crC i j)) =
      g.agT (B.akO i) (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.n26 g i v lC c hc0 hc1 hc2]
  symm
  apply fFT g _ c _ _ h1 h2
  intro hzero
  apply B.n28 i
  have hv : B.akO i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jlf i true
  let A : Plane → Plane := fun z =>
    (mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm z : Plane →L[ℝ] Plane)
      (B.bOv i v)
  exact (B.kQB i v hv).trans
    ((congrArg A hc0).symm.trans hzero)
theorem s76
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true))
    (h1 : (c.coord 1).linear (B.bOv i v) < 0)
    (h2 : (c.coord 2).linear (B.bOv i v) < 0) :
    let L := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (c 0)
    (∑ j : Bool, g.agT (B.akO i) (B.cyT i)
      (B.crC i j)) =
      2 * Real.pi - g.agT (B.akO i) (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  dsimp only
  rw [B.n26 g i v lC c hc0 hc1 hc2]
  apply n24 g _ c _ _ h1 h2
  intro hzero
  apply B.n28 i
  have hv : B.akO i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jlf i true
  let A : Plane → Plane := fun z =>
    (mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm z : Plane →L[ℝ] Plane)
      (B.bOv i v)
  exact (B.kQB i v hv).trans
    ((congrArg A hc0).symm.trans hzero)
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S]
  [Qg Plane S] [Qh (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n3c (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v) (j : Bool) :
    chartAt Plane v (B.akO j) - chartAt Plane v (B.akN i) ≠ 0 := by
  intro hzero
  have h := B.go6 i v lC j
  rw [hzero, map_zero] at h
  exact cPg (B.coordinates (i, j))
    (afS B.iO) (B.bLd _) (B.cYR _)
    (B.aVt _) (by decide : (1 : Fin 3) ≠ 2) h
theorem n3d (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v) (j : Bool) :
    chartAt Plane v (B.akN j) - chartAt Plane v (B.akO i) ≠ 0 := by
  intro hzero
  have h := B.go7 i v lC j
  rw [hzero, map_zero] at h
  exact cPg (B.coordinates (j, i))
    (afS B.iO) (B.bLd _) (B.cYR _)
    (B.aVt _) (by decide : (2 : Fin 3) ≠ 1) h
private theorem n3e (g : RiemannianMetric 2 S)
    (q : S) (w d e : Qd (𝓡 2) q) {a : ℝ}
    (ha : a < 0) (he : e = a • d) :
    g.agT q w d + g.agT q w e = Real.pi := by
  have he' : e = (-a) • (-d) := by rw [he, smul_neg, neg_smul, neg_neg]
  rw [he', g.cPf q w (-d) (neg_pos.mpr ha),
    g.eJQ]
  ring
variable [T2Space S]
theorem s8f
    (g : RiemannianMetric 2 S) (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v)
    (crD : ¬ LinearIndependent ℝ (![chartAt Plane v (B.akO false) -
      chartAt Plane v (B.akN i), chartAt Plane v (B.akO true) -
      chartAt Plane v (B.akN i)] : Fin 2 → Plane)) :
    (∑ j : Bool, g.agT (B.akN i)
      (B.cyS i) (B.crB i j)) = Real.pi := by
  obtain hi | ⟨a, ha, he⟩ := kQo
    (B.n3c i v lC false)
    (B.n3c i v lC true)
    (fun a ha => B.n2A i v lC ha)
  · exact (crD hi).elim
  have hd : B.crB i true = a • B.crB i false := by
    rw [B.go6 i v lC true,
      B.go6 i v lC false, he, map_smul]
  rw [Fintype.sum_bool, add_comm]
  exact n3e g _ _ _ _ ha hd
theorem s8g
    (g : RiemannianMetric 2 S) (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v)
    (crD : ¬ LinearIndependent ℝ (![chartAt Plane v (B.akN false) -
      chartAt Plane v (B.akO i), chartAt Plane v (B.akN true) -
      chartAt Plane v (B.akO i)] : Fin 2 → Plane)) :
    (∑ j : Bool, g.agT (B.akO i)
      (B.cyT i) (B.crC i j)) = Real.pi := by
  obtain hi | ⟨a, ha, he⟩ := kQo
    (B.n3d i v lC false)
    (B.n3d i v lC true)
    (fun a ha => B.n2B i v lC ha)
  · exact (crD hi).elim
  have hd : B.crC i true = a • B.crC i false := by
    rw [B.go7 i v lC true,
      B.go7 i v lC false, he, map_smul]
  rw [Fintype.sum_bool, add_comm]
  exact n3e g _ _ _ _ ha hd
theorem s8h
    (g : RiemannianMetric 2 S) (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v)
    (crD : ¬ LinearIndependent ℝ (![chartAt Plane v (B.akO false) -
      chartAt Plane v (B.akN i), chartAt Plane v (B.akO true) -
      chartAt Plane v (B.akN i)] : Fin 2 → Plane))
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akN i)) = Real.pi := by
  have h := B.kQC g i lines
  rw [B.s8f g i v lC crD] at h
  linarith
theorem s8i
    (g : RiemannianMetric 2 S) (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v)
    (crD : ¬ LinearIndependent ℝ (![chartAt Plane v (B.akN false) -
      chartAt Plane v (B.akO i), chartAt Plane v (B.akN true) -
      chartAt Plane v (B.akO i)] : Fin 2 → Plane))
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akO i)) = Real.pi := by
  have h := B.kQD g i lines
  rw [B.s8g g i v lC crD] at h
  linarith
end PoincareMT.Topology.Surface.aeO.aqm
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem gpt
    (c : Qk (Fin 3) ℝ Plane) (k : Fin 3) (hk : k ≠ 0) (z : Plane) :
    (c.coord k).linear (z - c 0) = c.coord k z := by
  change (c.coord k).linear (z -ᵥ c 0) = _
  rw [(c.coord k).linearMap_vsub, vsub_eq_sub]
  simp only [AffineBasis.coord_apply, if_neg hk, sub_zero]
private theorem n4M
    (c : Qk (Fin 3) ℝ Plane) {E : Set Plane}
    (hE : E =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    ∀ᶠ z in 𝓝 (c 0), z ∈ E →
      z - c 0 ∈ {u | (c.coord 1).linear u ≤ 0 ∨ (c.coord 2).linear u ≤ 0} := by
  filter_upwards [hE] with z hz hmem
  have hm : c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0 := Eq.mp hz hmem
  simpa only [mem_ofPred_eq, gpt c 1 (by decide),
    gpt c 2 (by decide)] using hm
private theorem n4N
    (c : Qk (Fin 3) ℝ Plane) {E : Set Plane}
    (hE : E =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    ∀ᶠ z in 𝓝 (c 0), z ∈ E →
      z - c 0 ∈ {u | 0 ≤ (c.coord 1).linear u ∧ 0 ≤ (c.coord 2).linear u} := by
  filter_upwards [hE] with z hz hmem
  have hm : 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z := Eq.mp hz hmem
  simpa only [mem_ofPred_eq, gpt c 1 (by decide),
    gpt c 2 (by decide)] using hm
private theorem n4O (c : Qk (Fin 3) ℝ Plane) :
    IsClosed {u | (c.coord 1).linear u ≤ 0 ∨ (c.coord 2).linear u ≤ 0} :=
  (isClosed_le (c.coord 1).linear.continuous_of_finiteDimensional continuous_const).union
    (isClosed_le (c.coord 2).linear.continuous_of_finiteDimensional continuous_const)
private theorem n4P (c : Qk (Fin 3) ℝ Plane) :
    IsClosed {u | 0 ≤ (c.coord 1).linear u ∧ 0 ≤ (c.coord 2).linear u} :=
  (isClosed_le continuous_const (c.coord 1).linear.continuous_of_finiteDimensional).inter
    (isClosed_le continuous_const (c.coord 2).linear.continuous_of_finiteDimensional)
private theorem n4Q (c : Qk (Fin 3) ℝ Plane)
    (r : ℝ) (hr : 0 < r) (u : Plane)
    (hu : u ∈ {u | (c.coord 1).linear u ≤ 0 ∨ (c.coord 2).linear u ≤ 0}) :
    r • u ∈ {u | (c.coord 1).linear u ≤ 0 ∨ (c.coord 2).linear u ≤ 0} := by
  simp only [mem_ofPred_eq, map_smul, smul_eq_mul] at hu ⊢
  exact hu.imp (mul_nonpos_of_nonneg_of_nonpos hr.le) (mul_nonpos_of_nonneg_of_nonpos hr.le)
private theorem n4R (c : Qk (Fin 3) ℝ Plane)
    (r : ℝ) (hr : 0 < r) (u : Plane)
    (hu : u ∈ {u | 0 ≤ (c.coord 1).linear u ∧ 0 ≤ (c.coord 2).linear u}) :
    r • u ∈ {u | 0 ≤ (c.coord 1).linear u ∧ 0 ≤ (c.coord 2).linear u} := by
  simp only [mem_ofPred_eq, map_smul, smul_eq_mul] at hu ⊢
  exact ⟨mul_nonneg hr.le hu.1, mul_nonneg hr.le hu.2⟩
theorem tba
    (b : Qk (Fin 3) ℝ Plane) (G : Plane → Plane)
    (L : Plane →L[ℝ] Plane) (i : Fin 3) (hG : Qu G L (b i))
    {A : Set Plane} (hA : IsClosed A)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ v ∈ A, r • v ∈ A)
    (iJ : ∀ᶠ z in 𝓝 (G (b i)),
      z ∈ G '' convexHull ℝ (range b) → z - G (b i) ∈ A)
    {q : Plane} (hq : q ∈ convexHull ℝ (range b)) : L (q - b i) ∈ A := by
  let γ : ℝ → Plane := fun t => G (AffineMap.lineMap (b i) q t)
  have hd : HasDerivAt (fun t : ℝ => AffineMap.lineMap (b i) q t) (q - b i) 0 := by
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, one_smul, id_eq]
      using ((hasDerivAt_id (0 : ℝ)).smul_const (q - b i)).add_const (b i)
  have hγ : HasDerivAt γ (L (q - b i)) 0 :=
    hG.comp_hasDerivAt_of_eq 0 hd (by simp)
  apply tbb hA hsmul hγ
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (G (b i))) := by
    simpa only [γ, AffineMap.lineMap_apply_zero] using
      hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually iJ, self_mem_nhdsWithin,
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 from
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with t ht hpos hone
  have hmem : γ t ∈ G '' convexHull ℝ (range b) :=
    mem_image_of_mem G ((convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) hq ⟨hpos.le, hone.le⟩)
  simpa only [γ, AffineMap.lineMap_apply_zero] using ht hmem
theorem n4S
    (b : Qk (Fin 3) ℝ Plane) (G : Plane → Plane)
    (L : Plane →L[ℝ] Plane) (i j k : Fin 3) (hG : Qu G L (b i))
    {A : Set Plane} (hA : IsClosed A)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ v ∈ A, r • v ∈ A)
    (iJ : ∀ᶠ z in 𝓝 (G (b i)),
      z ∈ G '' convexHull ℝ (range b) → z - G (b i) ∈ A)
    {s : ℝ} (hs : 0 ≤ s) : L (b j - b i) + s • L (b k - b i) ∈ A := by
  have hp : 0 < 1 + s := by linarith
  let q := AffineMap.lineMap (b j) (b k) (s / (1 + s))
  have hq : q ∈ convexHull ℝ (range b) :=
    (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self j))
      (subset_convexHull ℝ _ (mem_range_self k))
      ⟨div_nonneg hs hp.le, (div_le_one hp).mpr (by linarith)⟩
  have h := hsmul (1 + s) hp _
    (tba b G L i hG hA hsmul iJ hq)
  have he : (1 + s) • (q - b i) = (b j - b i) + s • (b k - b i) := by
    dsimp [q]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, smul_add,
      smul_smul, mul_div_cancel₀ _ hp.ne']
    module
  rw [← map_smul, he, map_add, map_smul] at h
  exact h
variable {S : Type*} [Qb S]
  [Qg Plane S] [Qh (𝓡 2) ∞ S]
theorem n4T
    (F : Qe Plane S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (v : S) (z : Plane) (hz : z ∈ F.source)
    (hv : F z ∈ (chartAt Plane v).source) :
    Qu (fun y => chartAt Plane v (F y))
      ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v) (F z)).comp
        (mfderiv (𝓡 2) (𝓡 2) F z)) z := by
  have hf := (hF.contMDiffAt (F.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := ((mdifferentiable_chart (I := 𝓡 2) v).1 _ hv).mdifferentiableAt
    ((chartAt Plane v).open_source.mem_nhds hv)
  have hG := (hc.comp z hf).differentiableAt.hasFDerivAt
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hc hf] at hG
  exact hG
namespace aeO.aqm
variable {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n4U
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    {A : Set Plane} (hA : IsClosed A)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ u ∈ A, r • u ∈ A)
    (iJ : ∀ᶠ z in 𝓝 (chartAt Plane v (B.akN i)),
      (chartAt Plane v).symm z ∈ ⋃ s, (B.face s).carrier →
        z - chartAt Plane v (B.akN i) ∈ A)
    (j : Bool) {s : ℝ} (hs : 0 ≤ s) :
    -B.bOu i v +
      s • (chartAt Plane v (B.akO j) -
        chartAt Plane v (B.akN i)) ∈ A := by
  let F := B.coordinates (i, j)
  let C := chartAt Plane v
  let b := afS B.iO
  let G : Plane → Plane := fun z => C (F z)
  let L : Plane →L[ℝ] Plane := (mfderiv (𝓡 2) (𝓡 2) C (F (b 1))).comp
    (mfderiv (𝓡 2) (𝓡 2) F (b 1))
  have hb : b 1 ∈ F.source :=
    B.aVt _ (subset_convexHull ℝ _ (mem_range_self 1))
  have htarget {z : Plane} (hz : z ∈ convexHull ℝ (range b)) : F z ∈ C.source := by
    simpa only [lC, C] using
      B.eoP (i, j) (F.map_source (B.aVt _ hz))
  have htip : F (b 1) = B.akN i := B.dNK i j
  have hc : B.akN i ∈ C.source := htip ▸ htarget
    (subset_convexHull ℝ _ (mem_range_self 1))
  have hG : Qu G L (b 1) := n4T F
    (B.bLd _) v (b 1) hb (htarget (subset_convexHull ℝ _ (mem_range_self 1)))
  have bpW : ∀ᶠ z in 𝓝 (G (b 1)),
      z ∈ G '' convexHull ℝ (range b) → z - G (b 1) ∈ A := by
    change ∀ᶠ z in 𝓝 (C (F (b 1))),
      z ∈ G '' convexHull ℝ (range b) → z - C (F (b 1)) ∈ A
    rw [htip]
    filter_upwards [iJ] with z hz hzmem
    apply hz
    obtain ⟨q, hq, rfl⟩ := hzmem
    change C.symm (C (F q)) ∈ ⋃ s, (B.face s).carrier
    rw [C.left_inv (htarget hq)]
    apply mem_iUnion.mpr
    refine ⟨(i, j), ?_⟩
    rw [B.aCZ]
    exact mem_image_of_mem F hq
  have h := n4S b G L 1 0 2
    hG hA hsmul bpW hs
  let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
  have hpoint := congrArg D htip
  have hL0 : L (b 0 - b 1) = -B.bOu i v := by
    change D (F (b 1)) ((mfderiv (𝓡 2) (𝓡 2) F (b 1)) (b 0 - b 1)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint, B.jk8]
    simp only [bOu, cyS, map_neg, neg_neg, C, D]
    rfl
  have hL2 : L (b 2 - b 1) = C (B.akO j) - C (B.akN i) := by
    change D (F (b 1)) ((mfderiv (𝓡 2) (𝓡 2) F (b 1)) (b 2 - b 1)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint]
    change (mfderiv (𝓡 2) (𝓡 2) C (B.akN i)) (B.crB i j) = _
    rw [B.go6 i v lC j]
    have he := congrArg (fun M : Plane →L[ℝ] Plane =>
      M (C (B.akO j) - C (B.akN i)))
      ((mdifferentiable_chart (I := 𝓡 2) v).comp_symm_deriv (C.map_source hc))
    change D (C.symm (C (B.akN i)))
      ((mfderiv (𝓡 2) (𝓡 2) C.symm (C (B.akN i)))
        (C (B.akO j) - C (B.akN i))) = _ at he
    rw [congrArg D (C.left_inv hc)] at he
    exact he
  rw [hL0, hL2] at h
  exact h
theorem n4V
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    {A : Set Plane} (hA : IsClosed A)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ u ∈ A, r • u ∈ A)
    (iJ : ∀ᶠ z in 𝓝 (chartAt Plane v (B.akO i)),
      (chartAt Plane v).symm z ∈ ⋃ s, (B.face s).carrier →
        z - chartAt Plane v (B.akO i) ∈ A)
    (j : Bool) {s : ℝ} (hs : 0 ≤ s) :
    -B.bOv i v +
      s • (chartAt Plane v (B.akN j) -
        chartAt Plane v (B.akO i)) ∈ A := by
  let F := B.coordinates (j, i)
  let C := chartAt Plane v
  let b := afS B.iO
  let G : Plane → Plane := fun z => C (F z)
  let L : Plane →L[ℝ] Plane := (mfderiv (𝓡 2) (𝓡 2) C (F (b 2))).comp
    (mfderiv (𝓡 2) (𝓡 2) F (b 2))
  have hb : b 2 ∈ F.source :=
    B.aVt _ (subset_convexHull ℝ _ (mem_range_self 2))
  have htarget {z : Plane} (hz : z ∈ convexHull ℝ (range b)) : F z ∈ C.source := by
    simpa only [lC, C] using
      B.eoP (j, i) (F.map_source (B.aVt _ hz))
  have htip : F (b 2) = B.akO i := B.dNL i j
  have hc : B.akO i ∈ C.source := htip ▸ htarget
    (subset_convexHull ℝ _ (mem_range_self 2))
  have hG : Qu G L (b 2) := n4T F
    (B.bLd _) v (b 2) hb (htarget (subset_convexHull ℝ _ (mem_range_self 2)))
  have bpW : ∀ᶠ z in 𝓝 (G (b 2)),
      z ∈ G '' convexHull ℝ (range b) → z - G (b 2) ∈ A := by
    change ∀ᶠ z in 𝓝 (C (F (b 2))),
      z ∈ G '' convexHull ℝ (range b) → z - C (F (b 2)) ∈ A
    rw [htip]
    filter_upwards [iJ] with z hz hzmem
    apply hz
    obtain ⟨q, hq, rfl⟩ := hzmem
    change C.symm (C (F q)) ∈ ⋃ s, (B.face s).carrier
    rw [C.left_inv (htarget hq)]
    apply mem_iUnion.mpr
    refine ⟨(j, i), ?_⟩
    rw [B.aCZ]
    exact mem_image_of_mem F hq
  have h := n4S b G L 2 0 1
    hG hA hsmul bpW hs
  let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
  have hpoint := congrArg D htip
  have hL0 : L (b 0 - b 2) = -B.bOv i v := by
    change D (F (b 2)) ((mfderiv (𝓡 2) (𝓡 2) F (b 2)) (b 0 - b 2)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint, B.jk9]
    simp only [bOv, cyT, map_neg, neg_neg, C, D]
    rfl
  have hL1 : L (b 1 - b 2) = C (B.akN j) - C (B.akO i) := by
    change D (F (b 2)) ((mfderiv (𝓡 2) (𝓡 2) F (b 2)) (b 1 - b 2)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint]
    change (mfderiv (𝓡 2) (𝓡 2) C (B.akO i)) (B.crC i j) = _
    rw [B.go7 i v lC j]
    have he := congrArg (fun M : Plane →L[ℝ] Plane =>
      M (C (B.akN j) - C (B.akO i)))
      ((mdifferentiable_chart (I := 𝓡 2) v).comp_symm_deriv (C.map_source hc))
    change D (C.symm (C (B.akO i)))
      ((mfderiv (𝓡 2) (𝓡 2) C.symm (C (B.akO i)))
        (C (B.akN j) - C (B.akO i))) = _ at he
    rw [congrArg D (C.left_inv hc)] at he
    exact he
  rw [hL0, hL1] at h
  exact h
theorem tbd
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : Qk (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    0 ≤ (c.coord 1).linear (B.bOu i v) ∧
      0 ≤ (c.coord 2).linear (B.bOu i v) := by
  have iJ := n4M c hcap
  rw [hc0] at iJ
  have ht (j : Bool) (s : ℝ) (hs : 0 ≤ s) :=
    B.n4U i v lC
      (n4O c) (n4Q c) iJ j hs
  have he (a b : Fin 3) (ha : a ≠ 0) :
      (c.coord a).linear (c b - c 0) = if a = b then 1 else 0 := by
    rw [gpt c a ha, AffineBasis.coord_apply]
  have h := n4W (c.coord 1).linear (c.coord 2).linear
    (-B.bOu i v) (c 1 - c 0) (c 2 - c 0)
    (by simpa using he 1 1 (by decide)) (by simpa using he 2 1 (by decide))
    (by simpa using he 1 2 (by decide)) (by simpa using he 2 2 (by decide))
    (by simpa only [hc0, hc1, mem_ofPred_eq] using ht false)
    (by simpa only [hc0, hc2, mem_ofPred_eq] using ht true)
  simpa only [map_neg, neg_nonpos] using h
theorem tbe
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : Qk (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    0 ≤ (c.coord 1).linear (B.bOv i v) ∧
      0 ≤ (c.coord 2).linear (B.bOv i v) := by
  have iJ := n4M c hcap
  rw [hc0] at iJ
  have ht (j : Bool) (s : ℝ) (hs : 0 ≤ s) :=
    B.n4V i v lC
      (n4O c) (n4Q c) iJ j hs
  have he (a b : Fin 3) (ha : a ≠ 0) :
      (c.coord a).linear (c b - c 0) = if a = b then 1 else 0 := by
    rw [gpt c a ha, AffineBasis.coord_apply]
  have h := n4W (c.coord 1).linear (c.coord 2).linear
    (-B.bOv i v) (c 1 - c 0) (c 2 - c 0)
    (by simpa using he 1 1 (by decide)) (by simpa using he 2 1 (by decide))
    (by simpa using he 1 2 (by decide)) (by simpa using he 2 2 (by decide))
    (by simpa only [hc0, hc1, mem_ofPred_eq] using ht false)
    (by simpa only [hc0, hc2, mem_ofPred_eq] using ht true)
  simpa only [map_neg, neg_nonpos] using h
theorem tbf
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : Qk (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (c.coord 1).linear (B.bOu i v) ≤ 0 ∧
      (c.coord 2).linear (B.bOu i v) ≤ 0 := by
  have iJ := n4N c hcap
  rw [hc0] at iJ
  have h := B.n4U i v lC
    (n4P c) (n4R c) iJ false (le_rfl : (0 : ℝ) ≤ 0)
  simpa only [zero_smul, add_zero, mem_ofPred_eq, map_neg, neg_nonneg] using h
theorem tbg
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : Qk (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hcap : (chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (c.coord 1).linear (B.bOv i v) ≤ 0 ∧
      (c.coord 2).linear (B.bOv i v) ≤ 0 := by
  have iJ := n4N c hcap
  rw [hc0] at iJ
  have h := B.n4V i v lC
    (n4P c) (n4R c) iJ false (le_rfl : (0 : ℝ) ≤ 0)
  simpa only [zero_smul, add_zero, mem_ofPred_eq, map_neg, neg_nonneg] using h
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRz (M : vE)
    (first second : List (Plane →ᵃ[ℝ] ℝ)) :
    M.ac7 (first ++ second) = (M.ac7 first).ac7 second := by
  induction first generalizing M with
  | nil => rfl
  | cons f fs ih => exact ih (M.aQn f)
theorem n5U
    (M : vE) (P : Finset M.Vertex → Prop)
    (u : M.Triangle) (v : M.Vertex) (hv : v ∈ u.1)
    (hq : M.position v ∈ (M.amV P).tobzA.support) :
    ∃ t : (M.amV P).Triangle, v ∈ t.1 := by
  rw [vE.toPlaneComplex_support] at hq
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
  let t : M.Triangle := ⟨s, ((M.bOy P).mp hs).1⟩
  refine ⟨⟨s, hs⟩, gpA M t u hv ?_⟩
  rw [aJD]
  exact hqs
theorem tcO
    (M : vE) (P : Finset M.Vertex → Prop) {q : Plane}
    (hq : q ∈ interior M.tobzA.support) :
    (M.amV (fun t => ¬P t)).tobzA.support =ᶠ[𝓝 q]
      (interior (M.amV P).tobzA.support)ᶜ := by
  let N := M.amV P
  let C := M.amV (fun t => ¬P t)
  have hsub : interior M.tobzA.support ∩ N.tobzA.supportᶜ ⊆
      C.tobzA.support := by
    rintro z ⟨hz, hzN⟩
    have hzM := interior_subset hz
    rw [vE.toPlaneComplex_support] at hzM ⊢
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzM
    refine mem_iUnion₂.mpr ⟨t,
      (M.bOy _).mpr ⟨ht, ?_⟩, hzt⟩
    intro htP
    apply hzN
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t, (M.bOy P).mpr ⟨ht, htP⟩, hzt⟩
  filter_upwards [isOpen_interior.mem_nhds hq] with z hz
  apply propext
  constructor
  · intro hzC hzN
    rw [vE.toPlaneComplex_support] at hzC
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzC
    obtain ⟨htM, htP⟩ := (M.bOy (fun t => ¬P t)).mp ht
    apply htP (jl6 M P hzN ⟨t, htM⟩ ?_)
    rw [aJD]
    exact hzt
  · intro hzN
    have bxJ : z ∈ closure N.tobzA.supportᶜ := by
      rw [closure_compl]
      exact hzN
    exact closure_minimal hsub C.tobzA.fbC.isClosed
      (isOpen_interior.inter_closure ⟨hz, bxJ⟩)
theorem kRn (c : Qk (Fin 3) ℝ Plane) :
    closure (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) =
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  have hc : Convex ℝ {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} :=
    ((convex_Ici (0 : ℝ)).affine_preimage (c.coord 1)).inter
      ((convex_Ici (0 : ℝ)).affine_preimage (c.coord 2))
  have hs : IsClosed {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} :=
    (isClosed_le continuous_const (continuous_barycentric_coord c 1)).inter
      (isClosed_le continuous_const (continuous_barycentric_coord c 2))
  have ht : convexHull ℝ (range c) ⊆ {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
    intro z hz
    rw [c.convexHull_eq_nonneg_coord] at hz
    exact ⟨hz 1, hz 2⟩
  have hn : (interior (convexHull ℝ (range c))).Nonempty :=
    (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
      (by simpa only [affineSpan_convexHull] using c.tot)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior (hn.mono (interior_mono ht)),
    hs.closure_eq]
theorem tcP
    (M : vE) (P : Finset M.Vertex → Prop) (c : Qk (Fin 3) ℝ Plane)
    (hq : c 0 ∈ interior M.tobzA.support)
    (hlocal : (M.amV P).tobzA.support =ᶠ[𝓝 (c 0)]
      (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ) :
    (M.amV (fun t => ¬P t)).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  have hcomp := tcO M P hq
  have hint := dNF hlocal
  filter_upwards [hcomp, hint] with z hz hi
  change (z ∈ (M.amV (fun t => ¬P t)).tobzA.support) =
    (z ∈ {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
  change (z ∈ (M.amV (fun t => ¬P t)).tobzA.support) =
    ¬(z ∈ interior (M.amV P).tobzA.support) at hz
  change (z ∈ interior (M.amV P).tobzA.support) =
    (z ∈ interior (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ) at hi
  rw [hz, hi]
  simp only [interior_compl, mem_compl_iff, not_not, kRn]
theorem tcQ
    (M : vE) (P : Finset M.Vertex → Prop) (f : Plane →ᵃ[ℝ] ℝ)
    (t : M.Triangle) (s : (M.b9w f t).Triangle) :
    (M.b9w f t).azs s.1 ⊆
      (M.amV P).tobzA.support ↔ P t.1 := by
  have hsub : (M.b9w f t).azs s.1 ⊆
      M.azs t.1 := by
    intro z hz
    have hz' : z ∈ (M.b9w f t).tobzA.support := by
      rw [vE.toPlaneComplex_support]
      exact mem_iUnion₂.mpr ⟨s.1, s.2, hz⟩
    rw [M.n5V f t] at hz'
    exact hz'
  constructor
  · intro hs
    have hne := (M.b9w f t).n5W s
    obtain ⟨z, hz⟩ := hne
    apply jl6 M P (interior_mono hs hz) t
    simpa only [vE.azs, aJD] using
      hsub (interior_subset hz)
  · intro ht z hz
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t.1, (M.bOy P).mpr ⟨t.2, ht⟩, hsub hz⟩
theorem n5X
    (M : vE) (P : Finset M.Vertex → Prop) (f : Plane →ᵃ[ℝ] ℝ)
    (t : M.Triangle) (s : (M.b9w f t).Triangle) :
    (M.aQn f).azs
      (gpH M f ⟨t, s⟩).1 ⊆
        (M.amV P).tobzA.support ↔ P t.1 := by
  have hc : (M.aQn f).azs
      (gpH M f ⟨t, s⟩).1 =
        (M.b9w f t).azs s.1 := by
    simp only [vE.azs, ← aJD,
      jl9]
  rw [hc]
  exact tcQ M P f t s
theorem tcR
    (M : vE) (P : Finset M.Vertex → Prop) (f : Plane →ᵃ[ℝ] ℝ) :
    ((M.aQn f).amV
      (fun s => (M.aQn f).azs s ⊆
        (M.amV P).tobzA.support)).tobzA.support =
      (M.amV P).tobzA.support := by
  apply subset_antisymm
  · intro z hz
    rw [vE.toPlaneComplex_support] at hz
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz
    exact (((M.aQn f).bOy _).mp hs).2 hzs
  · intro z hz
    rw [vE.toPlaneComplex_support] at hz
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    obtain ⟨htM, htP⟩ := (M.bOy P).mp ht
    let T : M.Triangle := ⟨t, htM⟩
    have hzl : z ∈ (M.b9w f T).tobzA.support := by
      rw [M.n5V]
      exact hzt
    rw [← dNN] at hzl
    obtain ⟨s, hzs⟩ := mem_iUnion.mp hzl
    let u := gpH M f ⟨T, s⟩
    rw [vE.toPlaneComplex_support]
    refine mem_iUnion₂.mpr ⟨u.1,
      ((M.aQn f).bOy _).mpr
        ⟨u.2, (n5X M P f T s).mpr htP⟩, ?_⟩
    change z ∈ (M.aQn f).azs u.1
    simpa only [u, vE.azs, ← aJD,
      jl9] using hzs
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
theorem tcS
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (f : Plane →ᵃ[ℝ] ℝ) (x : S) :
    afF g F ((M.aQn f).amV
      (fun s => (M.aQn f).azs s ⊆
        (M.amV P).tobzA.support)) x =
      ∑ t : M.Triangle, if P t.1 then
        afF g F (M.b9w f t) x else 0 := by
  rw [fbB,
    ← (gpH M f).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  simp only [n5X M P f]
  by_cases ht : P t.1
  · simp only [ht, if_true]
    unfold afF
    apply Finset.sum_congr rfl
    intro s _
    exact d4v g F _ _
      (jl9 M f t s) x
  · simp only [ht, if_false, Finset.sum_const_zero]
theorem tcT
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (f : Plane →ᵃ[ℝ] ℝ)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (u : M.Triangle) (v : M.Vertex) (hv : v ∈ u.1) :
    afF g F ((M.aQn f).amV
      (fun s => (M.aQn f).azs s ⊆
        (M.amV P).tobzA.support)) (F (M.position v)) =
      afF g F (M.amV P) (F (M.position v)) := by
  have dNP : M.position v ∈ F.source := by
    apply hM
    apply aMZ M u
    rw [aJD]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [tcS,
    fbB]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs
  · rw [n5Y g F M f t hF hFi
      ((aMZ M t).trans hM), add_eq_left]
    apply Finset.sum_eq_zero
    intro q hq
    have hqu := List.mem_toFinset.mp hq
    have aWh : q ∈ F.source := hM (aMZ M t
      (((finite_range _).isClosed_convexHull ℝ).frontier_subset
        (eJX M f t hqu).1))
    rw [if_neg]
    intro heq
    exact kRk M f t hqu u v hv
      (F.injOn aWh dNP heq)
  · rfl
theorem tcU
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    ∃ Q : Finset (M.ac7 lines).Vertex → Prop,
      ((M.ac7 lines).amV Q).tobzA.support =
        (M.amV P).tobzA.support ∧
      ∀ (u : M.Triangle) (v : M.Vertex), v ∈ u.1 →
        afF g F ((M.ac7 lines).amV Q)
          (F (M.position v)) =
            afF g F (M.amV P) (F (M.position v)) := by
  induction lines generalizing M with
  | nil => exact ⟨P, rfl, fun _ _ _ => rfl⟩
  | cons f fs ih =>
    let Q := fun s => (M.aQn f).azs s ⊆
      (M.amV P).tobzA.support
    obtain ⟨R, hRs, hRv⟩ := ih (M.aQn f) Q
      (by simpa only [M.eoR f] using hM)
    refine ⟨R, hRs.trans (tcR M P f), ?_⟩
    intro u v hv
    obtain ⟨t, ht⟩ := kRi M f u v hv
    exact (hRv t (M.bmc f v) ht).trans
      (tcT g F M P f hF hFi hM u v hv)
theorem n5Z
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (M.amV P).tobzA.support ⊆ F.source)
    (u : (M.amV P).Triangle) (v : (M.amV P).Vertex)
    (hv : v ∈ u.1) :
    ∃ Q : Finset (M.ac7 lines).Vertex → Prop,
      ((M.ac7 lines).amV Q).tobzA.support =
        (M.amV P).tobzA.support ∧
      afF g F ((M.amV P).ac7 lines)
        (F (M.position v)) =
          afF g F ((M.ac7 lines).amV Q)
            (F (M.position v)) := by
  let q := M.position v
  have hq : q ∈ F.source := by
    apply hsource
    apply aMZ (M.amV P) u
    rw [aJD]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  let G := fbD g F hF hFi q hq
  obtain ⟨Q, hQs, hQv⟩ := tcU
    G (OpenPartialHomeomorph.refl Plane) M P lines contMDiffOn_id contMDiffOn_id (by simp)
  refine ⟨Q, hQs, ?_⟩
  have adD : ((M.amV P).ac7 lines).tobzA.support ⊆
      F.source := by
    simpa only [vE.bxH] using hsource
  have haux : ((M.ac7 lines).amV Q).tobzA.support ⊆
      F.source := hQs ▸ hsource
  rw [gpI g F hF hFi q hq _ adD,
    gpI g F hF hFi q hq _ haux]
  have hpres := jl1
    G (OpenPartialHomeomorph.refl Plane) (M.amV P) lines
    contMDiffOn_id contMDiffOn_id (by simp) u v hv
  exact hpres.trans (hQv (gpG M P u).1 v hv).symm
theorem tcV
    {C : Set Plane} (hC : Convex ℝ C) {q : Plane} (hq : q ∈ C)
    (l : Plane →ᵃ[ℝ] ℝ) (hlq : l q = 0)
    (hlocal : ∀ᶠ z in 𝓝 q, z ∈ C → 0 ≤ l z) : C ⊆ {z | 0 ≤ l z} := by
  intro z hz
  let path : ℝ → Plane := AffineMap.lineMap q z
  have hp : Qm path := by
    simp only [path]
    fun_prop
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), path r ∈ C → 0 ≤ l (path r) := by
    have hpt : Tendsto path (𝓝 (0 : ℝ)) (𝓝 q) := by
      simpa only [path, AffineMap.lineMap_apply_zero] using
        hp.continuousAt.tendsto (x := (0 : ℝ))
    exact hpt.eventually hlocal
  have hlt : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds (by norm_num)
  have iJ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < 1 ∧ (path r ∈ C → 0 ≤ l (path r)) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      hlt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hr1 hr0
    exact ⟨hr0, hr1, hr⟩
  obtain ⟨r, hr0, hr1, hr⟩ := iJ.exists
  have hpr : path r ∈ C := by
    simp only [path, AffineMap.lineMap_apply_module]
    exact hC hq hz (sub_nonneg.mpr hr1.le) hr0.le (by ring)
  have hnonneg := hr hpr
  simp only [path, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    hlq, mul_zero, zero_add] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg hr0
theorem kRA
    (M : vE) (c : Qk (Fin 3) ℝ Plane)
    (hq : c 0 ∈ M.tobzA.support)
    (hlocal : ∀ᶠ z in 𝓝 (c 0), z ∈ M.tobzA.support →
      0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z) :
    ∃ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 ∧ M.position v = c 0 := by
  rw [vE.toPlaneComplex_support] at hq
  obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hq
  let T : M.Triangle := ⟨t, ht⟩
  have hsub : M.azs t ⊆ M.tobzA.support := by
    intro z hz
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t, ht, hz⟩
  have kH (i : Fin 3) (hi : i = 1 ∨ i = 2) :
      M.azs t ⊆ {z | 0 ≤ c.coord i z} := by
    apply tcV (convex_convexHull ℝ _) hqt (c.coord i)
    · rcases hi with rfl | rfl <;> norm_num [AffineBasis.coord_apply, Fin.ext_iff]
    · filter_upwards [hlocal] with z hz hzt
      rcases hi with rfl | rfl
      · exact (hz (hsub hzt)).1
      · exact (hz (hsub hzt)).2
  let l : Plane →ᵃ[ℝ] ℝ := c.coord 1 + c.coord 2
  let points : Finset Plane := t.image M.position
  have hn : ∀ z ∈ points, 0 ≤ l z := by
    intro z hz
    have hzt : z ∈ M.azs t := by
      apply subset_convexHull ℝ _
      simpa only [points, Finset.mem_image, mem_image, Finset.mem_coe] using hz
    exact add_nonneg (kH 1 (Or.inl rfl) hzt) (kH 2 (Or.inr rfl) hzt)
  have aij : c 0 ∈ convexHull ℝ (points.filter (fun z => l z = 0) : Set Plane) := by
    rw [← fbE points l hn]
    refine ⟨?_, ?_⟩
    · simpa only [points, Finset.coe_image] using hqt
    · norm_num [l, AffineBasis.coord_apply, Fin.ext_iff]
  have hne : (points.filter fun z => l z = 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at aij
    simp at aij
  obtain ⟨z, hz⟩ := hne
  obtain ⟨tcW, hzero⟩ := Finset.mem_filter.mp hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp tcW
  have hvt : M.position v ∈ M.azs t := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hv1 : 0 ≤ c.coord 1 (M.position v) := kH 1 (Or.inl rfl) hvt
  have hv2 : 0 ≤ c.coord 2 (M.position v) := kH 2 (Or.inr rfl) hvt
  change c.coord 1 (M.position v) + c.coord 2 (M.position v) = 0 at hzero
  have h1 : c.coord 1 (M.position v) = 0 := by linarith
  have h2 : c.coord 2 (M.position v) = 0 := by linarith
  refine ⟨T, v, hv, c.ext_elem fun i => ?_⟩
  have hs := c.sum_coord_apply_eq_one (M.position v)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change c.coord 0 (M.position v) + (c.coord 1 (M.position v) + c.coord 2 (M.position v)) = 1 at hs
  fin_cases i
  · change c.coord 0 (M.position v) = c.coord 0 (c 0)
    norm_num [AffineBasis.coord_apply]
    linarith
  · change c.coord 1 (M.position v) = c.coord 1 (c 0)
    simpa only [AffineBasis.coord_apply, show (1 : Fin 3) ≠ 0 by decide, if_false] using h1
  · change c.coord 2 (M.position v) = c.coord 2 (c 0)
    simpa only [AffineBasis.coord_apply, show (2 : Fin 3) ≠ 0 by decide, if_false] using h2
theorem n3k
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b c : Qk (Fin 3) ℝ Plane)
    (first second : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 first).Vertex → Prop)
    (h1 : ((vE.single b b.ind).ac7 (first ++ second)).aFJ (c.coord 1))
    (h2 : ((vE.single b b.ind).ac7 (first ++ second)).aFJ (c.coord 2))
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 first).amV P).tobzA.support ⊆
      F.source)
    (hq : c 0 ∈ (((vE.single b b.ind).ac7 first).amV P).tobzA.support)
    (aEo : c 0 ∈ interior (convexHull ℝ (range b)))
    (hlocal : (((vE.single b b.ind).ac7 first).amV P).tobzA.support
      =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    afF g F
      ((((vE.single b b.ind).ac7 first).amV P).ac7 second)
      (F (c 0)) = g.agT (F (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 2 - c 0)) := by
  obtain ⟨u, v, hv, hpos⟩ := kRA
    (((vE.single b b.ind).ac7 first).amV P) c hq
    (hlocal.mono fun z hz h => hz.mp h)
  have hex := n5Z g F
    ((vE.single b b.ind).ac7 first) P second hF hFi hsource u v hv
  rw [← kRz] at hex
  obtain ⟨Q, hQs, hQv⟩ := hex
  change ((vE.single b b.ind).ac7 first).position v = c 0 at hpos
  rw [hpos] at hQv
  rw [hQv]
  have hQq : c 0 ∈ (((vE.single b b.ind).ac7 (first ++ second)).amV Q).tobzA.support :=
    hQs.symm ▸ hq
  have gpJ : (((vE.single b b.ind).ac7 (first ++ second)).amV Q).tobzA.support
      =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := hQs.symm ▸ hlocal
  obtain ⟨t, a, ha, ha0⟩ := kRA
    (((vE.single b b.ind).ac7 (first ++ second)).amV Q) c hQq
    (gpJ.mono fun z hz h => hz.mp h)
  have ayv := tcX
    g F b c (first ++ second) Q h1 h2 hF hFi (hQs.symm ▸ hsource) t a ha
    (ha0.symm ▸ aEo) ha0 (ha0.symm ▸ gpJ)
  dsimp only at ayv
  have hright := congrArg (fun z : Plane => g.agT (F z)
    ((mfderiv (𝓡 2) (𝓡 2) F z) (c 1 - c 0))
    ((mfderiv (𝓡 2) (𝓡 2) F z) (c 2 - c 0))) ha0
  rw [hright] at ayv
  simpa only [ha0] using ayv
theorem tcY
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qk (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (hmono : ((vE.single b b.ind).ac7 lines).aFJ l)
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support ⊆
      F.source)
    (u : (((vE.single b b.ind).ac7 lines).amV P).Triangle)
    (a : (((vE.single b b.ind).ac7 lines).amV P).Vertex)
    (hau : a ∈ u.1)
    (aRV : (((vE.single b b.ind).ac7 lines).amV P).position a ∈
      interior (convexHull ℝ (range b)))
    (hal : l ((((vE.single b b.ind).ac7 lines).amV P).position a) = 0)
    (hlocal : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support
      =ᶠ[𝓝 ((((vE.single b b.ind).ac7 lines).amV P).position a)]
        {z | 0 ≤ l z}) :
    afF g F
      (((vE.single b b.ind).ac7 lines).amV P)
      (F ((((vE.single b b.ind).ac7 lines).amV P).position a)) =
        Real.pi := by
  let M := (vE.single b b.ind).ac7 lines
  let q := (M.amV P).position a
  have hq : q ∈ F.source := by
    apply hsource
    apply aMZ (M.amV P) u
    rw [aJD]
    exact subset_convexHull ℝ _ ⟨a, hau, rfl⟩
  let G := fbD g F hF hFi q hq
  have aEo : q ∈ interior M.tobzA.support := by
    simpa only [M, vE.bxH, vE.bH4] using aRV
  rw [gpI g F hF hFi q hq _ hsource]
  have a7D := n5P
    G (OpenPartialHomeomorph.refl Plane) M P
    (fun t => M.azs t ⊆ {z | 0 ≤ l z}) (by simp) (q := q) (by simp)
    (hlocal.trans (tcZ M l hl hmono aEo).symm)
  apply a7D.trans
  exact n5J G (OpenPartialHomeomorph.refl Plane)
    b lines l hl hmono contMDiffOn_id contMDiffOn_id (by simp)
    (gpG M P u).1 a hau aRV hal
theorem s8V
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qk (Fin 3) ℝ Plane)
    (first second : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 first).Vertex → Prop)
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (hmono : ((vE.single b b.ind).ac7 (first ++ second)).aFJ l)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 first).amV P).tobzA.support ⊆
      F.source)
    (u : ((((vE.single b b.ind).ac7 first).amV P).ac7 second).Triangle)
    (a : ((((vE.single b b.ind).ac7 first).amV P).ac7 second).Vertex)
    (hau : a ∈ u.1)
    (aRV : ((((vE.single b b.ind).ac7 first).amV P).ac7 second).position a ∈
      interior (convexHull ℝ (range b)))
    (hal : l (((((vE.single b b.ind).ac7 first).amV P).ac7 second).position a) = 0)
    (hlocal : (((vE.single b b.ind).ac7 first).amV P).tobzA.support
      =ᶠ[𝓝 (((((vE.single b b.ind).ac7 first).amV P).ac7 second).position a)]
        {z | 0 ≤ l z}) :
    afF g F
      ((((vE.single b b.ind).ac7 first).amV P).ac7 second)
      (F (((((vE.single b b.ind).ac7 first).amV P).ac7 second).position a)) =
        Real.pi := by
  let M := (vE.single b b.ind).ac7 first
  let N := M.amV P
  let q := (N.ac7 second).position a
  have hnot : q ∉ interior N.tobzA.support := by
    intro hq
    have hi := (Filter.EventuallyEq.mem_interior_iff hlocal).mp hq
    change q ∈ interior (l ⁻¹' Ici (0 : ℝ)) at hi
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_interior_eq_interior_preimage
      l.continuous_of_finiteDimensional, interior_Ici] at hi
    exact (ne_of_gt hi) hal
  rcases tc0 g F N second hF hFi hsource u a hau with
    ⟨t, v, hv, hpos, _⟩ | hnew
  · have hex := n5Z
      g F M P second hF hFi hsource t v hv
    dsimp only [M] at hex
    rw [← kRz] at hex
    obtain ⟨Q, hQs, hQv⟩ := hex
    change M.position v = q at hpos
    rw [hpos] at hQv
    rw [hQv]
    have aTk := n5v M second
      (gpG M P t).1 v hv
    dsimp only [M] at aTk
    rw [← kRz] at aTk
    obtain ⟨w, x, hx, hxpos⟩ := aTk
    have hxq : ((vE.single b b.ind).ac7 (first ++ second)).position x = q :=
      hxpos.trans hpos
    have hqN : q ∈ N.tobzA.support := by
      rw [← hpos]
      apply aMZ N t
      rw [aJD]
      exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ := n5U
      ((vE.single b b.ind).ac7 (first ++ second)) Q w x hx
      (by rw [hxq, hQs]; exact hqN)
    have ayv := tcY
      g F b (first ++ second) l hl hmono Q hF hFi (hQs.symm ▸ hsource) z x hz
      (hxq.symm ▸ aRV) (hxq.symm ▸ hal) (by rw [hQs]; exact hxq.symm ▸ hlocal)
    change afF g F
      (((vE.single b b.ind).ac7 (first ++ second)).amV Q)
      (F (((vE.single b b.ind).ac7 (first ++ second)).position x)) = Real.pi at ayv
    rwa [hxq] at ayv
  · change afF g F (N.ac7 second) (F q) =
      if q ∈ interior N.tobzA.support then 2 * Real.pi else Real.pi at hnew
    simpa only [if_neg hnot] using hnew
theorem s8u
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b c : Qk (Fin 3) ℝ Plane)
    (first second : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 first).Vertex → Prop)
    (h1 : ((vE.single b b.ind).ac7 (first ++ second)).aFJ (c.coord 1))
    (h2 : ((vE.single b b.ind).ac7 (first ++ second)).aFJ (c.coord 2))
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 first).amV P).tobzA.support ⊆
      F.source)
    (hq : c 0 ∈ (((vE.single b b.ind).ac7 first).amV P).tobzA.support)
    (aEo : c 0 ∈ interior (convexHull ℝ (range b)))
    (hlocal : (((vE.single b b.ind).ac7 first).amV P).tobzA.support
      =ᶠ[𝓝 (c 0)] (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ) :
    afF g F
      ((((vE.single b b.ind).ac7 first).amV P).ac7 second)
      (F (c 0)) = 2 * Real.pi - g.agT (F (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 2 - c 0)) := by
  let M := (vE.single b b.ind).ac7 first
  let N := M.amV P
  let C := M.amV (fun t => ¬P t)
  have hqM : c 0 ∈ interior M.tobzA.support := by
    simpa only [M, vE.bxH, vE.bH4] using aEo
  have hc := tcP M P c hqM hlocal
  have hqC : c 0 ∈ C.tobzA.support := by
    have he := hc.eq_of_nhds
    change (c 0 ∈ C.tobzA.support) = (0 ≤ c.coord 1 (c 0) ∧ 0 ≤ c.coord 2 (c 0)) at he
    rw [he]
    norm_num [AffineBasis.coord_apply, Fin.ext_iff]
  obtain ⟨t, v, hv, hpos⟩ := kRA C c hqC
    (hc.mono fun z hz h => hz.mp h)
  let u : M.Triangle := (gpG M (fun t => ¬P t) t).1
  have gpK : M.position v = c 0 := hpos
  obtain ⟨s, hs⟩ := n5U M P u v hv
    (gpK.symm ▸ hq)
  have aWh : c 0 ∈ F.source := hsource hq
  let G := fbD g F hF hFi (c 0) aWh
  have tc2 : (N.ac7 second).tobzA.support ⊆ F.source := by
    simpa only [vE.bxH] using hsource
  rw [gpI g F hF hFi (c 0) aWh _ tc2]
  have hN := jl1 G (OpenPartialHomeomorph.refl Plane)
    N second contMDiffOn_id contMDiffOn_id (by simp) s v hs
  have hC := jl1 G (OpenPartialHomeomorph.refl Plane)
    C second contMDiffOn_id contMDiffOn_id (by simp) t v hv
  change afF G (OpenPartialHomeomorph.refl Plane)
    (N.ac7 second) (M.position v) =
      afF G (OpenPartialHomeomorph.refl Plane) N (M.position v) at hN
  change afF G (OpenPartialHomeomorph.refl Plane)
    (C.ac7 second) (M.position v) =
      afF G (OpenPartialHomeomorph.refl Plane) C (M.position v) at hC
  rw [gpK] at hN hC
  have aLJ : C = @vE.amV M (fun t => ¬P t)
      (fun t => Classical.propDecidable (¬P t)) := by
    dsimp only [C]
    congr 1
  have hw := n3k
    G (OpenPartialHomeomorph.refl Plane) b c first second (fun t => ¬P t) h1 h2
    contMDiffOn_id contMDiffOn_id (by simp) (by rw [← aLJ]; exact hqC) aEo
    (by rw [← aLJ]; exact hc)
  rw [← aLJ] at hw
  change afF G (OpenPartialHomeomorph.refl Plane)
    (C.ac7 second) (c 0) =
      G.agT (c 0) ((mfderiv (𝓡 2) (𝓡 2) id (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) id (c 0)) (c 2 - c 0)) at hw
  rw [mfderiv_id] at hw
  have hsum := n5I
    G (OpenPartialHomeomorph.refl Plane) M P (c 0)
  have hall := gpv G (OpenPartialHomeomorph.refl Plane)
    b first contMDiffOn_id contMDiffOn_id (by simp) u v hv (gpK.symm ▸ hqM)
  change afF G (OpenPartialHomeomorph.refl Plane) M (M.position v) =
    2 * Real.pi at hall
  rw [gpK] at hall
  rw [hall] at hsum
  have hangle : G.agT (c 0) (c 1 - c 0) (c 2 - c 0) =
      g.agT (F (c 0)) ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 2 - c 0)) := by
    simp only [G, RiemannianMetric.agT, kRB, map_smul, smul_apply]
  change afF G (OpenPartialHomeomorph.refl Plane) (N.ac7 second)
    (c 0) = _
  change afF G (OpenPartialHomeomorph.refl Plane) N (c 0) +
    afF G (OpenPartialHomeomorph.refl Plane) C (c 0) = 2 * Real.pi at hsum
  change afF G (OpenPartialHomeomorph.refl Plane) (C.ac7 second)
    (c 0) = G.agT (c 0) (c 1 - c 0) (c 2 - c 0) at hw
  rw [hangle] at hw
  linarith
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qg Plane S] [Qh (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem tad (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) :
    (∑ i : Bool, ∑ j : Bool, afF g ((T.caps p).coordinates (i, j))
      (T.refinement.mesh (.inl (p, (i, j)))) (p : S)) = 2 * Real.pi := by
  have heq (s : Bool × Bool) : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  simp_rw [heq]
  exact (T.caps p).tbO g
    (fun s => (T.refinement.subdivision (.inl (p, s))).a9W)
theorem tah (g : RiemannianMetric 2 S)
    (p : T.decomposition.vertices)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : ∃ i, q.1 ∈ ((T.caps p).face i).carrier) (hcenter : q.1 ≠ (p : S))
    (fO : ∀ i, q.1 ≠ (T.caps p).akN i)
    (kJ : ∀ i, q.1 ≠ (T.caps p).akO i) :
    (∑ i : Bool × Bool, afF g ((T.caps p).coordinates i)
      (T.refinement.mesh (.inl (p, i))) q.1) =
      if ∃ (i : Bool × Bool) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
        (((T.caps p).face i).boundary 0).map t = q.1 then Real.pi else 2 * Real.pi := by
  have heq (i : Bool × Bool) : T.refinement.mesh (.inl (p, i)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, i))).a9W :=
    (T.refinement.subdivision (.inl (p, i))).bxF
  have aTk (i : Bool × Bool) (hi : q.1 ∈ ((T.caps p).face i).carrier) :
      ∃ (t : (T.refinement.mesh (.inl (p, i))).Triangle)
        (v : (T.refinement.mesh (.inl (p, i))).Vertex),
        v ∈ t.1 ∧ (T.caps p).coordinates i ((T.refinement.mesh (.inl (p, i))).position v) = q.1 := by
    apply T.fFO q (.inl (p, i))
    change q.1 ∈ (T.caps p).coordinates i '' (T.refinement.mesh (.inl (p, i))).tobzA.support
    rw [(T.refinement.subdivision (.inl (p, i))).support]
    exact (T.caps p).aCZ i ▸ hi
  simp_rw [heq]
  apply (T.caps p).tbP g
    (fun i => (T.refinement.subdivision (.inl (p, i))).a9W)
    hq hcenter fO kJ
  intro i hi
  have hw := aTk i hi
  rw [heq i] at hw
  exact hw
omit [T2Space S] in
theorem s8r (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (u : (T.refined.mesh R).Triangle)
    (v : (T.refined.mesh R).Vertex) (hv : v ∈ u.1) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩)))
        ((chartAt Plane (T.chart R : S)).symm ((T.refined.mesh R).position v))) =
      afF g (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
        ((chartAt Plane (T.chart R : S)).symm ((T.refined.mesh R).position v)) := by
  have heq (t : (T.refined.mesh R).Triangle) : T.refinement.mesh (.inr (.inr ⟨R, t⟩)) =
      (vE.single (acE (T.refined.mesh R) t)
        (acE (T.refined.mesh R) t).ind).ac7
          (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).bxF
  simp_rw [heq]
  exact n5m g
    (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)) (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    (T.refined.source R) _ u v hv
omit [T2Space S] in
theorem tbQ (g : RiemannianMetric 2 S) (R : T.decomposition.regions)
    (t : (T.refined.mesh R).Triangle) (v : (T.refined.mesh R).Vertex) (hv : v ∈ t.1)
    (hint : (T.refined.mesh R).position v ∈ interior (T.refined.mesh R).tobzA.support) :
    afF g (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
      ((chartAt Plane (T.chart R : S)).symm ((T.refined.mesh R).position v)) = 2 * Real.pi := by
  have hsource : (T.ce1 R).tobzA.support ⊆ (chartAt Plane (T.chart R : S)).target := by
    rw [← T.refined.support R]
    exact T.refined.source R
  have ayv : ∀ (s : (T.ce1 R).Triangle) (w : (T.ce1 R).Vertex), w ∈ s.1 →
      (T.ce1 R).position w ∈ interior (T.ce1 R).tobzA.support →
      afF g (chartAt Plane (T.chart R : S)).symm (T.ce1 R)
        ((chartAt Plane (T.chart R : S)).symm ((T.ce1 R).position w)) = 2 * Real.pi := by
    obtain ⟨b, lines, P, heq, _⟩ := T.hoG R
    rw [heq] at hsource ⊢
    exact fun s w hw hi => tbR
      g (chartAt Plane (T.chart R : S)).symm b lines P
      (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
      (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hsource s w hw hi
  have heq := T.refined.bxF R
  revert t v
  rw [heq]
  intro t v hv hint
  exact n5n g (chartAt Plane (T.chart R : S)).symm
    (T.ce1 R) _ (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hsource ayv t v hv hint
omit [T2Space S] in
theorem n3n
    (R : T.decomposition.regions)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hz : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (t : (T.refined.mesh R).Triangle)
    (ht : z ∈ convexHull ℝ (range (acE (T.refined.mesh R) t))) :
    ∃ (u : (T.refinement.mesh (.inr (.inr ⟨R, t⟩))).Triangle)
      (v : (T.refinement.mesh (.inr (.inr ⟨R, t⟩))).Vertex),
      v ∈ u.1 ∧ (T.refinement.mesh (.inr (.inr ⟨R, t⟩))).position v = z := by
  have hsupport : z ∈ (T.refinement.mesh (.inr (.inr ⟨R, t⟩))).tobzA.support := by
    rw [(T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).support]
    exact ht
  let i : T.Parent := .inr (.inr ⟨R, t⟩)
  have himage : q.1 ∈ T.a7z i '' (T.refinement.mesh i).tobzA.support :=
    ⟨z, hsupport, hz⟩
  apply tap (T.refinement.mesh i) (T.a7z i)
    (T.refinement.dyk T.dyl i)
    (T.refined.source R (aMZ _ t ht))
  rw [show T.a7z i z = q.1 from hz]
  exact T.fFO q i himage
omit [T2Space S] in
theorem tbu (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (chartAt Plane (T.chart R : S)).symm ''
      interior (T.refined.mesh R).tobzA.support) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) = 2 * Real.pi := by
  obtain ⟨z, hz, hez⟩ := hq
  have heq (t : (T.refined.mesh R).Triangle) : T.refinement.mesh (.inr (.inr ⟨R, t⟩)) =
      (vE.single (acE (T.refined.mesh R) t)
        (acE (T.refined.mesh R) t).ind).ac7
          (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).bxF
  simp_rw [heq]
  rw [← hez]
  apply tbS g (chartAt Plane (T.chart R : S)).symm
    (T.refined.mesh R) (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) (T.refined.source R) _
    (T.tbQ g R) hz
  intro t ht
  have hw := T.n3n R q hez t ht
  rw [heq t] at hw
  exact hw
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qg Plane S] [Qh (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem n2J (e : T.decomposition.ajr) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.decomposition.edge e.1 e.2).map t ∈
      acU T.decomposition.centers T.decomposition.radius := by
  rw [← T.decomposition.cGI]
  exact mem_iUnion.mpr ⟨e, mem_image_of_mem _ ht⟩
omit [T2Space S] in
theorem s7x (e : T.decomposition.ajr) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (hq : (T.decomposition.edge e.1 e.2).map t ∈ (T.bands p i).faces.carrier) :
    p.1.2 = e ∧ t ∈ Icc ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ) := by
  have htrace : (T.decomposition.edge e.1 e.2).map t ∈
      (T.decomposition.edge p.1.2.1 p.1.2.2).map ''
        Icc ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ) := by
    rw [← T.rE_boundary p i]
    exact ⟨hq, T.n2J e (Ioo_subset_Icc_self ht)⟩
  obtain ⟨s, hs, hse⟩ := htrace
  have cry := (T.graphs p).eJM i hs
  have he : p.1.2 = e := by
    by_contra hne
    have nZ := (T.decomposition.fbo p.1.2 e hne
      ⟨⟨s, Ioo_subset_Icc_self cry, hse⟩,
        mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩).1
    rcases nZ with hzero | hone
    · have hsz := T.decomposition.bzX p.1.2.1 p.1.2.2
        (Ioo_subset_Icc_self cry) (by norm_num : (0 : ℝ) ∈ Icc 0 1) (hse.trans hzero)
      linarith [cry.1]
    · have hso := T.decomposition.bzX p.1.2.1 p.1.2.2
        (Ioo_subset_Icc_self cry) (by norm_num : (1 : ℝ) ∈ Icc 0 1) (hse.trans hone)
      linarith [cry.2]
  refine ⟨he, ?_⟩
  subst e
  have hst := T.decomposition.bzX p.1.2.1 p.1.2.2
    (Ioo_subset_Icc_self cry) (Ioo_subset_Icc_self ht) hse
  exact hst ▸ hs
omit [T2Space S] in
theorem s7y
    (g : RiemannianMetric 2 S) {q : S}
    (hq : q ∈ acU T.decomposition.centers T.decomposition.radius)
    (R : T.decomposition.regions) (t : (T.refined.mesh R).Triangle) :
    afF g (T.a7z (.inr (.inr ⟨R, t⟩)))
      (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q = 0 := by
  apply d4n
  rintro ⟨z, hz, hez⟩
  rw [(T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).support] at hz
  exact connectedComponentIn_subset _ _
    (T.refined.cYP R ⟨z, aMZ (T.refined.mesh R) t hz, hez⟩) hq
omit [T2Space S] in
theorem n2K
    (g : RiemannianMetric 2 S) (e : T.decomposition.ajr) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (hpi : ¬ (p.1.2 = e ∧ t ∈ Icc ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ)))
    (s : Fin (T.bands p i).faces.interface.count × Bool) :
    afF g (T.a7z (.inr (.inl ⟨⟨p, i⟩, s⟩)))
      (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩)))
      ((T.decomposition.edge e.1 e.2).map t) = 0 := by
  apply d4n
  intro hq
  rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).support] at hq
  change (T.decomposition.edge e.1 e.2).map t ∈
    (T.bands p i).faces.adI s '' convexHull ℝ (range ((T.bands p i).faces.aa5 s)) at hq
  rw [← (T.bands p i).faces.aLP s] at hq
  exact hpi (T.s7x e ht p i (mem_iUnion.mpr ⟨s, hq⟩))
omit [T2Space S] in
theorem n2L (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) :
    (T.bands p i).faces.vertex (0, false) =
        (T.decomposition.edge p.1.2.1 p.1.2.2).map ((T.graphs p).cut i.castSucc) ∧
      (T.bands p i).faces.vertex (Fin.last (T.bands p i).faces.interface.count, false) =
        (T.decomposition.edge p.1.2.1 p.1.2.2).map ((T.graphs p).cut i.succ) := by
  constructor
  · have h := (T.bands p i).go0 ((T.graphs p).aAR i).le
    rw [(T.bands p i).faces.b9s] at h
    exact h
  · have h := (T.bands p i).go1 ((T.graphs p).aAR i).le
    rw [(T.bands p i).faces.b9s] at h
    change (T.bands p i).faces.vertex ((T.bands p i).faces.agp.succ, false) = _ at h
    have hl : (T.bands p i).faces.agp.succ =
        Fin.last (T.bands p i).faces.interface.count := by
      apply Fin.ext
      have hn := (T.bands p i).faces.interface.count_pos
      simp only [ajc.agp, Fin.val_succ, Fin.val_last]
      omega
    rwa [hl] at h
theorem s7z (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {t : ℝ} (ht : t ∈ Ioo ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ))
    (hpoint : (T.decomposition.edge p.1.2.1 p.1.2.2).map t = q.1) :
    (∑ s : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI s)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))) q.1) = Real.pi := by
  have heq (s : Fin (T.bands p i).faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩)) =
        (vE.single ((T.bands p i).faces.aa5 s)
          ((T.bands p i).faces.aa5 s).ind).ac7
            (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).bxF
  have cYQ : q.1 ∈ (T.bands p i).faces.akz := by
    rw [(T.chains p).go3 (T.bands p) i]
    exact ⟨t, Ioo_subset_Icc_self ht, hpoint⟩
  have go4 : q.1 ∈ (T.bands p i).faces.carrier :=
    (T.bands p i).faces.aoL.frontier_subset
      ((T.bands p i).faces.b9t (Or.inl (Or.inl (Or.inl cYQ))))
  obtain ⟨s, hs⟩ := mem_iUnion.mp go4
  have aTk := T.fFO q (.inr (.inl ⟨⟨p, i⟩, s⟩)) (by
    change q.1 ∈ (T.bands p i).faces.adI s ''
      (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))).tobzA.support
    rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).support]
    exact (T.bands p i).faces.aLP s ▸ hs)
  have jU := bH0
    (chartAt Plane (T.chart p.1.1 : S)).symm ((T.graphs p).piece i).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)) (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  simp_rw [heq]
  apply (T.bands p i).faces.s7A g jU.1 jU.2 _ cYQ
  · intro h
    rw [(T.n2L p i).1, ← hpoint] at h
    have bCe := (T.graphs p).eJM i (Ioo_subset_Icc_self ht)
    have he := T.decomposition.bzX p.1.2.1 p.1.2.2
      (Ioo_subset_Icc_self bCe) (Ioo_subset_Icc_self ((T.graphs p).ceZ i.castSucc)) h
    exact ht.1.ne' he
  · intro h
    rw [(T.n2L p i).2, ← hpoint] at h
    have bCe := (T.graphs p).eJM i (Ioo_subset_Icc_self ht)
    have he := T.decomposition.bzX p.1.2.1 p.1.2.2
      (Ioo_subset_Icc_self bCe) (Ioo_subset_Icc_self ((T.graphs p).ceZ i.succ)) h
    exact ht.2.ne he
  · refine ⟨s, ?_⟩
    rw [heq s] at aTk
    exact aTk
omit [T2Space S] in
theorem s7B (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i j : Fin (T.graphs p).count)
    (hij : i.succ = j.castSucc) :
    (∑ s : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI s)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩)))
        ((T.decomposition.edge p.1.2.1 p.1.2.2).map ((T.graphs p).cut i.succ))) +
    (∑ s : Fin (T.bands p j).faces.interface.count × Bool,
      afF g ((T.bands p j).faces.adI s)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, j⟩, s⟩)))
        ((T.decomposition.edge p.1.2.1 p.1.2.2).map ((T.graphs p).cut i.succ))) = Real.pi := by
  have heq (k : Fin (T.graphs p).count) (s : Fin (T.bands p k).faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, k⟩, s⟩)) =
        (vE.single ((T.bands p k).faces.aa5 s)
          ((T.bands p k).faces.aa5 s).ind).ac7
            (T.refinement.subdivision (.inr (.inl ⟨⟨p, k⟩, s⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, k⟩, s⟩))).bxF
  simp_rw [heq]
  exact (T.chains p).s7C (T.bands p)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)) (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    g (fun k s => (T.refinement.subdivision (.inr (.inl ⟨⟨p, k⟩, s⟩))).a9W) i j hij
omit [T2Space S] in
private theorem s7D (p : T.decomposition.aoB)
    {i j : Fin (T.graphs p).count} {t : ℝ}
    (hi : t ∈ Ioo ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ))
    (hj : t ∈ Icc ((T.graphs p).cut j.castSucc) ((T.graphs p).cut j.succ)) : j = i := by
  rcases lt_trichotomy j i with hji | hji | hij
  · have hle : j.succ ≤ i.castSucc := hji
    exact False.elim (not_lt_of_ge (hj.2.trans ((T.graphs p).aof.monotone hle)) hi.1)
  · exact hji
  · have hle : i.succ ≤ j.castSucc := hij
    exact False.elim (not_lt_of_ge (((T.graphs p).aof.monotone hle).trans hj.1) hi.2)
theorem s7E (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {t : ℝ} (ht : t ∈ Ioo (T.cut p.1.2 false) (1 - T.cut p.1.2 true))
    (hpoint : (T.decomposition.edge p.1.2.1 p.1.2.2).map t = q.1) :
    (∑ i : Fin (T.graphs p).count,
      ∑ s : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI s)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))) q.1) = Real.pi := by
  let b := fun i : Fin (T.graphs p).count =>
    ∑ s : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI s)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))) q.1
  have bCe : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(T.ceZ p.1.2 false).1.trans ht.1, by linarith [(T.ceZ p.1.2 true).1, ht.2]⟩
  have hoff (i : Fin (T.graphs p).count)
      (hi : t ∉ Icc ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ)) : b i = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rw [← hpoint]
    exact T.n2K g p.1.2 bCe p i
      (fun h => hi h.2) s
  change (∑ i, b i) = Real.pi
  by_cases j8 : ∃ k : Fin ((T.graphs p).count + 1), (T.graphs p).cut k = t
  · obtain ⟨k, hk⟩ := j8
    have hkpos : 0 < k.val := by
      have h : (0 : Fin ((T.graphs p).count + 1)) < k := (T.graphs p).aof.lt_iff_lt.mp
        (by simpa only [(T.graphs p).aJ7, hk] using ht.1)
      exact h
    have eoE : k.val < (T.graphs p).count := by
      have h : k < Fin.last (T.graphs p).count := (T.graphs p).aof.lt_iff_lt.mp
        (by simpa only [(T.graphs p).aId, hk] using ht.2)
      exact h
    let i : Fin (T.graphs p).count := ⟨k.val - 1, by omega⟩
    let j : Fin (T.graphs p).count := ⟨k.val, eoE⟩
    have hi : i.succ = k := by apply Fin.ext; simp only [i, Fin.val_succ]; omega
    have hj : j.castSucc = k := Fin.ext rfl
    have hij : i ≠ j := by intro h; have hval := congrArg Fin.val h; dsimp [i, j] at hval; omega
    have hsupport : (∑ m, b m) = ∑ m ∈ ({i, j} : Finset (Fin (T.graphs p).count)), b m := by
      symm
      apply Finset.sum_subset (by simp)
      intro m _ hm
      apply hoff
      intro n2M
      have eoF : m.castSucc ≤ k := (T.graphs p).aof.le_iff_le.mp (hk ▸ n2M.1)
      have fbp : k ≤ m.succ := (T.graphs p).aof.le_iff_le.mp (hk ▸ n2M.2)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hmi : m.val ≠ i.val := fun h => hm.1 (Fin.ext h)
      have hmj : m.val ≠ j.val := fun h => hm.2 (Fin.ext h)
      change m.val ≤ k.val at eoF
      change k.val ≤ m.val + 1 at fbp
      dsimp only [i, j] at hmi hmj
      omega
    rw [hsupport, Finset.sum_pair hij]
    have ayv := T.s7B g p i j (hi.trans hj.symm)
    simpa only [hi, hk, hpoint] using ayv
  · have hcover := jk5 (T.graphs p).count_pos
        (T.graphs p).cut (T.graphs p).aof.monotone
    rw [(T.graphs p).aJ7, (T.graphs p).aId] at hcover
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ Ioo_subset_Icc_self ht)
    have hio : t ∈ Ioo ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ) :=
      ⟨lt_of_le_of_ne hi.1 (fun h => j8 ⟨i.castSucc, h⟩),
        lt_of_le_of_ne hi.2 (fun h => j8 ⟨i.succ, h.symm⟩)⟩
    rw [Finset.sum_eq_single i]
    · exact T.s7z g p i q hio hpoint
    · intro j _ hji
      exact hoff j (fun hj => hji (T.s7D p hio hj))
    · simp
set_option maxHeartbeats 1600000 in
theorem s7F
    (g : RiemannianMetric 2 S) (e : T.decomposition.ajr)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {t : ℝ} (ht : t ∈ Ioo (T.cut e false) (1 - T.cut e true))
    (hpoint : (T.decomposition.edge e.1 e.2).map t = q.1)
    (hcap : ∀ (v : T.decomposition.vertices) (s : Bool × Bool),
      q.1 ∉ ((T.caps v).face s).carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  let f : T.Parent → ℝ := fun i =>
    afF g (T.a7z i) (T.refinement.mesh i) q.1
  let b := fun (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) =>
    ∑ s : Fin (T.bands p i).faces.interface.count × Bool, f (.inr (.inl ⟨⟨p, i⟩, s⟩))
  have bCe : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(T.ceZ e false).1.trans ht.1, by linarith [(T.ceZ e true).1, ht.2]⟩
  have adJ : (∑ a : T.decomposition.vertices × (Bool × Bool), f (.inl a)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨v, s⟩ _
    apply d4n
    intro hq
    rw [(T.refinement.subdivision (.inl (v, s))).support] at hq
    exact hcap v s ((T.caps v).aCZ s ▸ hq)
  have aQl : (∑ side : Bool, ∑ i : Fin (T.graphs (T.aTl e side)).count,
      b (T.aTl e side) i) =
      ∑ p : T.decomposition.aoB, ∑ i : Fin (T.graphs p).count, b p i := by
    apply Fintype.sum_of_injective (T.aTl e) (T.n2N e)
    · intro p hp
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro s _
      change afF g _ _ q.1 = 0
      rw [← hpoint]
      apply T.n2K g e bCe p i _ s
      exact fun h => hp (T.n2O e p h.1)
    · intro side
      rfl
  have kH (side : Bool) : (∑ i : Fin (T.graphs (T.aTl e side)).count,
      b (T.aTl e side) i) = Real.pi :=
    T.s7E g (T.aTl e side) q ht hpoint
  have bgX : (∑ a : Σ R : T.decomposition.regions, (T.refined.mesh R).Triangle,
      f (.inr (.inr a))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact T.s7y g
      (hpoint ▸ T.n2J e (Ioo_subset_Icc_self bCe)) a.1 a.2
  rw [T.cYO]
  change (∑ i : T.Parent, f i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, adJ, bgX, zero_add, add_zero]
  have kQv :
      (∑ a : Σ a : T.decomposition.aGD T.chart T.cut T.graphs,
        Fin (T.bands a.1 a.2).faces.interface.count × Bool, f (.inr (.inl a))) =
      ∑ side : Bool, ∑ i : Fin (T.graphs (T.aTl e side)).count,
        b (T.aTl e side) i := by
    rw [Fintype.sum_sigma]
    change (∑ a : T.decomposition.aGD T.chart T.cut T.graphs, b a.1 a.2) = _
    rw [Fintype.sum_sigma]
    exact aQl.symm
  rw [kQv]
  simp_rw [kH]
  simp only [Fintype.sum_bool]
  ring
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} (M : ama f)
theorem zVH
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hmax : IsLocalMax (fun q => inner Real (M.v : E3) (g q)) p) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  obtain ⟨D, lP⟩ := M.zWo hg P hP adJ hp hmax
  exact M.qAf hg P hP D lP
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zWY
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Qo (𝓡 2) 𝓘(Real, Real) ∞ h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {a b : Real} (hab : a < b) (jG : ∀ p ∈ C, a < h p)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (j8 : ∀ D ∈ L, D.center ≠ b)
    (ends : ∀ D ∈ L, D.center < b → aUX D C h a b)
    {p : S2} (hpC : p ∈ C) (hpb : h p ≤ b) :
    ∃ (D : adw v g B) (hD : D ∈ L) (hDb : D.center < b),
      p ∈ (ends D hD hDb).region := by
  obtain ⟨δ, hδ, F, hFs, _, _, ju, xO, hpF⟩ :=
    qAi hh hab l7 p
      ⟨(jG p hpC).le, hpb⟩
  let K := F '' (univ ×ˢ Icc a b)
  have hsub : univ ×ˢ Icc a b ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  have hK : Qp K := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (F.continuousOn.mono hsub)
  have aWm : K ⊆ F.target := by
    rintro y ⟨z, hz, rfl⟩
    exact F.map_source (hsub hz)
  have hKh (q : S2) (hq : q ∈ K) : h q ∈ Icc a b := by
    obtain ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩ := hq
    rw [ju z t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact ht
  obtain ⟨q, hq, hmin⟩ := (hK.inter_right hclosed).exists_isMinOn
    (show (K ∩ C).Nonempty from ⟨p, hpF, hpC⟩) hh.continuous.continuousOn
  have aCe : q ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior hq.2).mpr
    intro aEo
    have hlocal : IsLocalMin h q := by
      filter_upwards [isOpen_interior.mem_nhds aEo,
        F.open_target.mem_nhds (aWm hq.1),
        (hh.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds (jG q hq.2)] with y hyC hyF hyh
      by_cases hyb : h y ≤ b
      · apply hmin
        refine ⟨?_, interior_subset hyC⟩
        have hz := F.map_target hyF
        have hyt := ju (F.symm y).1 (F.symm y).2 (hFs ▸ hz).2
        rw [F.right_inv hyF] at hyt
        refine ⟨F.symm y, ⟨mem_univ _, ?_⟩, F.right_inv hyF⟩
        rw [← hyt]
        exact ⟨le_of_lt hyh, hyb⟩
      · exact (hKh q hq.1).2.trans (le_of_lt (lt_of_not_ge hyb))
    exact l7 q (hKh q hq.1)
      (Poincare.Geometry.Manifold.b8N hh hlocal)
  rw [eZh L hpair lP] at aCe
  simp only [mem_iUnion] at aCe
  obtain ⟨D, hD, hqD⟩ := aCe
  have axY : h q = D.center := ((acP q hq.2).eq_of_nhds).trans
    (D.cv4 q hqD)
  have hDb : D.center < b := lt_of_le_of_ne
    (axY ▸ (hKh q hq.1).2) (j8 D hD)
  let A := ends D hD hDb
  have hAK : A.rE = K := by
    rw [aUX.rE, A.component q hqD]
    exact (connectedComponentIn_eq (xO ▸ hq.1)).symm.trans xO.symm
  have hpA : p ∈ A.rE := hAK ▸ hpF
  obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzp⟩ := hpA
  have hpt : h p = t := hzp ▸ A.height z t
    ⟨by linarith [ht.1, A.avI], by linarith [ht.2, A.avI]⟩
  refine ⟨D, hD, hDb, ⟨(z, t), ⟨mem_univ _, ?_, ht.2⟩, hzp⟩⟩
  rw [← hpt, ← axY]
  exact hmin ⟨hpF, hpC⟩
theorem qAm
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Qo (𝓡 2) 𝓘(Real, Real) ∞ h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {a b : Real} (hab : a < b)
    (jG : ∀ p ∈ C, a < h p) (dTR : ∃ p ∈ C, b < h p)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (j8 : ∀ D ∈ L, D.center ≠ b) :
    ∃ ends : ∀ D ∈ L, D.center < b → aUX D C h a b,
      (∀ D hD hDb E hE hEb, D ≠ E →
        Disjoint (ends D hD hDb).region (ends E hE hEb).region) ∧
      (⋃ D, ⋃ hD : D ∈ L, ⋃ hDb : D.center < b, (ends D hD hDb).region) =
        C ∩ h ⁻¹' Iic b := by
  classical
  let ends : ∀ D ∈ L, D.center < b → aUX D C h a b :=
    fun D hD hDb => Classical.choice (zWB L hpair lP hC hclosed
      hh acP hab (fun p hp => (jG p hp).le) dTR l7 D hD hDb)
  have hcenter (D : adw v g B) (hD : D ∈ L) : a ≤ D.center := by
    obtain ⟨q, hq⟩ := D.cvZ.nonempty
    have hqC := ((dr8 L hpair lP D hD).superset hq).1
    have hqh := ((acP q hqC).eq_of_nhds).trans (D.cv4 q hq)
    exact hqh ▸ (jG q hqC).le
  refine ⟨ends, ?_, ?_⟩
  · intro D hD hDb E hE hEb hne
    exact (ends D hD hDb).zWF L hpair lP hh.continuous acP
      (ends E hE hEb) hD hE (hcenter D hD) (hcenter E hE) hDb hEb hne
  · ext p
    constructor
    · simp only [mem_iUnion]
      rintro ⟨D, hD, hDb, hp⟩
      refine ⟨(ends D hD hDb).retained hp, ?_⟩
      obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := hp
      change h ((ends D hD hDb).chart (q, t)) ≤ b
      rw [(ends D hD hDb).height q t
        ⟨by linarith [(ends D hD hDb).avI, hcenter D hD, ht.1],
          by linarith [(ends D hD hDb).avI, ht.2]⟩]
      exact ht.2
    · rintro ⟨hpC, hpb⟩
      obtain ⟨D, hD, hDb, hp⟩ := zWY L hpair lP hclosed
        hh acP hab jG l7 j8 ends hpC hpb
      exact mem_iUnion_of_mem D (mem_iUnion_of_mem hD (mem_iUnion_of_mem hDb hp))
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem beu.muY
    {v : E3} {A : Finset Real} {f : S2 -> E3}
    (tree : beu v A f)
    (dWn : ∀ g ∈ tree.leaves,
      ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        B '' sphere (0 : E3) 1 = range g) :
    ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B '' sphere (0 : E3) 1 = range f := by
  apply tree.zTU
    (fun g => ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B '' sphere (0 : E3) 1 = range g) dWn
  rintro g c R _ _ S ⟨aG6, aec⟩ ⟨a8B, aeB⟩
  exact S.zTV aG6 a8B aec aeB
theorem ama.muY
    {f : S2 -> E3} (M : ama f)
    (dWn : ∀ g ∈ M.tree.leaves,
      ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        B '' sphere (0 : E3) 1 = range g) :
    ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B '' sphere (0 : E3) 1 = range f := by
  obtain ⟨B, hB⟩ := M.tree.muY dWn
  refine ⟨B.trans M.D.symm, ?_⟩
  change (M.D.symm ∘ B) '' sphere (0 : E3) 1 = _
  rw [image_comp, hB, ← range_comp]
  congr 1
  funext p
  exact M.D.symm_apply_apply (f p)
end Poincare.Manifold.kG
end
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
open scoped BigOperators
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem abzz
    {aJl c5K X ι : Type*}
    [Qf aJl] [Qj ℝ aJl] [FiniteDimensional ℝ aJl]
    [Qf c5K] [Qj ℝ c5K] [FiniteDimensional ℝ c5K]
    [DecidableEq aJl] [DecidableEq c5K]
    [Qb X] [T2Space X]
    {e : ι → Qe X V3} {L U F anW N : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hN : j3 e N) (hNc : Qp N) (aor : F ∪ P.wR ⊆ N)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (a2m : SimplicialComplex ℝ c5K)
    (duX : aEh.faces.Finite) (iXJ : a2m.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    (gbh : ∀ s ∈ a2m.faces, s.card ≤ 3)
    {n m : ℕ}
    (beH : Fin n ↪ aEh.lJ.pZ.ConnectedComponent)
    (cjh : Fin m ↪ a2m.lJ.pZ.ConnectedComponent)
    (gold : aJl → X) (cWt : c5K → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (eIG : e5 e cWt a2m.space) (iWh : InjOn cWt a2m.space)
    (S : Fin n → Set X) (T : Fin m → Set X)
    (dbh : ∀ i, S i = gold '' (aEh.abX (beH i)).space)
    (bL2 : ∀ k, T k = cWt '' (a2m.abX (cjh k)).space)
    (hScompact : ∀ i, Qp (S i)) (b6w : ∀ i, IsConnected (S i))
    (cwA : (⋃ i, S i) = F)
    (gbC : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (dZS : Pairwise fun i k => Disjoint (S i) (S k))
    (ctR : ∀ k, Qp (T k)) (cYL : ∀ k, IsConnected (T k))
    (bdn : (⋃ k, T k) = anW)
    (e37 : ∀ k, ∀ x ∈ T k, connectedComponentIn anW x = T k)
    (dWq : Pairwise fun k l => Disjoint (T k) (T l))
    (e4c : X → c5K)
    (m2n : ∀ i, k7 (e4c ∘ (e i).symm) (e i).target)
    (m2o : InjOn e4c anW)
    (m2p : ∀ z ∈ a2m.space, e4c (cWt z) = z)
    (beG : Fin n → ℕ) (bzn : Fin m → ℕ)
    (rf3 : ∀ i, Nat.card (aEh.abX (beH i)).vertices +
      Nat.card (Triangle
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * beG i = Nat.card (Edge
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2)
    (rf4 : ∀ k, Nat.card (a2m.abX (cjh k)).vertices +
      Nat.card (Triangle
        (a2m.abX (cjh k)).lJ.toPreAbstractSimplicialComplex) +
      2 * bzn k = Nat.card (Edge
        (a2m.abX (cjh k)).lJ.toPreAbstractSimplicialComplex) + 2)
    (m2q : ∀ k, bzn k = 0 → Nonempty (oG e (T k))) :
    Wall.bwV ((List.finRange m).map bzn) <
      Wall.bwV ((List.finRange n).map beG) := by
  classical
  let Old := fun i => aEh.abX (beH i)
  let New := fun k => a2m.abX (cjh k)
  have aFd (i) : (Old i).faces.Finite := duX.subset (aEh.aqj _)
  have hNew (k) : (New k).faces.Finite := iXJ.subset (a2m.aqj _)
  have iXK (i) : (Old i).space ⊆ aEh.space :=
    SimplicialComplex.zV (aEh.aqj _)
  have m2r (k) : (New k).space ⊆ a2m.space :=
    SimplicialComplex.zV (a2m.aqj _)
  have iXL (i) : e5 e gold (Old i).space :=
    bMI.restrict_finite (Old i) (aFd i) (iXK i)
  have dhE : (⋃ i, gold '' (Old i).space) = F := by
    simpa only [dbh] using cwA
  have m2s : (⋃ k, cWt '' (New k).space) = anW := by
    simpa only [bL2] using bdn
  have hF : Qp F := cwA ▸ isCompact_iUnion hScompact
  have iXM : anW ⊆ N := by
    rw [hnew]
    rintro x (hx | hx)
    · exact aor (Or.inl hx.1)
    · exact aor (Or.inr (P.b7y hx))
  have bfc (k) : T k ⊆ anW := fun _ hx => bdn.subset (mem_iUnion.mpr ⟨k, hx⟩)
  obtain ⟨s, phi, m2t, m2u, jw, bfy, aDI,
    abz1, abz2, abz3, abz4, aCz⟩ :=
    P.rf5 hF j8 cQ ahi hN hNc aor
      Old gold aFd iXL dhE
  have m2v := rf2
    aEh duX duY beH gold bMI duZ dhE phi
      (bfy.mono (subset_union_left.trans aor)) aDI
      m2t abz1 abz3 beG rf3
  have m2w := rf2
    a2m iXJ gbh cjh cWt eIG iWh m2s phi
      (bfy.mono iXM) aDI m2u abz2
      (abz4.trans (congrArg (fun Z => phi '' Z) hnew.symm)) bzn rf4
  obtain ⟨c, q, same, _, _, _, hcap, _, _, _, aap⟩ :=
    P.rfK j8 cQ hnew S T
      hScompact b6w cwA gbC dZS
      ctR cYL bdn e37 dWq
  have abz5 (i : {i : Fin n // i ≠ c}) :
      beG i = bzn (same i) := by
    apply abz6 (Old i) (New (same i)) (aFd i) (hNew (same i))
      (fun t ht => duY t (aEh.aqj _ ht))
      (fun t ht => gbh t (a2m.aqj _ ht))
      gold cWt e4c (iXL i) (duZ.mono (iXK i))
      (dbh i).symm ((bL2 (same i)).symm.trans (aap i).symm)
      m2n (m2o.mono ((aap i).subset.trans (bfc (same i))))
      (fun z hz => m2p z (m2r (same i) hz))
      (beG i) (bzn (same i)) (rf3 i) (rf4 (same i))
  have mo (hne : q false ≠ q true) (b : Bool) : 0 < bzn (q b) := by
    have hne' : q b ≠ q (!b) := by
      cases b with
      | false => exact hne
      | true => exact Ne.symm hne
    have atY := (dWq hne').mono_right (hcap (!b))
    have iXN := P.rfM j8 cQ hnew
      (bfc (q b)) (e37 (q b)) b (hcap b) atY rim lW anv
      phi jw (bfy.mono ((bfc (q b)).trans iXM)) aDI
    apply Nat.pos_of_ne_zero
    intro hz
    exact iXN (m2q (q b) hz)
  apply Wall.abum beG bzn
    c q same abz5 mo
  rwa [m2v, m2w] at aCz
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qf U] [Qj ℝ U]
  [Qb M] {e : ι → Qe M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
namespace a9E
variable {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
theorem abfi
    (D : a9E step K j R Rim)
    (hK : K.faces.Finite) (hKs : K.space = afx.source)
    (a b : K.space) (hab : a ≠ b) (hpair : D.projected a = D.projected b)
    {W : Set s.Carrier} (hW : IsOpen W) (haW : D.projected a ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qe s.Carrier V3),
      D.endpoint a ∈ w.left.source ∧ D.endpoint b ∈ w.right.source ∧
      D.projected a ∈ Q.source ∧ Q (D.projected a) = 0 ∧
      Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      (∀ y ∈ Q.source, y ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (g : V3 → A), P.faces.Finite ∧
          P.space = (w.right.trans Q) ''
            (D.endpoint '' K.space ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF g P.space ∧ InjOn g P.space ∧
          MapsTo g P.space K.space ∧
          (∀ z ∈ P.space, D.endpoint (g z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (D.endpoint (g z)) = z) ∧
          ∀ z ∈ K.space, D.endpoint z ∈ (w.right.trans Q).source →
            (w.right.trans Q) (D.endpoint z) ∈ J.space →
              g ((w.right.trans Q) (D.endpoint z)) = z := by
  let p := step.projection ∘ step.inclusion
  have hp : Qm p := step.projection.continuous.comp step.inclusion.continuous
  have hne : (a : A) ≠ b := fun h ↦ hab (Subtype.ext h)
  have aRV := D.kj5 a.property b.property hne hpair
  have dhm : (a : A).1 ∉ sphere (0 : V1) 1 := by
    intro h
    have bG7 : (a : A) ∈ Rim := ⟨h, (hKs.subset a.property).2⟩
    exact ((D.e3c a a.property).mpr bG7).2 aRV
  obtain ⟨w, hal, hbr⟩ := step.dt3.eCO
    (fun z ↦ (step.cc7 z).1)
    (fun z ↦ (step.cc7 z).2) hpair
    (fun h ↦ hab (D.eDx.injective h))
  obtain ⟨k, hak⟩ := t.cover (D.endpoint a)
  let V := w.left.source ∩ p ⁻¹' (W ∩ interior (s.projection ⁻¹' R))
  have hV : IsOpen V := w.left.open_source.inter
    ((hW.inter isOpen_interior).preimage hp)
  obtain ⟨H, haH, hHV, _, hHz, adH, apQ⟩ :=
    afx.abfn K hK hKs D.iTS
      D.eDx (t.charts k) (fun l ↦ t.compatible l k)
      a dhm hak hV ⟨hal, haW, aRV⟩
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let T := H.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  have aw1 (l : t.Index) : (t.charts l).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    have h := (adV c.symm.toContinuousLinearMap.toContinuousAffineMap
      isOpen_univ).comp (apQ l).1
    exact h.mono ((t.charts l).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  let Q := w.left.symm.trans T
  have hleft (x : t.Carrier) (hx : x ∈ w.left.source) : w.left.symm (p x) = x :=
    (congrArg w.left.symm (congrFun w.aU2 x)).symm.trans (w.left.left_inv hx)
  have r8 (y : s.Carrier) (hy : y ∈ w.left.target) : p (w.left.symm y) = y :=
    (congrFun w.aU2 (w.left.symm y)).symm.trans (w.left.right_inv hy)
  have haQ : D.projected a ∈ Q.source := by
    refine ⟨?_, ?_⟩
    · change (step.projection ∘ step.inclusion) (D.endpoint a) ∈ w.left.target
      exact (congrFun w.aU2 (D.endpoint a)) ▸ w.left.map_source hal
    · change w.left.symm (p (D.endpoint a)) ∈ T.source
      rw [hleft _ hal]
      exact ⟨haH, mem_univ _⟩
  have hQW : Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) := by
    intro y hy
    have h := (hHV hy.2.1).1.2
    change p (w.left.symm y) ∈ W ∩ interior (s.projection ⁻¹' R) at h
    rw [r8 y hy.1] at h
    exact ⟨h.1, h.2, w.dIL.subset hy.1⟩
  have akn (l : s.Index) : (s.charts l).symm.trans Q ∈ jz V3 :=
    (kkb step) w.left (fun z _ ↦ congrFun w.aU2 z) T k
      (fun _ hz ↦ (hHV hz.1).2) (aw1 k) l
  have ajQ (l : t.Index) :
      (t.charts l).symm.trans (w.left.trans Q) ∈ jz V3 ∧
      (t.charts l).symm.trans (w.right.trans Q) ∈ jz V3 :=
    ⟨step.dhl w.left (fun z _ ↦ congrFun w.aU2 z) Q akn l,
      step.dhl w.right (fun z _ ↦ congrFun w.arF z) Q akn l⟩
  refine ⟨w, c, Q, hal, hbr, haQ, ?_, hQW, akn, ajQ, ?_, ?_, ?_⟩
  · change c.symm (H (w.left.symm (p (D.endpoint a)))) = 0
    rw [hleft _ hal, hHz, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQW hx).2.2 with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx ↦ hx.elim And.right And.right
  · intro y hy
    have hmem : y ∈ p '' (D.endpoint '' K.space ∩ w.left.source) ↔
        w.left.symm y ∈ D.endpoint '' K.space := by
      constructor
      · rintro ⟨x, ⟨hxK, hxL⟩, rfl⟩
        rwa [hleft _ hxL]
      · intro hx
        exact ⟨w.left.symm y, ⟨hx, w.left.map_target hy.1⟩, r8 _ hy.1⟩
    have hc : c (Q y) = H (w.left.symm y) := c.apply_symm_apply _
    rw [hc]
    exact hmem.trans (adH _ hy.2.1)
  · intro J hJ hJQ
    have eig : J.space ⊆ (w.right.trans Q).target := by
      intro z hz
      refine ⟨hJQ hz, ?_⟩
      change Q.symm z ∈ w.right.target
      rw [w.bG6]
      exact (hQW (Q.map_target (hJQ hz))).2.2
    obtain ⟨P, g, hP, hPs, hg, hgK, hright, hvalue⟩ :=
      D.iTS.egd K hK
        (fun x hx y hy hxy ↦ congrArg Subtype.val (D.eDx.injective
          (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
        (w.right.trans Q) (fun l ↦ (ajQ l).2) J hJ eig
    refine ⟨P, g, hP, hPs, hg, ?_, hgK, hright, hvalue⟩
    intro z hz v hv hgv
    exact (hright z hz).2.symm.trans ((congrArg ((w.right.trans Q) ∘ D.endpoint) hgv).trans
      (hright v hv).2)
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qf E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
local notation "V2" => (Fin 2 → ℝ)
theorem cVz (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (gamma : sphere (0 : V2) 1 ≃ₜ K.space) (kN : gamma.f8) :
    (∀ s ∈ K.faces, s.card ≤ 2) ∧
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t) ∧
    IsConnected K.space ∧
    (∀ v ∈ K.vertices, {t : Finset E | t ∈ K.faces ∧ t.card = 2 ∧ v ∈ t}.ncard = 2) ∧
    K.aiu = 0 := by
  classical
  obtain ⟨hdim, n, P, hPi, hP, _, hPs, hPf, _⟩ :=
    kiJ gamma kN K hK rfl
  have hconn : IsConnected K.space := by
    obtain ⟨g, hg, hgv⟩ := kN
    have himage : g '' sphere (0 : V2) 1 = K.space := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hgv ⟨x, hx⟩) ▸ (gamma ⟨x, hx⟩).property
      · intro hy
        let x := gamma.symm ⟨y, hy⟩
        exact ⟨x, x.property, (hgv x).symm.trans
          (congrArg Subtype.val (gamma.apply_symm_apply ⟨y, hy⟩))⟩
    rw [← himage]
    exact (isConnected_sphere (by simp) (0 : V2) zero_le_one).image g hg.continuousOn
  refine ⟨hdim, ?_, hconn, ?_, mMT K hK gamma kN⟩
  · intro s hs
    obtain ⟨j, hsj⟩ := ((hPf s).mp hs).2
    have hnext : j ≠ finRotate (n + 3) j := by
      intro h
      have hh : (1 : Fin (n + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
      have := congrArg Fin.val hh
      norm_num at this
    exact ⟨{P j, P (finRotate (n + 3) j)},
      (hPf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hPi.ne hnext), hsj⟩
  · intro v hv
    have hdegree := K.mTB hK P hP hPi hPs ⟨v, hv⟩
    rw [K.cpl, K.a7d] at hdegree
    simpa only [Finset.card_singleton, Finset.singleton_subset_iff] using hdegree
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Band" => m9 1 (1 / 8 : ℝ)
private theorem abeo :
    ∃ H : Band ≃ₜ c5x.carrier, H.f8 := by
  obtain ⟨C, hC, _⟩ := gU3
  obtain ⟨F, hF, hFv⟩ := hC
  let scale : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have gqd (x : V2 × ℝ) : scale x = (x.1, x.2 / 2) := by
    change (x.1, (1 / 2 : ℝ) * x.2) = _
    congr 1
    ring
  have lmW : Function.Injective scale := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [gqd, gqd] at h1 h2
    refine Prod.ext (show x.1 = y.1 from h1) ?_
    dsimp at h2
    linarith
  have hFi : InjOn F Band := by
    intro x hx y hy h
    exact congrArg Subtype.val (C.injective (Subtype.ext
      ((hFv ⟨x, hx⟩).trans (h.trans (hFv ⟨y, hy⟩).symm))))
  have himage : (scale ∘ F) '' Band = c5x.carrier := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Function.comp_apply, ← hFv ⟨x, hx⟩, gqd]
      have h := (C ⟨x, hx⟩).property
      exact ⟨h.1, by constructor <;> linarith [h.2.1, h.2.2]⟩
    · intro hy
      have ht : (y.1, 2 * y.2) ∈ Cyl :=
        ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
      let x := C.symm ⟨(y.1, 2 * y.2), ht⟩
      have hx : F x = (y.1, 2 * y.2) :=
        (hFv x).symm.trans (congrArg Subtype.val (C.apply_symm_apply _))
      refine ⟨x, x.property, ?_⟩
      rw [Function.comp_apply, hx, gqd]
      refine Prod.ext rfl ?_
      dsimp
      ring
  obtain ⟨H, hH, _⟩ := (hF.postcomp scale).akI
    (fun x hx y hy h ↦ hFi hx hy (lmW h))
  exact ⟨H.trans (Homeomorph.setCongr himage), hH.setCongr rfl himage⟩
variable {E : Type*} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
theorem aben (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (c : Band ≃ₜ K.space) (hc : c.f8) : K.aiu = 0 := by
  obtain ⟨H, hH⟩ := abeo
  let G := H.symm.trans c
  obtain ⟨g, hg, hgv⟩ := hH.symm.trans hc
  obtain ⟨S, hS, hSs, hSg⟩ := hg
  have hf : fF g S.space := ⟨S, hS, rfl, hSg⟩
  have hinj : InjOn g S.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hgv ⟨x, hSs.subset hx⟩).trans
        (hxy.trans (hgv ⟨y, hSs.subset hy⟩).symm))))
  have himage : g '' S.space = K.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hgv ⟨x, hSs.subset hx⟩]
      exact (G ⟨x, hSs.subset hx⟩).property
    · intro hy
      let x := G.symm ⟨y, hy⟩
      exact ⟨x, hSs.symm.subset x.property, (hgv x).symm.trans
        (congrArg Subtype.val (G.apply_symm_apply _))⟩
  have hdim := c5x.q67 S hSs.subset
  have htarget := hf.f7O hS hdim K himage.symm.subset
  exact (hf.e1V hS hK hdim htarget hinj himage).symm.trans
    (c5x.q68 S hS hSs)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem iSO
    {E F X ι : Type*} [Qf E] [Qj ℝ E]
    [Qf F] [Qj ℝ F] [FiniteDimensional ℝ F]
    [Qb X] [T2Space X]
    (e : ι → Qe X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (hb : 0 < b) (hbd : b < d)
    (A : Fin 2 → Set E) (c : ∀ k, m9 L d ≃ₜ A k)
    (f : E → X) (τ : C3 → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L))
      (u : Icc (-d) d),
      f (c k ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) =
        τ (a05 k u, s)) (j : Fin 2) :
    ∃ a : P2 → X,
      Topology.IsEmbedding (fun p : m9 L d ↦ a p) ∧
      e5 e a (m9 L d) ∧
      a '' m9 L d ⊆ τ '' aeU L d ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (aen L (by linarith) ((s : AddCircle (4 * L)), u)) =
          τ (cjd j ((u, max |(u : ℝ)| b), s))) ∧
      (∀ p : m9 L d, depth L p = -d → a p = f (c j p)) ∧
      (∀ p : m9 L d, depth L p = d → a p = f (c j.rev p)) := by
  obtain ⟨hτ', himage, bPQ⟩ := q5K e (by linarith) hd j τ hτ abD
  obtain ⟨aa, H, a, _, b3x, a3w, hH, haH, p8, _, b1k,
    aCa, _, _, _⟩ :=
    mUf e lV hd oT hb hbd true
      (τ ∘ cjd j) hτ' bPQ
  refine ⟨a, b3x, a3w, b1k.trans himage.subset, ?_, ?_, ?_⟩
  · intro s hs u
    rw [← hH ((s : AddCircle (4 * L)), u), haH, p8 s hs u]
    rfl
  · intro p hp
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [hp] at hsp
    let u : Icc (-d) d := ⟨-d, by constructor <;> linarith⟩
    have hcp : (⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩ : m9 L d) = p :=
      Subtype.ext hsp.symm
    have hh := (aCa s hs).1
    simp only [if_true, Function.comp_apply] at hh
    rw [kjt j d s |>.1] at hh
    exact (congrArg a hsp).trans (hh.trans ((hvalue j s hs u).symm.trans
      (congrArg (fun q ↦ f (c j q)) hcp)))
  · intro p hp
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [hp] at hsp
    let u : Icc (-d) d := ⟨d, by constructor <;> linarith⟩
    have hcp : (⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩ : m9 L d) = p :=
      Subtype.ext hsp.symm
    have hh := (aCa s hs).2
    simp only [if_true, Function.comp_apply] at hh
    rw [kjt j d s |>.2] at hh
    exact (congrArg a hsp).trans (hh.trans ((hvalue j.rev s hs u).symm.trans
      (congrArg (fun q ↦ f (c j.rev q)) hcp)))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mU2
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : E) (C : arZ e f S R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      c8 (ℝ × ℝ) (D.complex.m6 s).space
        ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      (D.complex.m6 s).space ∩ D.axis.space = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  have hp := D.axis.ala hs hps
  obtain ⟨x, y, C, hC, n8, mJ, aer⟩ := D.f9m p hp
  have bX1 : (D.inverse p : X) ∈ interior D.core := by
    apply D.bEi
    obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
    refine ⟨a, ha, ?_⟩
    exact (D.bgq _ (D.inverse p).property _
      ((D.aTX p (D.complex.vertices_subset_space (D.aKw hp))).trans hap.symm)).symm
  have cER : D.axis.jZ p ≤ D.complex.jZ p :=
    fun _ ht => ⟨D.aKw ht.1, D.aKw ht.2⟩
  have cMz (z : D.sample → ℝ × V3) (hz : z ∈ (D.axis.jZ p).space) :
      C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 :=
    ((mJ z (SimplicialComplex.zV cER hz)).mp
      (SimplicialComplex.zV (show D.axis.jZ p ≤ D.axis
        from fun _ ht => ht.1) hz)).2
  have gUX := (D.complex.dgd
    D.aJU D.homeomorph D.inverse D.aU4 (D.aKw hp) bX1 C.chart hC).1
  have ju : (D.axis.jZ p).n9 (fun z => C.chart (D.inverse z) 2) := by
    change (D.axis.jZ p).n9
      (((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).toContinuousAffineMap) ∘
        fun z => C.chart (D.inverse z))
    exact (show (D.axis.jZ p).n9 (fun z => C.chart (D.inverse z)) from
      fun t ht => n8 t (cER ht)).postcomp _
  have mU3 : InjOn (fun z => C.chart (D.inverse z) 2) (D.axis.jZ p).space := by
    intro z hz w hw he
    apply gUX (SimplicialComplex.zV cER hz)
      (SimplicialComplex.zV cER hw)
    ext j
    fin_cases j
    · exact (cMz z hz).1.trans (cMz w hw).1.symm
    · exact (cMz z hz).2.trans (cMz w hw).2.symm
    · exact he
  have hmax (t : Finset (D.sample → ℝ × V3)) (ht : t ∈ D.axis.faces) (hst : s ⊆ t) : t = s := by
    have bcP : t ∈ (D.axis.jZ p).faces :=
      ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
    have hbound := ju.cwR mU3 bcP
    exact (Finset.eq_of_subset_of_card_le hst (by simpa [hcard] using hbound)).symm
  let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
  refine ⟨x, y, C, hC, n8, mJ, aer,
    kjG D.complex D.homeomorph D.inverse
      D.aU4 (D.aKw hs) hcard hps bX1 C.chart hC n8, ?_⟩
  exact (D.complex.aQO D.axis D.aKw s).trans
    (D.axis.e12 hs hmax)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.kjK
    {E X ι : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qe X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (L : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hL : ∀ k, (L k).faces.Finite) (hLK : ∀ k, (L k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → E) (C : ∀ k, arZ e f S R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (L k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (L k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j)) :
    ∃ phi : Fin 2 → P2 → E,
      (∀ j, fF (phi j)
        (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ∈ S ∧
        f (phi j z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi j z)) = sigma (avw j z)) ∧
      (∀ k j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi j z ∈ (if label k j = 0 then (C k).left else (C k).right)) ∧
      (∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        phi j z ≠ phi j.rev z) ∧
      S ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
        (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) =
        (⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))))) ∧
      ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) →
        z.1 ≠ 0 → ∀ w ∈ S,
          f w = (D.inverse (sigma (avw j z)) : X) → w = phi j z := by
  classical
  have hex (j : Fin 2) (k : Fin (n + 2)) := D.mVc lP
    (L k) (hL k) (hLK k) (C k) (hLC k) (ht Fin.castSucc_lt_succ)
      sigma (oO k) (himage k) j (label k j)
      (fun z hz => (aae k j _ (aXB j hz)).mpr
        (gQ1 j hz))
  choose bb7 hPL hlocal using hex
  have hunique (j : Fin 2) (k : Fin (n + 2)) (z : P2)
      (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) (hne : z.1 ≠ 0)
      (w : E) (hw : w ∈ S)
      (hwf : f w = (D.inverse (sigma (avw j z)) : X)) :
      w = bb7 j k z := by
    have hval := hlocal j k z hz
    have hpoint : f (bb7 j k z) ∈ (C k).chart.source := by
      rw [hval.2.2.1]
      exact hLC k (himage k (aXB j hz))
    have hnot : (avw j z).1 ∉ alP j.rev := by
      rw [bBn _ (aXB j hz).1]
      fin_cases j <;> simpa [aVY, Fin.rev] using hne
    have hc : (C k).chart (f (bb7 j k z)) (label k j.rev).castSucc ≠ 0 := by
      rw [hval.2.2.1]
      exact fun h => hnot ((aae k j.rev _ (aXB j hz)).mp h)
    have hc' : (C k).chart (f (bb7 j k z)) 0 ≠ 0 ∨
        (C k).chart (f (bb7 j k z)) 1 ≠ 0 := by
      by_cases h : label k j.rev = 0
      · left
        simpa [h] using hc
      · right
        have h' : label k j.rev = 1 := by omega
        simpa [h'] using hc
    exact ((C k).mVb hval.1 hw hpoint
      (hval.2.2.1.trans hwf.symm) hc').symm
  have a7D (j : Fin 2) := mVd f
    (fun z => (D.inverse (sigma (avw j z)) : X)) t ht (bb7 j)
      (hPL j) (fun k z hz => (hlocal j k z hz).1)
      (fun k z hz => (hlocal j k z hz).2.2.1) (hunique j)
  choose phi aDI dJj d5a iTu using a7D
  refine ⟨phi, aDI, ?_, ?_, ?_, ?_, ?_⟩
  · intro j z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    refine ⟨d5a j hz, iTu j z hz, ?_⟩
    rw [dJj j k z hz']
    exact (hlocal j k z hz').2.2.2.1
  · intro k j z hz
    rw [dJj j k z hz]
    exact (hlocal j k z hz).2.1
  · intro j z hz heq
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    have hmem := (hlocal j k z hz').2.1
    have hmem' := (hlocal j.rev k z hz').2.1
    rw [← dJj j k z hz'] at hmem
    rw [← dJj j.rev k z hz'] at hmem'
    have ae0 : label k j ≠ label k j.rev := by
      intro h
      have hh := (label k).injective h
      fin_cases j <;> simp [Fin.rev] at hh
    by_cases h : label k j = 0
    · have h' : label k j.rev ≠ 0 := fun h' => ae0 (h.trans h'.symm)
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem (heq ▸ hmem')
    · have h' : label k j.rev = 0 := by omega
      simp only [h, h', if_pos, if_false] at hmem hmem'
      exact (C k).disjoint.notMem_of_mem_left hmem' (heq ▸ hmem)
  · ext w
    constructor
    · rintro ⟨hw, z, hz, hzf⟩
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      have hz' : z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
      have hpoint : (D.inverse (sigma z) : X) ∈ (C k).chart.source :=
        hLC k (himage k hz')
      have bfn := (C k).aS1.subset
        ⟨hw, show f w ∈ (C k).chart.source from hzf ▸ hpoint⟩
      have hcase (ell : Fin 2)
          (f9C : w ∈ (if ell = 0 then (C k).left else (C k).right)) :
          w ∈ ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
        let j := (label k).symm ell
        have hj : label k j = ell := (label k).apply_symm_apply ell
        have jU : (C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 := by
          rw [hj]
          fin_cases ell
          · exact ((C k).blR _ hpoint).mp ⟨w, f9C, hzf.symm⟩ |>.1
          · exact ((C k).blS _ hpoint).mp ⟨w, f9C, hzf.symm⟩ |>.1
        obtain ⟨u, hu, huz⟩ := q6o j hz'
          ((aae k j z hz').mp jU)
        have hu' : u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) :=
          ⟨hu.1, (ht.monotone (Fin.zero_le _)).trans hu.2.1,
            hu.2.2.trans (ht.monotone (Fin.le_last _))⟩
        have hwf : f w = (D.inverse (sigma (avw j u)) : X) := by
          rw [huz]
          exact hzf.symm
        have hwu := (hlocal j k u hu).2.2.2.2 w (by simpa only [hj] using f9C) hwf
        exact mem_iUnion.mpr ⟨j, u, hu', (dJj j k u hu).trans hwu.symm⟩
      exact bfn.elim (hcase 0) (hcase 1)
    · intro hw
      obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hw
      exact ⟨d5a j hu, avw j u, aXB j hu,
        (iTu j u hu).symm⟩
  · intro j z hz hne w hw hwf
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    have hz' : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) := ⟨hz.1, hk⟩
    exact (hunique j k z hz' hne w hw hwf).trans (dJj j k z hz').symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe w z
open Set Metric Geometry
open PoincareMT.aY PoincareMT.aY.dO
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {M : Type w} {ι : Type z} [Qb M]
  {e : ι → Qe M V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
  {r : M → ℝ} {C : Set M}
structure bY0 (st : Stage e S f r C) (R : Set M) where
  region : Set st.Carrier
  compact : Qp region
  domain : j3 st.charts region
  ayI : st.af8 '' S.space ⊆ region
  fvz : region ⊆ st.projection ⁻¹' R
  ki2 : ∀ u ∈ S.space, f u ∈ frontier R → st.af8 u ∈ frontier region
  endpoint : C(region, region)
  deformation : (ContinuousMap.id region).HomotopyRel endpoint
    (Subtype.val ⁻¹' (st.af8 '' S.space))
  ci6 : range endpoint = Subtype.val ⁻¹' (st.af8 '' S.space)
  sample : Finset region
  graph : st.Carrier → (sample → ℝ × V3)
  b7Y : Qm graph
  dYd : ∀ i, k7 (graph ∘ (st.charts i).symm) (st.charts i).target
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  boundary : SimplicialComplex ℝ (sample → ℝ × V3)
  finite : complex.faces.Finite
  boundary_le : boundary ≤ complex
  ki3 : ∀ s ∈ complex.faces,
    (∀ v ∈ s, v ∈ boundary.vertices) → s ∈ boundary.faces
  image : complex.space = graph '' region
  bM0 : boundary.space = graph '' frontier region
  homeomorph : region ≃ₜ complex.space
  bnB : ∀ x : region, (homeomorph x : sample → ℝ × V3) = graph x
  inverse : (sample → ℝ × V3) → region
  aU4 : ∀ x : complex.space, (inverse x : st.Carrier) = (homeomorph.symm x : st.Carrier)
  bbs : e5 st.charts (fun z => (inverse z : st.Carrier)) complex.space
  stars : ∀ p ∈ complex.vertices, ∃ B : Qe st.Carrier V3,
    MapsTo (fun z => (inverse z : st.Carrier)) (complex.jZ p).space B.source ∧
    (∀ i, (st.charts i).symm.trans B ∈ jz V3) ∧
    (complex.jZ p).n9 (fun z => B (inverse z)) ∧
    (B.source ⊆ region ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ region ↔ 0 ≤ ell (B y))
  ki4 :
    letI : Fintype complex.vertices := (complex.asy finite).fintype
    let A := complex.lJ.toPreAbstractSimplicialComplex
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + 1
  gUF :
    letI : Fintype boundary.vertices :=
      (boundary.asy (finite.subset boundary_le)).fintype
    let A := boundary.lJ.toPreAbstractSimplicialComplex
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
        Module.finrank (ZMod 2) (LinearMap.range (apR A)) + 2 ∧
      Module.finrank (ZMod 2) (LinearMap.ker (apR A).dualMap) ≤
        Module.finrank (ZMod 2) (LinearMap.range (ak5 A).dualMap) + 2 ∧
      Module.finrank (ZMod 2)
        (Submodule.Subquotient (LinearMap.ker (apR A).dualMap)
          (LinearMap.range (ak5 A).dualMap)) ≤ 2
theorem Stage.abav (st : Stage e S f r C)
    (hS : S.faces.Finite) (hsource : S.space = afx.source)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hr : Qm r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (j8 : ∀ x ∈ C, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ r x = 0)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qe M V3),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (hinj : Function.Injective (fun u : Q2 => f (afx.endpoint false, u)))
    (cW : ∀ u : Q2, f (afx.endpoint false, u) ∈ frontier R)
    (yP : ∀ (Y : Type w) [Qb Y] [T2Space Y] [Qv Y]
      (p : Y → st.Carrier), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ negative : C(Q2, Y),
        (∀ u, p (negative u) = st.af8 (afx.endpoint false, u)) → False) :
    Nonempty (bY0 st R) := by
  classical
  obtain ⟨z, c, _, _, _, _, hN, _, hDN, dIJ, bDX, _⟩ :=
    st.mO1 hS hfR hR hr aYp j8 hzero fq
  let N : Set st.Carrier := {x | st.projection x ∈ R ∧ c ≤ z x}
  have hNR : N ⊆ st.projection ⁻¹' R := fun _ hx => hx.1
  obtain ⟨a, H, ha, _⟩ := dIJ
  have heN : j3 st.charts N := ⟨st.cover, st.compatible, hN.isClosed, bDX⟩
  obtain ⟨p, F, K0, A0, J0, hFc, akw, hK0, hA0, _, aGr, cyE, hJ0, _, r8⟩ :=
    OpenPartialHomeomorph.dXB
      st.charts st.compatible st.cover hN bDX
  let u0 : Q2 := acZ 0
  let v0 : S.space := ⟨(afx.endpoint false, u0), hsource.symm.subset
    ⟨sphere_subset_closedBall (afx.aOb false), u0.property⟩⟩
  obtain ⟨K, A, J, g, hK, _, hA, hKs, hAs, _, hJF, _, hg, abw, ac6, _⟩ :=
    mPY heN S hS st.dYG v0
      (image_subset_iff.mp hDN) F akw K0 A0 hK0 hA0 aGr cyE J0 hJ0 r8
  obtain ⟨K', B, hK', J', hsub, gSa, hBs, dI0, hJ', hg', ehq, hrank⟩ :=
    st.abaM hsource hinj hDN H
      (fun y => ha.subset (mem_range_self y)) K (A 0) hK (hA 0).1 J F g hJF hg akw
      (by
        intro p hp
        obtain ⟨B, hB, lV, bG5, hreg⟩ := ac6 p hp
        exact ⟨B, hB, bG5, lV, hreg⟩) yP
  let : Fintype K'.vertices := (K'.asy hK').fintype
  let : Fintype B.vertices := (B.asy (hK'.subset gSa)).fintype
  have a8c : B.space = F '' frontier N := hBs.trans hAs
  have ehU := st.ki5
    hN.isClosed hDN hNR v0.property (cW u0) a H ha
    K' hK' B gSa dI0 J' F g hJ' hg' a8c
    (by
      intro p hp
      obtain ⟨B, hB, bG5, _, hreg⟩ := ehq p hp
      exact ⟨B, hB, bG5, hreg⟩) hrank
  exact ⟨{
    region := N
    compact := hN
    domain := heN
    ayI := hDN
    fvz := hNR
    ki2 := fun u hu hfu =>
      st.gTz hN.isClosed hDN hNR hu hfu
    endpoint := a
    deformation := H
    ci6 := ha
    sample := p
    graph := F
    b7Y := hFc
    dYd := akw
    complex := K'
    boundary := B
    finite := hK'
    boundary_le := gSa
    ki3 := dI0
    image := hsub.aaN.trans hKs
    bM0 := a8c
    homeomorph := J'
    bnB := hJ'
    inverse := g
    aU4 := hg'
    bbs := hsub.aaN.symm ▸ abw
    stars := fun p hp => by
      obtain ⟨B, hB, bG5, lV, hreg⟩ := ehq p hp
      exact ⟨B, hB, lV, bG5, hreg⟩
    ki4 := hrank
    gUF := ehU }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mU5
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (n8 : (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (j : Fin 2)
    (aer : ((D.complex.jZ p).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ p).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    let N := (D.complex.jZ p).ayT
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
    letI : Fintype N.faces := ((D.complex.jZ p).bUR _
      (SimplicialComplex.bnr D.aJU p)).fintype
    ∃ t ∈ N.faces, ∃ u ∈ N.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      c8 ℝ (N.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (N.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((N.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      (N.m6 s).space = (D.complex.m6 s).space ∩
        {z | C.chart (D.inverse z) j.castSucc = 0} ∧
      (N.m6 s).space ∩
          ((D.complex.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
      (N.m6 s).space =
        segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  let K := D.complex.jZ p
  let N := K.ayT
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  have dez : N.faces.Finite := K.bUR _
    (SimplicialComplex.bnr D.aJU p)
  let : Fintype N.faces := dez.fintype
  have hNK : N ≤ K := K.ciX _
  have hKD : K ≤ D.complex := fun _ ht => ht.1
  have bUJ : N.jZ p ≤ K := fun _ ht => hNK ht.1
  have hNk := SimplicialComplex.zV hNK
  have hKk := SimplicialComplex.zV hKD
  have hp := D.axis.ala hs hps
  have hpK : p ∈ D.complex.vertices := D.aKw hp
  have hsK : s ∈ K.faces := ⟨D.aKw hs, by
    simpa only [Finset.insert_eq_of_mem hps] using D.aKw hs⟩
  have hsN : s ∈ N.faces := by
    refine ⟨hsK, fun v hv => ?_⟩
    have hzero := (mJ v (K.subset_space hsK hv)).mp (D.axis.subset_space hs hv)
    refine ⟨hzero.1, ?_⟩
    fin_cases j
    · exact hzero.2.1
    · exact hzero.2.2
  have hpN : p ∈ N.vertices := N.ala hsN hps
  have aJo := hNk (N.vertices_subset_space hpN)
  have hpzero := (mJ p aJo).mp (D.axis.vertices_subset_space hp)
  have bX1 : (D.inverse p : X) ∈ interior D.core := by
    apply D.bEi
    obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
    exact ⟨a, ha, (D.bgq _ (D.inverse p).property _
      ((D.aTX p (D.complex.vertices_subset_space hpK)).trans hap.symm)).symm⟩
  obtain ⟨edI, ⟨O, hOo, hpO, hOC, hOK⟩, _⟩ :=
    D.complex.dgd D.aJU
      D.homeomorph D.inverse D.aU4 hpK bX1 C.chart hC
  let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj j.rev.castSucc).prod
    (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
  let a : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = j.castSucc then 0 else
      if k = j.rev.castSucc then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let shift : V3 →ᴬ[ℝ] V3 := ContinuousAffineMap.id ℝ V3 -
    ContinuousAffineMap.const ℝ V3 (C.chart (D.inverse p))
  let ell : (D.sample → ℝ × V3) → P2 :=
    fun z => r (C.chart (D.inverse z) - C.chart (D.inverse p))
  have hra (w : P2) : r (a w) = w := by fin_cases j <;> simp [r, a]
  have ha0 : a 0 = 0 := by ext k; fin_cases j <;> fin_cases k <;> simp [a]
  have haz (w : P2) : a w j.castSucc = 0 := by fin_cases j <;> simp [a]
  have hpz : C.chart (D.inverse p) j.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have hNz (z : D.sample → ℝ × V3) (hz : z ∈ (N.jZ p).space) :
      C.chart (D.inverse z) j.castSucc = 0 :=
    (aer.subset (SimplicialComplex.zV
      (show N.jZ p ≤ N from fun _ ht => ht.1) hz)).2.2
  have hell : (N.jZ p).n9 ell :=
    ((show (N.jZ p).n9 (fun z => C.chart (D.inverse z)) from
      fun t ht => n8 t (bUJ ht)).postcomp shift).postcomp r
  have ccn : InjOn ell (N.jZ p).space := by
    intro z hz w hw he
    apply edI (SimplicialComplex.zV bUJ hz)
      (SimplicialComplex.zV bUJ hw)
    have he0 := congrArg Prod.fst he
    have he1 := congrArg Prod.snd he
    change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc =
      C.chart (D.inverse w) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc at he0
    change C.chart (D.inverse z) 2 - C.chart (D.inverse p) 2 =
      C.chart (D.inverse w) 2 - C.chart (D.inverse p) 2 at he1
    have dbo := sub_left_inj.mp he0
    have eXU := sub_left_inj.mp he1
    ext k
    fin_cases j <;> fin_cases k
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact dbo
    · exact eXU
    · exact dbo
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact eXU
  obtain ⟨eta, jh, cQ⟩ := N.b3e dez hpN
  let U := O ∩ interior R ∩ D.graph ⁻¹' ball p eta
  have hUo : IsOpen U := (hOo.inter isOpen_interior).inter
    (isOpen_ball.preimage D.b7Y)
  have hpU : (D.inverse p : X) ∈ U :=
    ⟨⟨hpO, lP (D.inverse p).property⟩,
      by change D.graph (D.inverse p) ∈ ball p eta
         rw [D.aTX p (D.complex.vertices_subset_space hpK)]
         exact mem_ball_self jh⟩
  let b : X → V3 := fun z => C.chart z - C.chart (D.inverse p)
  have hbU : IsOpen (b '' U) := by
    have heq : b '' U = (Homeomorph.subRight (C.chart (D.inverse p))) '' (C.chart '' U) := by
      rw [image_image]; rfl
    rw [heq]
    exact (Homeomorph.subRight _).isOpenMap _
      (C.chart.isOpen_image_of_subset_source hUo (fun _ hz => hOC hz.1.1))
  let W := a ⁻¹' (b '' U)
  have hWo : IsOpen W := hbU.preimage a.continuous
  have hW0 : (0 : P2) ∈ W := ⟨D.inverse p, hpU, by simp [b, ha0]⟩
  have cCD : W ⊆ ell '' (N.jZ p).space := by
    rintro w ⟨z, hz, hbz⟩
    obtain ⟨v, hvK, hvz⟩ := hOK hz.1.1
    change (D.inverse v : X) = z at hvz
    have hgv : D.graph z = v := by rw [← hvz, D.aTX v (hKk hvK)]
    have hvR : (D.inverse v : X) ∈ R := hvz.symm ▸ interior_subset hz.1.2
    have aom : C.chart (D.inverse v) j.castSucc = 0 := by
      have he := congrArg (fun q : V3 => q j.castSucc) hbz
      simpa only [b, Pi.sub_apply, hpz, sub_zero, haz, hvz] using he
    have hvN : v ∈ N.space := aer.symm.subset ⟨hvK, hvR, aom⟩
    refine ⟨v, cQ ⟨hvN, hgv ▸ hz.2⟩, ?_⟩
    change r (C.chart (D.inverse v) - C.chart (D.inverse p)) = w
    rw [hvz]
    change r (b z) = w
    rw [hbz, hra]
  have iTn : ell p = 0 := by simp [ell, r]
  have hint : ell p ∈ interior (ell '' (N.jZ p).space) := by
    rw [iTn]
    exact interior_maximal cCD hWo hW0
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI⟩ :=
    N.iTo hsN (by simpa using hcard) hps ell hell ccn hint
  have bLB := N.mSV hsN ht hu hst hsu htu hI hmI
  let J := D.complex.m6 s
  have hND : N ≤ D.complex := le_trans hNK hKD
  have bpr : J.space ⊆ K.space := by
    intro z hz
    have hzV := SimplicialComplex.zV
      (D.complex.a04 (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.bHa hpK hv
    exact K.convexHull_subset_space hw (hvw hzv)
  have hzero : (N.m6 s).space = J.space ∩
      {z | C.chart (D.inverse z) j.castSucc = 0} := by
    rw [← D.complex.aQO N hND s]
    ext z
    constructor
    · rintro ⟨hz, hzN⟩
      exact ⟨hz, (aer.subset hzN).2.2⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, aer.symm.subset ⟨bpr hz,
        interior_subset (lP (D.inverse z).property), hz0⟩⟩
  have fq : (N.m6 s).space ∩
      (J.link (s.centroid ℝ id)).space = {t.centroid ℝ id, u.centroid ℝ id} := by
    rw [← J.cEv (N.m6 s)
      (D.complex.bG0 N hND s) (s.centroid ℝ id)
      (N.bpt hsN)]
    exact hbI
  have bb5 : s ∈ (N.jZ p).faces :=
    ⟨hsN, by simpa only [Finset.insert_eq_of_mem hps] using hsN⟩
  have bcP : t ∈ (N.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have eDr : u ∈ (N.jZ p).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have hsign := hell.cWc ccn bb5 bcP eDr
    (by simpa using hcard) htc huc hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
    (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
    (by
      intro z hzs
      change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc = 0
      have cmo := (mJ z (K.subset_space hsK hzs)).mp (D.axis.subset_space hs hzs)
      fin_cases j <;> simp_all)
  have aeH : C.chart (D.inverse p) j.rev.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.2
    · exact hpzero.2.1
  change
    (C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc) ∨
    (0 < C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc ∧
      C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0) at hsign
  simp only [aeH, sub_zero] at hsign
  rcases hsign with hsign | hsign
  · refine ⟨t, ht, u, hu, hst, hsu, ?_, ?_, htu, ?_, hI, hmI, hbI, hzero, fq,
      hsign.1, hsign.2, bLB⟩
    · simpa using htc
    · simpa using huc
    · intro v hv hsv hvc
      exact hco v hv hsv (by simpa using hvc)
  · refine ⟨u, hu, t, ht, hsu, hst, ?_, ?_, htu.symm, ?_, ?_, ?_, ?_, hzero, ?_,
      hsign.2, hsign.1, ?_, ?_⟩
    · simpa using huc
    · simpa using htc
    · intro v hv hsv hvc
      exact (hco v hv hsv (by simpa using hvc)).symm
    · simpa only [pair_comm] using hI
    · simpa only [pair_comm] using hmI
    · simpa only [pair_comm] using hbI
    · simpa only [pair_comm] using fq
    · simpa only [union_comm] using bLB.1
    · simpa only [inter_comm] using bLB.2
open Classical in
theorem anD.mU6
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : V2) (C : aU6 e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      c8 P2 (D.complex.m6 s).space
        ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      (D.complex.m6 s).space ∩ D.axis.space = {s.centroid ℝ id} ∧
      ∀ j : Fin 2,
        let N := (D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
        letI : Fintype N.faces := ((D.complex.jZ p).bUR _
          (SimplicialComplex.bnr D.aJU p)).fintype
        ∃ t ∈ N.faces, ∃ u ∈ N.faces,
          s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
          (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
          c8 ℝ (N.m6 s).space
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          s.centroid ℝ id ∈ (N.m6 s).space \
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          ((N.m6 s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          (N.m6 s).space = (D.complex.m6 s).space ∩
            {z | C.chart (D.inverse z) j.castSucc = 0} ∧
          (N.m6 s).space ∩
              ((D.complex.m6 s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
          0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
          (N.m6 s).space =
            segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
          segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA⟩ := D.mU2 s hs hcard p hps
  exact ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA,
    fun j => D.mU5 lP s hs hcard p hps C hC n8 mJ j (aer j)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qe X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem mXY.f9h
    (D : aT0 old i) [Fintype D.complex.faces]
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = (D.marks (.inr 2)).vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (C : mXY D p) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool)
      (sigma : C3 → D.sample → ℝ × V3),
      frame 0 = (fun _ ↦ true) ∧
      closing = gVA (C.left 0) (C.right (Fin.last (n + 2)))
        (frame 0) (frame (Fin.last (n + 2))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.ai9 (D.marks (.inr 2))).space ∧
      (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔
          (x : C3).1 ∈ alP k) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
        (D.marks (.inr 2)).space ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            bcX closing (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            bcX closing (y : C3).1 = (x : C3).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have aeH (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have fO : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (D.complex.m6 {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (D.complex.m6 {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let bJ5 := (D.complex.m6
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨kS, lZ, _, _, acH, _, _, hcover⟩ :=
    D.complex.gQ2 (D.marks (.inr 2))
      (D.bh6 (.inr 2)).1 (D.bh6 (.inr 2)).2.2 p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map.f8 ∧ ∀ x,
          (map x : D.sample → ℝ × V3) = C.map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map, hm, hv⟩ :=
      kcu (C.map j) (C.dIX j) (j.val : ℝ)
    have hsource : oN ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        oN ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map' := (Homeomorph.setCongr hsource.symm).trans (map.trans (Homeomorph.setCongr rfl))
    refine ⟨map', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps e0h b3a using hmaps
  have j4 (j : Fin (n + 2)) (x : oN) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc (azU (C.right j.castSucc) x) := by
    rw [b3a]
    convert C.upper j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have jG (j : Fin (n + 2)) (x : oN) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc (azU (C.left j.succ) x) := by
    rw [b3a]
    have h := C.lower j.succ x
    rw [aeH] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2)) (azU (C.left 0) x) := by
    rw [b3a]
    have h := C.lower 0 x
    rw [fO] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2))
          (azU (C.right (Fin.last (n + 2))) x) := by
    rw [b3a]
    convert C.upper (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, hPL, hval, himage, abD⟩ :=
    qNb t ht B J
      (fun j ↦ C.joint j.castSucc) (fun j ↦ C.dIY j.castSucc) maps e0h
      (fun j ↦ C.right j.castSucc) (fun j ↦ C.left j.succ)
      (C.left 0) (C.right (Fin.last (n + 2))) (fun _ ↦ true)
      (by intro j; simpa only [J, B, hsucc] using kS j)
      j4 jG bJ5 (C.joint (Fin.last (n + 2)))
      (by simpa only [bJ5, B, hlast] using lZ) a1l hlast' acH
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by
    simp [t]
  have aqP (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.bpv
    simpa only [htime.1, htime.2] using x.property.2
  have aer (k : Fin 2) (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (D.marks (.inr k.castSucc)).space ↔ (x : C3).1 ∈ alP k := by
    obtain ⟨j, hj⟩ := aqP x
    let y : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, b3a]
    exact (C.cwv j k _).symm.trans (mEb (frame j) k _)
  have mJ (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0) := by
    obtain ⟨j, hj⟩ := aqP x
    let y : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, b3a, ← C.axis]
    change bcX (frame j) (x : C3).1 = (0, 0) ↔ _
    simpa only [e0i] using
      (bcX (frame j)).injective.eq_iff
        (a := (x : C3).1) (b := (0, 0))
  have bgY : sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
      (D.complex.ai9 (D.marks (.inr 2))).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  refine ⟨frame, closing, sigma, hf0, hc, ?_, bgY, aer, mJ, ?_, ?_⟩
  · simpa only [htime.1, htime.2] using hPL
  · let _ : Fintype (D.marks (.inr 2)).faces := (D.bh6 (.inr 2)).2.1.fintype
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mJ ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := D.complex.c4t
        (D.bh6 (.inr 2)).1 hz
      obtain ⟨x, hx, rfl⟩ := bgY.symm.subset hzN
      have hx0 := (mJ ⟨x, hx⟩).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  · rw [htime.1, htime.2] at abD
    exact abD
theorem aT0.abjR
    (D : aT0 old i) (lP : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (n : ℕ) (closing : Fin 2 → Bool) (sigma : C3 → D.sample → ℝ × V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.ai9 (D.marks (.inr 2))).space ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) D.complex.space ∧
      (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔
          (x : C3).1 ∈ alP k) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
        (D.marks (.inr 2)).space ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            bcX closing (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            bcX closing (y : C3).1 = (x : C3).1) := by
  classical
  let _ : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨n, p, hpi, hpv, hpf, ⟨C⟩⟩ := D.abjI lP P hP hPi hPs
  obtain ⟨_, closing, sigma, _, _, hPL, himage, aer, mJ, bQM, abD⟩ :=
    C.f9h D p hpi hpv hpf
  refine ⟨n, closing, sigma, hPL, himage, ?_, aer, mJ, bQM, abD⟩
  intro x hx
  have hN := himage.subset (mem_image_of_mem sigma hx)
  have hsub := zV (D.complex.bJ4 (D.marks (.inr 2))) hN
  exact D.complex.azA.aaN ▸ hsub
theorem anM.abjS
    (old : anM e f R) {i : old.Index}
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (nP : Fin 2 → ℕ) (Pj : ∀ j, Polygon V2 (nP j + 3)),
      (∀ j, (Pj j).vH) ∧ (∀ j, Function.Injective (Pj j)) ∧
      ∀ j, (Pj j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i) := by
  classical
  obtain ⟨g, hg, ag6⟩ := old.dI9
  have hsub : P.boundary ℝ ⊆ aac f (closedBall (0 : V2) 1) :=
    hPs ▸ old.aDw i
  have hinj : InjOn g (P.boundary ℝ) := by
    intro x hx y hy hxy
    have hp : old.ae4 ⟨x, hsub hx⟩ = old.ae4 ⟨y, hsub hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (old.ae4.injective hp)
  obtain ⟨k, Q, hQi, hQ, hQs⟩ := P.brO hP hPi hg hsub hinj
  let d := old.ae4.aqz (old.aDw i)
    (old.aDw (old.mate i)) (old.iR4 i)
  have hval (x : old.pieces i) : g x = (d x : V2) :=
    (ag6 ⟨x, old.aDw i x.property⟩).symm
  have himage : g '' old.pieces i = old.pieces (old.mate i) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hval ⟨y, hy⟩]
      exact (d ⟨y, hy⟩).property
    · intro hx
      refine ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property, ?_⟩
      rw [hval, d.apply_symm_apply]
  have abjT : Q.boundary ℝ = old.pieces (old.mate i) := by
    rw [hQs, hPs, himage]
  let nP : Fin 2 → ℕ := ![m, k]
  let Pj : ∀ j, Polygon V2 (nP j + 3) := Fin.cases P (Fin.cases Q (fun j ↦ j.elim0))
  refine ⟨nP, Pj, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hP
    · exact hQ
  · intro j
    fin_cases j
    · exact hPi
    · exact hQi
  · intro j
    fin_cases j
    · exact hPs
    · exact abjT
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem cEJ.aa8d
    {E : Type*} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {A L : SimplicialComplex ℝ E} [Fintype A.faces]
    (hLA : L ≤ A)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    {n : ℕ} {p : Fin (n + 3) → E} (hpi : Function.Injective p)
    (hpv : range p = L.vertices)
    (hpf : ∀ s : Finset E, s ∈ L.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (D : cEJ A L p) :
    ∃ c : m9 1 (1 / 8) ≃ₜ (A.ai9 L).space,
      c.f8 ∧ c.symm.f8 ∧
      (∀ x : m9 1 (1 / 8), (c x : E) ∈ L.space ↔ depth 1 x = 0) ∧
      ∃ sigma : P2 × ℝ → E,
        fF sigma (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) ∧
        sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) =
          (A.ai9 L).space ∧
        ∀ (s : ℝ) (_hs : s ∈ Icc 0 4) (u : Icc (-(1 / 8 : ℝ)) (1 / 8)),
          (c ⟨aen 1 (by norm_num) ((s : AddCircle (4 * (1 : ℝ))), u),
            _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : E) =
            sigma ((0, 8 * (u : ℝ)), ((n : ℝ) + 3) / 4 * s) := by
  classical
  let B := fun j ↦ (A.m6 {p j}).space
  let J := fun j ↦ (A.m6 {p j, p (finRotate (n + 3) j)}).space
  obtain ⟨hadj, lZ, _, _, acH, _, _, hcover⟩ :=
    A.gQ2 L hLA kL p hpi hpv hpf
  have hnext (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hh
      omega
  have hadj' (j : Fin (n + 2)) : B j.castSucc ∩ B j.succ = J j.castSucc := by
    simpa only [B, J, hnext] using hadj j
  have cmT : B 0 ∩ B (Fin.last (n + 2)) = J (Fin.last (n + 2)) := by
    simpa only [B, J, finRotate_last] using lZ
  obtain ⟨sigma, oO, himage, ae5, abD⟩ :=
    q3v B J D.joint D.map D.dIX D.lower D.upper hadj' cmT acH
  have mJ := q3w B D.map sigma ae5 L.space D.axis
  obtain ⟨c, hc, hci, p8, lP⟩ :=
    q3x sigma oO abD L.space mJ
  have htarget : sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) =
      (A.ai9 L).space := himage.trans hcover
  let c' := c.trans (Homeomorph.setCongr htarget)
  have hc' : c'.f8 := by
    obtain ⟨f, hf, hval⟩ := hc
    exact ⟨f, hf, hval⟩
  exact ⟨c', hc', hc'.symm, lP, sigma, oO, htarget, p8⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aa8b
    {R S : Set V3} (hR : IsCompact R)
    (he : j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : sphere (0 : V2) 1 ≃ₜ S) (kN : gamma.f8) :
    ∃ (A L : SimplicialComplex ℝ V3) (hA : A.faces.Finite) (_hL : L.faces.Finite)
      (n : ℕ) (P : Polygon V3 (n + 3)),
      A.space = frontier R ∧ L.space = S ∧ L ≤ A ∧
      (∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces) ∧
      Function.Injective P ∧ P.vH ∧ range P = L.vertices ∧
      P.boundary ℝ = L.space ∧
      (∀ s : Finset V3, s ∈ L.faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {P j, P (finRotate (n + 3) j)}) ∧
      (letI : Fintype A.faces := hA.fintype
       Nonempty (cEJ A L P) ∧
         ∃ U : Set V3, IsOpen U ∧ S ⊆ U ∧
           U ∩ frontier R ⊆ (A.ai9 L).space) := by
  classical
  obtain ⟨K, A, L, hK, hAK, hLA, _, hAs, hLs, _, kL, ac6, _, hpure, u6, abz⟩ :=
    aa7J hR he hS gamma kN
  have hA : A.faces.Finite := hK.subset hAK
  have hL : L.faces.Finite := hA.subset hLA
  let : Fintype A.faces := hA.fintype
  let : Fintype L.faces := hL.fintype
  obtain ⟨number, sign, aBt, hcancel⟩ := aa8c
    K A hAK hA R hAs.subset ac6
  obtain ⟨aIs, n, P, hPi, hP, hPv, hPs, hPf, _⟩ :=
    kiJ gamma kN L hL hLs
  have cjc (s : Finset V3) (hs : s ∈ A.faces) :
      ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t := by
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have k9 (s : Finset V3) (hs : s ∈ A.faces) (hsc : s.card = 2) :
      {t : Finset V3 | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    have h := u6 s hs hsc
    simpa only [A.a7d, hsc] using h
  have b4q (t : Finset V3) (ht : t ∈ A.faces) (hv : ∀ v ∈ t, v ∈ L.vertices) :
      t ∈ L.faces := kL t (hAK ht) hv
  have dIW (v : V3) (hv : v ∈ L.vertices) : IsConnected (A.link v).space := by
    simpa only [A.aYo] using abz v (hLA hv)
  refine ⟨A, L, hA, hL, n, P, hAs, hLs, hLA, b4q, hPi, hP, hPv, hPs, hPf,
    mSS A L hLA cjc k9 b4q aIs dIW
      number sign aBt hcancel P hPi hPv hPf, ?_⟩
  obtain ⟨U, hU, hLU, hUA⟩ := A.f5U hLA
  exact ⟨U, hU, hLs ▸ hLU, hAs ▸ hUA⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qe M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
  {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
  {old : aSq t R wS base aEH}
theorem bny.aa1n
    (data : bny step old)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (a b : D2) (hab : a ≠ b) (bG7 : (a : V2) ∈ Q2)
    (hpair : step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)))
    (U : Set s.Carrier) (hU : IsOpen U)
    (haU : step.projection (step.inclusion (data.initial.map a)) ∈ U) :
    ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (Small : Set t.Carrier),
      Qm (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
      Qm (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ i j, (t.charts i).symm.trans
        ((G 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      (∀ u, EqOn (G u) id ((step.projection ∘ step.inclusion) ⁻¹' U)ᶜ) ∧
      Qp Small ∧ Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' U ∧
      (∀ u, EqOn (G u) id (data.initial.map '' D2 \ Small)) ∧
      step.projection (step.inclusion (data.initial.map a)) ∈
        (step.projection ∘ step.inclusion) '' Small ∧
      ∀ x y : D2, x ≠ y →
        step.projection (step.inclusion (G 1 (data.initial.map x))) =
          step.projection (step.inclusion (G 1 (data.initial.map y))) →
        step.projection (step.inclusion (G 1 (data.initial.map x))) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ G 1 '' Small) →
        ∃ B : dYH s.charts (step.projection ∘ step.inclusion)
          (G 1 ∘ data.initial.map) (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ U := by
  obtain ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta,
    _ha, _hb, _haQ, _hQzero, hQU, _hJ, hJQ, _hQPL, _hbranches, _hwhole,
    hG, apS, aoQ, _hformula, anQ, _hGprotected, _hGleft, bEa,
    anu, b3n, _hpath, _hB, _hK, _hKB, hBs, _hKs, a0F,
    _hqB, _hqi, _hqD, _hqrim, _hvertices, mD, hinterior,
    ⟨Small, biS, _hSmallEnd, gTA, hcenter, iQO⟩,
    _history, _hregion, _holdplane, e2d, _hbad, _relation⟩ :=
    data.aa1o step he hF hopen old
      a b hab bG7 hpair U hU haU 1 zero_lt_one
  let p := step.projection ∘ step.inclusion
  have hwr : (w.right : t.Carrier → s.Carrier) = p := w.arF
  have hQw : Q.source ⊆ w.target := fun _ hz ↦ (hQU hz).2
  have mOZ : Small ⊆ p ⁻¹' U := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := gTA (Or.inl hx)
    have hzQ := hJQ (interior_subset hz)
    have hzW : Q.symm z ∈ w.right.target :=
      w.bG6.symm ▸ hQw (Q.map_target hzQ)
    change p (w.right.symm (Q.symm z)) ∈ U
    rw [← congrFun hwr _, w.right.right_inv hzW]
    exact (hQU (Q.map_target hzQ)).1
  have hnew : new.map = G 1 ∘ data.initial.map := funext b3n
  refine ⟨G, Small, hG, apS, aoQ, anu 1,
    fun u ↦ (bEa u).1, fun u ↦ (bEa u).2.2,
    fun u ↦ gTB w Q hJQ hQw
      (fun _ hz ↦ (hQU hz).1) (anQ u), biS, mOZ, iQO, hcenter, ?_⟩
  intro x y hxy eCI dFw
  rw [← hnew]
  simp only [← b3n] at eCI dFw
  change p (new.map x) = p (new.map y) at eCI
  obtain ⟨v, hv, hvp⟩ := dFw
  change p v = p (new.map x) at hvp
  obtain ⟨z, hzJ, hzs⟩ := gTA hv
  have b7T := hJQ (interior_subset hzJ)
  have hzW : Q.symm z ∈ w.right.target :=
    w.bG6.symm ▸ hQw (Q.map_target b7T)
  have hpoint : p (new.map x) = Q.symm z := by
    rw [← hvp, ← hzs]
    change p (w.right.symm (Q.symm z)) = Q.symm z
    rw [← congrFun hwr _, w.right.right_inv hzW]
  have hxQ : p (new.map x) ∈ Q.source := hpoint.symm ▸ Q.map_target b7T
  have hne : new.map x ≠ new.map y := fun h ↦ hxy (new.embedding.injective h)
  obtain ⟨hleft, hright⟩ := iQP w
    (mem_image_of_mem new.map x.property) (mem_image_of_mem new.map y.property)
    hne eCI (hQw hxQ)
  have c15 := (e2d _ hxQ).mp hleft
  have cly : Q (p (new.map x)) = z := by rw [hpoint, Q.right_inv b7T]
  rw [cly] at c15
  have hzB : z ∈ B.space := by
    rw [hBs]
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := hright
    change p v = p (new.map x) at hvp
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change w.right v ∈ Q.source
      rw [hwr, hvp]
      exact hxQ
    · change Q (w.right v) = z
      rw [hwr, hvp]
      exact cly
  have hzU : Q.symm z ∈ U := (hQU (Q.map_target b7T)).1
  by_cases hz0 : (c z).1.1 = 0
  · have hzK : z ∈ K.space := a0F.symm ▸ ⟨hzB, hz0⟩
    obtain ⟨T, hzT, _hT0, hTU, aw1, _hpre, hreg, cW, iQQ, iQR⟩ :=
      mD z hzK hzJ c15.2 U hU hzU
    obtain ⟨D, hDs⟩ := mO0 s.charts p new.map
      (s.projection ⁻¹' R) x y w T (c.trans q0F) hne eCI
      (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2) aw1
      (fun v hv ↦ (iQQ v hv).trans (by
        change (0 ≤ (c (T v)).2 ∧ (c (T v)).1.1 = 0) ↔
          (c (T v)).1.1 = 0 ∧ v ∈ s.projection ⁻¹' R
        rw [hreg v hv]
        exact and_comm))
      (fun v hv ↦ (iQR v hv).trans (by
        change (0 ≤ (c (T v)).2 ∧ (c (T v)).1.2 = 0) ↔
          (c (T v)).1.2 = 0 ∧ v ∈ s.projection ⁻¹' R
        rw [hreg v hv]
        exact and_comm)) (Or.inr ⟨hreg, cW⟩)
    exact ⟨D, fun v hv ↦ (hTU (hDs ▸ hv)).1⟩
  · have hzpos : 0 < (c z).1.1 := lt_of_le_of_ne c15.1 (Ne.symm hz0)
    obtain ⟨T, hzT, _hT0, hTU, aw1, _hpre, iQQ, iQR⟩ :=
      hinterior z hzB hzJ hzpos c15.2 U hU hzU
    have bt2 : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTU hv).2.2
    obtain ⟨D, hDs⟩ := mO0 s.charts p new.map
      (s.projection ⁻¹' R) x y w T (c.trans khi) hne eCI
      (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2.1) aw1
      (fun v hv ↦ (iQQ v hv).trans
        ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
      (fun v hv ↦ (iQR v hv).trans
        ⟨fun h ↦ ⟨h, interior_subset (bt2 hv)⟩, And.left⟩)
      (Or.inl bt2)
    exact ⟨D, fun v hv ↦ (hTU (hDs ▸ hv)).1⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Idx" => Sum Bool (Fin 3)
local notation "I" => Icc (0 : ℝ) 1
private theorem aap8
    (K L : SimplicialComplex ℝ V3) [hK : Fintype K.faces] [hL : Fintype L.faces]
    (h : K = L) (s : Finset V3) : K.m6 s = L.m6 s := by
  subst L
  have hi : hK = hL := Subsingleton.elim _ _
  cases hi
  rfl
theorem aap6
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    {m : ℕ} (L : Polygon V3 (m + 3)) (hL : L.vH)
    (hLi : Function.Injective L) (hPL : (P 2).space = L.boundary ℝ)
    {W : Set V3} (hW : IsOpen W) (hLW : L.boundary ℝ ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ L.boundary ℝ ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (abp : ∀ x ∈ L.boundary ℝ, ∃ B : OpenPartialHomeomorph V3 V3,
      x ∈ B.source ∧ B ∈ jz V3 ∧
      ∀ (i : Fin 2) y, y ∈ B.source → (y ∈ (P i.castSucc).space ↔ B y i.castSucc = 0)) :
    ∃ (N : SimplicialComplex ℝ V3) (M : Idx → SimplicialComplex ℝ V3)
      (n : ℕ) (p : Fin (n + 3) → V3) (hN : N.faces.Finite),
      L.boundary ℝ ⊆ interior N.space ∧ N.space ⊆ W ∧
      (∀ i, M i ≤ N ∧ (M i).faces.Finite ∧
        ∀ f ∈ N.faces, (∀ v ∈ f, v ∈ (M i).vertices) → f ∈ (M i).faces) ∧
      M (.inl false) = N ∧ (M (.inl true)).space = ∅ ∧
      (M (.inr 2)).space = L.boundary ℝ ∧
      (∀ i : Fin 2, (M (.inr i.castSucc)).space = N.space ∩ (P i.castSucc).space) ∧
      Function.Injective p ∧ range p = (M (.inr 2)).vertices ∧
      (∀ s : Finset V3, s ∈ (M (.inr 2)).faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      letI : Fintype N.faces := hN.fintype
      ∃ (joint : ∀ j : Fin (n + 3), oN ≃ₜ
          (N.m6 {p j, p (finRotate (n + 3) j)}).space)
        (left right : Fin (n + 3) → Fin 2 → Bool)
        (map : ∀ j : Fin (n + 3), ↥(oN ×ˢ I) ≃ₜ
          (N.m6 {p j}).space),
        (∀ j, (joint j).f8) ∧ (∀ j, (map j).f8) ∧
        (∀ j (x : oN),
          (map j ⟨(x, 0), x.property, le_rfl, zero_le_one⟩ : V3) =
            joint ((finRotate (n + 3)).symm j) (azU (left j) x)) ∧
        (∀ j (x : oN),
          (map j ⟨(x, 1), x.property, zero_le_one, le_rfl⟩ : V3) =
            joint j (azU (right j) x)) ∧
        (∀ j k (x : ↥(oN ×ˢ I)),
          (x : P2 × ℝ).1 ∈ alP k ↔
            (map j x : V3) ∈ (M (.inr k.castSucc)).space) ∧
        ∀ j (x : ↥(oN ×ˢ I)),
          (x : P2 × ℝ).1 = (0, 0) ↔ (map j x : V3) ∈ (M (.inr 2)).space := by
  classical
  obtain ⟨N, M, n, p, hN, hLN, hNW, hM, iME, qNc, qNd, kct,
    hpi, hpv, hpf, B, hBW, hB₀⟩ := aap9 P hP L hL hLi hPL
      hW hLW aZ6 abp
  let : Fintype N.faces := hN.fintype
  let : ∀ i, Fintype (M i).faces := fun i => (hM i).2.1.fintype
  have hpN : p 0 ∈ N.space := zV (hM (.inr 2)).1
    ((M (.inr 2)).vertices_subset_space (hpv ▸ mem_range_self 0))
  let g : V3 → N.space := fun x => if hx : x ∈ N.space then ⟨x, hx⟩ else ⟨p 0, hpN⟩
  have hg (x : V3) (hx : x ∈ N.space) : (g x : V3) = x := by simp only [g, dif_pos hx]
  let e := fun _ : Unit => OpenPartialHomeomorph.refl V3
  have abw : e5 e (fun x => (g x : V3)) N.space :=
    (qNe N hN).congr (fun x hx => (hg x hx).symm)
  have hreg (x : V3) (hx : x ∈ N.space) :
      x ∈ (M (.inl false)).space ↔ (g x : V3) ∈ (univ : Set V3) := by
    rw [iME]
    exact iff_of_true hx (mem_univ _)
  have hfr (x : V3) (_hx : x ∈ N.space) :
      x ∈ (M (.inl true)).space ↔ (g x : V3) ∈ frontier (univ : Set V3) := by
    simp only [qNc, frontier_univ, mem_empty_iff_false]
  have afn (x : V3) (hx : x ∈ N.space) :
      x ∈ (M (.inr 2)).space ↔ (g x : V3) ∈ L.boundary ℝ := by rw [qNd, hg x hx]
  have aer (i : Fin 2) (x : V3) (hx : x ∈ N.space) :
      x ∈ (M (.inr i.castSucc)).space ↔ (g x : V3) ∈ (P i.castSucc).space := by
    rw [kct, hg x hx]
    exact and_iff_right hx
  have hB (v : (M (.inr 2)).vertices) :
      MapsTo (fun x => (g x : V3)) (N.jZ v).space (B v).source ∧
      (N.jZ v).n9 (fun x => B v (g x)) ∧
      (∀ y ∈ (B v).source, y ∈ L.boundary ℝ ↔ y ∈ (univ : Set V3) ∧ B v y 0 = 0 ∧ B v y 1 = 0) ∧
      ∀ (i : Fin 2) y, y ∈ (B v).source →
        (y ∈ (P i.castSucc).space ↔ y ∈ (univ : Set V3) ∧ B v y i.castSucc = 0) := by
    have ab8 : (N.jZ v).space ⊆ N.space := zV (fun _ hs => hs.1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      change (g x : V3) ∈ (B v).source
      rw [hg x (ab8 hx)]
      exact (hB₀ v).1 hx
    · exact (hB₀ v).2.1.congr (fun x hx => congrArg (B v) (hg x (ab8 hx)).symm)
    · intro y hy
      simpa only [mem_univ, true_and] using (hB₀ v).2.2.1 y hy
    · intro i y hy
      simpa only [mem_univ, true_and] using (hB₀ v).2.2.2 i y hy
  have hAR : L.boundary ℝ ⊆ (univ : Set V3) := subset_univ _
  have hAF : (L.boundary ℝ ∩ frontier (univ : Set V3)).Finite := by simp
  obtain ⟨G, eta, hG, hcenter, aiw⟩ := mEc
    hLN hAR hAF (fun i : Fin 2 => (P i.castSucc).space) N id continuous_id
    (Homeomorph.refl N.space) (fun _ => rfl) g (fun z => hg z z.property) abw M
    (fun i => (hM i).1) (fun i => (hM i).2.2) (.inl false) (.inl true) (.inr 2)
    (fun i : Fin 2 => .inr i.castSucc) hreg hfr afn aer B (by
      convert hB using 1
      have hdec : (fun a b : V3 => Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : (M (.inr 2)).vertices := ⟨p j, hpv ▸ mem_range_self j⟩
  let Edge := {s : Finset V3 // s ∈ (M (.inr 2)).faces ∧ s.card = 2}
  let edge (j : Fin (n + 3)) : Edge := ⟨{p j, p (finRotate (n + 3) j)},
    (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
    Finset.card_pair (hpi.ne (hnext j))⟩
  have f5V := (N.iMF (M (.inr 2))
    (hM (.inr 2)).1 (hM (.inr 2)).2.2 p hpi hpv hpf).2.2.2.1
  let incident (j : Fin (n + 3)) (side : Bool) := if side then j else (finRotate (n + 3)).symm j
  have a2U (j : Fin (n + 3)) (side : Bool) : (vertex j : V3) ∈
      (edge (incident j side) : Finset V3) := by
    cases side <;> simp [vertex, edge, incident]
  let sign (j : Fin (n + 3)) (side : Bool) := eta (edge (incident j side)) (vertex j) (a2U j side)
  have aPN (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ I) ≃ₜ (N.m6 {p j}).space,
        map.f8 ∧
        (∀ side (x : oN),
          (map ⟨(x, if side then 1 else 0), x.property, by cases side <;> norm_num⟩ : V3) =
            G (edge (incident j side)) (azU (sign j side) x)) ∧
        (∀ k (x : ↥(oN ×ˢ I)), (x : P2 × ℝ).1 ∈ alP k ↔
          (map x : V3) ∈ (M (.inr k.castSucc)).space) ∧
        ∀ x : ↥(oN ×ˢ I), (x : P2 × ℝ).1 = (0, 0) ↔
          (map x : V3) ∈ (M (.inr 2)).space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := f5V ((finRotate (n + 3)).symm j) j hne
    let s := fun side : Bool => (edge (incident j side) : Finset V3)
    let Gj := fun side : Bool => G (edge (incident j side))
    obtain ⟨b, map, hb, hb0, hb1, hm, j6, mJ, jDT, aEv, blK⟩ :=
      qNf hLN hAR hAF
        (fun i : Fin 2 => (P i.castSucc).space) N id continuous_id
        (Homeomorph.refl N.space) (fun _ => rfl) g (fun z => hg z z.property) abw M
        (fun i => (hM i).1) (fun i => (hM i).2.2) (.inl false) (.inl true) (.inr 2)
        (fun i : Fin 2 => .inr i.castSucc) hreg hfr afn aer B (by
          convert hB using 1
          have hdec : (fun a b : V3 => Fintype.decidablePiFintype a b) =
              Classical.decEq _ := Subsingleton.elim _ _
          rw [hdec])
        (vertex j) (by simp) (Or.inl (by simp)) s
        (fun side => (edge (incident j side)).property.1)
        (fun side => (edge (incident j side)).property.2) (a2U j)
        (by simpa only [s, edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj)
        Gj (fun side => hG (edge (incident j side))) (sign j)
        (fun side => aiw (edge (incident j side)) (vertex j) (a2U j side))
        (fun side => hcenter (edge (incident j side)))
    have o7 := congrArg SimplicialComplex.space
      (aap8 _ _ iME {(vertex j : V3)})
    let map' := map.trans (Homeomorph.setCongr o7)
    refine ⟨map', hm.setCongr rfl o7, j6, blK, ?_⟩
    intro x
    exact (aEv x).trans (and_iff_right (o7 ▸ (map x).property))
  choose map hmap j6 c4u mJ using aPN
  exact ⟨N, M, n, p, hN, hLN, hNW, hM, iME, qNc, qNd, kct,
    hpi, hpv, hpf, (fun j => G (edge j)), (fun j => sign j false),
    (fun j => sign j true), map, (fun j => hG (edge j)), hmap,
    (fun j x => j6 j false x), (fun j x => j6 j true x), c4u, mJ⟩
end PoincareMT.aY
end
section
open Set Metric Geometry CategoryTheory
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem aaz9
    {X κ : Type u} {ι : Type*} [Qb X] [T2Space X]
    [Fintype κ] [DecidableEq κ] {e : ι → Qe X V3}
    (R Q : Set X) (hR : Qp R) (aZc : j3 e R) (hRc : IsConnected R)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (O : κ → Set X) (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (aoW : Q = R \ ⋃ i,O i) (hQ : Qp Q) (akn : j3 e Q)
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ R)
    (hCC : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (aa9 : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    ∃ D : ConnectedComponents Q → Set X,
      (∀ x : Q, D (ConnectedComponents.mk x) = connectedComponentIn Q x) ∧
      Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
        {v | Limits.IsZero (a3x.homology (D v) 1)}.ncard := by
  classical
  obtain ⟨B,H,hW,fts,aCk,hcover⟩ := aanj O W aoW hCR hCC aa9
  have cDu (b : κ × Bool) : IsConnected (B b) := by
    let : Qv (S b.1) := (sS b.1).parametrization.connectedSpace_iff.mp
      (isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) (0 : V3) zero_le_one))
    let : Qv (B b) := (H b.1 b.2).connectedSpace_iff.mp inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨hfin,D,owner,hD,hDD,cft,ayR,abZ,adD⟩ :=
    kbT hQ akn B cDu aCk
  let := hfin
  let : Fintype (ConnectedComponents Q) := Fintype.ofFinite _
  let ends := fun i b => owner (i,b)
  have hinc (i) (v) : closure (O i) ∩ D v = ⋃ b ∈ {b | ends i b = v}, B (i,b) := by
    apply subset_antisymm
    · rintro x ⟨hxC,hxD⟩
      have hxQ : x ∈ Q := (hD v).2.2.2.1 hxD
      have hxB := (fts i).subset ⟨hxC,hxQ⟩
      have hb : ∃ b : Bool, x ∈ B (i,b) := by
        rcases hxB with hxB | hxB
        · exact ⟨false,hxB⟩
        · exact ⟨true,hxB⟩
      obtain ⟨b,hb⟩ := hb
      have he : ends i b = v := by
        by_contra hne
        exact disjoint_left.mp (abZ (i,b) v hne) hb hxD
      exact mem_iUnion₂.mpr ⟨b,he,hb⟩
    · intro x hx
      obtain ⟨b,hb,hxB⟩ := mem_iUnion₂.mp hx
      have hxC : x ∈ closure (O i) :=
        ((fts i).symm.subset (by cases b <;> simp_all)).1
      exact ⟨hxC,(ayR (i,b) v).mpr hb hxB⟩
  refine ⟨D,adD,?_⟩
  exact aaAi R Q hR aZc hRc S sS O B H W D ends
    aoW hQ.isClosed hO hCR hCC hcover
    (fun v => ⟨(hD v).1,(hD v).2.1,(hD v).2.2.1,(hD v).2.2.2.1⟩)
    hDD cft adD hinc hW
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aak8
    {X ι κ : Type*} [MetricSpace X]
    {e : ι → Qe X V3} {R T U : Set X}
    (c : aA6 e R κ) (sT : oG e T)
    (hT : T ⊆ interior c.carrier) (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ d : aA6 e R (Option κ),
      d.spheres = (fun i : Option κ => i.elim T c.spheres) ∧
      (∀ i,d.collar (some i) = c.collar i) ∧
      (∀ i b,d.ports (some i,b) = c.ports (i,b)) ∧
      d.carrier = c.carrier \ d.collar none ∧
      closure (d.collar none) ⊆ U ∩ interior c.carrier ∧
      Nonempty (eBo e c.carrier T (d.collar none)
        (fun b => d.ports (none,b))) ∧
      ∀ (b : Bool) (A : Set X), adW e A (d.ports (none,b)) →
        A ⊆ d.carrier → ∃ A', Nonempty (adW e A' T) ∧
          A ⊆ interior A' ∧ A' ⊆ A ∪ closure (d.collar none) ∧ A' ⊆ c.carrier := by
  obtain ⟨Q,N,B,H,sB,W,_,z8,aE3,hQ,hQR,hQc,akn,hN,hNc,cb2,qLj,mD,hCC,
      kS,hBB,cW,_,hW,hcenter,hopen,aak9,hTN,_⟩ :=
    aala c.collar rfl c.dXn c.dfT c.b2Y
      sT hT hU hTU
  let S : Option κ → Set X := fun i => i.elim T c.spheres
  let O : Option κ → Set X := fun i => i.elim N c.collar
  let P : Option κ × Bool → Set X := fun b => b.1.elim (B b.2) (fun i => c.ports (i,b.2))
  let J : ∀ b,S b.1 ≃ₜ P b := fun b => by
    rcases b with ⟨i,b⟩
    cases i with
    | none => exact H b
    | some i => exact c.dHF (i,b)
  let V : ∀ i,(S i × unitInterval) ≃ₜ closure (O i) := fun i => by
    cases i with
    | none => exact W
    | some i => exact c.product i
  have bLN (b : Bool) : B b ⊆ closure N := by
    intro x hx
    apply (kS.symm.subset _).1
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have aP4 : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact (mD j).mono hTN (c.dsZ j)
    | some i =>
      cases j with
      | none => exact ((mD i).mono hTN (c.dsZ i)).symm
      | some j => exact c.fsB (fun h => hij (congrArg some h))
  have aLv : Pairwise fun i j => Disjoint (P i) (P j) := by
    rintro ⟨i,b⟩ ⟨j,d⟩ hij
    cases i with
    | none =>
      cases j with
      | none => exact hBB (fun h => hij (by cases h; rfl))
      | some j => exact (mD j).mono (bLN b) (c.ciG (j,d))
    | some i =>
      cases j with
      | none => exact ((mD i).mono (bLN d) (c.ciG (i,b))).symm
      | some j => exact c.cU3 (fun h => hij (by cases h; rfl))
  have aalb : (⋃ i,O i) = (⋃ i,c.collar i) ∪ N := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact Or.inr hi
      | some i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    · rintro (hx | hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨some i,hi⟩
      · exact mem_iUnion.mpr ⟨none,hx⟩
  have hQ' : (R \ ⋃ i,O i) = Q := by rw [aalb,←hQR]
  have dQf : (⋃ i,P i) = (⋃ i,c.ports i) ∪ ⋃ b,B b := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i,b⟩,hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact Or.inr (mem_iUnion.mpr ⟨b,hi⟩)
      | some i => exact Or.inl (mem_iUnion.mpr ⟨(i,b),hi⟩)
    · rintro (hx | hx)
      · obtain ⟨⟨i,b⟩,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨(some i,b),hi⟩
      · obtain ⟨b,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨(none,b),hi⟩
  have bd0 : frontier (R \ ⋃ i,O i) = frontier R ∪ ⋃ i,P i := by
    rw [hQ',cW,c.cLv,dQf,union_assoc]
  refine ⟨{
    spheres := S
    dHG := ?_
    fsC := ?_
    fsB := aP4
    collar := O
    product := V
    dXo := ?_
    cwh := ?_
    dXn := hCC
    dfU := ?_
    dXp := ?_
    dsZ := ?_
    ports := P
    dHF := J
    bDP := ?_
    cU3 := aLv
    ciG := ?_
    dHH := ?_
    endpoints := ?_
    center := ?_
    dfT := hQ'.symm ▸ hQc
    b2Y := hQ'.symm ▸ akn
    cLv := bd0 },rfl,(fun _ => rfl),(fun _ _ => rfl),?_,qLj,z8,?_⟩
  · intro i
    cases i
    · exact sT
    · exact c.dHG _
  · intro i
    cases i
    · exact hT.trans (interior_mono sdiff_subset)
    · exact c.fsC _
  · intro i
    cases i
    · exact hN
    · exact c.dXo _
  · intro i
    cases i
    · exact qLj.trans (inter_subset_right.trans (interior_mono sdiff_subset))
    · exact c.cwh _
  · intro i
    cases i
    · exact hopen
    · exact c.dfU _
  · intro i
    cases i
    · exact aak9
    · exact c.dXp _
  · intro i
    cases i
    · exact hTN
    · exact c.dsZ _
  · rintro ⟨i,b⟩
    cases i
    · exact sB b
    · exact c.bDP _
  · rintro ⟨i,b⟩
    cases i
    · exact bLN b
    · exact c.ciG _
  · intro i
    cases i with
    | none => exact hQ'.symm ▸ kS
    | some i =>
      change closure (c.collar i) ∩ (R \ ⋃ i,O i) = _
      rw [hQ',hQ]
      ext x
      constructor
      · exact fun hx => (c.dHH i).subset ⟨hx.1,hx.2.1⟩
      · intro hx
        obtain ⟨xQ,hxQ⟩ := (c.dHH i).symm.subset hx
        exact ⟨xQ,hxQ,fun hn => disjoint_left.mp (mD i) (subset_closure hn) xQ⟩
  · intro i
    cases i
    · exact hW
    · exact c.endpoints _
  · intro i
    cases i
    · exact hcenter
    · exact c.center _
  · exact hQ'.trans hQ
  · intro b A ball hA
    apply aE3 b A ball
    exact hA.trans hQ'.subset
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aaqK
    {ι κ α ν : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (c : aA6 e (p7 ι κ L) ν)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D) :
    let R := p7 ι κ L
    ∃ (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool)),
      (∀ i, IsCompact (Q i) ∧ frontier (Q i) = c.ports i ∧
        aPk V3 (Q i) (c.ports i) ∧ Q i ⊆ interior R) ∧
      Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
      let A := R \ ⋃ i : t, interior (Q i)
      IsCompact A ∧ IsConnected A ∧ j3 e A ∧
      frontier A = frontier R ∪ ⋃ i : t, c.ports i ∧ frontier R ⊆ A ∧
      A ⊆ c.carrier ∧ (∀ x ∈ A, connectedComponentIn c.carrier x = A) ∧
      (∀ i : t, A ∩ Q i = c.ports i) ∧
      (∀ i, (c.ports i ∩ A).Nonempty ↔ i ∈ t) ∧
      A ∪ ⋃ i : t, Q i = R := by
  classical
  let R := p7 ι κ L
  have hR : IsCompact R := bDR ι κ L
  have hquot : IsConnected (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)) := by
    have h := (isConnected_univ : IsConnected (univ : Set (κ → ℝ))).image
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup))
      QuotientAddGroup.continuous_mk.continuousOn
    simpa only [image_univ,range_eq_univ.mpr QuotientAddGroup.mk_surjective] using h
  have hRc : IsConnected R := ((convex_closedBall (0 : ι → ℝ) 1).isConnected
    ⟨0,mem_closedBall_self zero_le_one⟩).prod hquot
  obtain ⟨Q,hQ,cW,hball,_,lU,_,t,cD7,_,_,_,cD8⟩ :=
    qNK L c.ports c.bDP he hdim
      (fun i => (c.ciG i).trans (c.cwh i.1)) c.cU3
  let A := R \ ⋃ i : t, interior (Q i)
  obtain ⟨hA,hAc,heA,hAf,hRA⟩ := qNP he hR hRc
    (Finset.univ : Finset t) (fun i => Q i) (fun i => c.ports i)
    (fun i _ => hQ i) (fun i _ => c.bDP i) (fun i _ => cW i)
    (fun i _ => hball i) (fun i _ => lU i) (fun _ _ _ _ hij => cD7 hij)
  simp only [Finset.mem_univ,iUnion_true] at hA hAc heA hAf hRA
  have lP : A ⊆ c.carrier ∧ ∀ x ∈ A, connectedComponentIn c.carrier x = A := by
    by_cases hpos : 0 < Fintype.card ι
    · obtain ⟨p,_,hp⟩ := bD.qNM hpos
      exact c.qNQ Q t cW cD8 hAf heA hAc hRA ⟨p,hp⟩
    · have hi : Fintype.card ι = 0 := by omega
      let : IsEmpty ι := Fintype.card_eq_zero_iff.mp hi
      have mCE : R = univ := by
        apply eq_univ_of_forall
        intro x
        refine ⟨?_,mem_univ _⟩
        rw [Subsingleton.elim x.1 0]
        exact mem_closedBall_self zero_le_one
      exact c.aaqZ L hdim mCE
        Q t cW hball cD7 cD8 hAf heA hAc
  obtain ⟨hAC,xO⟩ := lP
  have kS (i : t) : A ∩ Q i = c.ports i := by
    rw [←cW i,(hQ i).isClosed.frontier_eq]
    apply Subset.antisymm
    · rintro x ⟨hxA,hxQ⟩
      exact ⟨hxQ,fun hx => hxA.2 (mem_iUnion.mpr ⟨i,hx⟩)⟩
    · rintro x ⟨hxQ,aga⟩
      refine ⟨⟨interior_subset (lU i hxQ),?_⟩,hxQ⟩
      intro hx
      obtain ⟨j,hxj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact aga (hij.symm ▸ hxj)
      · exact disjoint_left.mp (cD7 hij) hxQ (interior_subset hxj)
  refine ⟨Q,t,fun i => ⟨hQ i,cW i,hball i,lU i⟩,cD7,
    hA,hAc,heA,hAf,hRA,hAC,xO,kS,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨x,hxi,hxA⟩
      by_contra hi
      obtain ⟨j,hj⟩ := cD8 i hi
      exact hxA.2 (mem_iUnion.mpr ⟨j,hj ((hball i).1 hxi)⟩)
    · intro hi
      obtain ⟨x,hx⟩ := (c.bDP i).isConnected.nonempty
      exact ⟨x,hx,((kS ⟨i,hi⟩).symm.subset hx).1⟩
  · apply Subset.antisymm
    · exact union_subset sdiff_subset (iUnion_subset fun i => (lU i).trans interior_subset)
    · intro x hx
      by_cases hh : x ∈ ⋃ i : t, Q i
      · exact Or.inr hh
      · exact Or.inl ⟨hx,fun hint => hh (iUnion_mono (fun _ => interior_subset) hint)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aatE
    {X : Type*} {S S' C t : Set X}
    (abY : S' \ C = S \ C) (hCt : Disjoint C t) : S' ∩ t = S ∩ t := by
  ext x
  by_cases hxt : x ∈ t
  · have hxC : x ∉ C := fun hx => Set.disjoint_left.mp hCt hx hxt
    have hmem : x ∈ S' ↔ x ∈ S := by
      simpa only [mem_sdiff, hxC, not_false_eq_true, and_true] using
        Set.ext_iff.mp abY x
    simpa only [mem_inter_iff, hxt, and_true] using hmem
  · simp only [mem_inter_iff, hxt, and_false]
theorem qOI
    {X : Type*} [Qb X]
    (Q : Qe X V3) (G : SimplicialComplex ℝ V3)
    {S S' C t : Set X} {T : Set V3}
    (hGT : G.space ⊆ Q.target) (aar : Q.symm '' G.space = S ∩ t)
    (hC : IsClosed C) (hCt : Disjoint C t) (abY : S' \ C = S \ C)
    (f6m : ∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qe V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) :
    Q.symm '' G.space = S' ∩ t ∧
    ∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qe V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S' ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0 := by
  refine ⟨aar.trans (aatE abY hCt).symm, ?_⟩
  intro w hw
  have hwt : Q.symm w ∈ t := (aar.subset ⟨w, hw.1, rfl⟩).2
  have hwC : Q.symm w ∉ C := fun hx => Set.disjoint_left.mp hCt hx hwt
  exact mEX Q hC abY (hGT hw.1) hwC
    (f6m w hw)
theorem b7G.iM8
    {E X : Type*} [Qf E] [Qj ℝ E] [Qb X]
    {Q : Qe X V3} {S S' C : Set X} {g : E → X}
    {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : b7G Q S g s A)
    (hC : IsClosed C) (hCt : Disjoint C (g '' convexHull ℝ (s : Set E)))
    (abY : S' \ C = S \ C) :
    b7G Q S' g s A := by
  obtain ⟨G, hG, hGT, hGc, aar, hi, he, hf, mD, aqe⟩ := h
  obtain ⟨hp, hc⟩ := qOI Q G
    (hGT.trans inter_subset_right) aar hC hCt abY mD
  exact ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc, aqe⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aaww
    {E X ι κ : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qe X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K N : SimplicialComplex ℝ E) (hNK : N ≤ K)
    (g : E → X) (hgi : InjOn g K.space)
    {Z : Set X} (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qe X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hSZ : Disjoint (⋃ i, S i) Z)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅) :
    ∃ (C : G.lJ.pZ.ConnectedComponent)
      (n : ℕ) (L : Polygon V3 (n + 3)) (D : Set V3) (i : κ),
      Function.Injective L ∧ L.vH ∧
      L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
      c8 P2 D (L.boundary ℝ) ∧ Qp D ∧
      D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) ∧
      D ∩ G.space = L.boundary ℝ ∧
      Qp (Q.symm '' D) ∧
      Q.symm '' D ⊆ g '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      Disjoint (Q.symm '' D) Z ∧
      Disjoint (Q.symm '' D) (⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 2),
        g '' convexHull ℝ (a : Set E)) ∧
      (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ ∧
      Q.symm '' L.boundary ℝ ⊆ S i ∧
      (∀ j, Q.symm '' L.boundary ℝ ⊆ S j → j = i) := by
  classical
  obtain ⟨F, R, C, n, P, hRF, hi, hP, hPB, hball, hcompact, hDT, aJE⟩ :=
    aatt K g hgi hs hs3 Q A hmap hA
      G hG hdim (hGT.trans inter_subset_left) hfinite hinterior ayC agL
  let L := P.aUZ F.toAffineMap
  let D := F '' closure P.inside
  have hLB : L.boundary ℝ = F '' P.boundary ℝ := P.bYD F.toAffineMap
  have hLi : Function.Injective L := hRF.injective.comp hi
  have hL : L.vH :=
    P.dXC hP F.toAffineMap hRF.injective
  have hLD : L.boundary ℝ ⊆ D := hLB.trans_subset hball.1
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hDQ : D ⊆ Q.target := (hDT.trans intrinsicInterior_subset).trans hTQ
  have hne (v : G.vertices) :
      (G.lJ.pZ.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    by_cases hv : (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))
    · rw [hinterior v hv]
      norm_num
    · rw [ayC v hv]
      norm_num
  have cHN (C : G.lJ.pZ.ConnectedComponent) :
      ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ S i := by
    simpa only [Homeomorph.refl_apply, id_eq, image_id'] using
      qPd S sS hdis
        (Homeomorph.refl X) Q G (hGT.trans inter_subset_right)
        (by simpa only [Homeomorph.refl_apply, id_eq, image_id'] using
          ccT.subset.trans inter_subset_left) hne C
  have hsN : s ∉ N.faces := by
    intro hsN
    have hxG : L 0 ∈ G.space := (aJE.symm.subset
      (hLB.subset (L.aWK 0))).2
    have hx := ccT.subset (mem_image_of_mem Q.symm hxG)
    obtain ⟨u, hu, hux⟩ := hx.2
    exact disjoint_left.mp hSZ hx.1 (hux ▸
      (hmark u (K.convexHull_subset_space hs hu)).mpr
        (N.convexHull_subset_space hsN hu))
  have aawx : Qp (Q.symm '' D) :=
    hcompact.image_of_continuousOn (Q.symm.continuousOn.mono hDQ)
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro u hu v hv huv
    exact hgi (K.convexHull_subset_space hs hu) (K.convexHull_subset_space hs hv)
      (Q.injOn (hmap hu) (hmap hv) ((hA hu).trans (huv.trans (hA hv).symm)))
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  have hrel : intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) =
      A '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    change intrinsicInterior ℝ (convexHull ℝ (A.toAffineMap '' (s : Set E))) =
      A.toAffineMap '' intrinsicInterior ℝ (convexHull ℝ (s : Set E))
    rw [← A.toAffineMap.image_convexHull,
      A.toAffineMap.eBJ _ cLJ]
  have aar : Q.symm '' D ⊆ g '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hrel.subset (hDT hx)
    refine ⟨u, hu, ?_⟩
    rw [← hA (intrinsicInterior_subset hu)]
    exact (Q.left_inv (hmap (intrinsicInterior_subset hu))).symm
  have hDZ : Disjoint (Q.symm '' D) Z := by
    apply disjoint_left.mpr
    intro x hx hxZ
    obtain ⟨u, hu, rfl⟩ := aar hx
    exact hsN ((SimplicialComplex.mGM hNK hs hu).mp
      ((hmark u (K.convexHull_subset_space hs (intrinsicInterior_subset hu))).mp hxZ))
  have kdg : Disjoint (Q.symm '' D) (⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 2),
      g '' convexHull ℝ (a : Set E)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ iNR
    have cW := aawy K g hgi hs hs3
      Q A hmap hA (intrinsicInterior_subset (hDT hx)) iNR
    rw [← closure_sdiff_intrinsicInterior] at cW
    exact cW.2 (hDT hx)
  have oL : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
      have hxp : Q.symm x ∈ g '' convexHull ℝ (s : Set E) :=
        (image_mono intrinsicInterior_subset) (aar (mem_image_of_mem Q.symm hx))
      obtain ⟨y, hyG, hyx⟩ := ccT.symm.subset ⟨hxS, hxp⟩
      have hyx' := Q.symm.injOn (hGT hyG).2 (hDQ hx) hyx
      have hxG := hyx' ▸ hyG
      exact ⟨x, hLB.symm.subset (aJE.subset ⟨hx, hxG⟩), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxD := hLD hx
      have hxG := (aJE.symm.subset (hLB.subset hx)).2
      exact ⟨⟨x, hxD, rfl⟩,
        (ccT.subset (mem_image_of_mem Q.symm hxG)).1⟩
  obtain ⟨i, hiS, kdh⟩ := cHN C
  have hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) :=
    hLB.trans hPB
  refine ⟨C, n, L, D, i, hLi, hL, hLC, ?_, hcompact, hDT, ?_, aawx,
    aar, hDZ, kdg, oL, ?_, ?_⟩
  · rwa [hLB]
  · exact aJE.trans hLB.symm
  · rwa [hLC]
  · intro j hj
    exact kdh j (by rwa [← hLC])
end PoincareMT.aY
end
section
open Set Geometry aDv
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aavd
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {K N : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 → apP e (S i) K g a)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X),
      G.faces.Finite ∧ G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      (∀ w : G.vertices,
        (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1) ∧
      (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn dQ id Z ∧ EqOn dQ id (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card ≤ 2 →
        (g '' convexHull ℝ (a : Set E)) ∩ (dQ '' (⋃ i, S i)) =
          (g '' convexHull ℝ (a : Set E)) ∩ (⋃ i, S i)) ∧
      (∃ W : Set X, IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧
        (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s → g '' convexHull ℝ (a : Set E) ⊆ W) ∧
        EqOn dQ id W) ∧
      (∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : OpenPartialHomeomorph V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∩ Q.target ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      ∀ a : Finset E, a ⊆ s → a.card = 2 →
      (∃ C : G.lJ.pZ.ConnectedComponent,
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set E))) →
      let edge := g '' convexHull ℝ (a : Set E)
      ∃ (H : X ≃ₜ X) (C U : Set X) (x y : X),
        x ≠ y ∧ x ∈ edge ∩ (⋃ i, S i) ∧ y ∈ edge ∩ (⋃ i, S i) ∧
        IsOpen U ∧ IsCompact C ∧ C ⊆ U ∧
        Disjoint U Z ∧ Disjoint U (g '' K.vertices) ∧
        (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
          Disjoint U (g '' convexHull ℝ (t : Set E))) ∧
        (∀ z ∉ C, H z = z) ∧ (∀ z ∉ U, H z = z) ∧
        (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        edge ∩ (H.symm '' (dQ '' (⋃ i, S i))) = (edge ∩ (⋃ i, S i)) \ {x, y} ∧
        (edge ∩ (H.symm '' (dQ '' (⋃ i, S i)))).ncard = (edge ∩ (⋃ i, S i)).ncard - 2 ∧
        EqOn H id Z ∧ EqOn H id (g '' K.vertices) ∧
        (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
          (g '' convexHull ℝ (t : Set E)) ∩ (H.symm '' (dQ '' (⋃ i, S i))) =
            (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) ∧
        (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
          ((g '' convexHull ℝ (t : Set E)) ∩ (H.symm '' (dQ '' (⋃ i, S i)))).ncard =
            ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)).ncard) ∧
        ((⋃ t : K.acf 2, g '' convexHull ℝ (t.1 : Set E)) ∩
          (H.symm '' (dQ '' (⋃ i, S i)))).ncard + 2 =
          ((⋃ t : K.acf 2, g '' convexHull ℝ (t.1 : Set E)) ∩ (⋃ i, S i)).ncard ∧
        ∀ i, ∀ t ∈ K.faces, t.card = 2 →
          apP e (H.symm '' (dQ '' S i)) K g t := by
  classical
  have hD : IsClosed (Z ∪ g '' K.vertices) :=
    hZ.union ((K.asy hK).image g).isClosed
  have hSD : Disjoint (⋃ i, S i) (Z ∪ g '' K.vertices) := disjoint_union_right.mpr ⟨hSZ, hSV⟩
  obtain ⟨J, M, G, dQ, W, hJ, mFF, hJQ, hM, hMJ, hG, fsW, dtg,
      aar, b7n, b28, bYB, ciI, hW, hDW, c4E, fio, hagree,
      bbo, hinterior, ayC, hfinite, aqe⟩ :=
    aatZ S sS hdis he K hK g hgc hgi hSV hs hs3 alO
      k9 Q hQ A hmap hA hD hSD hε
  have cLK (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ W :=
    c4E a ha (by omega) (by intro h; subst a; omega)
  have hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) := fun x hx => (fsW.subset hx).2
  have mGd : EqOn dQ id Z := fio.mono (subset_union_left.trans hDW)
  have gRt : EqOn dQ id (g '' K.vertices) := fio.mono (subset_union_right.trans hDW)
  have e0R (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      (g '' convexHull ℝ (a : Set E)) ∩ (dQ '' (⋃ i, S i)) = (g '' convexHull ℝ (a : Set E)) ∩ (⋃ i, S i) := by
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, (hagree.subset ⟨hxS, cLK a ha ha2 hx⟩).1⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, (hagree.symm.subset ⟨hxS, cLK a ha ha2 hx⟩).1⟩
  have aawi : Disjoint (dQ '' (⋃ i, S i)) Z := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hz
    have hfix : dQ (dQ x) = dQ x := mGd hz
    have heq : dQ x = x := dQ.injective hfix
    exact disjoint_left.mp hSZ hx (heq ▸ hz)
  have iNJ (i : κ) (t : Finset E) (ht : t ∈ K.faces) (ht2 : t.card = 2) :
      apP e (dQ '' S i) K g t := by
    apply (k9 i t ht ht2).eBn dQ hW.isClosed_compl
    · exact disjoint_left.mpr (fun x hx biI => hx (cLK t ht ht2.le biI))
    · simpa only [compl_compl] using fio
  have aawj : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : OpenPartialHomeomorph V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∩ Q.target ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0 := by
    intro w hw O hO hwO
    have hwJ : w ∈ interior J.space := mFF (intrinsicInterior_subset hw.2)
    obtain ⟨B, hwB, hBO, hBw, aXD, aVs, hBM, hBT⟩ :=
      bbo w ⟨(fsW.subset hw.1).1, hw.2⟩
        (O ∩ interior J.space) (hO.inter isOpen_interior) ⟨hwO, hwJ⟩
    refine ⟨B, hwB, (fun x hx => ⟨(hBO hx).1, hJQ (interior_subset (hBO hx).2)⟩),
      hBw, aXD, aVs, ?_, hBT⟩
    intro x hx
    exact (ciI x (interior_subset (hBO hx).2)).trans (hBM x hx)
  refine ⟨G, dQ, hG, hGT, dtg, hinterior, ayC, hfinite,
    aar, b28, bYB, mGd, gRt,
    e0R, ⟨W, hW, hDW, c4E, fio⟩, aawj, ?_⟩
  intro a has ha2 hret
  have ha : a ∈ K.faces := K.down_closed hs has (Finset.card_pos.mp (by omega))
  obtain ⟨F, R, n, labels, ciN, i, p, hRF, hFR, n8, hbase, gRn, kc9,
      kda, hinner, mFI, qO2, lU, hdp, cW, cwt, fT1,
      am5, axW, aawk⟩ := aqe a has ha2 hret
  obtain ⟨f, hf, hfi, bX9, hfu, hfv, agO, hfS, f6q, a5u, hfin,
      kdb, fsY⟩ := aawk univ isOpen_univ (subset_univ _)
  obtain ⟨c, hc, bAO, hcne, hleft, hright, qO5, qO6, hwball,
      aawl, afx6, mFM, kO, axis, mFN, qO4⟩ :=
    fsY 1 zero_lt_one
  have bHx : c ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hc
  have iNP := Ioo_subset_Icc_self bHx
  have e0K : EqOn (F ∘ R) id (convexHull ℝ (A '' (s : Set E))) :=
    hFR.mono (convexHull_subset_affineSpan _)
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  have mGH := cLJ.mono (affineSpan_mono ℝ (convexHull_mono has))
  have a5w : intrinsicInterior ℝ (convexHull ℝ (A '' (a : Set E))) =
      A '' intrinsicInterior ℝ (convexHull ℝ (a : Set E)) := by
    change intrinsicInterior ℝ (convexHull ℝ (A.toAffineMap '' (a : Set E))) =
      A.toAffineMap '' intrinsicInterior ℝ (convexHull ℝ (a : Set E))
    rw [← A.toAffineMap.image_convexHull]
    exact A.toAffineMap.eBJ _ mGH
  have hpa (k : Fin 2) : p k ∈ convexHull ℝ (A '' (a : Set E)) := intrinsicInterior_subset (cwt k)
  have hpT (k : Fin 2) : p k ∈ convexHull ℝ (A '' (s : Set E)) :=
    convexHull_mono (image_mono has) (hpa k)
  have hpG (k : Fin 2) : p k ∈ G.space := by
    have hpR : R (p k) ∈ R '' G.space := (axW.symm.subset (by fin_cases k <;> simp)).1
    obtain ⟨y, hy, heq⟩ := hpR
    have hyp : y = p k := (e0K (hGT hy)).symm.trans
      ((congrArg F heq).trans (e0K (hpT k)))
    exact hyp ▸ hy
  have qPC (k : Fin 2) : ∃ u ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)),
      A u = p k ∧ g u = Q.symm (p k) := by
    obtain ⟨u, hu, heq⟩ := a5w.subset (cwt k)
    refine ⟨u, hu, heq, ?_⟩
    have hus := convexHull_mono has (intrinsicInterior_subset hu)
    rw [← heq, ← hA hus]
    exact (Q.left_inv (hmap hus)).symm
  have qPD (k : Fin 2) : Q.symm (p k) ∈ dQ '' (⋃ i, S i) :=
    (aar.subset ⟨p k, hpG k, rfl⟩).1
  have aawm (k : Fin 2) : Q.symm (p k) ∈ g '' convexHull ℝ (a : Set E) := by
    obtain ⟨u, hu, _, heq⟩ := qPC k
    exact ⟨u, intrinsicInterior_subset hu, heq⟩
  have kdn (k : Fin 2) : Q.symm (p k) ∈ (g '' convexHull ℝ (a : Set E)) ∩ (⋃ i, S i) :=
    (e0R a ha ha2.le).subset ⟨aawm k, qPD k⟩
  obtain ⟨u, hu, huA, huQ⟩ := qPC 0
  have huZ : g u ∉ Z := fun hz => disjoint_left.mp aawi (huQ.symm ▸ qPD 0) hz
  have hFW : F '' ((fun t : ℝ => f (c, t)) '' I) ⊆
      A '' (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
        intrinsicInterior ℝ (convexHull ℝ (a : Set E))) := by
    have aYT : F '' (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) =
        convexHull ℝ (A '' (a : Set E)) := by
      rw [← Polygon.ef3
        (show ((0 : ℝ), (0 : ℝ)).2 = 0 from rfl)
        (show ((1 : ℝ), (0 : ℝ)).2 = 0 from rfl) zero_le_one]
      exact hbase
    have hh := aawn K g hgi hs has Q A hmap hA
      F R hRF e0K aYT f c (fun t ht => hfin (c, t) ⟨bHx, ht⟩)
      (by
        intro t ht
        rcases ht with ht | ht
        · subst t
          exact ⟨(kdb c bHx).1, (f6q c iNP).1⟩
        · rw [mem_singleton_iff] at ht
          subst t
          exact ⟨(kdb c bHx).2, (f6q c iNP).2⟩)
    exact image_subset_iff.mpr hh
  have hup : ∀ z ∈ ((fun t : ℝ => f (c, t)) '' I), 0 ≤ z.2 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, heq⟩ := bX9
      (show (c, t) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I from ⟨iNP, ht⟩)
    obtain ⟨z, hz, rfl⟩ := n8.symm.subset hy
    rw [hRF] at heq
    change 0 ≤ (f (c, t)).2
    rw [← heq]
    exact ((b7C z).mp hz).2.1
  have hpq : (f (c, 0)).1 < (f (c, 1)).1 := lt_trans hleft (lt_trans fT1 hright)
  have hGM : R '' (convexHull ℝ (A '' (s : Set E)) ∩ M.space) = R '' G.space := by
    rw [fsW, inter_comm]
  rw [hGM] at kO
  have kS : (R '' G.space) ∩ segment ℝ (f (c, 0)) (f (c, 1)) =
      {R (p 0), R (p 1)} := by rwa [inter_comm]
  have hcd : R (p 0) ≠ R (p 1) := fun heq => fT1.ne (congrArg Prod.fst heq)
  have aawo : ((g '' convexHull ℝ (a : Set E)) ∩ (dQ '' (⋃ i, S i))).Finite := by
    rw [e0R a ha ha2.le, inter_comm]
    exact alO a ha ha2
  obtain ⟨H, C, U, hU, hC, hCU, hUZ, hUV, dHc, hHC, hHU, apQ, aNc,
      hfix, himage, aJE, bqZ, hHZ, hHV, abZ, mDU, fs4, mGI⟩ :=
    aaoQ e he hK hNK g hgc hgi hZ hmark hs ha hs3 ha2 has
      hu huZ Q hQ A hmap hA F R hRF hFR n8 hbase aawl hpq
      (f6q c iNP).1 (f6q c iNP).2 hup mFM hFW G hGT
      aar kO kS hcd aawo
  have hjp (k : Fin 2) : Q.symm (F (R (p k))) = Q.symm (p k) := congrArg Q.symm (e0K (hpT k))
  have qPE : Q.symm (p 0) ≠ Q.symm (p 1) := by
    intro heq
    have hpQ (k : Fin 2) : p k ∈ Q.target := hJQ (hMJ ((fsW.subset (hpG k)).1))
    exact hcd (congrArg R (Q.symm.injOn (hpQ 0) (hpQ 1) heq))
  simp only [hjp] at aJE
  rw [e0R a ha ha2.le] at aJE bqZ
  have mGJ (t : Finset E) (ht : t ∈ K.faces) (ht2 : t.card ≤ 2) (hta : t ≠ a) :
      (g '' convexHull ℝ (t : Set E)) ∩ (H.symm '' (dQ '' (⋃ i, S i))) =
        (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i) :=
    (abZ t ht ht2 hta).trans (e0R t ht ht2)
  have aawp : Disjoint (H.symm '' (dQ '' (⋃ i, S i))) (g '' K.vertices) := by
    apply disjoint_left.mpr
    rintro z ⟨y, ⟨x, hx, rfl⟩, heq⟩ hz
    have heq' := congrArg H heq
    simp only [H.apply_symm_apply, hHV hz, id_eq] at heq'
    have hxz : x = z := dQ.injective (heq'.trans (gRt hz).symm)
    exact disjoint_left.mp hSV hx (hxz.symm ▸ hz)
  refine ⟨H, C, U, Q.symm (p 0), Q.symm (p 1), qPE, kdn 0, kdn 1,
    hU, hC, hCU, hUZ, hUV, dHc, hHC, hHU, apQ, aNc, aJE, bqZ,
    hHZ, hHV, mGJ, ?_, ?_, ?_⟩
  · intro t ht ht2 hta
    rw [mGJ t ht ht2 hta]
  · apply aapa K hK g hgi
      (⋃ i, S i) (H.symm '' (dQ '' (⋃ i, S i))) hSV aawp
      (fun t => by simpa only [inter_comm] using alO t.1 t.2.1 t.2.2)
      ⟨a, ha, ha2⟩ qPE (kdn 0) (kdn 1) aJE
    intro t hta
    exact mGJ t.1 t.2.1 t.2.2.le (fun h => hta (Subtype.ext h))
  · intro i t ht ht2
    apply (iNJ i t ht ht2).aakK H.symm hC.isClosed
    · apply disjoint_left.mpr
      rintro z hzC ⟨hzS, hzt⟩
      by_cases hta : t = a
      · subst t
        exact disjoint_left.mp mGI hzC ⟨hzt,
          image_mono (image_mono (subset_iUnion S i)) hzS⟩
      · exact disjoint_left.mp (dHc t ht ht2.le hta) (hCU hzC) hzt
    · intro z hz
      apply H.injective
      change H (H.symm z) = H z
      rw [H.apply_symm_apply, hHC z hz]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaRy
    {X γ ρ κ : Type*} [TopologicalSpace X] [Finite γ] [Finite ρ] [Finite κ]
    {B F cap D : Set X} (P : γ → Set X) (rim : ρ → Set X) (S : κ → Set X)
    (hP : ∀ c, IsClosed (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (a38 : (⋃ i, S i) ∩ B ⊆ ⋃ c, P c) (hPS : ∀ c, P c ⊆ ⋃ i, S i)
    (hS : ∀ i, IsClosed (S i)) (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (hF : IsClosed F) (hFB : F ⊆ B) (lW : ∀ j, IsConnected (rim j))
    (cwK : Pairwise fun j k => Disjoint (rim j) (rim k))
    (bG3 : (⋃ j, rim j) = (⋃ i, S i) ∩ F)
    (i : κ) (V : Fin 2 → Set X) (hV : ∀ k, IsClosed (V k))
    (mMd : V 0 ∪ V 1 = S i) (iPL : V 0 ∩ V 1 ⊆ cap)
    (hcap : IsClosed cap) (cLz : Disjoint cap F)
    (c : γ) (kS : cap ∩ (⋃ i, S i) ⊆ P c)
    (a : ρ) (haP : rim a ⊆ P c)
    (abZ : ∃ y ∈ P c ∩ F, y ∉ rim a)
    (repair : Fin 2) (haV : rim a ⊆ V repair)
    (cvy : ∀ x ∈ rim a, connectedComponentIn ((V repair ∪ cap) ∩ B) x = D)
    (bbm : D ∩ F = rim a) :
    ∃ (old : ρ → γ) (side : ρ → ({j : κ // j ≠ i} ⊕ Fin 2)) (point : ρ → X),
      (∀ j, rim j ⊆ P (old j) ∧ point j ∈ rim j) ∧
      side a = Sum.inr repair ∧
      (∀ j, rim j ⊆ Sum.elim (fun k : {j : κ // j ≠ i} => S k.val) V (side j)) ∧
      ∀ selected : Set ({j : κ // j ≠ i} ⊕ Fin 2),
        let retained := {j | side j ∈ selected}
        let family := Sum.elim (fun k : {j : κ // j ≠ i} => S k.val) (fun k => V k ∪ cap)
        let label := fun j => (side j, connectedComponentIn (family (side j) ∩ B) (point j))
        retained.ncard - (label '' retained).ncard < Nat.card ρ - (Set.range old).ncard := by
  classical
  have dtP (j : ρ) : rim j ⊆ (⋃ i, S i) ∩ F :=
    (subset_iUnion rim j).trans bG3.subset
  have hold (j : ρ) : ∃ c, rim j ⊆ P c := by
    obtain ⟨c,hc,_⟩ := (lW j).cDW P hP aLv
      (fun x hx => a38 ⟨(dtP j hx).1,hFB (dtP j hx).2⟩)
    exact ⟨c,hc⟩
  choose old hold using hold
  have hoa : old a = c := by
    obtain ⟨x,hx⟩ := (lW a).nonempty
    by_contra hn
    exact disjoint_left.mp (aLv hn) (hold a hx) (haP hx)
  obtain ⟨y,hy,f7H⟩ := abZ
  obtain ⟨b,hyb⟩ := mem_iUnion.mp (bG3.symm.subset ⟨hPS c hy.1,hy.2⟩)
  have hab : a ≠ b := by
    intro heq
    exact f7H (heq.symm ▸ hyb)
  have hob : old b = c := by
    by_contra hn
    exact disjoint_left.mp (aLv hn) (hold b hyb) hy.1
  let R : ({j : κ // j ≠ i} ⊕ Fin 2) → Set X :=
    Sum.elim (fun k => S k.val) V
  let caps : ({j : κ // j ≠ i} ⊕ Fin 2) → Set X :=
    Sum.elim (fun _ => ∅) (fun _ => cap)
  have hVS (k : Fin 2) : V k ⊆ S i := by
    fin_cases k
    · exact subset_union_left.trans mMd.subset
    · exact subset_union_right.trans mMd.subset
  have bYx (k) : IsClosed (R k ∩ F) := by
    cases k with
    | inl k => exact (hS k.val).inter hF
    | inr k => exact (hV k).inter hF
  have eWR : Pairwise fun k l => Disjoint (R k ∩ F) (R l ∩ F) := by
    intro k l hkl
    apply disjoint_left.mpr
    rintro x ⟨hx,hxF⟩ ⟨hy,hyF⟩
    cases k with
    | inl k =>
      cases l with
      | inl l => exact disjoint_left.mp (aP4 (by intro h; exact hkl (by simpa [Subtype.ext_iff] using h))) hx hy
      | inr l => exact disjoint_left.mp (aP4 k.property) hx (hVS l hy)
    | inr k =>
      cases l with
      | inl l => exact disjoint_left.mp (aP4 l.property) hy (hVS k hx)
      | inr l =>
        have hne : k ≠ l := fun h => hkl (congrArg Sum.inr h)
        have aLX : x ∈ cap := by
          fin_cases k <;> fin_cases l
          · exact (hne rfl).elim
          · exact iPL ⟨hx,hy⟩
          · exact iPL ⟨hy,hx⟩
          · exact (hne rfl).elim
        exact disjoint_left.mp cLz aLX hxF
  have fug : (⋃ i, S i) ∩ F ⊆ ⋃ k, R k ∩ F := by
    rintro x ⟨hx,hxF⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · subst j
      rcases mMd.symm.subset hj with hx | hx
      · exact mem_iUnion.mpr ⟨Sum.inr 0,hx,hxF⟩
      · exact mem_iUnion.mpr ⟨Sum.inr 1,hx,hxF⟩
    · exact mem_iUnion.mpr ⟨Sum.inl ⟨j,hji⟩,hj,hxF⟩
  obtain ⟨side,point,hpoint,kH,hcount⟩ := aaRO
    P rim old R caps hP aLv a38 hPS c (by intro k; cases k <;> simp [caps,hcap])
    (by intro k; cases k with
      | inl k => simp [caps]
      | inr k => exact kS) lW
    (fun j x hx => ⟨⟨(dtP j hx).1,hFB (dtP j hx).2⟩,(dtP j hx).2⟩)
    hold cwK bYx (by intro k; cases k with
      | inl k => exact subset_iUnion S k.val
      | inr k => exact (hVS k).trans (subset_iUnion S i)) fug eWR hab
    (hoa.trans hob.symm) (Sum.inr repair) haV cvy bbm
  refine ⟨old,side,point,fun j => ⟨hold j,(hpoint j).1⟩,kH,fun j => (hpoint j).2,?_⟩
  intro selected
  have acg (k) : R k ∪ caps k =
      Sum.elim (fun j : {j : κ // j ≠ i} => S j.val) (fun j => V j ∪ cap) k := by
    cases k <;> simp [R,caps]
  simpa only [acg] using hcount selected
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
theorem aaUi
    {E : Type*} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
    {D r : Set E} (hD : c8 (ℝ × ℝ) D r)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (hLr : L.space = r) :
    L.aiu = 0 := by
  let c : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨H,hH,hHr⟩ := hD.aXz c
  let e := H.aqz hD.1 isClosed_closedBall.frontier_subset hHr
  have he : e.f8 := hH.aqz hD.1
    isClosed_closedBall.frontier_subset hHr L hL hLr
  have hr : frontier (closedBall (0 : Fin 2 → ℝ) 1) = sphere (0 : Fin 2 → ℝ) 1 :=
    frontier_closedBall _ (by norm_num)
  let G := (Homeomorph.setCongr hr.symm).trans
    (e.symm.trans (Homeomorph.setCongr hLr.symm))
  have hG : G.f8 := he.symm.setCongr hr hLr.symm
  exact dO.Annuli.mMT L hL G hG
end PoincareMT.aY.aeQ
end
