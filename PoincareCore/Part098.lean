/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import PoincareCore.Part094
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => Diffeomorph
local notation:max "Qc" => ContDiff
local notation:max "Qd" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (phi : Qb (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
@[instance_reducible]
noncomputable def iLQ :
    ChartedSpace cZ (ULift.{u} (aSY phi)) where
  atlas := Set.range (fun p : aSY phi =>
    (Homeomorph.toOpenPartialHomeomorph
      (Homeomorph.ulift : ULift.{u} (aSY phi) ≃ₜ aSY phi)).trans
        (chartAt cZ p))
  chartAt p := (Homeomorph.toOpenPartialHomeomorph
    (Homeomorph.ulift : ULift.{u} (aSY phi) ≃ₜ aSY phi)).trans
      (chartAt cZ p.down)
  mem_chart_source p := by
    refine ⟨Set.mem_univ p, ?_⟩
    change p.down ∈ (chartAt cZ p.down).source
    exact mem_chart_source _ p.down
  chart_mem_atlas p := ⟨p.down, rfl⟩
theorem mCo :
    letI := iLQ.{u} phi
    IsManifold (𝓡 3) ∞ (ULift.{u} (aSY phi)) := by
  let := iLQ.{u} phi
  apply isManifold_of_contDiffOn (𝓡 3) ∞ (ULift.{u} (aSY phi))
  intro e e' he he'
  obtain ⟨p, rfl⟩ := he
  obtain ⟨p', rfl⟩ := he'
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chartAt cZ p')
      (chartAt cZ p').source := contMDiffOn_chart
  have hcs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (chartAt cZ p).symm
      (chartAt cZ p).target := contMDiffOn_chart_symm
  simpa only [mfld_simps, Set.preimage_preimage, Function.comp_def,
    Homeomorph.apply_symm_apply] using (hc.comp' hcs).contDiffOn
attribute [local instance] iLQ mCo
theorem kbt :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (ULift.down : ULift.{u} (aSY phi) → aSY phi) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
theorem qKH :
    ContMDiff (𝓡 3) (𝓡 3) ∞
      (ULift.up : aSY phi → ULift.{u} (aSY phi)) := by
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓡 3) (x := p)
noncomputable def bwE : l5.{u} := by
  letI : MeasurableSpace (ULift.{u} (aSY phi)) :=
    borel (ULift.{u} (aSY phi))
  exact {
    carrier := ULift.{u} (aSY phi)
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := iLQ phi
    isManifold := mCo phi
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology }
theorem aahx :
    IsCompact (Set.univ : Set (bwE.{u} phi).carrier) := by
  let : CompactSpace (ULift.{u} (aSY phi)) :=
    Homeomorph.ulift.symm.surjective.compactSpace Homeomorph.ulift.symm.continuous
  change IsCompact (Set.univ : Set (ULift.{u} (aSY phi)))
  exact isCompact_univ
theorem aahy :
    IsConnected (Set.univ : Set (bwE.{u} phi).carrier) := by
  let : ConnectedSpace (ULift.{u} (aSY phi)) :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  change IsConnected (Set.univ : Set (ULift.{u} (aSY phi)))
  exact isConnected_univ
noncomputable def aahz : aYj (bwE.{u} phi) where
  projection q := bGS phi q.down
  cSw := (qKI phi).comp continuous_uliftDown
  dGF := by
    intro b
    obtain ⟨q, hq⟩ := aajn phi b
    exact ⟨ULift.up q, hq⟩
  a12 := (mCp phi).comp (kbt phi)
  dTl := by
    intro b
    refine ⟨eZB b, qFz b, z8O b,
      (fun q => kbu phi b q.down),
      (fun p => ULift.up (efS phi b p)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨Set.mem_univ _, hq⟩
      · intro hp
        refine ⟨ULift.up (efS phi b p), ?_,
          qKJ phi b p⟩
        change bGS phi (efS phi b p) ∈ eZB b
        rw [mCq]
        exact hp.2
    · intro q _
      apply ULift.ext
      exact aajo phi b q.down
    · intro p _
      exact qKJ phi b p
    · exact (aajp phi b).comp
        (kbt phi).contMDiffOn (fun _ hq => hq)
    · exact (qKH phi).comp_contMDiffOn
        (aajq phi b)
    · intro q _
      rfl
end PoincareMT.M38
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.M38
noncomputable def cUX (a t : ℝ) : ℝ :=
  a * t + (1 - a) * cUO t * t
theorem qJ9 (a : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    cUX a t = a * t := by
  rw [cUX, qGZ ht]
  ring
theorem mB6 (a : ℝ) {t : ℝ} (ht : 1 / 4 ≤ |t|) :
    cUX a t = t := by
  rw [cUX, qG0 ht]
  ring
theorem kbn (a : ℝ) : Qc ℝ ∞ (cUX a) :=
  (contDiff_const.mul contDiff_id).add
    ((contDiff_const.mul mAF).mul contDiff_id)
theorem qKa {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (t : ℝ) :
    0 < deriv (cUX a) t := by
  have hd := ((hasDerivAt_id t).const_mul a).add
    (((qG1 t).const_mul (1 - a)).mul (hasDerivAt_id t))
  change HasDerivAt (cUX a) _ t at hd
  have oA : deriv (cUX a) t =
      a + (1 - a) * cUO t +
        (1 - a) * 64 * t ^ 2 * deriv Real.smoothTransition (32 * t ^ 2 - 1) := by
    rw [hd.deriv]
    simp only [id_eq]
    ring
  rw [oA]
  have hq : 0 ≤ cUO t := Real.smoothTransition.nonneg _
  have hdq : 0 ≤ deriv Real.smoothTransition (32 * t ^ 2 - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr ha1.le) hq))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le)
      (by norm_num)) (sq_nonneg t)) hdq)
theorem aahJ {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    StrictMono (cUX a) :=
  strictMono_of_deriv_pos (qKa ha ha1)
theorem aahK (a : ℝ) :
    Function.Surjective (cUX a) := by
  intro y
  let l := min y (-1)
  let r := max y 1
  have hl : l ≤ -1 := min_le_right _ _
  have hr : 1 ≤ r := le_max_right _ _
  have hly : l ≤ y := min_le_left _ _
  have hyr : y ≤ r := le_max_left _ _
  have hfl : cUX a l = l := mB6 a (by
    rw [abs_of_nonpos (by linarith : l ≤ 0)]
    linarith)
  have hfr : cUX a r = r := mB6 a (by
    rw [abs_of_nonneg (by linarith : 0 ≤ r)]
    linarith)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (hly.trans hyr)
    (kbn a).continuous.continuousOn
    (show y ∈ Icc (cUX a l) (cUX a r) by
      rw [hfl, hfr]
      exact ⟨hly, hyr⟩)
  exact ⟨t, ht⟩
noncomputable def eZW (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : ℝ ≃o ℝ :=
  (aahJ ha ha1).orderIsoOfSurjective _
    (aahK a)
@[simp] theorem aahL (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (t : ℝ) :
    eZW a ha ha1 t = cUX a t := rfl
theorem aahM {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Qc ℝ ∞ (eZW a ha ha1).symm := by
  apply (eZW a ha ha1).toHomeomorph.contDiff_symm_deriv
    (fun t => (qKa ha ha1 t).ne')
    (fun t => ((kbn a).differentiable (by simp) t).hasDerivAt)
    (kbn a)
theorem aahN {a t : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (ht : |t| ≤ a / 8) : (eZW a ha ha1).symm t = t / a := by
  apply (eZW a ha ha1).injective
  rw [OrderIso.apply_symm_apply, aahL,
    qJ9 a (by
      rw [abs_div, abs_of_pos ha]
      exact (div_le_iff₀ ha).mpr (by linarith))]
  field_simp
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private noncomputable def b2V : ℝ ≃o ℝ :=
  efD (1 / 2) (by norm_num) (by norm_num)
noncomputable def coH : ℝ ≃o ℝ :=
  (OrderIso.subRight (1 : ℝ)).trans (b2V.trans (OrderIso.addLeft 1))
noncomputable def dfL : ℝ ≃o ℝ where
  toFun t := 1 - 2 * b2V ((1 - t) / 2)
  invFun t := 1 - 2 * b2V.symm ((1 - t) / 2)
  left_inv t := by
    change 1 - 2 * b2V.symm
      ((1 - (1 - 2 * b2V ((1 - t) / 2))) / 2) = t
    rw [show (1 - (1 - 2 * b2V ((1 - t) / 2))) / 2 =
      b2V ((1 - t) / 2) by ring, OrderIso.symm_apply_apply]
    ring
  right_inv t := by
    change 1 - 2 * b2V
      ((1 - (1 - 2 * b2V.symm ((1 - t) / 2))) / 2) = t
    rw [show (1 - (1 - 2 * b2V.symm ((1 - t) / 2))) / 2 =
      b2V.symm ((1 - t) / 2) by ring, OrderIso.apply_symm_apply]
    ring
  map_rel_iff' := by
    intro a b
    change 1 - 2 * b2V ((1 - a) / 2) ≤
      1 - 2 * b2V ((1 - b) / 2) ↔ a ≤ b
    constructor
    · intro h
      have hF : b2V ((1 - b) / 2) ≤ b2V ((1 - a) / 2) := by
        linarith
      have h' := b2V.le_iff_le.mp hF
      linarith
    · intro h
      have hF := b2V.monotone (show (1 - b) / 2 ≤ (1 - a) / 2 by linarith)
      linarith
theorem qGy (t : ℝ) :
    coH t = 1 + bYt (1 / 2) (t - 1) := rfl
theorem qGz (t : ℝ) :
    dfL t = 1 - 2 * bYt (1 / 2) ((1 - t) / 2) := rfl
theorem aaaQ (t : ℝ) :
    coH.symm t =
      1 + (efD (1 / 2) (by norm_num) (by norm_num)).symm (t - 1) := by
  apply coH.injective
  rw [OrderIso.apply_symm_apply]
  change t = 1 + b2V
    (1 + b2V.symm (t - 1) - 1)
  rw [show 1 + b2V.symm (t - 1) - 1 =
    b2V.symm (t - 1) by ring, OrderIso.apply_symm_apply]
  ring
theorem aaaR : Qc ℝ ∞ coH := by
  change Qc ℝ ∞ (fun t : ℝ => 1 + bYt (1 / 2) (t - 1))
  exact contDiff_const.add ((fr1 (1 / 2)).comp
    (contDiff_id.sub contDiff_const))
theorem aaaS : Qc ℝ ∞ dfL := by
  change Qc ℝ ∞ (fun t : ℝ =>
    1 - 2 * bYt (1 / 2) ((1 - t) / 2))
  exact contDiff_const.sub (contDiff_const.mul ((fr1 (1 / 2)).comp
    ((contDiff_const.sub contDiff_id).div_const 2)))
theorem aaaT :
    Qc ℝ ∞ coH.symm := by
  rw [show (coH.symm : ℝ → ℝ) = _ from
    funext aaaQ]
  exact contDiff_const.add ((iKr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)).comp
      (contDiff_id.sub contDiff_const))
theorem aaaU :
    Qc ℝ ∞ dfL.symm := by
  change Qc ℝ ∞ (fun t : ℝ =>
    1 - 2 * (efD (1 / 2) (by norm_num) (by norm_num)).symm
      ((1 - t) / 2))
  exact contDiff_const.sub (contDiff_const.mul ((iKr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)).comp
      ((contDiff_const.sub contDiff_id).div_const 2)))
theorem qGA {t : ℝ} (ht : t ≤ 1 / 2) :
    coH t = t := by
  rw [qGy, eAY (1 / 2) (by
    rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    linarith)]
  ring
theorem qGB {t : ℝ} (ht : t ≤ 1 / 2) :
    dfL t = t := by
  rw [qGz, eAY (1 / 2) (by
    rw [abs_of_nonneg (by linarith : 0 ≤ (1 - t) / 2)]
    linarith)]
  ring
@[simp] theorem aaaV : coH 0 = 0 :=
  qGA (by norm_num)
@[simp] theorem aaaW : dfL 0 = 0 :=
  qGB (by norm_num)
@[simp] theorem aaaX : coH 1 = 1 := by
  change 1 + b2V (1 - 1) = 1
  have hzero : b2V 0 = 0 :=
    j98 (1 / 2) (by norm_num) (by norm_num)
  rw [sub_self, hzero, add_zero]
@[simp] theorem aaaY : dfL 1 = 1 := by
  change 1 - 2 * b2V ((1 - 1) / 2) = 1
  have hzero : b2V 0 = 0 :=
    j98 (1 / 2) (by norm_num) (by norm_num)
  rw [sub_self, zero_div, hzero, mul_zero, sub_zero]
theorem kaz {s : ℝ} (hs : |s| ≤ 1 / 8) :
    coH (1 - s) = (1 + s / 2) / (1 + s) := by
  have hden : 1 + s ≠ 0 := by have h := (abs_le.mp hs).1; linarith
  rw [qGy, show 1 - s - 1 = -s by ring,
    gPD (1 / 2) (by simpa only [abs_neg] using hs)]
  rw [sub_neg_eq_add]
  field_simp [hden]
  ring
theorem qGC {s : ℝ} (hs : |s| ≤ 1 / 8) :
    dfL (1 + s) = (1 + s) / (1 + s / 2) := by
  have hden : 1 + s / 2 ≠ 0 := by have h := (abs_le.mp hs).1; linarith
  have htwo : 2 + s ≠ 0 := by have h := (abs_le.mp hs).1; linarith
  have cQ : |(1 - (1 + s)) / 2| ≤ 1 / 8 := by
    rw [abs_le]
    have h := abs_le.mp hs
    constructor <;> linarith
  rw [qGz, gPD (1 / 2) cQ]
  have heq : 1 - (1 - (1 + s)) / 2 = 1 + s / 2 := by ring
  rw [heq]
  field_simp [hden, htwo]
  ring
theorem qGD :
    coH (9 / 8) = 15 / 14 := by
  have h := kaz (s := -1 / 8) (by norm_num)
  norm_num at h
  exact h
theorem aaaZ :
    dfL (9 / 8) = 18 / 17 := by
  have h := qGC (s := 1 / 8) (by norm_num)
  norm_num at h
  exact h
private theorem aaa0 (e : ℝ ≃o ℝ) (he0 : e 0 = 0) : e.symm 0 = 0 := by
  apply e.injective
  rw [OrderIso.apply_symm_apply, he0]
private noncomputable def qGE (e : ℝ ≃o ℝ)
    (he : Qc ℝ ∞ e) (hi : Qc ℝ ∞ e.symm)
    (hfix : ∀ t, t ≤ 1 / 2 → e t = t) :
    Qb (𝓡 3) (𝓡 3) cZ cZ ∞ := by
  have he0 : e 0 = 0 := hfix 0 (by norm_num)
  have dsE (t : ℝ) (ht : t ≤ 1 / 2) : e.symm t = t := by
    apply e.injective
    rw [OrderIso.apply_symm_apply, hfix t ht]
  exact {
    toFun := bwF e
    invFun := bwF e.symm
    left_inv := fsc e he0
    right_inv := fsc e.symm (aaa0 e he0)
    contMDiff_toFun := contMDiff_iff_contDiff.mpr
      (fsd e he (1 / 2) 1 (by norm_num)
        (fun t ht => by simpa only [one_mul] using hfix t ht))
    contMDiff_invFun := contMDiff_iff_contDiff.mpr
      (fsd e.symm hi (1 / 2) 1 (by norm_num)
        (fun t ht => by simpa only [one_mul] using dsE t ht)) }
noncomputable def f47 :
    Qb (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  qGE coH aaaR
    aaaT (fun _ => qGA)
noncomputable def kaA :
    Qb (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  qGE dfL aaaS
    aaaU (fun _ => qGB)
theorem qGF (x : cZ) :
    ‖f47 x‖ = coH ‖x‖ :=
  gPT _ aaaV
    (fun t ht => by simpa using coH.monotone ht) x
theorem aaa1 (x : cZ) :
    ‖kaA x‖ = dfL ‖x‖ :=
  gPT _ aaaW
    (fun t ht => by simpa using dfL.monotone ht) x
private theorem qGG (f : ℝ → ℝ) (z : aZ)
    {t : ℝ} (ht : 0 < t) : bwF f (t • z.val) = f t • z.val := by
  rw [bwF, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    show ‖z.val‖ = 1 by simp, mul_one, smul_smul, div_mul_cancel₀ _ ht.ne']
theorem qGH (z : aZ) {t : ℝ} (ht : 0 < t) :
    f47 (t • z.val) = coH t • z.val :=
  qGG _ z ht
theorem aaa2 (z : aZ) {t : ℝ} (ht : 0 < t) :
    kaA (t • z.val) = dfL t • z.val :=
  qGG _ z ht
private theorem eZH {a : ℝ} (ha8 : a ≤ 1 / 8) : a < 1 := by
  linarith
variable {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
include ha ha8
noncomputable def eZI :
    Qb (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  ((bni 1 a ha (eZH ha8)).trans
    f47).trans
      ((LinearEquiv.smulOfNeZero ℝ cZ (3 / 2 : ℝ)
        (by norm_num)).toContinuousLinearEquiv.toDiffeomorph)
noncomputable def eZJ :
    Qb (𝓡 3) (𝓡 3) cZ cZ ∞ :=
  ((bni 1 a ha (eZH ha8)).trans
    kaA).trans
      ((LinearEquiv.smulOfNeZero ℝ cZ (8 / 3 : ℝ)
        (by norm_num)).toContinuousLinearEquiv.toDiffeomorph)
theorem qGI (x : cZ) :
    eZI ha ha8 x =
      (3 / 2 : ℝ) • f47
        (bni 1 a ha (eZH ha8) x) := rfl
theorem qGJ (x : cZ) :
    eZJ ha ha8 x =
      (8 / 3 : ℝ) • kaA
        (bni 1 a ha (eZH ha8) x) := rfl
theorem qGK (x : cZ) :
    ‖eZI ha ha8 x‖ =
      (3 / 2) * coH (bDN 1 a ‖x‖) := by
  rw [qGI, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), qGF,
    iKY]
theorem qGL (x : cZ) :
    ‖eZJ ha ha8 x‖ =
      (8 / 3) * dfL (bDN 1 a ‖x‖) := by
  rw [qGJ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3), aaa1,
    iKY]
private theorem qGM {x : cZ}
    (hx : x ∈ Metric.ball 0 2) : bDN 1 a ‖x‖ < 9 / 8 := by
  have hm : bni 1 a ha (eZH ha8) x ∈
      Metric.ball 0 (1 + a) := by
    rw [← gPU ha (eZH ha8)]
    exact Set.mem_image_of_mem _ hx
  have hnorm : bDN 1 a ‖x‖ < 1 + a := by
    simpa only [Metric.mem_ball, dist_zero_right, iKY] using hm
  linarith
theorem aaa3 {x : cZ}
    (hx : x ∈ Metric.ball 0 2) : ‖eZI ha ha8 x‖ < 45 / 28 := by
  have h := coH.strictMono (qGM ha ha8 hx)
  rw [qGD] at h
  rw [qGK]
  linarith
theorem aaa4 :
    Set.MapsTo (eZI ha ha8) (Metric.ball 0 2) (Metric.ball 0 2) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have h := aaa3 ha ha8 hx
  linarith
theorem aaa5 {x : cZ}
    (hx : x ∈ Metric.ball 0 2) :
    dfL (bDN 1 a ‖x‖) < 18 / 17 := by
  have h := dfL.strictMono (qGM ha ha8 hx)
  rwa [aaaZ] at h
theorem aaa6 {x : cZ}
    (hx : x ∈ Metric.ball 0 2) : ‖eZJ ha ha8 x‖ < 48 / 17 := by
  rw [qGL]
  have h := aaa5 ha ha8 hx
  linarith
private theorem qGN
    (e : Qb (𝓡 3) (𝓡 3) cZ cZ ∞)
    (f : ℝ ≃o ℝ) (hf1 : f 1 = 1) (r : ℝ) (hr : 0 < r)
    (hnorm : ∀ x, ‖e x‖ = r * f (bDN 1 a ‖x‖)) :
    e '' Metric.closedBall 0 1 = Metric.closedBall 0 r := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have himage : e x ∈ e '' Metric.closedBall 0 1 ↔ x ∈ Metric.closedBall 0 1 :=
    e.injective.mem_set_image
  change e x ∈ e '' Metric.closedBall 0 1 ↔ e x ∈ Metric.closedBall 0 r
  rw [himage]
  simp only [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hc := iKZ ha (eZH ha8)
  constructor
  · intro hx
    have hp : bDN 1 a ‖x‖ ≤ 1 := by
      simpa only [mAz] using hc.monotone hx
    have hf : f (bDN 1 a ‖x‖) ≤ 1 := by
      simpa only [hf1] using f.monotone hp
    nlinarith
  · intro hx
    have hf : f (bDN 1 a ‖x‖) ≤ f 1 := by
      rw [hf1]
      nlinarith
    have hp := f.le_iff_le.mp hf
    exact hc.le_iff_le.mp (by simpa only [mAz] using hp)
theorem aaa7 :
    eZI ha ha8 '' Metric.closedBall 0 1 =
      Metric.closedBall 0 (3 / 2) :=
  qGN ha ha8 _ _ aaaX (3 / 2)
    (by norm_num) (qGK ha ha8)
theorem aaa8 :
    eZJ ha ha8 '' Metric.closedBall 0 1 =
      Metric.closedBall 0 (8 / 3) :=
  qGN ha ha8 _ _ aaaY (8 / 3)
    (by norm_num) (qGL ha ha8)
private theorem qGO {s : ℝ} (hs : |s| < 1) : |a * s| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_pos ha]
  have h := mul_lt_mul_of_pos_left hs ha
  linarith
theorem aaa9 (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    eZI ha ha8 ((1 - s) • z.val) =
      ((3 / 2) * ((1 + a * s / 2) / (1 + a * s))) • z.val := by
  rw [qGI,
    gPV ha (eZH ha8) z (1 - s)
      (by linarith [hs.2])]
  have harg : 1 + a * (1 - s - 1) = 1 - a * s := by ring
  rw [harg, qGH z (by nlinarith [hs.2]),
    kaz (qGO ha ha8
      (abs_lt.mpr ⟨hs.1, by linarith [hs.2]⟩)), smul_smul]
theorem aaba (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    eZJ ha ha8 ((1 + s) • z.val) =
      ((8 / 3) * ((1 + a * s) / (1 + a * s / 2))) • z.val := by
  rw [qGJ,
    gPV ha (eZH ha8) z (1 + s)
      (by linarith [hs.1]), add_sub_cancel_left,
    aaa2 z (by nlinarith [mul_pos ha hs.1]),
    qGC (qGO ha ha8
      (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)), smul_smul]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped ContDiff
namespace PoincareMT.M38
theorem z9n (t : ℝ) : t - 1 ≤ aFY t := by
  rw [kao, bDN]
  have h := Real.smoothTransition.nonneg (4 * ((t - 1 / 2) / 2) - 1)
  nlinarith
noncomputable def cUL (k t : ℝ) : ℝ :=
  k * (aFY.symm (t / k) - 1)
noncomputable def mAb (k t : ℝ) : ℝ :=
  k * aFY (1 + t / k)
theorem mAc (k : ℝ) : Qc ℝ ∞ (cUL k) :=
  contDiff_const.mul
    ((qFJ.comp (contDiff_id.div_const k)).sub contDiff_const)
theorem z9o (k : ℝ) : Qc ℝ ∞ (mAb k) :=
  contDiff_const.mul
    (kap.comp (contDiff_const.add (contDiff_id.div_const k)))
theorem z9p {k : ℝ} (hk : 0 < k) : StrictMono (cUL k) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (aFY.symm.strictMono
      ((div_lt_div_iff_of_pos_right hk).mpr hst)) 1) hk
theorem z9q {k : ℝ} (hk : 0 < k) :
    Function.LeftInverse (mAb k) (cUL k) := by
  intro t
  change k * aFY
    (1 + k * (aFY.symm (t / k) - 1) / k) = t
  have harg : 1 + k * (aFY.symm (t / k) - 1) / k =
      aFY.symm (t / k) := by field_simp [hk.ne']; ring
  rw [harg, OrderIso.apply_symm_apply, mul_div_cancel₀ _ hk.ne']
theorem z9r {k : ℝ} (hk : 0 < k) (t : ℝ) :
    0 < deriv (cUL k) t := by
  have hnonneg : 0 ≤ deriv (cUL k) t := (z9p hk).monotone.deriv_nonneg
  have h := (((z9o k).differentiable (by simp)
    (cUL k t)).hasDerivAt.comp t
      (((mAc k).differentiable (by simp)) t).hasDerivAt).deriv
  have hcomp : mAb k ∘ cUL k = id :=
    funext (z9q hk)
  rw [hcomp, deriv_id] at h
  by_contra hnot
  have hzero : deriv (cUL k) t = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  simp only [hzero, mul_zero, one_ne_zero] at h
theorem z9s {k : ℝ} (hk : 0 < k) (t : ℝ) : cUL k t ≤ t := by
  have h := z9n (aFY.symm (t / k))
  rw [OrderIso.apply_symm_apply] at h
  have hmul := mul_le_mul_of_nonneg_left h hk.le
  simpa only [cUL, mul_div_cancel₀ _ hk.ne'] using hmul
theorem z9t {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    cUL k t = t := by
  have hinv : aFY.symm (t / k) = 1 + t / k := by
    apply aFY.injective
    rw [OrderIso.apply_symm_apply,
      qFK _ (by
        have hdiv : t / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hk.le
        linarith)]
    ring
  rw [cUL, hinv]
  field_simp [hk.ne']
  ring
noncomputable def dfH (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1)
noncomputable def coA (k t : ℝ) : ℝ :=
  (1 - dfH t) * cUL k t + dfH t * t
theorem mAd : Qc ℝ ∞ dfH :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem z9u : Monotone dfH := by
  intro s t hst
  exact Real.smoothTransition.monotone (by linarith)
theorem qEN (k : ℝ) {t : ℝ} (ht : t ≤ 1 / 8) :
    coA k t = cUL k t := by
  have hq : dfH t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [coA, hq]
  ring
theorem mzw (k : ℝ) {t : ℝ} (ht : 1 / 4 ≤ t) :
    coA k t = t := by
  have hq : dfH t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [coA, hq]
  ring
theorem qFL {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    coA k t = t := by
  rw [qEN k (by linarith), z9t hk ht]
theorem j96 (k : ℝ) : Qc ℝ ∞ (coA k) :=
  ((contDiff_const.sub mAd).mul (mAc k)).add
    (mAd.mul contDiff_id)
theorem z9v (k t : ℝ) :
    deriv (coA k) t =
      (1 - dfH t) * deriv (cUL k) t + dfH t +
        deriv dfH t * (t - cUL k t) := by
  have hq := (mAd.differentiable (by simp) t).hasDerivAt
  have hr := ((mAc k).differentiable (by simp) t).hasDerivAt
  have h := (((hasDerivAt_const t 1).sub hq).mul hr).add (hq.mul (hasDerivAt_id t))
  change HasDerivAt (coA k) _ t at h
  rw [h.deriv]
  simp only [id_eq, Pi.sub_apply, mul_one, zero_sub]
  ring
theorem qFM {k : ℝ} (hk : 0 < k) (t : ℝ) :
    0 < deriv (coA k) t := by
  rw [z9v]
  have hq0 : 0 ≤ dfH t := Real.smoothTransition.nonneg _
  have hq1 : dfH t ≤ 1 := Real.smoothTransition.le_one _
  have z8 := z9r hk t
  have hmain : 0 < (1 - dfH t) * deriv (cUL k) t + dfH t := by
    by_cases hq : dfH t = 1
    · rw [hq]
      norm_num
    · have hq' : 0 < 1 - dfH t := by
        rcases hq1.eq_or_lt with h | h
        · exact False.elim (hq h)
        · exact sub_pos.mpr h
      exact add_pos_of_pos_of_nonneg (mul_pos hq' z8) hq0
  exact add_pos_of_pos_of_nonneg hmain
    (mul_nonneg z9u.deriv_nonneg
      (sub_nonneg.mpr (z9s hk t)))
theorem qEJ {k : ℝ} (hk : 0 < k) : StrictMono (coA k) :=
  strictMono_of_deriv_pos (qFM hk)
theorem z9w {k : ℝ} (hk : 0 < k) : Function.Surjective (coA k) := by
  intro y
  let a : ℝ := min y (-1)
  let b : ℝ := max y 1
  have ha : a ≤ -1 := min_le_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have hay : a ≤ y := min_le_left _ _
  have hyb : y ≤ b := le_max_left _ _
  have hfa : coA k a = a := qFL hk (by linarith)
  have hfb : coA k b = b := mzw k (by linarith)
  obtain ⟨t, _, hty⟩ := intermediate_value_Icc (hay.trans hyb)
    (j96 k).continuous.continuousOn
      (show y ∈ Set.Icc (coA k a) (coA k b) by
        rw [hfa, hfb]
        exact ⟨hay, hyb⟩)
  exact ⟨t, hty⟩
noncomputable def gPC (k : ℝ) (hk : 0 < k) : ℝ ≃o ℝ :=
  (qEJ hk).orderIsoOfSurjective _ (z9w hk)
@[simp] theorem afw2 (k : ℝ) (hk : 0 < k) (t : ℝ) :
    gPC k hk t = coA k t := rfl
theorem z7m {k : ℝ} (hk : 0 < k) :
    Qc ℝ ∞ (gPC k hk).symm := by
  apply (gPC k hk).toHomeomorph.contDiff_symm_deriv
    (fun t => (qFM hk t).ne')
    (fun t => ((j96 k).differentiable (by simp) t).hasDerivAt)
    (j96 k)
@[simp] theorem z7s (k : ℝ) (hk : 0 < k) : gPC k hk 0 = 0 :=
  qFL hk le_rfl
@[simp] theorem z7o (k : ℝ) (hk : 0 < k) : gPC k hk 1 = 1 :=
  mzw k (by norm_num)
end PoincareMT.M38
end
section
open Set
universe u
namespace PoincareMT
namespace aAF
noncomputable def mys {n : ℕ}
    {pieces : Fin n → l5.{u}} {C : l5.{u}}
    (D : aAF pieces C) (i : Fin n) (x : (pieces i).carrier) :
    Qd (pieces i).carrier x ≃* Qd C.carrier ((D.identify i).map x) := by
  let e := (Homeomorph.Set.univ (pieces i).carrier).symm.trans (D.identify i).toHomeomorph
  exact (e.bjn x).trans
    ((show IsClopen (D.region i) from ⟨D.by2 i, D.aKS i⟩).bjn
      (e x))
end aAF
namespace bhQ
theorem factor {A C : l5.{u}} (h : bhQ A C)
    (x : A.carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qd C.carrier y)
        (Qd A.carrier x)) := by
  obtain ⟨B, D, ⟨U⟩, ⟨S⟩⟩ := h
  have hx : x ∈ ⋃ i, U.region i := U.cover.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  fin_cases i
  · obtain ⟨a, _, rfl⟩ := (U.identify 0).aoi.symm.subset hi
    obtain ⟨y, ⟨E⟩⟩ := S.z3T a
    exact ⟨y, ⟨E.trans (b66.ofMulEquiv (U.mys 0 a))⟩⟩
  · obtain ⟨a, _, rfl⟩ := (U.identify 1).aoi.symm.subset hi
    obtain ⟨y, ⟨E⟩⟩ := S.z3V a
    exact ⟨y, ⟨E.trans (b66.ofMulEquiv (U.mys 1 a))⟩⟩
theorem z33 {A C : l5.{u}}
    (h : Relation.ReflTransGen bhQ A C) (x : A.carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qd C.carrier y)
        (Qd A.carrier x)) := by
  induction h with
  | refl => exact ⟨x, ⟨b66.ofMulEquiv (MulEquiv.refl _)⟩⟩
  | tail _ hnext ih =>
    obtain ⟨b, ⟨E⟩⟩ := ih
    obtain ⟨c, ⟨D⟩⟩ := hnext.factor b
    exact ⟨c, ⟨D.trans E⟩⟩
end bhQ
namespace aAG
theorem qCS {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}} (R : aAG pieces C)
    (i : Fin n) (x : (pieces i).carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qd C.carrier y)
        (Qd (pieces i).carrier x)) := by
  obtain ⟨y, ⟨D⟩⟩ := bhQ.z33 R.operations
    ((R.disjoint_union.identify i).map x)
  exact ⟨y, ⟨D.trans (b66.ofMulEquiv
    (R.disjoint_union.mys i x).symm)⟩⟩
end aAG
theorem z3R {A B : l5.{u}}
    (C : a8b A B) : Nonempty (fZs C) := by
  classical
  choose b hb using C.reconstruction.qCS
  exact ⟨{
    fZu := fun i _ x => b i x
    l6l := fun i _ x => Classical.choice (hb i x) }⟩
end PoincareMT
end
section
open Set Metric EuclideanGeometry
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
theorem qD5 (z : cZ) : ccK z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have heq := congrArg c4c h
    simpa only [j9U, z6t] using heq
  · rintro rfl
    exact qD6
theorem qD7 (z : cZ) :
    ‖inversion (0 : cZ) 2 z‖ = 4 / ‖z‖ := by
  simpa only [dist_zero_right, show (2 : ℝ) ^ 2 = 4 by norm_num]
    using dist_inversion_center (0 : cZ) z (2 : ℝ)
theorem qD8 {z : cZ} (hz : 2 < ‖z‖) :
    inversion (0 : cZ) 2 z ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, qD7]
  apply (div_lt_iff₀ (by linarith : 0 < ‖z‖)).mpr
  linarith
noncomputable def efC (z : cZ) : cZ :=
  inversion 0 2 (ccK z)
noncomputable def eZw (z : cZ) : cZ :=
  c4c (inversion 0 2 z)
@[simp] theorem qD9 : efC 0 = 0 := by
  simp [efC]
theorem z6u (z : cZ) :
    eZw (efC z) = z := by
  rw [eZw, efC, inversion_inversion 0 (by norm_num : (2 : ℝ) ≠ 0),
    j9U]
theorem qEa {z : cZ} (hz : 2 < ‖z‖) :
    efC (eZw z) = z := by
  rw [efC, eZw, my6 (qD8 hz),
    inversion_inversion 0 (by norm_num : (2 : ℝ) ≠ 0)]
theorem z6v {z : cZ} (hz : z ≠ 0) :
    2 < ‖efC z‖ := by
  have hn : 0 < ‖ccK z‖ :=
    norm_pos_iff.mpr (mt (qD5 z).mp hz)
  rw [efC, qD7]
  apply (lt_div_iff₀ hn).mpr
  have hlt := mem_ball_zero_iff.mp (my7 z)
  linarith
theorem z6w {z : cZ} (hz : 2 < ‖z‖) :
    eZw z ≠ 0 := by
  intro h
  have heq := qEa hz
  rw [h, qD9] at heq
  have : z = 0 := heq.symm
  subst z
  norm_num at hz
theorem z5q {z : cZ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ efC z :=
  contDiffAt_const.inversion contDiffAt_const myE.contDiffAt
    (mt (qD5 z).mp hz)
theorem z5s {z : cZ} (hz : 2 < ‖z‖) :
    ContDiffAt ℝ ∞ eZw z := by
  have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  exact (myH.contDiffAt
    (isOpen_ball.mem_nhds (qD8 hz))).comp z
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hne)
theorem z6x (p : e8) :
    inversion (0 : cZ) 2 (cDD p) =
      cDD (dHl p) := by
  rw [inversion]
  simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  rw [j9V]
  simp only [cDD, dHl, smul_smul]
  congr 1
  have hn := (gPA p.2).ne'
  have heq := qEb p.2
  field_simp
  nlinarith
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M74
private theorem z6D
    {P : l5.{u}}
    (h : Nonempty (Qb (𝓡 3) (𝓡 3) P.carrier aBi ∞)) :
    IsConnected (univ : Set P.carrier) := by
  obtain ⟨d⟩ := h
  let : ConnectedSpace aBi := Subtype.connectedSpace
    (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num))
  let : ConnectedSpace P.carrier := d.toHomeomorph.connectedSpace_iff.mpr inferInstance
  exact isConnected_univ
theorem bQC.z6E
    (iai : ∀ B0 B1 C : l5.{u},
      a66 B0 B1 C →
      Nonempty (Qb (𝓡 3) (𝓡 3) B0.carrier aBi ∞) →
      Nonempty (Qb (𝓡 3) (𝓡 3) B1.carrier aBi ∞) →
      Nonempty (Qb (𝓡 3) (𝓡 3) C.carrier aBi ∞))
    {A C : l5.{u}}
    (hstep : bhQ A C) (hA : bQC A) : bQC C := by
  classical
  obtain ⟨n, pieces, ⟨D⟩, aiE⟩ := hA
  obtain ⟨B0, B1, ⟨E⟩, ⟨S⟩⟩ := hstep
  have hconnected (i : Fin n) : IsConnected (univ : Set (pieces i).carrier) :=
    z6D (aiE i)
  have fgw (i : Fin n) : IsPreconnected (univ : Set (pieces i).carrier) :=
    (hconnected i).isPreconnected
  have jCe (i : Fin n) : IsConnected (D.region i) := by
    rw [← (D.identify i).aoi]
    exact (hconnected i).image _ (D.identify i).agA.continuousOn
  obtain ⟨i0, eAX, _, j9Y⟩ :=
    D.qDp E fgw 0 S.aP1
  obtain ⟨i1, frY, _, j9Z⟩ :=
    D.qDp E fgw 1 S.aYi
  let U : Fin n → Set B0.carrier := fun i => (E.identify 0).map ⁻¹' D.region i
  let V : Fin n → Set B1.carrier := fun i => (E.identify 1).map ⁻¹' D.region i
  have hU (i : Fin n) : IsClopen (U i) := D.qDU E i 0
  have hV (i : Fin n) : IsClopen (V i) := D.qDU E i 1
  have eIo : S.aP1.map '' ball (0 : cZ) 2 ⊆ U i0 :=
    fun _ hx => eAX (mem_image_of_mem _ hx)
  have my9 : S.aYi.map '' ball (0 : cZ) 2 ⊆ V i1 :=
    fun _ hx => frY (mem_image_of_mem _ hx)
  let T := S.mza (hU i0) (hV i1) eIo my9
  have hT : IsClopen (T : Set C.carrier) :=
    S.j9M (hU i0) (hV i1) eIo my9
  have lP : Nonempty
      (Qb (𝓡 3) (𝓡 3) (C.opens T).carrier aBi ∞) :=
    iai (pieces i0) (pieces i1) (C.opens T)
      (S.z6F (D.j9O E i0 0 j9Y) (D.j9O E i1 1 j9Z)
        (hU i0) (hV i1) eIo my9)
      (aiE i0) (aiE i1)
  let z0 : aZ := Classical.choice
    (NormedSpace.sphere_nonempty (E := cZ).mpr zero_le_one).coe_sort
  let y0 : T := ⟨S.collar (z0, 0),
    Or.inr (mem_image_of_mem _ ⟨mem_univ z0, mem_singleton 0⟩)⟩
  let F : Fin n → Set C.carrier := fun i => S.cUI (U i)
  let G : Fin n → Set C.carrier := fun i => S.cUJ (V i)
  let R : Fin n → Set C.carrier := fun i => F i ∪ G i
  have ctg (i : Fin n) (hi : i ≠ i0) :
      Disjoint (U i) (S.aP1.map '' ball (0 : cZ) 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    exact Set.disjoint_left.mp (D.pairwise_disjoint i i0 hi) hx
      (eAX (mem_image_of_mem _ hb))
  have c0o (i : Fin n) (hi : i ≠ i1) :
      Disjoint (V i) (S.aYi.map '' ball (0 : cZ) 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    exact Set.disjoint_left.mp (D.pairwise_disjoint i i1 hi) hx
      (frY (mem_image_of_mem _ hb))
  have qEc (i : Fin n) (hi0 : i ≠ i0) (hi1 : i ≠ i1) : IsClopen (R i) :=
    (S.z6G (hU i) (ctg i hi0)).union
      (S.z6H (hV i) (c0o i hi1))
  have z6I (i : Fin n) (hi0 : i ≠ i0) (hi1 : i ≠ i1) :
      Nonempty (ak4 (pieces i) C univ (R i)) := by
    obtain ⟨j, hj, _⟩ := E.qDo (jCe i)
    fin_cases j
    · have lWp : V i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact Set.disjoint_left.mp (E.pairwise_disjoint 0 1 (by decide)) (hj hx)
          ((E.identify 1).aoi.subset (mem_image_of_mem _ (mem_univ x)))
      have hRi : R i = F i := by
        simp only [R, G, lWp, a66.cUJ,
          preimage_empty, inter_empty, union_empty]
      rw [hRi]
      exact ⟨S.z6J (D.j9O E i 0 hj) (ctg i hi0)⟩
    · have z6K : U i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact Set.disjoint_left.mp (E.pairwise_disjoint 0 1 (by decide))
          ((E.identify 0).aoi.subset (mem_image_of_mem _ (mem_univ x))) (hj hx)
      have hRi : R i = G i := by
        simp only [R, F, z6K, a66.cUI,
          preimage_empty, inter_empty, empty_union]
      rw [hRi]
      exact ⟨S.z6L (D.j9O E i 1 hj) (c0o i hi1)⟩
  have daT (i j : Fin n) (hij : i ≠ j) : Disjoint (F i) (F j) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (D.pairwise_disjoint i j hij) hx.2 hy.2)
  have jeZ (i j : Fin n) (hij : i ≠ j) : Disjoint (G i) (G j) :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (D.pairwise_disjoint i j hij) hx.2 hy.2)
  have hFG (i j : Fin n) : Disjoint (F i) (G j) :=
    S.b2H.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have e86 (i j : Fin n) (hij : i ≠ j) : Disjoint (R i) (R j) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (daT i j hij) hx hy
    · exact Set.disjoint_left.mp (hFG i j) hx hy
    · exact Set.disjoint_left.mp (hFG j i) hy hx
    · exact Set.disjoint_left.mp (jeZ i j hij) hx hy
  have hTR (i : Fin n) (hi0 : i ≠ i0) (hi1 : i ≠ i1) :
      Disjoint (T : Set C.carrier) (R i) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ F i0 ∪ G i1 ∪ S.collar '' (univ ×ˢ ({0} : Set ℝ)) at hx
    change x ∈ F i ∪ G i at hy
    rcases hx with (hx | hx) | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp (daT i0 i hi0.symm) hx hy
    · exact Set.disjoint_left.mp (hFG i0 i) hx hy
    · exact Set.disjoint_left.mp (hFG i i1) hy hx
    · exact Set.disjoint_left.mp (jeZ i1 i hi1.symm) hx hy
    · exact Set.disjoint_left.mp S.b2I hx (Or.inl hy.1)
    · exact Set.disjoint_left.mp S.b2I hx (Or.inr hy.1)
  let Remaining := {i : Fin n // i ≠ i0 ∧ i ≠ i1}
  let z6M : Option Remaining → l5.{u} :=
    fun i => i.elim (C.opens T) (fun j => pieces j.1)
  let z6N : Option Remaining → Set C.carrier :=
    fun i => i.elim (T : Set C.carrier) (fun j => R j.1)
  apply bQC.z6s z6M z6N
  · intro i
    cases i with
    | none => exact hT.isOpen
    | some i => exact (qEc i.1 i.2.1 i.2.2).isOpen
  · intro i
    cases i with
    | none => exact hT.isClosed
    | some i => exact (qEc i.1 i.2.1 i.2.2).isClosed
  · intro i
    cases i with
    | none => exact C.z6O T y0
    | some i => exact Classical.choice (z6I i.1 i.2.1 i.2.2)
  · intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hTR j.1 j.2.1 j.2.2
    | some i =>
        cases j with
        | none => exact (hTR i.1 i.2.1 i.2.2).symm
        | some j =>
            apply e86
            intro heq
            exact hij (congrArg Option.some (Subtype.ext heq))
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ S.ayh ∪ S.aGn ∪
        S.collar '' (univ ×ˢ ({0} : Set ℝ)) := S.cover.symm ▸ mem_univ x
    rcases hx with (hx | hx) | hx
    · have hD : (E.identify 0).map (S.bet.inverse x) ∈ ⋃ i, D.region i :=
        D.cover.symm ▸ mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hD
      by_cases hi0 : i = i0
      · refine mem_iUnion.mpr ⟨none, Or.inl (Or.inl ⟨hx, ?_⟩)⟩
        change (E.identify 0).map (S.bet.inverse x) ∈ D.region i0
        simpa only [hi0] using hi
      · have hi1 : i ≠ i1 := by
          intro hei
          have hE1 : (E.identify 0).map (S.bet.inverse x) ∈ E.region 1 :=
            j9Z (hei ▸ hi)
          have hE0 : (E.identify 0).map (S.bet.inverse x) ∈ E.region 0 :=
            (E.identify 0).aoi.subset (mem_image_of_mem _ (mem_univ _))
          exact Set.disjoint_left.mp (E.pairwise_disjoint 0 1 (by decide)) hE0 hE1
        exact mem_iUnion.mpr ⟨some ⟨i, hi0, hi1⟩, Or.inl ⟨hx, hi⟩⟩
    · have hD : (E.identify 1).map (S.bbe.inverse x) ∈ ⋃ i, D.region i :=
        D.cover.symm ▸ mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hD
      by_cases hi1 : i = i1
      · refine mem_iUnion.mpr ⟨none, Or.inl (Or.inr ⟨hx, ?_⟩)⟩
        change (E.identify 1).map (S.bbe.inverse x) ∈ D.region i1
        simpa only [hi1] using hi
      · have hi0 : i ≠ i0 := by
          intro hei
          have hE0 : (E.identify 1).map (S.bbe.inverse x) ∈ E.region 0 :=
            j9Y (hei ▸ hi)
          have hE1 : (E.identify 1).map (S.bbe.inverse x) ∈ E.region 1 :=
            (E.identify 1).aoi.subset (mem_image_of_mem _ (mem_univ _))
          exact Set.disjoint_left.mp (E.pairwise_disjoint 0 1 (by decide)) hE0 hE1
        exact mem_iUnion.mpr ⟨some ⟨i, hi0, hi1⟩, Or.inr ⟨hx, hi⟩⟩
    · exact mem_iUnion.mpr ⟨none, Or.inr hx⟩
  · intro i
    cases i with
    | none => exact lP
    | some i => exact aiE i.1
theorem z6P
    (iai : ∀ B0 B1 C : l5.{u},
      a66 B0 B1 C →
      Nonempty (Qb (𝓡 3) (𝓡 3) B0.carrier aBi ∞) →
      Nonempty (Qb (𝓡 3) (𝓡 3) B1.carrier aBi ∞) →
      Nonempty (Qb (𝓡 3) (𝓡 3) C.carrier aBi ∞)) :
    j9w.{u} :=
  z6A
    (fun _ _ => bQC.z6E iai)
end PoincareMT.M74
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem r4J (p q : Plane) :
    adz p q '' Icc (0 : ℝ) 1 = affineSegment ℝ p q := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem adPE (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    b i ∈ frontier (convexHull ℝ (range b)) := by
  rw [dyu]
  fin_cases i
  · exact mem_iUnion.mpr ⟨1, by
      change b 0 ∈ affineSegment ℝ (b 0) (b 2)
      rw [affineSegment_eq_segment]
      exact left_mem_segment ℝ _ _⟩
  · exact mem_iUnion.mpr ⟨0, by
      change b 1 ∈ affineSegment ℝ (b 1) (b 2)
      rw [affineSegment_eq_segment]
      exact left_mem_segment ℝ _ _⟩
  · exact mem_iUnion.mpr ⟨0, by
      change b 2 ∈ affineSegment ℝ (b 1) (b 2)
      rw [affineSegment_eq_segment]
      exact right_mem_segment ℝ _ _⟩
private theorem r4K (T : vE)
    (s t : T.Triangle) (hst : s ≠ t) :
    convexHull ℝ (range (acE T s)) ∩
      convexHull ℝ (range (acE T t)) ⊆
        frontier (convexHull ℝ (range (acE T s))) := by
  rcases fbG T s t hst with ⟨k, l, hk, _⟩ | ⟨v, hv, hsub⟩
  · rw [hk, dyu]
    exact subset_iUnion (fun i : Fin 3 => affineSegment ℝ
      (acE T s (i.succAbove 0)) (acE T s (i.succAbove 1))) k
  · intro z hz
    rw [mem_singleton_iff.mp (hsub hz)]
    obtain ⟨i, hi⟩ : v ∈ range (T.akA s) := by
      rw [T.b0h]
      exact hv
    rw [← hi]
    exact adPE (acE T s) i
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
omit [T2Space M] [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M] in
theorem jys (T : vE)
    (C : Qa Plane M) (hsource : T.tobzA.support ⊆ C.source)
    (s t : T.Triangle) (hst : s ≠ t) :
    aqX C C (acE T s) (acE T t) := by
  have hs := (aMZ T s).trans hsource
  have ht := (aMZ T t).trans hsource
  have hinter : (C '' convexHull ℝ (range (acE T s))) ∩
      (C '' convexHull ℝ (range (acE T t))) =
        C '' (convexHull ℝ (range (acE T s)) ∩
          convexHull ℝ (range (acE T t))) := (C.injOn.image_inter hs ht).symm
  rcases fbG T s t hst with ⟨k, l, hk, hl⟩ | ⟨v, _, hv⟩
  · apply aqX.dAT k l 0 1 0 1
      (by simp) (by simp) (by simp) (by simp)
    · rw [hinter, hk, uIcc_of_le zero_le_one, ← r4J, image_image]
      rfl
    · rw [hinter, hk, hl, uIcc_of_le zero_le_one, ← r4J, image_image]
      rfl
  · by_cases hn : ((C '' convexHull ℝ (range (acE T s))) ∩
        (C '' convexHull ℝ (range (acE T t)))).Nonempty
    · obtain ⟨q, hq⟩ := hn
      obtain ⟨z, hz, rfl⟩ := hinter ▸ hq
      apply aqX.point (C z)
      · exact mem_image_of_mem C (r4K T s t hst hz)
      · exact mem_image_of_mem C (r4K T t s hst.symm ⟨hz.2, hz.1⟩)
      · rw [hinter]
        rintro _ ⟨w, hw, rfl⟩
        exact congrArg C ((mem_singleton_iff.mp (hv hw)).trans (mem_singleton_iff.mp (hv hz)).symm)
    · exact .disjoint (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn))
namespace afO
variable (D : afO (M := M))
omit [T2Space M] in
theorem jlg {R S : D.regions} (hne : R ≠ S) :
    Disjoint (connectedComponentIn (acU D.centers D.radius)ᶜ R)
      (closure (connectedComponentIn (acU D.centers D.radius)ᶜ S)) := by
  apply disjoint_left.mpr
  intro q hqR hqS
  exact disjoint_left.mp (D.b2H hne) hqR
    (D.d4r S
      ⟨hqS, connectedComponentIn_subset _ _ hqR⟩)
omit [T2Space M] in
theorem nx6
    {R S : D.regions} (hne : R ≠ S)
    (T : vE) (C F : Qa Plane M)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (lP : C '' T.tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R)
    (bkd : F '' convexHull ℝ (range b) ⊆
      closure (connectedComponentIn (acU D.centers D.radius)ᶜ S))
    (t : T.Triangle) :
    aqX C F (acE T t) b :=
  .disjoint ((D.jlg hne).mono
    ((image_mono (aMZ T t)).trans lP) bkd)
omit [T2Space M] in
theorem adJ4
    {R S : D.regions} (hne : R ≠ S)
    (T U : vE) (C F : Qa Plane M)
    (hT : C '' T.tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R)
    (hU : F '' U.tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ S)
    (t : T.Triangle) (u : U.Triangle) :
    aqX C F (acE T t) (acE U u) :=
  D.nx6 hne T C F (acE U u) hT
    (((image_mono (aMZ U u)).trans hU).trans subset_closure) t
omit [T2Space M] in
theorem adJ1
    {R S : D.regions} (hne : R ≠ S)
    (T : vE) (C : Qa Plane M)
    {radius : M → ℝ} {p : M} {P : aeO radius p}
    {x : Bool × Bool → M} (caps : aeO.aqm P x)
    (s : Bool × Bool)
    (lP : C '' T.tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R)
    (hcap : (caps.face s).carrier ⊆
      closure (connectedComponentIn (acU D.centers D.radius)ᶜ S))
    (t : T.Triangle) :
    aqX C (caps.coordinates s)
      (acE T t) (afS caps.iO) := by
  apply D.nx6 hne T C (caps.coordinates s) _ lP _ t
  rwa [← caps.aCZ]
omit [T2Space M] in
theorem adJ2
    {R S : D.regions} (hne : R ≠ S)
    (T : vE) (C F : Qa Plane M)
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (lP : C '' T.tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R)
    (sW : B.carrier ⊆
      closure (connectedComponentIn (acU D.centers D.radius)ᶜ S))
    (t : T.Triangle) (j : Fin B.interface.count × Bool) :
    aqX C (B.adI j)
      (acE T t) (B.aa5 j) := by
  apply D.nx6 hne T C (B.adI j) _ lP _ t
  rw [← B.aLP]
  exact (subset_iUnion (fun v => (B.face v).carrier) j).trans sW
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem r3Y (e : D.ajr)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {W U V : Set M}
    (hW : W ∈ 𝓝 ((D.edge e.1 e.2).map t))
    (asY : W \ acU D.centers D.radius = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (drn : (D.edge e.1 e.2).map t ∈ closure U)
    (gf4 : (D.edge e.1 e.2).map t ∈ closure V) :
    ∃ upper lower : D.regions, upper ≠ lower ∧
      (∀ q : D.regions, q = upper ∨ q = lower ↔ q = D.biG e ∨ q = D.biH e) ∧
      U ⊆ connectedComponentIn (acU D.centers D.radius)ᶜ upper ∧
      V ⊆ connectedComponentIn (acU D.centers D.radius)ᶜ lower ∧
      W ∩ connectedComponentIn (acU D.centers D.radius)ᶜ upper = U ∧
      W ∩ connectedComponentIn (acU D.centers D.radius)ᶜ lower = V := by
  let K := acU D.centers D.radius
  have hUK : U ⊆ Kᶜ := by
    intro z hz
    exact (show z ∈ W \ K from asY ▸ Or.inl hz).2
  have hVK : V ⊆ Kᶜ := by
    intro z hz
    exact (show z ∈ W \ K from asY ▸ Or.inr hz).2
  obtain ⟨u, hu⟩ := hUne
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨upper, j4⟩ := D.kAb u (hUK hu)
  obtain ⟨lower, jG⟩ := D.kAb v (hVK hv)
  have hindex {q s : D.regions}
      (heq : connectedComponentIn Kᶜ q = connectedComponentIn Kᶜ s) : q = s :=
    Subtype.ext (D.i8J q q.property s s.property heq)
  have hpK : (D.edge e.1 e.2).map t ∈ K := by
    change (D.edge e.1 e.2).map t ∈ acU D.centers D.radius
    rw [← D.cGI]
    exact mem_iUnion.mpr ⟨e, t, Ioo_subset_Icc_self ht, rfl⟩
  have a2U (q : D.regions) : q = upper ∨ q = lower ↔
      q = D.biG e ∨ q = D.biH e := by
    rw [← D.fF8 e t ht q]
    rw [Poincare.Topology.nxG
      hW asY hU hV hu hv hpK drn gf4, j4, jG]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact fun h => h.elim (fun h => Or.inl (hindex h)) (fun h => Or.inr (hindex h))
  have hne : upper ≠ lower := by
    intro heq
    have hl := (a2U (D.biG e)).mpr (Or.inl rfl)
    have hr := (a2U (D.biH e)).mpr (Or.inr rfl)
    have hlu : D.biG e = upper := hl.elim id (fun h => h.trans heq.symm)
    have hru : D.biH e = upper := hr.elim id (fun h => h.trans heq.symm)
    exact D.eJU e (hlu.trans hru.symm)
  have hUC : U ⊆ connectedComponentIn Kᶜ upper := by
    rw [← j4]
    exact hU.subset_connectedComponentIn hu hUK
  have hVC : V ⊆ connectedComponentIn Kᶜ lower := by
    rw [← jG]
    exact hV.subset_connectedComponentIn hv hVK
  have hdis : Disjoint (connectedComponentIn Kᶜ upper) (connectedComponentIn Kᶜ lower) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact hne (hindex ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm))
  refine ⟨upper, lower, hne, a2U, hUC, hVC, ?_, ?_⟩
  · apply subset_antisymm
    · intro z hz
      have hloc : z ∈ U ∪ V := asY ▸
        (show z ∈ W \ K from ⟨hz.1, connectedComponentIn_subset _ _ hz.2⟩)
      exact hloc.resolve_right (fun hzV => disjoint_left.mp hdis hz.2 (hVC hzV))
    · intro z hz
      exact ⟨(show z ∈ W \ K from asY ▸ Or.inl hz).1, hUC hz⟩
  · apply subset_antisymm
    · intro z hz
      have hloc : z ∈ U ∪ V := asY ▸
        (show z ∈ W \ K from ⟨hz.1, connectedComponentIn_subset _ _ hz.2⟩)
      exact hloc.resolve_left (fun hzU => disjoint_left.mp hdis (hUC hzU) hz.2)
    · intro z hz
      exact ⟨(show z ∈ W \ K from asY ▸ Or.inr hz).1, hVC hz⟩
omit [T2Space M] in
theorem adNO (e : D.ajr)
    (H : Qa (ℝ × ℝ) M)
    {a b δ x t : ℝ} (hab : a < b) (hδ : 0 < δ) (hx : x ∈ Ioo a b)
    (ht : t ∈ Ioo (0 : ℝ) 1) (mJ : H (x, 0) = (D.edge e.1 e.2).map t)
    (hsource : Icc a b ×ˢ Icc (-δ) δ ⊆ H.source)
    (fq : ∀ q ∈ Icc a b ×ˢ Icc (-δ) δ,
      H q ∈ acU D.centers D.radius ↔ q.2 = 0) :
    ∃ upper lower : D.regions, upper ≠ lower ∧
      (∀ q : D.regions, q = upper ∨ q = lower ↔ q = D.biG e ∨ q = D.biH e) ∧
      H '' (Ioo a b ×ˢ Ioo 0 δ) ⊆ connectedComponentIn
        (acU D.centers D.radius)ᶜ upper ∧
      H '' (Ioo a b ×ˢ Ioo (-δ) 0) ⊆ connectedComponentIn
        (acU D.centers D.radius)ᶜ lower ∧
      H '' (Icc a b ×ˢ Icc 0 δ) ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ upper) ∧
      H '' (Icc a b ×ˢ Icc (-δ) 0) ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ lower) ∧
      (H '' (Ioo a b ×ˢ Ioo (-δ) δ)) ∩ connectedComponentIn
        (acU D.centers D.radius)ᶜ upper = H '' (Ioo a b ×ˢ Ioo 0 δ) ∧
      (H '' (Ioo a b ×ˢ Ioo (-δ) δ)) ∩ connectedComponentIn
        (acU D.centers D.radius)ᶜ lower = H '' (Ioo a b ×ˢ Ioo (-δ) 0) := by
  let R : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (-δ) δ
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo 0 δ
  let V : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (-δ) 0
  have hR : R ⊆ H.source :=
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hsource
  have hUR : U ⊆ R := by
    intro q hq
    exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
  have hVR : V ⊆ R := by
    intro q hq
    exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
  have hopen : IsOpen (H '' R) := H.isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_Ioo) hR
  have hpR : (x, (0 : ℝ)) ∈ R := ⟨hx, by constructor <;> linarith⟩
  have hW : H '' R ∈ 𝓝 ((D.edge e.1 e.2).map t) :=
    hopen.mem_nhds ⟨(x, 0), hpR, mJ⟩
  have asY : H '' R \ acU D.centers D.radius =
      H '' U ∪ H '' V := by
    apply subset_antisymm
    · rintro z ⟨⟨q, hq, rfl⟩, hqK⟩
      have fcF : q ∈ Icc a b ×ˢ Icc (-δ) δ :=
        ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
      have hne : q.2 ≠ 0 := fun h => hqK ((fq q fcF).mpr h)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inr ⟨q, ⟨hq.1, hq.2.1, hneg⟩, rfl⟩
      · exact Or.inl ⟨q, ⟨hq.1, hpos, hq.2.2⟩, rfl⟩
    · rintro z (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · have hqr := hUR hq
        refine ⟨⟨q, hqr, rfl⟩, ?_⟩
        intro hK
        have hzero := (fq q ⟨Ioo_subset_Icc_self hqr.1,
          Ioo_subset_Icc_self hqr.2⟩).mp hK
        exact (ne_of_gt hq.2.1) hzero
      · have hqr := hVR hq
        refine ⟨⟨q, hqr, rfl⟩, ?_⟩
        intro hK
        have hzero := (fq q ⟨Ioo_subset_Icc_self hqr.1,
          Ioo_subset_Icc_self hqr.2⟩).mp hK
        exact (ne_of_lt hq.2.2) hzero
  have hU : IsPreconnected (H '' U) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image H (H.continuousOn.mono (hUR.trans hR))
  have hV : IsPreconnected (H '' V) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image H (H.continuousOn.mono (hVR.trans hR))
  have hUne : (H '' U).Nonempty := ⟨H (x, δ / 2), (x, δ / 2),
    ⟨hx, by constructor <;> linarith⟩, rfl⟩
  have hVne : (H '' V).Nonempty := ⟨H (x, -δ / 2), (x, -δ / 2),
    ⟨hx, by constructor <;> linarith⟩, rfl⟩
  have f2E : closure U = Icc a b ×ˢ Icc 0 δ := by
    change closure (Ioo a b ×ˢ Ioo 0 δ) = _
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hδ.ne]
  have f7f : closure V = Icc a b ×ˢ Icc (-δ) 0 := by
    change closure (Ioo a b ×ˢ Ioo (-δ) 0) = _
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo (by linarith : -δ ≠ 0)]
  have h9D : (D.edge e.1 e.2).map t ∈ closure (H '' U) := by
    rw [← mJ]
    apply mem_closure_image (H.continuousAt (hR hpR))
    rw [f2E]
    exact ⟨Ioo_subset_Icc_self hx, le_rfl, hδ.le⟩
  have eo2 : (D.edge e.1 e.2).map t ∈ closure (H '' V) := by
    rw [← mJ]
    apply mem_closure_image (H.continuousAt (hR hpR))
    rw [f7f]
    exact ⟨Ioo_subset_Icc_self hx, by linarith, le_rfl⟩
  obtain ⟨upper, lower, hne, hpair, j4, jG, adNP, adNQ⟩ :=
    D.r3Y e ht hW asY hU hV hUne hVne h9D eo2
  refine ⟨upper, lower, hne, hpair, j4, jG, ?_, ?_, adNP, adNQ⟩
  · rintro z ⟨q, hq, rfl⟩
    apply closure_mono j4
    apply mem_closure_image (H.continuousAt (hsource ⟨hq.1, by
      constructor <;> linarith [hq.2.1, hq.2.2]⟩))
    rwa [f2E]
  · rintro z ⟨q, hq, rfl⟩
    apply closure_mono jG
    apply mem_closure_image (H.continuousAt (hsource ⟨hq.1, by
      constructor <;> linarith [hq.2.1, hq.2.2]⟩))
    rwa [f7f]
theorem adNR (e : D.ajr)
    (F : Qa (EuclideanSpace ℝ (Fin 2)) M)
    (G : Qa ℝ ℝ) (h : ℝ → ℝ)
    {a b l r : ℝ} (hab : a ≤ b) (hla : l < a) (hbr : b < r)
    (ha : 0 < a) (hb : b < 1) (caK : G.source = Ioo l r)
    (hmono : StrictMonoOn G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (dv5 : ∀ x ∈ G.target, m8.symm (x, h x) ∈ F.source)
    (r7 : ∀ t ∈ G.source, (D.edge e.1 e.2).map t =
      F (m8.symm (G t, h (G t)))) :
    ∃ (α β δ : ℝ) (upper lower : D.regions), α < G a ∧ G b < β ∧
      0 < δ ∧ upper ≠ lower ∧
      (∀ q : D.regions, q = upper ∨ q = lower ↔ q = D.biG e ∨ q = D.biH e) ∧
      ∀ x ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
        m8.symm (x, h x + z) ∈ F.source ∧
        (F (m8.symm (x, h x + z)) ∈
          acU D.centers D.radius ↔ z = 0) ∧
        (0 < z → F (m8.symm (x, h x + z)) ∈
          connectedComponentIn (acU D.centers D.radius)ᶜ upper) ∧
        (z < 0 → F (m8.symm (x, h x + z)) ∈
          connectedComponentIn (acU D.centers D.radius)ᶜ lower) ∧
        (0 ≤ z → F (m8.symm (x, h x + z)) ∈
          closure (connectedComponentIn (acU D.centers D.radius)ᶜ upper)) ∧
        (z ≤ 0 → F (m8.symm (x, h x + z)) ∈
          closure (connectedComponentIn (acU D.centers D.radius)ᶜ lower)) := by
  let c := (max l 0 + a) / 2
  let d := (b + min r 1) / 2
  have hc : max l 0 < c ∧ c < a := by
    have h := max_lt hla ha
    dsimp [c]
    constructor <;> linarith
  have hd : b < d ∧ d < min r 1 := by
    have h := lt_min hbr hb
    dsimp [d]
    constructor <;> linarith
  have hcd : c < d := hc.2.trans_le hab |>.trans hd.1
  have hlc : l < c := (le_max_left l 0).trans_lt hc.1
  have hc0 : 0 < c := (le_max_right l 0).trans_lt hc.1
  have hdr : d < r := hd.2.trans_le (min_le_left r 1)
  have hd1 : d < 1 := hd.2.trans_le (min_le_right r 1)
  have hI : Icc c d ⊆ G.source := by
    rw [caK]
    exact fun t ht => ⟨hlc.trans_le ht.1, ht.2.trans_lt hdr⟩
  have hcG := hI (left_mem_Icc.mpr hcd.le)
  have hdG := hI (right_mem_Icc.mpr hcd.le)
  have haG := hI (show a ∈ Icc c d from ⟨hc.2.le, (hab.trans hd.1.le)⟩)
  have hbG := hI (show b ∈ Icc c d from ⟨hc.2.le.trans hab, hd.1.le⟩)
  have adNS : G c < G d := hmono hcG hdG hcd
  have hGa : G c < G a := hmono hcG haG hc.2
  have hGb : G b < G d := hmono hbG hdG hd.1
  obtain ⟨X, ε, hX, hIX, hXG, hε, ajU⟩ :=
    D.adNU e F G h hcd.le hlc hdr hc0 hd1 caK hmono
      hh.continuousOn dv5 r7
  let P := dm8 G.open_target hh (hh.add contDiffOn_const)
    (show ∀ x ∈ G.target, h x < h x + 1 from fun _ _ => by linarith)
  let H := (P.trans m8.symm.toHomeomorph.toOpenPartialHomeomorph).trans F
  have hH (q : ℝ × ℝ) : H q = F (m8.symm (q.1, h q.1 + q.2)) := by
    simp [H, P, dm8, a5k]
  have hδ : 0 < ε / 2 := by linarith
  have hsource : Icc (G c) (G d) ×ˢ Icc (-(ε / 2)) (ε / 2) ⊆ H.source := by
    intro q hq
    have ndU : |q.2| < ε := abs_lt.mpr (by constructor <;> linarith [hq.2.1, hq.2.2])
    refine ⟨⟨⟨hXG (hIX hq.1), mem_univ _⟩, mem_univ _⟩, ?_⟩
    simpa [P, dm8, a5k] using (ajU q.1 (hIX hq.1) q.2 ndU).1
  have fq : ∀ q ∈ Icc (G c) (G d) ×ˢ Icc (-(ε / 2)) (ε / 2),
      H q ∈ acU D.centers D.radius ↔ q.2 = 0 := by
    intro q hq
    rw [hH]
    exact (ajU q.1 (hIX hq.1) q.2
      (abs_lt.mpr (by constructor <;> linarith [hq.2.1, hq.2.2]))).2
  have mJ : H (G a, 0) = (D.edge e.1 e.2).map a := by
    rw [hH]
    simpa using (r7 a haG).symm
  obtain ⟨upper, lower, hne, hpair, j4, jG, adNV, adNW, _, _⟩ :=
    D.adNO e H adNS hδ
      ⟨hGa, (hmono.monotoneOn haG hbG hab).trans_lt hGb⟩
      ⟨ha, hab.trans_lt hb⟩ mJ hsource fq
  refine ⟨G c, G d, ε / 2, upper, lower, hGa, hGb, hδ, hne, hpair, ?_⟩
  intro x hx z hz
  have bcT : x ∈ Ioo (G c) (G d) := hx
  have hzx := abs_lt.mp hz
  have ajU := ajU x (hIX (Ioo_subset_Icc_self bcT)) z (by linarith)
  refine ⟨ajU.1, ajU.2, ?_, ?_, ?_, ?_⟩
  · intro hzpos
    exact j4 ⟨(x, z), ⟨bcT, hzpos, hzx.2⟩, hH (x, z)⟩
  · intro bLR
    exact jG ⟨(x, z), ⟨bcT, hzx.1, bLR⟩, hH (x, z)⟩
  · intro hzpos
    exact adNV ⟨(x, z), ⟨Ioo_subset_Icc_self bcT, hzpos, hzx.2.le⟩, hH (x, z)⟩
  · intro bLR
    exact adNW ⟨(x, z), ⟨Ioo_subset_Icc_self bcT, hzx.1.le, bLR⟩, hH (x, z)⟩
end afO
end PoincareMT.Topology.Surface
end
