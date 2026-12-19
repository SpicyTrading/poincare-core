/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.Compact
import PoincareCore.Part341
import PoincareCore.Part342
import PoincareCore.Part343
import PoincareCore.Part344
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => AddCircle
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => PartialDiffeomorph
local notation:max "Qn" => Continuous
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => BorelSpace
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => IsCompact
local notation:max "Qs" => Diffeomorph
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => ContinuousAt
local notation:max "Qw" => PreconnectedSpace
local notation:max "Qx" => HasDerivWithinAt
local notation:max "Qy" => NoncompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory AddCircle PoincareMT.amv
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "H" => State ((ℤ × Fin 2) × ι)
theorem tEa
    (F : bY n M (Icc a b)) {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {S L : ℝ} (hS : 0 < S) (hSb : S < b - a) [Fact (0 < L)]
    {K : Set (W × W)} (hK : Qr K)
    (hKU : K ⊆ {z : W × W | z.1 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (Vn : ℕ → C(Icc (0 : ℝ) S, H)) (V : C(Icc (0 : ℝ) S, H))
    (hV : Tendsto Vn atTop (𝓝 V)) (qn : ℕ → ℝ → ℝ → W)
    (hq : ∀ j, Qt ℝ ∞ (Function.uncurry (qn j)) (Icc 0 S ×ˢ univ))
    (ajO : ∀ j (t : Icc (0 : ℝ) S) (x : ℝ), qn j t.1 x =
      WithLp.toLp 2 (akB (L := L) 1 0 (by omega)
        (Vn j t) (x : Qf L)))
    (zW : ∀ j (t : Icc (0 : ℝ) S), Qu ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0)
    (qO : ∀ j (t : Icc (0 : ℝ) S) (x : Qf L),
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) (Vn j t) x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) (Vn j t) x)) ∈ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ w : ℕ → ℝ → C(Qf L, ℝ),
      (∀ j, Qg (w j) (Icc 0 S)) ∧
      (∀ j t, t ∈ Icc 0 S → ∀ x : ℝ, w j t (x : Qf L) =
        deriv (fun y => awC F ρ (a + t)
          (qn j t y) (deriv (qn j t) y)) x / 2) ∧
      ∀ j t, t ∈ Icc 0 S →
        ‖ContinuousMap.toLp 2 haarAddCircle ℝ (w j t)‖ ≤ B := by
  classical
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let f : ℝ × (W × W) → ℝ := fun z =>
    awC F ρ (a + z.1) z.2.1 z.2.2
  have hΩ : IsOpen Ω := fcN F hU hρ
  have d5m :=
    (d5k F (e := fun _ => (0 : W)) contMDiff_const hU hρ).1
  have u7 : ContDiff ℝ ∞
      (fun z : ℝ × (W × W) => ((a + z.1, z.2.1), z.2.2)) := by fun_prop
  have hf : Qt ℝ ∞ f (Ico 0 (b - a) ×ˢ Ω) :=
    d5m.comp (s := Ico 0 (b - a) ×ˢ Ω) u7.contDiffOn (by
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
  obtain ⟨g, hg, hgc, O, hO, hKO, _hOU, heq⟩ :=
    oft 2 hΩ hK hKU (hS.trans hSb)
      hS.le hSb f (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  let G := fun t z => (fderiv ℝ g (t, z)).comp
    (ContinuousLinearMap.inr ℝ ℝ (W × W))
  obtain ⟨hG, A, _B, a1t, _hGlip⟩ := kXR hg hgc
  change Continuous (Function.uncurry G) at hG
  change ∀ t z, HasFDerivAt (fun y => g (t, y)) (G t z) z ∧ ‖G t z‖ ≤ A at a1t
  have adD (t : ℝ) (ht : t ∈ Icc 0 S) (z : W × W) (hz : z ∈ K) :
      HasFDerivAt (fun y => f (t, y)) (G t z) z := by
    have iJ : ∀ᶠ y in 𝓝 z, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt (hO.mem_nhds (hKO ⟨ht, hz⟩))
    apply ((a1t t z).1).congr_of_eventuallyEq
    filter_upwards [iJ] with y hy
    exact (heq ⟨hy, ht.1, mem_univ _⟩).symm
  obtain ⟨P0, hP0⟩ := hK.exists_bound_of_continuousOn
    (continuous_snd.continuousOn : Qg (fun z : W × W => z.2) K)
  let P : ℝ := max P0 0
  have hP : 0 ≤ P := le_max_right _ _
  have c8f (z : W × W) (hz : z ∈ K) : ‖z.2‖ ≤ P :=
    (hP0 z hz).trans (le_max_left _ _)
  obtain ⟨C0, hC0⟩ := hV.isCompact_insert_range.exists_bound_of_continuousOn
    (continuousOn_id : Qg (fun u : C(Icc (0 : ℝ) S, H) => u) (insert V (range Vn)))
  let C : ℝ := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have bB3 (j : ℕ) (t : Icc (0 : ℝ) S) : ‖Vn j t‖ ≤ C :=
    ((Vn j).norm_coe_le_norm t).trans
      ((hC0 (Vn j) (mem_insert_of_mem _ (mem_range_self j))).trans (le_max_left _ _))
  let D2 : H →L[ℝ] Lp W 2 (haarAddCircle (T := L)) := grl
  have hD2 (j : ℕ) (t : Icc (0 : ℝ) S) : ‖D2 (Vn j t)‖ ≤ ‖D2‖ * C :=
    (D2.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bB3 j t) (norm_nonneg _))
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let Q (u : H) : C(Qf L, W) := E.symm.toContinuousLinearMap.compLeftContinuous ℝ _
    (akB (L := L) 1 0 (by omega) u)
  let Q1 (u : H) : C(Qf L, W) := E.symm.toContinuousLinearMap.compLeftContinuous ℝ _
    (akB (L := L) 1 1 (by omega) u)
  have hqeq (j : ℕ) (t : Icc (0 : ℝ) S) :
      qn j t.1 = fun x : ℝ => Q (Vn j t) (x : Qf L) := funext (ajO j t)
  have fO (j : ℕ) (t : Icc (0 : ℝ) S) (x : ℝ) :
      Qq (qn j t.1) (Q1 (Vn j t) (x : Qf L)) x := by
    rw [hqeq j t]
    exact E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (by omega : 0 < 1) (Vn j t) x)
  have hder (j : ℕ) (t : Icc (0 : ℝ) S) :
      deriv (qn j t.1) = fun x : ℝ => Q1 (Vn j t) (x : Qf L) :=
    funext fun x => (fO j t x).deriv
  have hJ (j : ℕ) (t : Icc (0 : ℝ) S) (x : Qf L) :
      (Q (Vn j t) x, Q1 (Vn j t) x) ∈ K := qO j t x
  have anG (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) (x : ℝ) :
      qn j t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (deriv (qn j t) x) ≠ 0 := by
    rw [hder j ⟨t, ht⟩, hqeq j ⟨t, ht⟩]
    exact hKU (hJ j ⟨t, ht⟩ (x : Qf L))
  let raw := fun j t x => deriv (fun y =>
    awC F ρ (a + t) (qn j t y) (deriv (qn j t) y)) x / 2
  have l7 (j : ℕ) :
      Qt ℝ ∞ (Function.uncurry (raw j)) (Icc 0 S ×ˢ univ) ∧
        ∀ t ∈ Icc 0 S, Function.Periodic (raw j t) L := by
    apply kXF F hU hρ hS (by linarith) (hq j)
    · intro t ht x
      rw [hqeq j ⟨t, ht⟩]
      change Q (Vn j ⟨t, ht⟩) ((x + L : ℝ) : AddCircle L) =
        Q (Vn j ⟨t, ht⟩) (x : Qf L)
      rw [AddCircle.coe_add_period]
    · exact anG j
  have hdesc (j : ℕ) : ∃ w : ℝ → C(Qf L, ℝ),
      Qg w (Icc 0 S) ∧
        ∀ t ∈ Icc 0 S, ∀ x : ℝ, w t (x : Qf L) = raw j t x := by
    have ofu : Qg (Function.uncurry (raw j)) (Icc 0 S ×ˢ univ) :=
      (l7 j).1.continuousOn
    let w : ℝ → C(Qf L, ℝ) := fun t => if ht : t ∈ Icc 0 S then
      ⟨((l7 j).2 t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
          (ofu.comp_continuous (f := fun x : ℝ => (t, x))
            (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩))⟩ else 0
    have hval (t : ℝ) (ht : t ∈ Icc 0 S) (x : ℝ) :
        w t (x : Qf L) = raw j t x := by
      simp only [w, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    refine ⟨w, continuousOn_iff_continuous_domRestrict.mpr ?_, hval⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : Icc (0 : ℝ) S × ℝ => (p.1, (p.2 : Qf L))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hc : Qn (fun p : Icc (0 : ℝ) S × ℝ => raw j p.1.1 p.2) :=
      ofu.comp_continuous (f := fun p : Icc (0 : ℝ) S × ℝ => (p.1.1, p.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2, mem_univ _⟩)
    exact hc.congr (fun p => (hval p.1.1 p.1.2 p.2).symm)
  choose w hw a94 using hdesc
  let T : C(Qf L, ℝ) →L[ℝ] Lp ℝ 2 haarAddCircle :=
    ContinuousMap.toLp 2 haarAddCircle ℝ
  have cO6 : ‖T‖ ≤ 1 := by
    simpa [T, measureUnivNNReal] using
      (ContinuousMap.toLp_norm_le (p := 2) (𝕜 := ℝ) (E := ℝ) haarAddCircle)
  obtain ⟨Mul, tEe, hMul⟩ := jpw
    (haarAddCircle : Measure (Qf L)) (ContinuousLinearMap.id ℝ (W →L[ℝ] ℝ))
  have tEf : ‖Mul‖ ≤ 1 := tEe.trans ContinuousLinearMap.norm_id_le
  refine ⟨(A : ℝ) / 2 * (‖D2‖ * C + P), by positivity, w, hw, a94, ?_⟩
  intro j t ht
  let u := Vn j ⟨t, ht⟩
  let J : C(Qf L, W × W) := (Q u).prodMk (Q1 u)
  have b0o (z : Qf L) : J z ∈ K := hJ j ⟨t, ht⟩ z
  have hGJ : Qn (fun z : Qf L => G t (J z)) :=
    hG.comp (continuous_const.prodMk J.continuous)
  let lam : C(Qf L, W →L[ℝ] ℝ) :=
    ⟨fun z => (1 / 2 : ℝ) • (G t (J z)).comp (ContinuousLinearMap.inr ℝ W W),
      (continuous_const : Qn (fun _ : Qf L => (1 / 2 : ℝ))).smul
        (hGJ.clm_comp (continuous_const : Qn
          (fun _ : Qf L => ContinuousLinearMap.inr ℝ W W)))⟩
  let eta : C(Qf L, ℝ) :=
    ⟨fun z => G t (J z) ((J z).2, 0) / 2,
      (hGJ.clm_apply ((continuous_snd.comp J.continuous).prodMk continuous_const)).div_const 2⟩
  have tEg : ‖lam‖ ≤ (A : ℝ) / 2 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    change ‖(1 / 2 : ℝ) • (G t (J z)).comp (ContinuousLinearMap.inr ℝ W W)‖ ≤ _
    rw [norm_smul]
    norm_num only [Real.norm_eq_abs, abs_div, abs_one]
    have hc := (G t (J z)).opNorm_comp_le (ContinuousLinearMap.inr ℝ W W)
    have hi := ContinuousLinearMap.norm_inr_le_one ℝ W W
    have hb := (a1t t (J z)).2
    nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg (G t (J z)))]
  have tEh : ‖eta‖ ≤ (A : ℝ) / 2 * P := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    change ‖G t (J z) ((J z).2, 0) / 2‖ ≤ _
    rw [norm_div]
    have hp : ‖((J z).2, (0 : W))‖ = ‖(J z).2‖ := by simp
    have hb := (G t (J z)).le_opNorm ((J z).2, 0)
    rw [hp, Real.norm_eq_abs] at hb
    have hmul := mul_le_mul (a1t t (J z)).2 (c8f (J z) (b0o z))
      (norm_nonneg _) A.property
    norm_num only [Real.norm_eq_abs]
    nlinarith
  obtain ⟨r, _hrc2, hr, _hrder, ofw⟩ := ofq u
    (zW j ⟨t, ht⟩)
  change D2 u = ContinuousMap.toLp 2 haarAddCircle ℝ r at ofw
  have kJ (x : ℝ) : Qq (deriv (qn j t)) (r (x : Qf L)) x := by
    rw [hder j ⟨t, ht⟩]
    exact hr x
  have agN (x : ℝ) : raw j t x =
      lam (x : Qf L) (r (x : Qf L)) + eta (x : Qf L) := by
    have hpair := (fO j ⟨t, ht⟩ x).prodMk (kJ x)
    have ha : HasFDerivAt (fun y => f (t, y)) (G t (J (x : Qf L)))
        (qn j t x, deriv (qn j t) x) := by
      rw [hder j ⟨t, ht⟩, hqeq j ⟨t, ht⟩]
      exact adD t ht (J (x : Qf L)) (b0o _)
    have hchain := ha.comp_hasDerivAt x hpair
    have hd : deriv (fun y => f (t, (qn j t y, deriv (qn j t) y))) x =
        G t (J (x : Qf L))
          (Q1 u (x : Qf L), r (x : Qf L)) := by
      simpa only [Function.comp_def, hqeq j ⟨t, ht⟩, hder j ⟨t, ht⟩] using hchain.deriv
    have hsplit : G t (J (x : Qf L))
        (Q1 u (x : Qf L), r (x : Qf L)) =
      G t (J (x : Qf L)) (Q1 u (x : Qf L), 0) +
        G t (J (x : Qf L)) (0, r (x : Qf L)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    change deriv (fun y => f (t, (qn j t y, deriv (qn j t) y))) x / 2 = _
    rw [hd, hsplit]
    change (G t (J (x : AddCircle L)) (Q1 u (x : AddCircle L), 0) +
        G t (J (x : Qf L)) (0, r (x : Qf L))) / 2 =
      (1 / 2 : ℝ) * G t (J (x : Qf L)) (0, r (x : Qf L)) +
        G t (J (x : Qf L)) (Q1 u (x : Qf L), 0) / 2
    ring
  have tEi : Mul lam (D2 u) + T eta = T (w j t) := by
    rw [ofw]
    apply Lp.ext
    filter_upwards [hMul lam (ContinuousMap.toLp 2 haarAddCircle ℝ r),
      ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) r,
      ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) eta,
      ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (w j t),
      Lp.coeFn_add (Mul lam (ContinuousMap.toLp 2 haarAddCircle ℝ r)) (T eta)]
      with z hMz hrz tEk hwz hout
    rw [hout, Pi.add_apply, hMz, hrz, tEk, hwz]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change lam (x : AddCircle L) (r (x : AddCircle L)) + eta (x : AddCircle L) = _
    rw [a94 j t ht x, agN]
  have hprod : ‖Mul lam (D2 u)‖ ≤ (A : ℝ) / 2 * (‖D2‖ * C) := by
    calc
      _ ≤ ‖Mul‖ * ‖lam‖ * ‖D2 u‖ := Mul.le_opNorm₂ _ _
      _ ≤ (1 * ((A : ℝ) / 2)) * ‖D2 u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul tEf tEg (norm_nonneg lam) (by norm_num)) (norm_nonneg _)
      _ ≤ (A : ℝ) / 2 * (‖D2‖ * C) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_left (hD2 j ⟨t, ht⟩) (by positivity : 0 ≤ (A : ℝ) / 2)
  have hconst : ‖T eta‖ ≤ (A : ℝ) / 2 * P := by
    calc
      _ ≤ ‖T‖ * ‖eta‖ := T.le_opNorm eta
      _ ≤ 1 * ‖eta‖ := mul_le_mul_of_nonneg_right cO6 (norm_nonneg _)
      _ ≤ (A : ℝ) / 2 * P := by simpa only [one_mul] using tEh
  change ‖T (w j t)‖ ≤ _
  rw [← tEi]
  exact (norm_add_le _ _).trans ((add_le_add hprod hconst).trans_eq (by ring))
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem jpM
    (F : bY n M (Icc a b)) {tau s : ℝ} (hts : tau < s)
    {c : ℝ → ℝ → M} (hc : akG F c (Icc tau s))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (oD : ∀ t ∈ Ioo tau s, ContDiff ℝ ∞ (fun x => e (c x t)))
    (qO : ∀ k : ℕ, Qg
      (fun z : ℝ × ℝ => iteratedDeriv k (fun x => e (c x z.2)) z.1)
      (univ ×ˢ Ioo tau s)) :
    bxP F c (Icc tau s) := by
  let q := fun t x => e (c x t)
  let Ω : Set (W × W) :=
    {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let D : Set ((ℝ × W) × W) :=
    {z | z.1.1 ∈ Ioo a b ∧ (z.1.2, z.2) ∈ Ω}
  let V : Set (ℝ × (W × (W × W))) :=
    {z | z.1 ∈ Ioo a b ∧ (z.2.1, z.2.2.1) ∈ Ω}
  let α : (ℝ × W) × W → ℝ :=
    fun z => awC F ρ z.1.1 z.1.2 z.2
  let β : (ℝ × W) × W → W :=
    fun z => aHn F e ρ z.1.1 z.1.2 z.2
  let P : ℝ × (W × (W × W)) → (ℝ × W) × W :=
    fun z => ((z.1, z.2.1), z.2.2.1)
  let direction : ℝ × (W × (W × W)) → (ℝ × W) × W :=
    fun z => ((0, z.2.2.1), z.2.2.2)
  let Φ : ℝ × (W × (W × W)) → W := fun z =>
    α (P z) • z.2.2.2 + β (P z) +
      (fderiv ℝ α (P z) (direction z) / 2) • z.2.2.1
  have hΩ : IsOpen Ω := fcN F hU hρ
  have hD : IsOpen D := (isOpen_Ioo.preimage continuous_fst.fst).inter
    (hΩ.preimage (continuous_fst.snd.prodMk continuous_snd))
  have hV : IsOpen V := (isOpen_Ioo.preimage continuous_fst).inter
    (hΩ.preimage (continuous_snd.fst.prodMk continuous_snd.snd.fst))
  obtain ⟨d5m, dzf, _⟩ := d5k F he hU hρ
  have hα : Qt ℝ ∞ α D :=
    d5m.mono (fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  have hβ : Qt ℝ ∞ β D :=
    dzf.mono (fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  have hDα := hα.fderiv_of_isOpen hD (m := ∞) (by simp)
  have hP : ContDiff ℝ ∞ P := by fun_prop
  have hdir : ContDiff ℝ ∞ direction := by fun_prop
  have hPD : MapsTo P V D := fun _ hz => hz
  have hAc := hα.comp (s := V) hP.contDiffOn hPD
  have hBc := hβ.comp (s := V) hP.contDiffOn hPD
  have hDc := hDα.comp (s := V) hP.contDiffOn hPD
  have fO : Qt ℝ ∞
      (fun z : ℝ × (W × (W × W)) => z.2.2.1) V :=
    contDiff_snd.snd.fst.contDiffOn
  have kJ : Qt ℝ ∞
      (fun z : ℝ × (W × (W × W)) => z.2.2.2) V :=
    contDiff_snd.snd.snd.contDiffOn
  have hΦ : Qt ℝ ∞ Φ V :=
    ((hAc.smul kJ).add hBc).add
      (((hDc.clm_apply hdir.contDiffOn).div_const 2).smul fO)
  have hat : a ≤ tau := (hc.aIH ⟨le_rfl, hts.le⟩).1
  have hsb : s ≤ b := (hc.aIH ⟨hts.le, le_rfl⟩).2
  have ogk {t : ℝ} (ht : t ∈ Ioo tau s) : t ∈ Ioo a b :=
    ⟨hat.trans_lt ht.1, ht.2.trans_le hsb⟩
  have z4 := b9I hc he
  have hleft := (boq he hU heU hρ hρe).2.2
  have anG (t : ℝ) (ht : t ∈ Ioo tau s) (x : ℝ) :
      q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0 := by
    refine ⟨heU (mem_range_self _), ?_⟩
    have hd := (z4.2.1 t (Ioo_subset_Icc_self ht) x).deriv
    change deriv (q t) x = _ at hd
    rw [hd]
    erw [hleft (c x t) (jV (n := n) (fun y => c y t) x)]
    exact hc.immersed t (Ioo_subset_Icc_self ht) x
  have ag1 (t : ℝ) (ht : t ∈ Ioo tau s) (x : ℝ) :
      deriv (fun y => α ((t, q t y), deriv (q t) y)) x =
        fderiv ℝ α ((t, q t x), deriv (q t) x)
          ((0, deriv (q t) x), iteratedDeriv 2 (q t) x) := by
    have hq := ((oD t ht).differentiable (by simp) x).hasDerivAt
    have hq' : Qq (deriv (q t)) (iteratedDeriv 2 (q t) x) x := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        (((contDiff_infty_iff_deriv.mp (oD t ht)).2).differentiable
          (by simp) x).hasDerivAt
    have hp : Qq (fun y => ((t, q t y), deriv (q t) y))
        ((0, deriv (q t) x), iteratedDeriv 2 (q t) x) x :=
      ((hasDerivAt_const x t).prodMk hq).prodMk hq'
    have hmem : ((t, q t x), deriv (q t) x) ∈ D := ⟨ogk ht, anG t ht x⟩
    exact (((hα.contDiffAt (hD.mem_nhds hmem)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have kq (t : ℝ) (ht : t ∈ Ioo tau s) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
        Φ (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x))) := by
    have nT (y : ℝ) : q t y = e (ρ (q t y)) := by
      dsimp only [q]
      rw [hρe]
    have heq := kXZ F he hU heU hρ hρe t
      ((oD t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (anG t ht) nT x
    have sO : (fun y => ρ (q t y)) = fun y => c y t :=
      funext fun y => hρe (c y t)
    have hpush := congrArg (fun gamma : ℝ → M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x)
        (adK F (fun y (_ : ℝ) => gamma y) t x) : W)) sO
    change mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (q t x))
      (adK F (fun y (_ : ℝ) => ρ (q t y)) t x) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) at hpush
    rw [hpush] at heq
    change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
      α ((t, q t x), deriv (q t) x) • deriv (deriv (q t)) x +
        β ((t, q t x), deriv (q t) x) +
          (deriv (fun y => α ((t, q t y), deriv (q t) y)) x / 2) • deriv (q t) x at heq
    rw [ag1 t ht x] at heq
    simpa only [Φ, P, direction, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using heq
  have htime (t : ℝ) (ht : t ∈ Ioo tau s) (x : ℝ) :
      Qq (fun r => q r x)
        (Φ (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x)))) t := by
    have hd := (epw hc he).2 t
      (by simpa only [interior_Icc] using ht) x
    exact hd.congr_deriv (kq t ht x)
  have nQ (k : ℕ) : Qg
      (fun z : ℝ × ℝ => iteratedDeriv k (q z.1) z.2) (Ioo tau s ×ˢ univ) :=
    (qO k).comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have hq := tFX hV hΦ oD nQ
    (fun t ht x => ⟨ogk ht, anG t ht x⟩) htime
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hq' := hq.comp (s := univ ×ˢ Ioo tau s) hswap.contDiffOn
    (fun z hz => ⟨hz.2, hz.1⟩)
  have hm := hρ.comp hq'.contMDiffOn (fun z _hz => heU (mem_range_self (c z.1 z.2)))
  refine ⟨hc, ?_⟩
  rw [interior_Icc]
  exact hm.congr (fun z _hz => (hρe (c z.1 z.2)).symm)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped ContDiff
namespace PoincareMT.u9
open amv
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
  {T : ℝ} (hT : 0 ≤ T) (w : State ((ℤ × Fin 2) × ι))
  (F0 : aiB ((ℤ × Fin 2) × ι) T)
noncomputable def bOL : ℝ → ℝ → Qa ℝ ι :=
  fun t x => WithLp.toLp 2 (akB (L := L) 1 0 (by omega)
    (avR (fun p : (ℤ × Fin 2) × ι => aTn L p.1)
      w hT F0 (projIcc 0 T hT t)) (x : Qf L))
theorem grf :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let V := avR lambda w hT F0
    let q := bOL (L := L) hT w F0
    Continuous (Function.uncurry q) ∧
      (∀ t, Function.Periodic (q t) L) ∧
      (∀ x, q 0 x = WithLp.toLp 2
        (akB (L := L) 1 0 (by omega) w (x : AddCircle L))) ∧
      ∀ (t x : ℝ), HasDerivAt (q t) (WithLp.toLp 2
        (akB (L := L) 1 1 (by omega)
          (V (projIcc 0 T hT t)) (x : AddCircle L))) x := by
  dsimp only
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := avR lambda w hT F0
  let E : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let D := akB (L := L) (ι := ι) 1 0 (by omega)
  have hcont : Continuous (fun z : ℝ × ℝ =>
      D (V (projIcc 0 T hT z.1)) (z.2 : AddCircle L)) :=
    continuous_eval.comp
      ((D.continuous.comp (V.continuous.comp
        (continuous_projIcc.comp continuous_fst))).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd))
  refine ⟨E.continuous.comp hcont, ?_, ?_, ?_⟩
  · intro t x
    change E (D (V (projIcc 0 T hT t)) ((x + L : ℝ) : AddCircle L)) = _
    rw [AddCircle.coe_add_period]
    rfl
  · intro x
    unfold bOL
    rw [projIcc_left, (dOA lambda w hT F0).1]
  · intro t x
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (k := 1) (j := 0) (by omega)
        (V (projIcc 0 T hT t)) x)
theorem kXJ :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let q := bOL (L := L) hT w F0
    ContDiffAt ℝ ∞ (fun s : ℝ => avR lambda
      (arK (L := L) s w) hT
      ((arK (L := L) s).compLpL 2 (aeL T) F0)) 0 →
    (∀ t : ℝ, ContDiff ℝ ∞ (q t)) ∧
      ∀ k : ℕ, ∃ J : C(Icc (0 : ℝ) T, C(AddCircle L, EuclideanSpace ℝ ι)),
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          iteratedDeriv k (q (t : ℝ)) x = J t (x : AddCircle L) := by
  dsimp only
  intro amZ
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := avR lambda w hT F0
  let E : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let P := E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)
  obtain ⟨oD, qO⟩ := ofa (L := L) hT w F0 amZ
  constructor
  · intro t
    exact E.contDiff.comp (oD (projIcc 0 T hT t))
  · intro k
    obtain ⟨J, hJ⟩ := qO k
    refine ⟨⟨fun t => P (J t), P.continuous.comp J.continuous⟩, ?_⟩
    intro t x
    have hq : bOL (L := L) hT w F0 (t : ℝ) =
        E.toContinuousLinearMap ∘ (fun y : ℝ =>
          akB (L := L) 1 0 (by omega) (V t) (y : AddCircle L)) := by
      funext y
      simp only [bOL, projIcc_val]
      rfl
    rw [hq, kXK E.toContinuousLinearMap k
      ((oD t).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)), hJ]
    rfl
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tKs
    {F : bY n M (Icc a b)} {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {N : Set W} (hN : IsOpen N) (heN : range e ⊆ N) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ N) (hret : ∀ p, ρ (e p) = p)
    {s T : ℝ} (_hsT : s < T) {c : ℝ → ℝ → M}
    (hc : akG F c (Icc s T))
    {r : ℝ → W} (hr : ContDiff ℝ ∞ r) {m M0 B radius eps : ℝ}
    (hm : 0 < m) (hM : 0 < M0) (hB : 0 ≤ B)
    (aao : 0 < radius) (oQ : 0 < eps)
    (jG : ∀ y, m ≤ ‖deriv r y‖) (j4 : ∀ y, ‖deriv r y‖ ≤ M0)
    (kJ : ∀ y, ‖deriv (deriv r) y‖ ≤ B)
    (cQ : 2 * B * (eps + M0 * radius) ≤ m ^ 2)
    (aby : 4 * eps * M0 ≤ m ^ 2 * radius)
    {eta : ℝ} (jh : 0 ≤ eta) (adx : 2 * M0 * (eta + B * radius) ≤ m ^ 2)
    (b5d : Function.Periodic r c9)
    (lZ : ∀ t ∈ Icc s T, ∀ x, ‖e (c x t) - r x‖ < eps)
    (fO : ∀ t ∈ Icc s T, ∀ x,
      ‖deriv (fun y => e (c y t)) x - deriv r x‖ ≤ eta) :
    ∃ phi : ℝ → (ℝ ≃o ℝ),
      (∀ t ∈ Icc s T,
        (∀ x, phi t x = bFd r radius eps (x, e (c x t))) ∧
        ContDiff ℝ 2 (phi t : ℝ → ℝ) ∧ ContDiff ℝ 2 ((phi t).symm : ℝ → ℝ) ∧
        (∀ x, |phi t x - x| < radius) ∧ (∀ x, 0 < deriv (phi t) x) ∧
        (∀ y, HasDerivAt (phi t).symm ((deriv (phi t) ((phi t).symm y))⁻¹) y ∧
          0 < deriv (phi t).symm y) ∧
        (∀ x, phi t (x + c9) = phi t x + c9) ∧
        (∀ y, (phi t).symm (y + c9) = (phi t).symm y + c9) ∧
        let U : ℝ → W := fun y => e (c ((phi t).symm y) t) - r y
        ContDiff ℝ 2 U ∧ Function.Periodic U c9 ∧
        (∀ y, ⟪U y, deriv r y⟫ = 0) ∧ ∀ x, e (c x t) = r (phi t x) + U (phi t x)) ∧
      let psi : ℝ → ℝ → ℝ := fun y t => (phi t).symm y
      let q : ℝ → ℝ → M := fun y t => c (psi y t) t
      let U : ℝ → ℝ → W := fun y t => e (q y t) - r y
      let V : ℝ → ℝ → W := fun y t => deriv (fun z => e (q z t)) y
      let A : ℝ → ℝ → ℝ := fun y t => awC F ρ t (e (q y t)) (V y t)
      let jqH : ℝ → ℝ → W := fun y t => dzq (A y t)
        (aHn F e ρ t (e (q y t)) (V y t))
        (deriv r y) (deriv (deriv r) y) (deriv (deriv (deriv r)) y)
        (U y t) (deriv (fun z => U z t) y)
      ContinuousOn (Function.uncurry psi) (univ ×ˢ Icc s T) ∧
      ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => psi y z.2) z.1)
        (univ ×ˢ Icc s T) ∧
      ContDiffOn ℝ 1 (Function.uncurry psi) (univ ×ˢ Ioo s T) ∧
      ContinuousOn (Function.uncurry U) (univ ×ˢ Icc s T) ∧
      ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => U y z.2) z.1)
        (univ ×ˢ Icc s T) ∧
      ContinuousOn (fun z : ℝ × ℝ => deriv (deriv (fun y => U y z.2)) z.1)
        (univ ×ˢ Icc s T) ∧
      ContDiffOn ℝ 1 (Function.uncurry U) (univ ×ˢ Ioo s T) ∧
      (∀ t ∈ Icc s T, ∀ y,
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (q y t)) (V y t) ≠ 0 ∧
        ⟪V y t, deriv r y⟫ ≠ 0) ∧
      ∀ t ∈ Ioo s T, ∀ y, HasDerivAt (U y)
        (A y t • deriv (deriv (fun z => U z t)) y + jqH y t) t := by
  classical
  let Z := Icc s T
  let q0 : Z → ℝ → W := fun t x => e (c x t)
  obtain ⟨oD, _hpush0, hvalue, nQ, kq⟩ :=
    b9I hc he
  have u7 : Continuous (fun p : Z × ℝ => (p.2, (p.1 : ℝ))) :=
    continuous_snd.prodMk continuous_fst.subtype_val
  have hq0 : Continuous (fun p : Z × ℝ => q0 p.1 p.2) :=
    hvalue.comp_continuous u7 (fun p => ⟨mem_univ _, p.1.2⟩)
  have hq1 : Continuous (fun p : Z × ℝ => deriv (q0 p.1) p.2) :=
    nQ.comp_continuous u7 (fun p => ⟨mem_univ _, p.1.2⟩)
  have hP : 0 < c9 := by unfold c9; positivity
  obtain ⟨aSF, tKX, _hPhi0, bWb, _hPhi1, tKY, hU0, hU1⟩ :=
    tKZ hr hm hM hB aao oQ
      jG j4 kJ cQ aby jh adx hP b5d hq0 hq1
      (fun t => oD t t.2) (fun t x => congrArg e (hc.periodic t t.2 x))
      (fun t => lZ t t.2) (fun t => fO t t.2)
  let phi : ℝ → (ℝ ≃o ℝ) := fun t =>
    if ht : t ∈ Icc s T then aSF ⟨t, ht⟩ else OrderIso.refl ℝ
  have jw (t : Z) : phi t = aSF t := by
    dsimp only [phi]
    rw [dif_pos (show (t : ℝ) ∈ Icc s T from t.2)]
  have z4 := tKX
  simp_rw [← jw] at z4
  let psi : ℝ → ℝ → ℝ := fun y t => (phi t).symm y
  let q : ℝ → ℝ → M := fun y t => c (psi y t) t
  let U : ℝ → ℝ → W := fun y t => e (q y t) - r y
  let V : ℝ → ℝ → W := fun y t => deriv (fun z => e (q z t)) y
  let A : ℝ → ℝ → ℝ := fun y t => awC F ρ t (e (q y t)) (V y t)
  let jqH : ℝ → ℝ → W := fun y t => dzq (A y t)
    (aHn F e ρ t (e (q y t)) (V y t))
    (deriv r y) (deriv (deriv r) y) (deriv (deriv (deriv r)) y)
    (U y t) (deriv (fun z => U z t) y)
  let D : Set (ℝ × ℝ) := univ ×ˢ Icc s T
  have hswap : Continuous (fun z : D =>
      ((⟨z.1.2, z.2.2⟩ : Z), z.1.1)) :=
    (continuous_subtype_val.snd.subtype_mk _).prodMk continuous_subtype_val.fst
  have aad : ContinuousOn (Function.uncurry psi) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (bWb.comp hswap).congr (fun z => by
      simp only [psi, Function.uncurry_def, Set.domRestrict_apply, Function.comp_def, ← jw])
  have dzs : ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => psi y z.2) z.1) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (tKY.comp hswap).congr (fun z => by
      simp only [psi, Set.domRestrict_apply, Function.comp_def, ← jw])
  have hU : ContinuousOn (Function.uncurry U) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hU0.comp hswap).congr (fun z => by
      simp only [U, q, q0, psi, Function.uncurry_def, Set.domRestrict_apply,
        Function.comp_def, ← jw])
  have kZ7 : ContinuousOn (fun z : ℝ × ℝ => deriv (fun y => U y z.2) z.1) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hU1.comp hswap).congr (fun z => by
      simp only [U, q, q0, psi, Set.domRestrict_apply, Function.comp_def, ← jw])
  have jqx (t : ℝ) (ht : t ∈ Icc s T) : ContDiff ℝ 2 (phi t : ℝ → ℝ) :=
    (z4 ⟨t, ht⟩).2.1
  have eLI (t : ℝ) (ht : t ∈ Icc s T) : ContDiff ℝ 2 (fun y => psi y t) :=
    (z4 ⟨t, ht⟩).2.2.1
  have kZZ (t : ℝ) (ht : t ∈ Icc s T) (x : ℝ) : 0 < deriv (phi t) x :=
    (z4 ⟨t, ht⟩).2.2.2.2.1 x
  have h0G (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) :
      0 < deriv (fun z => psi z t) y := ((z4 ⟨t, ht⟩).2.2.2.2.2.1 y).2
  have fc5 (t : ℝ) (ht : t ∈ Icc s T) : ContDiff ℝ 2 (fun y => U y t) :=
    (z4 ⟨t, ht⟩).2.2.2.2.2.2.2.2.1
  have hnormal (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) : ⟪U y t, deriv r y⟫ = 0 :=
    (z4 ⟨t, ht⟩).2.2.2.2.2.2.2.2.2.2.1 y
  have hC1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => e (c z.1 z.2))
      (univ ×ˢ Ioo s T) := by
    simpa only [interior_Icc] using (epw hc he).1
  have kZ2 (t x : ℝ) (ht : t ∈ Ioo s T) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => phi p.1 p.2) (t, x) := by
    have z8 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => e (c z.1 z.2)) (x, t) :=
      hC1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)
    have anc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2, e (c p.2 p.1))) (t, x) :=
      contDiffAt_snd.prodMk (z8.comp
        (f := fun p : ℝ × ℝ => (p.2, p.1))
        (g := fun p : ℝ × ℝ => e (c p.1 p.2))
        (t, x) (contDiffAt_snd.prodMk contDiffAt_fst))
    have bSu := (gr3 hr hm hM hB aao oQ
      jG j4 kJ cQ aby (x, e (c x t))
        (lZ t (Ioo_subset_Icc_self ht) x)).1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hcomp := bSu.comp (f := fun p : ℝ × ℝ => (p.2, e (c p.2 p.1)))
      (t, x) anc
    apply hcomp.congr_of_eventuallyEq
    have iJ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), p.1 ∈ Ioo s T :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds ht)
    filter_upwards [iJ] with p hp
    exact (z4 ⟨p.1, Ioo_subset_Icc_self hp⟩).1 p.2
  have kZ8 : ContDiffOn ℝ 1 (Function.uncurry psi) (univ ×ˢ Ioo s T) := by
    intro z hz
    have ht := Ioo_subset_Icc_self hz.2
    have hinv := tK0 phi (by norm_num : (1 : ℕ∞ω) ≠ 0)
      (kZ2 z.2 (psi z.1 z.2) hz.2)
      ((jqx z.2 ht).differentiable (by norm_num) (psi z.1 z.2)).hasDerivAt
      (kZZ z.2 ht (psi z.1 z.2)).ne'
    exact (hinv.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) z
      (contDiffAt_snd.prodMk contDiffAt_fst)).contDiffWithinAt
  have tK1 : ContDiffOn ℝ 1 (Function.uncurry U) (univ ×ˢ Ioo s T) :=
    (hC1.comp (s := univ ×ˢ Ioo s T) (kZ8.prodMk contDiffOn_snd)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)).sub
      ((hr.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).contDiffOn
  have hr1 : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have d5q (t : ℝ) (ht : t ∈ Icc s T) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t) :=
    (hc.wA_regular t ht).comp (eLI t ht).contMDiff
  have jqF (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) :
      jV (n := n) (fun z => q z t) y ≠ 0 := by
    have hv := b47 (phi := fun z => psi z t)
      (((hc.wA_regular t ht) (psi y t)).mdifferentiableAt (by norm_num))
      ((eLI t ht).differentiable (by norm_num) y).hasDerivAt
    change jV (n := n) (fun z => q z t) y = _ at hv
    rw [hv]
    exact smul_ne_zero (h0G t ht y).ne' (hc.immersed t ht (psi y t))
  have hV (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) :
      V y t = deriv r y + deriv (fun z => U z t) y := by
    have hdiff : Differentiable ℝ (fun z => e (q z t)) :=
      ((oD t ht).comp (eLI t ht)).differentiable (by norm_num)
    have hd := deriv_sub (hdiff y) (hr.differentiable (by simp) y)
    change deriv (fun z => U z t) y = V y t - deriv r y at hd
    rw [hd]
    abel
  have a95 (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) :
      ⟪V y t, deriv r y⟫ ≠ 0 := by
    have hd := (((fc5 t ht).differentiable (by norm_num) y).hasDerivAt.inner ℝ
      (hr1.differentiable (by simp) y).hasDerivAt).unique
        ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (hnormal t ht)))
    have aro : ⟪V y t, deriv r y⟫ =
        ‖deriv r y‖ ^ 2 - ⟪U y t, deriv (deriv r) y⟫ := by
      rw [hV t ht y, inner_add_left, real_inner_self_eq_norm_sq]
      linarith only [hd]
    have hw : |y - psi y t| < radius := by
      simpa only [psi, OrderIso.apply_symm_apply] using
        (z4 ⟨t, ht⟩).2.2.2.1 (psi y t)
    have hy : y ∈ Icc (psi y t - radius) (psi y t + radius) :=
      ⟨by linarith [(abs_lt.mp hw).1], by linarith [(abs_lt.mp hw).2]⟩
    have hl := h0w hr hm hM hB aao oQ
      jG j4 kJ cQ (lZ t ht (psi y t)) hy
    have hpos : 0 < ⟪V y t, deriv r y⟫ := by
      rw [aro]
      exact lt_of_lt_of_le (by positivity) hl
    exact hpos.ne'
  have epB (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) :
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (q y t)) (V y t) ≠ 0 := by
    have hchain : fderiv ℝ (fun z => e (q z t)) y =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q y t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => q z t) y) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp y (he.mdifferentiable (by simp)).mdifferentiableAt
        ((d5q t ht y).mdifferentiableAt (by norm_num))
    have hpush := congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
    change V y t = mfderiv (𝓡 n) 𝓘(ℝ, W) e (q y t)
      (jV (n := n) (fun z => q z t) y) at hpush
    rw [hpush]
    erw [(boq he hN heN hρ hret).2.2]
    exact jqF t ht y
  have cZq : ContinuousOn (Function.uncurry V) D := by
    have hsum := ((hr1.continuous.comp continuous_fst).continuousOn.add kZ7)
    exact hsum.congr (fun z hz => hV z.2 hz.2 z.1)
  let adu : ℝ × ℝ → W := fun z =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (q z.1 z.2) (adK F q z.2 z.1)
  have aqQ : ContinuousOn adu D := by
    have dyZ := kq.comp (s := D) (aad.prodMk continuousOn_snd)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
    apply dyZ.congr
    intro z hz
    have hS := b9M F c
      (hc.wA_regular z.2 hz.2) (hc.immersed z.2 hz.2)
    have acn : adK F q z.2 z.1 =
        adK F c z.2 (psi z.1 z.2) :=
      dOy F c ((hc.wA_regular z.2 hz.2).mdifferentiable (by norm_num))
        ((eLI z.2 hz.2).differentiable (by norm_num)) (h0G z.2 hz.2)
        ((hS (psi z.1 z.2)).mdifferentiableAt (by simp))
    dsimp only [adu, Function.comp_def]
    rw [acn]
    rfl
  let G := ℝ × (W × W)
  let Ω : Set G := {z | r z.1 + z.2.1 ∈ N ∧
    mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
    ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}
  let J : ℝ × ℝ → ℝ × G := fun z =>
    (z.2, (z.1, (U z.1 z.2, deriv (fun y => U y z.2) z.1)))
  have hJ : ContinuousOn J D :=
    continuousOn_snd.prodMk (continuousOn_fst.prodMk (hU.prodMk kZ7))
  have hpoint (y t : ℝ) : r y + U y t = e (q y t) := by
    dsimp only [U]
    abel
  have b0o (z : ℝ × ℝ) (hz : z ∈ D) : J z ∈ Icc a b ×ˢ Ω := by
    refine ⟨hc.aIH hz.2, ?_⟩
    change r z.1 + U z.1 z.2 ∈ N ∧ _
    rw [hpoint, ← hV z.2 hz.2 z.1]
    exact ⟨heN (mem_range_self _), epB z.2 hz.2 z.1, a95 z.2 hz.2 z.1⟩
  obtain ⟨d5m, dzf, agt⟩ := oiC F he hN hρ hr
  have fH3 : ContinuousOn (Function.uncurry A) D := by
    have hcomp := d5m.continuousOn.comp hJ b0o
    exact hcomp.congr (fun z hz => by
      dsimp only [J, Function.comp_def, Function.uncurry_def, A]
      rw [hpoint, ← hV z.2 hz.2 z.1])
  have bka : ContinuousOn (Function.uncurry jqH) D := by
    have hcomp := dzf.continuousOn.comp hJ b0o
    exact hcomp.congr (fun z hz => by
      dsimp only [J, Function.comp_def, Function.uncurry_def, jqH, A]
      rw [hpoint, ← hV z.2 hz.2 z.1])
  have bz7 (z : ℝ × ℝ) (hz : z ∈ D) : A z.1 z.2 ≠ 0 := by
    have hp := agt z.2 (J z).2 (b0o z hz).2
    dsimp only [J] at hp
    rw [hpoint, ← hV z.2 hz.2 z.1] at hp
    exact hp.ne'
  have tK2 : ContinuousOn
      (fun z : ℝ × ℝ => deriv (deriv (fun y => U y z.2)) z.1) D := by
    apply tJ8 fH3 bka cZq
      (hr1.continuous.comp continuous_fst).continuousOn aqQ bz7
      (fun z hz => a95 z.2 hz.2 z.1)
    intro z hz
    exact oiJ F he hN heN hρ hret q
      (d5q z.2 hz.2) (jqF z.2 hz.2) hr (hnormal z.2 hz.2) z.1
      (a95 z.2 hz.2 z.1)
  refine ⟨phi, fun t ht => z4 ⟨t, ht⟩, aad, dzs, kZ8,
    hU, kZ7, tK2, tK1,
    fun t ht y => ⟨epB t ht y, a95 t ht y⟩, ?_⟩
  intro t ht y
  have htime : DifferentiableAt ℝ (psi y) t :=
    ((kZ8.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ y, ht⟩)).differentiableAt (by norm_num)).comp t
        (differentiableAt_const y |>.prodMk differentiableAt_id)
  exact tKU he hN heN hρ hret hc hr psi
    (by simpa only [interior_Icc] using ht) (eLI t (Ioo_subset_Icc_self ht))
    (h0G t (Ioo_subset_Icc_self ht)) htime hnormal
    (a95 t (Ioo_subset_Icc_self ht) y)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.bY
variable {M : Type} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yE5
    (P : auG) (F : bY 3 M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≤ 0, ∀ x : M,
      (F.connection t).aah m x ≤ C := by
  have hKp : 0 < K + 1 := by linarith
  obtain ⟨C, hC, axL⟩ := P.bfE m (K + 1) (K + 1) 1
    hKp hKp (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hshift : (fun s : ℝ => s + (t - 1)) '' Icc 0 1 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (t - 1) ≤ 0
    linarith [hs.2]
  have hne : (Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
  let G := F.translate (t - 1) hshift ordConnected_Icc hne
  have hcompact : Qr (closure ((G.metric 0).ball x 1)) := by
    change IsCompact (closure ((F.metric (0 + (t - 1))).ball x 1))
    exact (F.metric _).aLd
      (hcomplete _ (by linarith)) x 1
  have kq : ∀ s ∈ Icc 0 1, ∀ y ∈ (G.metric 0).ball x 1,
      (G.connection s).iQ y ≤ K + 1 := by
    intro s hs y _
    exact (hbound (s + (t - 1)) (by linarith [hs.2]) y).trans (by linarith)
  have hx : x ∈ (G.metric 0).ball x (1 / 2) := by
    change (G.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have h := axL M 1 (by norm_num) (by rw [div_self hKp.ne'])
    G x hcompact kq 1 (by norm_num) x hx
  change (F.connection (1 + (t - 1))).aah m x ≤
    C / (1 : ℝ) ^ ((m : ℝ) / 2) at h
  rwa [show 1 + (t - 1) = t by ring, Real.one_rpow, div_one] at h
private theorem yE6
    (P : auG)
    {T : ℝ} (F : bY 3 M (Icc 0 T))
    {O : M} (S : bd4 F O) (hT : 0 ≤ T)
    (hcomplete : mC (F.metric 0))
    (m5 : ∀ t ∈ Icc 0 T, ∀ x (v : Qc (𝓡 3) x),
      0 ≤ (F.connection t).e4 x v v)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (oC : ∀ x, (F.connection 0).aF x ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → (F.connection t).aF x ≤ 0 := by
  apply S.phP (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩)
    hcomplete (u := fun x t => (F.connection t).aF x)
    (du := fun x t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) (C := 2 * B) (B := B)
    (by positivity) Subset.rfl
  · have hreg : Qg (fun z : ℝ × M => (F.connection z.1).aF z.2)
        (Icc 0 T ×ˢ univ) := (P.azp M (Icc 0 T) F).continuousOn
    exact hreg.comp (f := fun z : M × ℝ => (z.2, z.1))
      (continuous_snd.prodMk continuous_fst).continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  · intro t ht
    have hs : Ql (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ (fun x : M => (t, x)) :=
      (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := t)).prodMk
        (contMDiff_id (I := 𝓡 3))
    simpa only [Function.comp_def] using
      (P.azp M (Icc 0 T) F).comp_contMDiff (f := fun x : M => (t, x))
        hs (fun x => ⟨ht, mem_univ x⟩)
  · intro x t ht
    exact P.ay4 M (Icc 0 T) F t ⟨ht.1.le, ht.2⟩ x
  · intro x t ht
    exact hbound t ht x
  · intro x t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have asQ := (F.connection t).dDg
      (P.acO 3 M (F.metric t) (F.connection t)) x (m5 t ht' x)
    have hnonneg : 0 ≤ (F.connection t).aF x :=
      Finset.sum_nonneg (fun i _ => m5 t ht' x _)
    have aQ9 := mul_le_mul_of_nonneg_right (hbound t ht' x) hnonneg
    nlinarith
  · exact oC
private theorem yE7
    [CompactSpace M] (P : auG)
    {T : ℝ} (F : bY 3 M (Icc 0 T))
    (m5 : ∀ t ∈ Icc 0 T, ∀ x (v : Qc (𝓡 3) x),
      0 ≤ (F.connection t).e4 x v v)
    {B : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (oC : ∀ x, (F.connection 0).aF x ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → (F.connection t).aF x ≤ 0 := by
  have hsmooth (t : ℝ) (ht : t ∈ Icc 0 T) :
      Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.connection t).aF := by
    have hs : Ql (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ (fun x : M => (t, x)) :=
      (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := t)).prodMk
        (contMDiff_id (I := 𝓡 3))
    simpa only [Function.comp_def] using
      (P.azp M (Icc 0 T) F).comp_contMDiff (f := fun x : M => (t, x))
        hs (fun x => ⟨ht, mem_univ x⟩)
  apply Poincare.acI.jmQ
    (K := univ) isCompact_univ
    (F := fun x t => (F.connection t).aF x)
    (F' := fun x t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) (c := 2 * B)
  · exact (P.azp M (Icc 0 T) F).continuousOn.comp
      (f := fun z : M × ℝ => (z.2, z.1))
      (continuous_snd.prodMk continuous_fst).continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  · intro x t ht
    exact P.ay4 M (Icc 0 T) F t ⟨ht.1.le, ht.2⟩ x
  · intro x t ht _ hmax
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have ab7 := (F.connection t).laplacian_nonpos_of_isLocalMax (hsmooth t ht')
      (Filter.Eventually.of_forall hmax)
    have asQ := (F.connection t).dDg
      (P.acO 3 M (F.metric t) (F.connection t)) x (m5 t ht' x)
    have hnonneg : 0 ≤ (F.connection t).aF x :=
      Finset.sum_nonneg (fun i _ => m5 t ht' x _)
    have aQ9 := mul_le_mul_of_nonneg_right (hbound t ht' x) hnonneg
    nlinarith
  · exact oC
  · intro x hx
    exact False.elim (hx (mem_univ x))
theorem yE8
    (P : auG) (F : bY 3 M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {a : ℝ} (ha : a < 0)
    (oC : ∀ x, (F.connection a).aF x ≤ 0) :
    ∀ x, (F.connection 0).aF x ≤ 0 := by
  classical
  by_cases hc : Qr (univ : Set M)
  · letI : CompactSpace M := ⟨hc⟩
    have hshift : (fun t : ℝ => t + a) '' Icc 0 (-a) ⊆ Iic 0 := by
      rintro _ ⟨t, ht, rfl⟩
      change t + a ≤ 0
      linarith [ht.2]
    have hne : (Icc 0 (-a)).Nontrivial := by
      refine ⟨0, ⟨le_rfl, by linarith⟩, -a, ⟨by linarith, le_rfl⟩, ?_⟩
      linarith
    let G := F.translate a hshift ordConnected_Icc hne
    have akj : ∀ x t, t ∈ Icc 0 (-a) → (G.connection t).aF x ≤ 0 := by
      refine yE7 P G
        (B := (3 : ℝ) ^ 2 * K) ?_ ?_ ?_
      · intro t ht x v
        exact ((G.connection t).aH9
          (P.acO 3 M (G.metric t) (G.connection t)) x
          (yZ (t + a) (by linarith [ht.2]) x) v).1
      · intro t ht x
        exact (le_abs_self _).trans
          (((G.connection t).bkD x).trans
            (mul_le_mul_of_nonneg_left (hbound (t + a) (by linarith [ht.2]) x)
              (sq_nonneg _)))
      · intro x
        change (F.connection (0 + a)).aF x ≤ 0
        rw [zero_add]
        exact oC x
    intro x
    have hx := akj x (-a) ⟨by linarith, le_rfl⟩
    change (F.connection (-a + a)).aF x ≤ 0 at hx
    exact (congrArg (fun t => (F.connection t).aF x ≤ 0)
      (neg_add_cancel a)).mp hx
  letI : Qy M := ⟨hc⟩
  have hshift : (fun t : ℝ => t + a) '' Icc 0 (-a) ⊆ Iic 0 := by
    rintro _ ⟨t, ht, rfl⟩
    change t + a ≤ 0
    linarith [ht.2]
  have hne : (Icc 0 (-a)).Nontrivial := by
    refine ⟨0, ⟨le_rfl, by linarith⟩, -a, ⟨by linarith, le_rfl⟩, ?_⟩
    linarith
  let G := F.translate a hshift ordConnected_Icc hne
  have hzero : (0 : ℝ) ∈ Icc 0 (-a) := ⟨le_rfl, by linarith⟩
  have cmX : mC (G.metric 0) := by
    simpa only [G, translate, zero_add] using hcomplete a ha.le
  have kq (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).iQ x ≤ K :=
    hbound (t + a) (by linarith [ht.2]) x
  have cgg (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).aaO x :=
    yZ (t + a) (by linarith [ht.2]) x
  obtain ⟨C, hCpos, hderiv⟩ :=
    F.yE5 P hcomplete hK hbound 1
  obtain ⟨B, _, hsmooth⟩ := RiemannianMetric.kTG 3 hK
  let O : M := Classical.choice inferInstance
  obtain ⟨S, _⟩ := hsmooth (G.metric 0) (G.connection 0) cmX (kq 0 hzero) O
  have cg7 : ∀ t ∈ Icc 0 (-a), ∀ y (v w z : Qc (𝓡 3) y),
      |(G.connection t).j7 (G.connection t).v9
        y ![v, w, z]| ≤ (3 : ℝ) * C * (G.metric t).cV y v *
          (G.metric t).cV y w * (G.metric t).cV y z := by
    intro t ht y v w z
    apply ((G.connection t).fkb
      (P.acO 3 M (G.metric t) (G.connection t)) y v w z).trans
    have hd : (G.connection t).aah 1 y ≤ C :=
      hderiv (t + a) (by linarith [ht.2]) y
    have hnorm (v : Qc (𝓡 3) y) : 0 ≤ (G.metric t).cV y v :=
      Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
        (hnorm v)) (hnorm w)) (hnorm z)
  let exhaustion := G.iox O 0 hzero S K
    ((3 : ℝ) * C) (-a) hK (by positivity)
    (fun t ht => by simpa only [sub_zero, abs_of_nonneg ht.1] using ht.2)
    kq cg7
  have eNf (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).aF x ≤ (3 : ℝ) ^ 2 * K :=
    (le_abs_self _).trans (((G.connection t).bkD x).trans
      (mul_le_mul_of_nonneg_left (kq t ht x) (sq_nonneg _)))
  have akj : ∀ x t, t ∈ Icc 0 (-a) → (G.connection t).aF x ≤ 0 := by
    refine yE6 P G exhaustion
      (by linarith) cmX ?_ (by positivity) eNf ?_
    · intro t ht x v
      exact ((G.connection t).aH9
        (P.acO 3 M (G.metric t) (G.connection t)) x (cgg t ht x) v).1
    · intro x
      exact (congrArg (fun t => (F.connection t).aF x ≤ 0) (zero_add a)).mpr
        (oC x)
  intro x
  have hx := akj x (-a) ⟨by linarith, le_rfl⟩
  change (F.connection (-a + a)).aF x ≤ 0 at hx
  exact (congrArg (fun t => (F.connection t).aF x ≤ 0) (neg_add_cancel a)).mp hx
theorem mdE
    (P : auG) (F : bY 3 M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p) :
    ∀ a ≤ 0, ∃ x : M, 0 < (F.connection a).aF x := by
  intro a ha
  rcases lt_or_eq_of_le ha with ha | rfl
  · by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := aBm
    exact hp.not_ge
      (F.yE8
        P hcomplete yZ hK hbound ha hn p)
  · exact aBm
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.b2k
variable {d n : ℕ} (H : b2k.{u} d)
  {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qi M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M] (K : oz n M)
include H
theorem cS9 {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : M) :
    (K.flow.connection s).aF x ≤ (K.flow.connection t).aF x := by
  apply K.p26
    (H.fkB n M K.flow K.complete K.au2
      (fun t ht ↦ K.p27 t ht
        (H.acO n M _ _)) K.a6N) s t hst ht x
theorem p24 {J : Set ℝ} (hJ : J ⊆ Iic (0 : ℝ)) :
    azg K.flow J := by
  obtain ⟨C, hC, hbound⟩ := K.p28
    (fun t _ ↦ H.acO n M _ _)
    (fun _ _ hst ht x ↦ H.cS9 K hst ht x)
  refine ⟨fun t ht ↦ K.complete t (hJ ht), C, hC, fun t ht x ↦ ?_⟩
  rw [abs_of_nonneg (by unfold aO.iQ; positivity)]
  exact hbound t (hJ ht) x
theorem yyD {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) (-1))
    (x : M) (hx : (K.flow.connection (-1)).aF x ≤ 2)
    (v : Qc (𝓡 n) x) :
    (K.flow.metric s).inner x v v ≤ Real.exp 4 * (K.flow.metric (-1)).inner x v v := by
  have hnonneg (t : ℝ) : 0 ≤ (K.flow.metric t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((K.flow.metric t).pos x v hv).le
  have m5 (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) :
      |(K.flow.connection t).e4 x v v| ≤ 2 * (K.flow.metric t).inner x v v := by
    have ht0 : t ≤ 0 := ht.2.trans (by norm_num)
    have hbound := (K.flow.connection t).aH9
      (H.acO n M _ _) x (K.au2 t ht0 x) v
    rw [abs_of_nonneg hbound.1]
    exact hbound.2.trans (mul_le_mul_of_nonneg_right
      ((H.cS9 K ht.2 (by norm_num) x).trans hx) (hnonneg t))
  have hcomp := (K.flow.cHo (convex_Icc (-2) (-1))
    (fun t ht ↦ ht.2.trans (by norm_num)) x v 2 m5
    (a := -1) (by norm_num) hs).2
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_right _ (hnonneg (-1))
  apply Real.exp_le_exp.mpr
  rw [abs_of_nonpos (by linarith [hs.2] : s - -1 ≤ 0)]
  linarith [hs.1]
end PoincareMT.b2k
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace oz
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qi M] [Qp M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
theorem bmQ (jo : kD.{u})
    (cvr : b6A.{u}) (K : oz n M)
    (t b : ℝ) (htb : t ≤ b) (hb : b ≤ 0) (x : M) :
    (K.flow.connection t).iQ x ≤
      (K.flow.connection b).aF x :=
  ((K.flow.connection t).cq0
    (jo.acO n M _ _) x
    (K.au2 t (htb.trans hb) x)).trans
      (K.cS9 jo cvr t b htb hb x)
noncomputable def yx5 (jo : kD.{u})
    (cvr : b6A.{u})
    (acC : avd.{u} n)
    (K : oz n M) : mbX K where
  ahx := K.ahx jo cvr
  yx6 t ht x :=
    (K.flow.connection t).cq0
      (jo.acO n M _ _) x (K.au2 t ht x)
  yx7 t _ x :=
    (K.flow.connection t).b82 x
  e4_nonnegative t ht x v := (K.mbY jo t ht x v).1
  e4_upper_bound t ht x v := (K.mbY jo t ht x v).2
  eWz := K.eWz jo cvr
  cS9 := K.cS9 jo cvr
  gKR := K.gKR jo
  fph := K.fph jo
  dp9 s t hst ht x r := by
    intro y hy
    exact lt_of_le_of_lt (K.fph jo s t hst ht x y) hy
  bmQ := K.bmQ jo cvr
  yya b hb A C hC t ht x hx :=
    (K.bmQ jo cvr t b ht hb x).trans (hC x hx)
  pvG b hb := by
    obtain ⟨C, hC, hbound⟩ := K.a72 b hb
    refine ⟨(n : ℝ) * C + 1, by positivity, ?_⟩
    intro t ht x
    rw [abs_of_nonneg (show 0 ≤ (K.flow.connection t).iQ x from
      Real.sqrt_nonneg _)]
    calc
      _ ≤ (K.flow.connection b).aF x :=
        K.bmQ jo cvr t b ht hb x
      _ ≤ (n : ℝ) * (K.flow.connection b).iQ x :=
        (K.flow.connection b).b82 x
      _ ≤ (n : ℝ) * C :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * C + 1 := by linarith
  normalization p b hb := yyb acC K p b hb
    (K.ahx jo cvr b hb p)
end oz
theorem jQb
    (n : ℕ)
    (jo : kD.{u})
    (cvr : b6A.{u})
    (acC : avd.{u} n) :
    p2X.{u} n := by
  exact ⟨⟨fun _ _ _ _ _ _ _ _ _ _ K => K.yx5 jo cvr acC⟩⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem yNC
    {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qk M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (hbounded : ∀ a ≤ 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc a 0, ∀ x, (F.connection t).iQ x ≤ K)
    (yP : ∃ p : M, 0 < (F.connection 0).aF p) :
    ∀ a ≤ 0, ∃ x : M, 0 < (F.connection a).aF x := by
  classical
  intro a ha
  rcases lt_or_eq_of_le ha with ha | rfl
  · by_contra oC
    push Not at oC
    obtain ⟨K, hK, hbound⟩ := hbounded a ha.le
    obtain ⟨p, hp⟩ := yP
    have m5 (t : ℝ) (ht : t ≤ 0) (x : M) (v : Qc (𝓡 3) x) :
        0 ≤ (F.connection t).e4 x v v :=
      ((F.connection t).aH9
        (hC.acO 3 M (F.metric t) (F.connection t)) x (yZ t ht x) v).1
    by_cases hc : Qr (univ : Set M)
    · let : CompactSpace M := ⟨hc⟩
      have atw : ∀ x t, t ∈ Icc a 0 → (F.connection t).aF x ≤ 0 := by
        apply Poincare.acI.dyL
          (F := fun x t => (F.connection t).aF x)
          (F' := fun x t => (F.connection t).laplacian (F.connection t).aF x +
            2 * (F.connection t).z6 x) (K := 2 * ((3 : ℝ) ^ 2 * K))
        · exact (hC.azp 3 M (Iic 0) F).continuousOn.comp
            (f := fun z : M × ℝ => (z.2, z.1))
            (continuous_snd.prodMk continuous_fst).continuousOn
            (fun z hz => ⟨hz.2.2, mem_univ z.1⟩)
        · intro x t ht
          exact (hC.ay4 3 M (Iic 0) F t ht.2 x).mono
            (fun _ hs => hs.2)
        · intro x t ht mo hmax
          have hsmooth := Poincare.bY.ad8.fTC
            hC (Iic 0) F t ht.2
          have ab7 := (F.connection t).laplacian_nonpos_of_isLocalMax hsmooth
            (Filter.Eventually.of_forall hmax)
          have asQ := (F.connection t).dDg
            (hC.acO 3 M (F.metric t) (F.connection t)) x (m5 t ht.2 x)
          have hscalar : (F.connection t).aF x ≤ (3 : ℝ) ^ 2 * K :=
            (le_abs_self _).trans
              (((F.connection t).bkD x).trans
                (mul_le_mul_of_nonneg_left (hbound t ⟨ht.1.le, ht.2⟩ x) (sq_nonneg _)))
          have aQ9 := mul_le_mul_of_nonneg_right hscalar mo.le
          nlinarith
        · exact oC
      exact hp.not_ge (atw p 0 ⟨ha.le, le_rfl⟩)
    · let : Qy M := ⟨hc⟩
      have hzero : (F.connection a).aF p = 0 :=
        le_antisymm (oC p) (Finset.sum_nonneg fun i _ => m5 a ha.le p _)
      have aya (t : ℝ) (hta : t ≤ a) (x : M) :
          (F.connection t).iQ x = 0 := by
        let b := t - 1
        let T := a - b
        have hT : 0 < T := by dsimp [T, b]; linarith
        have hshift : (fun s : ℝ => s + b) '' Icc 0 T ⊆ Iic 0 := by
          rintro _ ⟨s, hs, rfl⟩
          change s + b ≤ 0
          dsimp [T] at hs
          linarith [hs.2]
        have hne : (Icc 0 T).Nontrivial :=
          ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
        let G := F.translate b hshift ordConnected_Icc hne
        have hsec : ∀ s ∈ Icc 0 T, (G.connection s).ahW := by
          intro s hs y v w
          exact (F.connection (s + b)).aLF
            y (yZ (s + b) (by dsimp [T] at hs; linarith [hs.2]) y) v w
        have yQX : (G.connection T).aF p = 0 := by
          change (F.connection (T + b)).aF p = 0
          exact (congrArg (fun s => (F.connection s).aF p = 0)
            (show T + b = a by dsimp [T]; ring)).mpr hzero
        have hflat := hC.ibo M T hT G hsec p yQX
        have htime : (1 : ℝ) ∈ Icc 0 T := by
          constructor
          · norm_num
          · dsimp [T, b]
            linarith
        have hx := hflat 1 htime x
        change (F.connection (1 + b)).iQ x = 0 at hx
        exact (congrArg (fun s => (F.connection s).iQ x = 0)
          (show 1 + b = t by dsimp [b]; ring)).mp hx
      have ahv (t : ℝ) (ht : t ≤ 0) (x : M) :
          (F.connection t).iQ x ≤ K := by
        by_cases hta : t ≤ a
        · rw [aya t hta x]
          exact hK
        · exact hbound t ⟨(lt_of_not_ge hta).le, ht⟩ x
      exact hp.not_ge (F.piI
        hC hcomplete yZ hK ahv ha oC p)
  · exact yP
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
theorem yPG
    {M : Type u} [Qb M] [T3Space M] [Qk M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u})
    {T Q : ℝ} (hT : 0 < T) (hQ : 0 < Q)
    (F : bY 3 M (Ioc (-T) 0))
    (hcomplete : ∀ t ∈ Ioc (-T) 0, mC (F.metric t))
    (yZ : ∀ t ∈ Ioc (-T) 0, ∀ x,
      (F.connection t).aaO x)
    (hscalar : ∀ t ∈ Ioc (-T) 0, ∀ x,
      (F.connection t).aF x ≤ Q * T / (t + T))
    (t : ℝ) (ht : t ∈ Ioc (-T) 0) (x y : M) :
    ((F.metric 0).edist x y).toReal ≤ ((F.metric t).edist x y).toReal ∧
      ((F.metric t).edist x y).toReal ≤
        ((F.metric 0).edist x y).toReal + 40 * Real.sqrt Q * T := by
  by_cases hxy : x = y
  · subst y
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero,
      zero_add]
    exact ⟨le_rfl, by positivity⟩
  by_cases ht0 : t = 0
  · subst t
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  have aOw : t < 0 := lt_of_le_of_ne ht.2 ht0
  let d (s : ℝ) := ((F.metric s).edist x y).toReal
  have hinner (s : ℝ) (z : M) (v : Qc (𝓡 3) z) :
      0 ≤ (F.metric s).inner z v v := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have awc (s : ℝ) (hs : s ∈ Ioc (-T) 0) (z : M)
      (v : Qc (𝓡 3) z) :
      0 ≤ (F.connection s).e4 z v v ∧
        (F.connection s).e4 z v v ≤ Q * T / (s + T) * (F.metric s).inner z v v := by
    obtain ⟨hlo, hhi⟩ := (F.connection s).aH9
      (hC.acO 3 M (F.metric s) (F.connection s)) z (yZ s hs z) v
    exact ⟨hlo, hhi.trans
      (mul_le_mul_of_nonneg_right (hscalar s hs z) (hinner s z v))⟩
  have hIJ : Icc t 0 ⊆ Ioc (-T) 0 :=
    fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  let K := Q * T / (t + T)
  have yPH (s : ℝ) (hs : s ∈ Icc t 0) (z : M)
      (v : Qc (𝓡 3) z) :
      |(F.connection s).e4 z v v| ≤ K * (F.metric s).inner z v v := by
    rw [abs_of_nonneg (awc s (hIJ hs) z v).1]
    apply (awc s (hIJ hs) z v).2.trans
    apply mul_le_mul_of_nonneg_right _ (hinner s z v)
    exact div_le_div_of_nonneg_left (mul_pos hQ hT).le
      (by linarith [ht.1]) (by linarith [hs.1])
  have acM (a b : ℝ) (ha : a ∈ Icc t 0) (hb : b ∈ Icc t 0) :
      d b ≤ Real.exp (K * |b - a|) * d a :=
    F.toReal_edist_le_exp_of_ricci_bound (convex_Icc t 0) hIJ ha hb K yPH x y
  have hcont : Qg d (Icc t 0) := by
    intro v hv
    have he : Tendsto (fun s : ℝ => Real.exp (K * |s - v|))
        (𝓝[Icc t 0] v) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ => Real.exp (K * |s - v|)) := by fun_prop
      simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero] using
        (hc.continuousAt (x := v)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Icc t 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun s => d v / Real.exp (K * |s - v|))
      (h := fun s => Real.exp (K * |s - v|) * d v)
    · simpa only [Pi.div_def, div_one, d] using
        (tendsto_const_nhds (x := d v)).div he (by norm_num : (1 : ℝ) ≠ 0)
    · simpa only [one_mul] using he.mul (tendsto_const_nhds (x := d v))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      simpa only [abs_sub_comm v s, mul_comm] using acM s v hs hv
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact acM v s hv hs
  have p9e (b : ℝ) (hb : b ∈ Ioo t 0) : Icc t b ⊆ interior (Ioc (-T) 0) := by
    intro s hs
    rw [interior_Ioc]
    exact ⟨ht.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
  have jG (b : ℝ) (hb : b ∈ Ioo t 0) : d b ≤ d t := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hrpos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
    have hy : y ∈ (F.metric t).ball x r := by
      change (F.metric t).edist x y < ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal ((F.metric t).edist_ne_top x y)]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr hr
    have hin := F.c2c (p9e b hb) x r
      (left_mem_Icc.mpr hb.1.le) (right_mem_Icc.mpr hb.1.le) hb.1.le
      (fun s hs z _ v => (awc s (hIJ ⟨hs.1, hs.2.trans hb.2.le⟩) z v).1) hy
    exact (ENNReal.toReal_lt_of_lt_ofReal hin).le
  have yPI : d 0 ≤ d t :=
    Poincare.Asymptotics.lGY aOw
      (hcont 0 (right_mem_Icc.mpr ht.2)) continuousWithinAt_const jG
  let A := Real.sqrt (Q * T)
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos hQ hT)
  have c7T : A ^ 2 = Q * T := Real.sq_sqrt (mul_pos hQ hT).le
  let w (s : ℝ) := -40 * A * Real.sqrt (s + T)
  have b4L : Continuous w := by dsimp only [w]; fun_prop
  have hstep (b : ℝ) (hb : b ∈ Ioo t 0) : d t - w t ≤ d b - w b := by
    have hc : Qg (fun s => d s - w s) (Icc t b) :=
      (hcont.mono (Icc_subset_Icc_right hb.2.le)).sub b4L.continuousOn
    have hsupport (s : ℝ) (hs : s ∈ Ioc t b) :
        ∃ u : ℝ → ℝ, u s = d s - w s ∧
          (∀ r, d r - w r ≤ u r) ∧ Qu ℝ u s ∧ - (0 : ℝ) ≤ deriv u s := by
      have hsJ : s ∈ Ioc (-T) 0 := ⟨ht.1.trans hs.1, hs.2.trans hb.2.le⟩
      have agR : 0 < s + T := by linarith [hsJ.1]
      let z := Real.sqrt (s + T)
      have hz : 0 < z := Real.sqrt_pos.mpr agR
      have bZG : z ^ 2 = s + T := Real.sq_sqrt agR.le
      have hy : y ∈ (F.metric s).ball x (d s + 1) := by
        change (F.metric s).edist x y < ENNReal.ofReal (d s + 1)
        rw [← ENNReal.ofReal_toReal ((F.metric s).edist_ne_top x y)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [d]; positivity)).mpr
          (lt_add_one (d s))
      obtain ⟨U, rho, _hU, hyU, _hsmooth, heq, habove, _hgrad, _hlap, hd, hder⟩ :=
        F.pip (m := 2)
          (p9e b hb (Ioc_subset_Icc_self hs)) (by norm_num)
          (hcomplete s hsJ) (fun q v => (awc s hsJ q v).1)
          (div_nonneg (mul_pos hQ hT).le agR.le) (div_pos hA hz) x y hy hxy
          (fun q _ v => (awc s hsJ q v).2)
      have hcoeff : 4 * (3 : ℝ) * (A / z) + 8 * (Q * T / (s + T)) / (A / z) =
          20 * A / z := by
        rw [← c7T, ← bZG]
        field_simp
        ring
      change -(4 * (3 : ℝ) * (A / z) + 8 * (Q * T / (s + T)) / (A / z)) ≤
        deriv (fun r => rho r y) s at hder
      rw [hcoeff] at hder
      have gK2 : Qq w (-(20 * A / z)) s := by
        have h3Y := ((hasDerivAt_id s).add_const T).sqrt agR.ne'
        convert! h3Y.const_mul (-40 * A) using 1
        dsimp only [z, id_eq]
        ring
      have hud : Qq (fun r => rho r y - w r)
          (deriv (fun r => rho r y) s - -(20 * A / z)) s := by
        simpa only [Pi.sub_def] using hd.hasDerivAt.sub gK2
      refine ⟨fun r => rho r y - w r, ?_,
        fun r => sub_le_sub_right (habove r y hyU) _, hud.differentiableAt, ?_⟩
      · change rho s y - w s = d s - w s
        rw [heq]
      · rw [hud.deriv]
        simpa only [neg_zero] using sub_nonneg.mpr hder
    have hh := Poincare.air.plE
      hb.1.le hc hsupport
    simpa only [zero_mul, add_zero] using hh
  have afo4 : d t - w t ≤ d 0 - w 0 :=
    Poincare.Asymptotics.lGY aOw continuousWithinAt_const
      ((hcont 0 (right_mem_Icc.mpr ht.2)).sub b4L.continuousAt.continuousWithinAt) hstep
  have dbE : w t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hA.le) (Real.sqrt_nonneg _)
  have ara : -w 0 = 40 * Real.sqrt Q * T := by
    dsimp only [w, A]
    rw [zero_add, Real.sqrt_mul hQ.le]
    calc
      -(-40 * (Real.sqrt Q * Real.sqrt T) * Real.sqrt T) =
          40 * Real.sqrt Q * (Real.sqrt T * Real.sqrt T) := by ring
      _ = 40 * Real.sqrt Q * T := by rw [Real.mul_self_sqrt hT.le]
  exact ⟨yPI, by linarith⟩
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
theorem p9f
    (hC : kD.{u}) (hH : b6A.{u})
    {T : ℝ} (L : akC.{u} (Ioc (-T) 0)) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ioc (-T) 0,
      ∀ x y : L.carrier.carrier,
        ((L.flow.metric 0).edist x y).toReal ≤
          ((L.flow.metric t).edist x y).toReal ∧
        ((L.flow.metric t).edist x y).toReal ≤
          ((L.flow.metric 0).edist x y).toReal + D := by
  let : Qk L.carrier.carrier := L.connectedSpace
  have hT : 0 < T := by linarith [L.zero_mem.1]
  obtain ⟨Q, hQ, hscalar⟩ := yPq hC hH L
  refine ⟨40 * Real.sqrt Q * T, by positivity, ?_⟩
  intro t ht x y
  exact yPG hC hT hQ L.flow L.complete
    L.au2 hscalar t ht x y
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.aKh
open nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qp M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem loT (T : aKh g)
    (i j : ℤ) (hi : i ∈ T.iG.chain.shape.active) (hj : j ∈ T.iG.chain.shape.active)
    (hdisj : Disjoint (T.iG.chain.b9 i).carrier (T.iG.chain.b9 j).carrier)
    (hcap : Disjoint T.cap.carrier (T.iG.chain.b9 i).carrier ∨
      Disjoint T.cap.carrier (T.iG.chain.b9 j).carrier)
    (cQ : T.iG.epsilon ≤ bqP)
    {η : ℝ → M} {a b L : ℝ} (hab : a ≤ b)
    (hη : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b))
    (hηU : MapsTo η (Icc a b) T.carrier)
    (hη0 : η a = (T.iG.chain.b9 i).center)
    (hη1 : η b = (T.iG.chain.b9 j).center)
    (hηL : g.pathELength η a b < ENNReal.ofReal L) :
    ∃ γ : ℝ → M, γ 0 = η a ∧ γ 1 = η b ∧
      Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
      g.pathELength γ 0 1 = adk g T.carrier (η a) (η b) ∧
      g.pathELength γ 0 1 ≠ ⊤ ∧ g.pathELength γ 0 1 < ENNReal.ofReal L := by
  let N : Bool → d9 g := fun k => T.iG.chain.b9 (if k then j else i)
  have aaD (k : Bool) : (if k then j else i) ∈ T.iG.chain.shape.active := by
    cases k
    · exact hi
    · exact hj
  have aY0 (k : Bool) : (N k).epsilon ≤ bqP :=
    (T.iG.chain.aaX _ (aaD k)).trans_le cQ
  have hNU (k : Bool) : (N k).carrier ⊆ T.carrier := by
    apply Subset.trans _ T.iG_subset
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨_, aaD k⟩ Subset.rfl
  obtain ⟨K, hK, hKU, mD⟩ := T.loU i j hi hj hdisj hcap
  have hopen : IsOpen T.carrier := by
    rw [T.aCZ_union]
    exact T.cap.rO.union T.iG.rO
  let U : TopologicalSpace.Opens M := ⟨T.carrier, hopen⟩
  obtain ⟨α, hα0, hα1, hα, hαU, ePL⟩ := d8p g hab hη hηU
  have hαL : g.pathELength α 0 1 < ENNReal.ofReal L := ePL ▸ hηL
  have bn2 : ∀ γ : ℝ → M, γ 0 = η a → γ 1 = η b →
      Qg γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
        ∃ (k : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
          γ c ∈ (N k).lK ∧ γ d ∈ (N k).lK ∧
          γ t ∉ (N k).region (-((N k).epsilon⁻¹ / 2)) ((N k).epsilon⁻¹ / 2) := by
    intro γ hγ0 hγ1 hγ hγU t ht hnot
    exact mD γ (hγ0.trans hη0) (hγ1.trans hη1) hγ hγU t ht hnot
  obtain ⟨_, _, _, hmin⟩ :=
    ifC g U hK hKU N aY0
      (fun k => (N k).abQ.trans (hNU k))
      bn2 hα0 hα1 hα hαU hαL
  exact hmin
end PoincareMT.aKh
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qp M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
set_option maxHeartbeats 1600000 in
theorem vqP
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (R : M → ℝ) (hR : Qg R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ C : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → C < R x)
    (cQ : T.epsilon ≤ bqP)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    ∃ i ∈ T.chain.shape.active, ∃ (f : M → ℝ) (b : ℝ), 1 / 2 < b ∧ b < 1 ∧
      Qg f T.carrier ∧
      (∀ x ∈ T.carrier, f x = 0 ↔ x ∈ (T.chain.b9 i).lK) ∧
      (T.chain.b9 i).carrier ⊆ (U : Set M) ∧
      (∀ x ∈ T.carrier, b < (A.inverse x).2 → 0 < f x) ∧
      ∀ p q : U, 0 < f p → 0 < f q →
        ∃ gamma : ℝ → U, gamma 0 = p ∧ gamma 1 = q ∧ Qn gamma ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (gamma s) (gamma t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q := by
  obtain ⟨i, hi, dCb, gzd, c1f, _haMinus, _haMinusHalf,
      fPm, jD2, fPl, jD3, _hlowerMinus, fPn, aqI⟩ :=
    vqQ T A U hU hA R hR hratio bjc
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have lrM : (T.chain.b9 i).carrier ⊆ (U : Set M) := by
    intro x hx
    rw [hU]
    have hh := (A.aIl true
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mp
        (fPn hx)
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨hh.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans hh.2⟩
  refine ⟨i, hi, bkP dCb, c1f, fPm, jD2,
    etx dCb, fPl, lrM, ?_, ?_⟩
  · intro x hx tW
    rw [jD3 x hx (Or.inr tW)]
    exact sub_pos.mpr (fPm.trans tW)
  intro p q hp hq
  obtain ⟨j, hj, c, aNQ, hc1, gze, d8J, gzf, dCa,
      _haPlus, _haPlusHalf, _hbPlusHalf, _hbPlus, _hzeroPlus, _htailPlus,
      _hlowerPlus, K, B, hK, hKU, _hpK, _hqK, fhH, _hB, _hB1,
      _hcapture, mD⟩ := aqI (hUV p.property) (hUV q.property) hp hq
  have eQe : 1 / 2 < c := fPm.trans
    (((le_max_left _ _).trans (le_max_left _ _)).trans_lt aNQ)
  have hc0 : 0 < c := lt_trans (by norm_num) eQe
  let N : Bool → d9 g := fun k =>
    if k then T.chain.b9 j else T.chain.b9 i
  have d6D : ∀ k, (N k).epsilon ≤ bqP := by
    intro k
    cases k with
    | false =>
      change (T.chain.b9 i).epsilon ≤ _
      rw [T.chain.aaX i hi]
      exact cQ
    | true =>
      change (T.chain.b9 j).epsilon ≤ _
      rw [T.chain.aaX j hj]
      exact cQ
  have hNU : ∀ k, (N k).carrier ⊆ (U : Set M) := by
    intro k x hx
    rw [hU]
    apply (A.aIl true (by norm_num) (by norm_num)).mpr
    cases k with
    | false =>
      have hh := (A.aIl true
        (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mp
          (fPn hx)
      exact ⟨hh.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans hh.2⟩
    | true =>
      have hh := (A.aIl true hc0 hc1).mp (gze hx)
      exact ⟨hh.1, eQe.trans hh.2⟩
  let d := adk g (U : Set M) (p : M) (q : M)
  let ceiling : ℝ := d.toReal + 1
  have hd : d < ENNReal.ofReal ceiling := by
    calc
      d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal (hfinite p q)).symm
      _ < ENNReal.ofReal ceiling :=
        (ENNReal.ofReal_lt_ofReal_iff (by dsimp [ceiling]; positivity)).mpr (by
          dsimp [ceiling]
          linarith)
  obtain ⟨eta, aqQ, a0o, jh, gzg, fJV⟩ := dRK g hd
  obtain ⟨paths, arf, abE, _⟩ :=
    ifC g U hK hKU N d6D
      (fun k => (N k).abQ.trans (hNU k))
      mD aqQ a0o jh gzg fJV
  obtain ⟨ad9, axj, aTx, hcont, w7, d7⟩ :=
    oVX g U hK hKU
      (fun k => (arf k).2.2.1) (fun k => (arf k).1)
      (fun k => (arf k).2.1) (fun k => (arf k).2.2.2.1)
      (fun k => (arf k).2.2.2.2) abE
  let gamma (t : ℝ) : U :=
    ⟨ad9 (projIcc 0 1 zero_le_one t),
      hKU (w7 (projIcc 0 1 zero_le_one t).property)⟩
  have hval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (gamma t : M) = ad9 t := by
    dsimp only [gamma]
    rw [projIcc_of_mem zero_le_one ht]
  refine ⟨gamma, Subtype.ext ((hval (by norm_num)).trans axj),
    Subtype.ext ((hval (by norm_num)).trans aTx), ?_, ?_, ?_⟩
  · exact (hcont.domRestrict.comp continuous_projIcc).subtype_mk _
  · intro t
    exact fhH _ (w7 (projIcc 0 1 zero_le_one t).property)
  · intro s hs t ht
    rw [a2Z, a2Z, hval hs, hval ht]
    exact d7 s hs t ht
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vqL
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N N' : d9 g)
    (cQ : N.epsilon ≤ 1 / (256 * aJe + 1))
    (hcenter : N'.center = N.center) (jg : N'.scale = N.scale)
    (w7 : N'.lK ⊆ N.carrier) :
    N'.lK ⊆ N.region (-(N.epsilon⁻¹ / 32)) (N.epsilon⁻¹ / 32) := by
  have hP : 0 < aJe := cgh
  have hinv : 256 * aJe + 1 ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos cQ
    simpa only [one_div, inv_inv] using h
  have hcN := N.abQ N.aay
  have hc0 : (N.dD N.center).2 = 0 :=
    (N.bqW hcN).mp N.aay
  intro x hx
  obtain ⟨sigma, h0, h1, hsmooth, aaW, uj, _, _⟩ :=
    fht N' N'.aay hx
  have abf : MapsTo sigma (Icc (0 : ℝ) 1) N.carrier :=
    fun t _ => w7 (aaW (mem_univ t))
  have hbound := (fhi N zero_le_one
    hsmooth.contMDiffOn abf).trans_lt uj
  rw [h0, h1, hcenter, hc0, sub_zero, jg] at hbound
  have hreal := (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hP) N.iO)).mp hbound
  have ju : |(N.dD x).2| < 8 * aJe := by
    nlinarith [N.iO]
  have oVW : |(N.dD x).2| < N.epsilon⁻¹ / 32 := by
    linarith
  exact ⟨w7 hx, (abs_lt.mp oVW).1, (abs_lt.mp oVW).2⟩
theorem vmk :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qi M] [Qp M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        N'.center = N.center → N'.scale = N.scale →
          ∃ f : aZ → ℝ,
            Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
            (∀ p, |f p| < N.epsilon⁻¹ / 32) ∧
            N'.lK = range (fun p : aZ => N.cO (p, f p)) := by
  obtain ⟨baE, bbN, c9O, r7⟩ := jDR.{u}
  have hP : 0 < aJe := cgh
  refine ⟨min baE (1 / (256 * aJe + 1)),
    lt_min bbN (by positivity), (min_le_left _ _).trans c9O, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' hN hN' hcenter jg
  have hcN := N.abQ N.aay
  have hc0 : (N.dD N.center).2 = 0 :=
    (N.bqW hcN).mp N.aay
  obtain ⟨q, hq⟩ : ∃ q : aZ, N'.cO (q, 0) = N'.center := by
    have h := N'.aay
    rw [← N'.bkT] at h
    exact h
  have hzero : (0 : ℝ) ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr N'.epsilon_pos), inv_pos.mpr N'.epsilon_pos⟩
  have nZ : N'.cO (q, 0) ∈ N.carrier := by rw [hq, hcenter]; exact hcN
  have mJ : |(N.dD (N'.cO (q, 0))).2| ≤
      3 * N.epsilon⁻¹ / 4 := by
    rw [hq, hcenter, hc0, abs_zero]
    have hA := inv_pos.mpr N.epsilon_pos
    positivity
  obtain ⟨phi, _, f, hf, adr, _, hrange⟩ := r7 M g D N N'
    (hN.trans (min_le_left _ _)) (hN'.trans (min_le_left _ _)) 0 hzero q nZ mJ
  have hdom (p : aZ) : f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have h := abs_lt.mp (adr p)
    have hA := inv_pos.mpr N.epsilon_pos
    constructor <;> linarith [h.1, h.2]
  have aaW : N'.lK =
      range (fun p : aZ => N.cO (p, f p)) :=
    N'.bkT.symm.trans hrange
  have w7 : N'.lK ⊆ N.carrier := by
    rw [aaW]
    rintro _ ⟨p, rfl⟩
    exact N.btu _ (hdom p)
  have cAc := vqL N N'
    (hN.trans (min_le_right _ _)) hcenter jg w7
  refine ⟨f, hf, ?_, aaW⟩
  intro p
  have hx : N.cO (p, f p) ∈ N'.lK :=
    aaW.symm ▸ mem_range_self p
  have h := (cAc hx).2
  rw [N.b1l _ (hdom p)] at h
  exact abs_lt.mpr h
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Qp M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vsX
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (D : aO g) (hR : ContinuousOn D.aF T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D.aF y ≤ 2 * D.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x)
    {B : ℝ} (hB : 0 < B) (hdiam : aog g (U : Set M) ≤ ENNReal.ofReal B)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∃! E : UniformSpace.Completion U,
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) ∧
      (∀ eta : ℝ, 0 < eta → ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧
        ∀ x : U, a < (A.inverse x).2 → dist (x : UniformSpace.Completion U) E < eta) ∧
      (∀ q : ℕ → U, Tendsto (fun n => (A.inverse (q n)).2) atTop (𝓝 1) →
        Tendsto (fun n => (q n : UniformSpace.Completion U)) atTop (𝓝 E)) ∧
      Continuous (fun x : U => dist (x : UniformSpace.Completion U) E) ∧
      (∀ x : U, 0 < dist (x : UniformSpace.Completion U) E) ∧
      ∀ x y : U,
        |dist (x : UniformSpace.Completion U) E - dist (y : UniformSpace.Completion U) E| ≤
          dist x y ∧
        dist x y ≤ dist (x : UniformSpace.Completion U) E +
          dist (y : UniformSpace.Completion U) E := by
  let := aD6 g U hfinite
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have ju : Continuous (fun x : U => (A.inverse x).2) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuous_snd.comp_continuousOn A.yF.continuousOn).mono hUV)
  have hbelow (x : U) : (A.inverse x).2 < 1 :=
    (A.auh x (hUV x.property)).2.2
  have aV7 : ∀ a : ℝ, a < 1 → ∃ x : U, a < (A.inverse x).2 := by
    intro a ha
    have hcpos : 0 < max a (3 / 4 : ℝ) := lt_max_of_lt_right (by norm_num)
    have hc1 : max a (3 / 4 : ℝ) < 1 := max_lt ha (by norm_num)
    obtain ⟨x, hx⟩ := A.c07 true hcpos hc1
    have eQo := (A.aIl true hcpos hc1).mp hx
    have hxU : x ∈ U := by
      change x ∈ (U : Set M)
      rw [hU]
      exact (A.aIl true (by norm_num) (by norm_num)).mpr
        ⟨eQo.1, lt_trans (by norm_num : (1 / 2 : ℝ) < 3 / 4)
          ((le_max_right _ _).trans_lt eQo.2)⟩
    exact ⟨⟨x, hxU⟩, (le_max_left _ _).trans_lt eQo.2⟩
  obtain ⟨p, _hp⟩ := aV7 0 (by norm_num)
  have cri : ∀ eta : ℝ, 0 < eta → ∃ a : ℝ, a < 1 ∧
      ∀ x y : U, a < (A.inverse x).2 → a < (A.inverse y).2 → dist x y < eta := by
    intro eta jh
    obtain ⟨a, _ha, ha1, lZ⟩ := vsY
      T A U hU hA D hR hratio bjc hB hdiam p eta jh
    refine ⟨a, ha1, ?_⟩
    intro x y hx hy
    have hxy := lZ x y hx hy
    rw [← fg9 g U hfinite x y, edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff jh).mp hxy
  obtain ⟨E, ⟨abY, htail, gye, afe, mo, adp⟩, hunique⟩ :=
    UniformSpace.Completion.vde
      (fun x : U => (A.inverse x).2) ju hbelow aV7 cri
  refine ⟨E, ⟨abY, ?_, gye, afe, mo, adp⟩, ?_⟩
  · intro eta jh
    obtain ⟨a, ha1, lZ⟩ := htail eta jh
    refine ⟨max a (3 / 4 : ℝ), lt_max_of_lt_right (by norm_num),
      max_lt ha1 (by norm_num), ?_⟩
    intro x hx
    exact lZ x ((le_max_left _ _).trans_lt hx)
  · intro F hF
    apply hunique F
    refine ⟨hF.1, ?_, hF.2.2⟩
    intro eta jh
    obtain ⟨a, _ha, ha1, lZ⟩ := hF.2.1 eta jh
    exact ⟨a, ha1, lZ⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def a1L (N : d9 g) (f : aZ → ℝ) (x : M) : ℝ :=
  (N.dD x).2 - f (N.dD x).1
theorem jEv (N : d9 g)
    {f : aZ → ℝ} (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    Qg (a1L N f) N.carrier :=
  (continuous_snd.comp_continuousOn N.afX.continuousOn).sub
    (hf.continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn N.afX.continuousOn))
theorem oW3 (N : d9 g)
    (f : aZ → ℝ) (p : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    a1L N f (N.cO (p, s)) = s - f p := by
  unfold a1L
  rw [N.aib ⟨mem_univ _, hs⟩]
theorem eQb (N : d9 g)
    {f : aZ → ℝ}
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.carrier) :
    a1L N f x = 0 ↔
      x ∈ range (fun p : aZ => N.cO (p, f p)) := by
  constructor
  · intro hz
    have heq : (N.dD x).2 = f (N.dD x).1 :=
      sub_eq_zero.mp hz
    refine ⟨(N.dD x).1, ?_⟩
    change N.cO ((N.dD x).1, f (N.dD x).1) = x
    rw [← heq]
    exact N.aif hx
  · rintro ⟨p, rfl⟩
    rw [oW3 N f p (hdom p), sub_self]
theorem vuP (N : d9 g)
    {f : aZ → ℝ} (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsOpen (N.carrier ∩ a1L N f ⁻¹' Iio 0) ∧
    IsOpen (N.carrier ∩ a1L N f ⁻¹' Ioi 0) ∧
    Disjoint (N.carrier ∩ a1L N f ⁻¹' Iio 0)
      (N.carrier ∩ a1L N f ⁻¹' Ioi 0) ∧
    (N.carrier ∩ a1L N f ⁻¹' Iio 0) ∪
        (N.carrier ∩ a1L N f ⁻¹' Ioi 0) =
      N.carrier \ range (fun p : aZ => N.cO (p, f p)) := by
  have hq := jEv N hf
  refine ⟨hq.isOpen_inter_preimage N.rO isOpen_Iio,
    hq.isOpen_inter_preimage N.rO isOpen_Ioi, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have hn : a1L N f x < 0 := hx.2
    have hp : 0 < a1L N f x := hy.2
    exact (not_lt_of_ge hn.le) hp
  · ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, fun hz => (ne_of_lt hx.2)
          ((eQb N hdom hx.1).mpr hz)⟩
      · exact ⟨hx.1, fun hz => (ne_of_gt hx.2)
          ((eQb N hdom hx.1).mpr hz)⟩
    · rintro ⟨hx, hxS⟩
      have hne : a1L N f x ≠ 0 :=
        fun hz => hxS ((eQb N hdom hx).mp hz)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inl ⟨hx, hneg⟩
      · exact Or.inr ⟨hx, hpos⟩
theorem lrt (N : d9 g)
    (f : aZ → ℝ) {T : Set M} (hT : IsOpen T)
    (p : aZ) (hp : N.cO (p, f p) ∈ T)
    (hdom : f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {kappa : ℝ} (aaS : kappa = 1 ∨ kappa = -1) :
    ∃ y ∈ T, y ∈ N.carrier ∧ kappa * a1L N f y < 0 := by
  let z : ℝ → e8 := fun t => (p, f p - kappa * t)
  let curve : ℝ → M := N.cO ∘ z
  have hz : Qn z :=
    continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
  have hz0 : z 0 ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change p ∈ univ ∧ f p - kappa * 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [mul_zero, sub_zero] using And.intro (mem_univ p) hdom
  have aak : Qv curve 0 :=
    (N.acz.continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz0)).comp hz.continuousAt
  have cq2 : curve 0 ∈ T := by
    simpa only [curve, Function.comp_apply, z, mul_zero, sub_zero] using hp
  have hW : {t : ℝ | z t ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧ curve t ∈ T}
      ∈ 𝓝 (0 : ℝ) :=
    inter_mem (hz.continuousAt.preimage_mem_nhds
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz0))
      (aak.preimage_mem_nhds (hT.mem_nhds cq2))
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hW
  have ht : delta / 2 ∈ Metric.ball (0 : ℝ) delta := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨aa9, hmem⟩ := hball ht
  refine ⟨curve (delta / 2), hmem, N.acj aa9, ?_⟩
  change kappa * a1L N f (N.cO (p, f p - kappa * (delta / 2))) < 0
  rw [oW3 N f p aa9.2]
  dsimp only [z]
  rcases aaS with rfl | rfl <;> nlinarith
theorem oW4 (N : d9 g)
    {f : aZ → ℝ} (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qg γ (Icc a b)) (hγN : MapsTo γ (Icc a b) N.carrier)
    {kappa : ℝ} (aaS : kappa = 1 ∨ kappa = -1)
    (ha : kappa * a1L N f (γ a) < 0)
    (hb : 0 < kappa * a1L N f (γ b)) :
    ∃ t ∈ Ioo a b,
      γ t ∈ range (fun p : aZ => N.cO (p, f p)) := by
  apply gyF
    (continuousOn_const.mul (jEv N hf)) ?_ hab hγ hγN ha hb
  intro x hx
  have hne : kappa ≠ 0 := by rcases aaS with rfl | rfl <;> norm_num
  change kappa * a1L N f x = 0 ↔
    x ∈ range (fun p : aZ => N.cO (p, f p))
  rw [mul_eq_zero, or_iff_right hne]
  exact eQb N hdom hx
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
theorem jEY (j5 : aaM.{u} n)
    (m : zH G T τ₁ τ₂ x y) (hmin : ajV m)
    (q : zH G T τ₁ τ₂ x y)
    (p : zH G T τ₁ c x (q.curve c)) (hc : c < τ₂) :
    ag5 G m ≤ ag5 G p +
      ∫ s in c..τ₂, a0I G q s := by
  obtain ⟨D⟩ := vGu q p hc
  let A := fun d => (∫ s in τ₁..(c - 2 * d), a0I G p s) +
    (∫ s in (c - 2 * d)..(c - d),
      aD5 G
        (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))
        (aEb G
          (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))) s) +
    ∫ s in (c - d)..τ₂, a0I G q s
  have hp := oXZ p.ad4 p.a7U
    (by norm_num : (0 : ℝ) < 2)
  have hq := (vEx q.a7U ⟨p.ad4, hc⟩
    (1 : ℝ)).mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlim : Tendsto A (𝓝[>] 0)
      (𝓝 (ag5 G p + ∫ s in c..τ₂, a0I G q s)) := by
    simpa only [A, one_mul, add_zero, ag5, a0I] using
      (hp.add (D.vGv j5)).add hq
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [Ioo_mem_nhdsGT (by linarith [D.radius_pos] : 0 < D.radius / 2)] with d hd
  have cQ : 2 * d < D.radius := by linarith [hd.2]
  exact (hmin (lwP j5 q p D d hd.1 cQ)).trans_eq
    (vGw j5 q p D d hd.1 cQ)
theorem jER (j5 : aaM.{u} n)
    (q : zH G T τ₁ τ₂ x y) (hmin : ajV q)
    (hc : c ∈ Ioo τ₁ τ₂) :
    ajV (cmv q c hc.1 hc.2.le) := by
  intro p
  have hle := jEY j5 q hmin q p hc.2
  have hsplit : ag5 G (cmv q c hc.1 hc.2.le) +
      (∫ s in c..τ₂, a0I G q s) = ag5 G q :=
    intervalIntegral.integral_add_adjacent_intervals
      (cmv q c hc.1 hc.2.le).a7U
      (lwt q c hc.1.le hc.2).a7U
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
theorem jGs
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E) :
    Qj (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => p.curve (s ^ 2))
      (nU τ₁ τ₂) := by
  let A := Real.sqrt τ₁
  let B := Real.sqrt τ₂
  let C := Icc A B
  let γ := fun s => p.curve (s ^ 2)
  have hAB : A < B := Real.sqrt_lt_sqrt p.akW p.ad4
  have hγ : Qg γ C := cug p
  intro s hs
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, _⟩ := cbj G (γ s)
  have iJ : γ ⁻¹' U ∈ 𝓝[C] s :=
    (hγ s hs).preimage_mem_nhdsWithin (hU.mem_nhds hsU)
  obtain ⟨N, hN, eQS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp iJ
  obtain ⟨l, r, ⟨hls, hsr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  let l' := (l + s) / 2
  let r' := (s + r) / 2
  let c := max A l'
  let d := min B r'
  have hll : l < l' := by dsimp only [l']; linarith
  have cRU : l' < s := by dsimp only [l']; linarith
  have hsr' : s < r' := by dsimp only [r']; linarith
  have hrr : r' < r := by dsimp only [r']; linarith
  have hcd : c < d := max_lt
    (lt_min hAB (hs.1.trans_lt hsr'))
    (lt_min (cRU.trans_le hs.2) (cRU.trans hsr'))
  have hsub : Icc c d ⊆ C := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsrc : ∀ t ∈ Icc c d, γ t ∈ U := by
    intro t ht
    exact eQS ⟨hlr ⟨hll.trans_le ((le_max_right _ _).trans ht.1),
      (ht.2.trans (min_le_right _ _)).trans_lt hrr⟩, hsub ht⟩
  have hlocal := vIR p b lift v8 j5 E atM
    hU hlift hright hcd (le_max_left _ _) (min_le_left _ _) hsrc
  have lxK : s ∈ Icc c d := ⟨max_le hs.1 cRU.le, le_min hs.2 hsr'.le⟩
  have vI7 : Icc c d ∈ 𝓝[C] s := by
    apply mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds cRU hsr')))
    intro t ht
    exact ⟨max_le ht.1.1 ht.2.1.le, le_min ht.1.2 ht.2.2.le⟩
  exact (hlocal s lxK).mono_of_mem_nhdsWithin vI7
theorem o1Q
    (hγ : Qj (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => p.curve (s ^ 2))
      (nU τ₁ τ₂)) {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (fun r => p.curve (r ^ 2))
        (nU τ₁ τ₂) s (1 : ℝ) =
      -(2 * s) • G.e9.ajt (p.curve (s ^ 2)) +
        (bcs G (fun r => p.curve (r ^ 2))
          (nU τ₁ τ₂) s).val := by
  let γ := fun r => p.curve (r ^ 2)
  let C := nU τ₁ τ₂
  have htime : Ql (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have ht := (htime.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp_hasMFDerivWithinAt s
    ((hγ s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hd := ht.hasFDerivWithinAt.hasDerivWithinAt
  have hc : Qx (fun r => G.e9.rW (γ r)) (-(2 * s)) C s := by
    have am5 : Qq (fun r : ℝ => T - r ^ 2) (-(2 * s)) s := by
      convert! (hasDerivAt_const s T).sub (hasDerivAt_pow 2 s) using 1
      simp
    exact am5.hasDerivWithinAt.congr_of_mem
      (fun r hr => p.ay6 _ (c1y p hr)) hs
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs
  have lB := (hd.derivWithin hC).symm.trans (hc.derivWithin hC)
  let v := mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ C s (1 : ℝ)
  change v = -(2 * s) • G.e9.ajt (γ s) +
    (G.e9.aou (γ s) v).val
  rw [G.e9.cRj]
  change v = -(2 * s) • G.e9.ajt (γ s) +
    (v - (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s) v) •
      G.e9.ajt (γ s))
  rw [show (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s) v) =
    -(2 * s) from lB, neg_smul, sub_neg_eq_add]
  abel
noncomputable def d81
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E) : agU G p where
  curve s := p.curve (s ^ 2)
  domain := nU τ₁ τ₂
  adn := Subset.rfl
  smooth := jGs p v8 j5 E atM
  agrees _ _ := rfl
  ay6 s hs := p.ay6 _ (c1y p hs)
  zP := bcs G (fun s => p.curve (s ^ 2))
    (nU τ₁ τ₂)
  doh s hs := by
    change bcs G (fun r => p.curve (r ^ 2))
      (nU τ₁ τ₂) s = (2 * s) • p.zP (s ^ 2)
    unfold bcs
    rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := gI n)
      (show nU τ₁ τ₂ ∈ 𝓝 s from Icc_mem_nhds hs.1 hs.2)]
    exact fQJ p hs
  a5B s hs := o1Q p
    (jGs p v8 j5 E atM) hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} (p : zH G T 0 τ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
theorem vJL
    (j5 : aaM.{u} n) {U K : Set G.Point}
    (hlift : Qj (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (lB : ∀ q ∈ U, (lift q).1.val = G.e9.rW q)
    (hKU : K ⊆ U) (hK : IsClosed K) (hxK : x ∈ interior K)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε)
    (atg : ∀ q ∈ K, ∀ v : Qa ℝ (Fin n),
      κ * ‖v‖ ^ 2 ≤ ((G.jN.metric b).metric (lift q).1.val).inner (lift q).2 v v)
    (hball : MapsTo (G.jN.cylinder b).tol9
      (Metric.ball (lift x) ε) (interior K))
    (hτ : τ < ε)
    (zQ : Real.sqrt τ * (∫ s in 0..Real.sqrt τ, aFz p s) < κ * ε ^ 2) :
    MapsTo (fun s => p.curve (s ^ 2)) (Icc 0 (Real.sqrt τ)) (interior K) := by
  by_contra abP
  change ¬ ∀ s ∈ Icc 0 (Real.sqrt τ), p.curve (s ^ 2) ∈ interior K at abP
  push Not at abP
  have hcont : Qg (fun s => p.curve (s ^ 2)) (Icc 0 (Real.sqrt τ)) := by
    simpa only [nU, Real.sqrt_zero] using cug p
  have hstart : p.curve (0 ^ 2) ∈ interior K := by
    simpa only [zero_pow (by decide : 2 ≠ 0), p.aTy] using hxK
  obtain ⟨c, hc, vJM, _, hprefix⟩ :=
    jwG hcont isOpen_interior hstart abP
  have hsrc : ∀ s ∈ Icc 0 c, p.curve (s ^ 2) ∈ K :=
    fun s hs => closure_minimal interior_subset hK (hprefix hs)
  have hcK := hsrc c ⟨hc.1.le, le_rfl⟩
  have hxU := hKU (interior_subset hxK)
  have hcU := hKU hcK
  have u7 : c ^ 2 ∈ Icc 0 τ := c1y p (by
    simpa only [nU, Real.sqrt_zero] using ⟨hc.1.le, hc.2⟩)
  have htime : dist (lift (p.curve (c ^ 2))).1 (lift x).1 < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, lB _ hcU, lB _ hxU,
      p.ay6 _ u7, p.a0H, sub_zero]
    have heq : T - c ^ 2 - T = -(c ^ 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (sq_nonneg c)]
    exact u7.2.trans_lt hτ
  have hdist : ε ≤ dist (lift (p.curve (c ^ 2))) (lift x) := by
    by_contra h
    have hm := hball (show lift (p.curve (c ^ 2)) ∈ Metric.ball (lift x) ε from
      lt_of_not_ge h)
    exact vJM (by simpa only [hright _ hcU] using hm)
  have oD : ε ≤ ‖(lift (p.curve (c ^ 2))).2.val - (lift x).2.val‖ := by
    rw [Prod.dist_eq] at hdist
    have hh := (le_max_iff.mp hdist).resolve_left (not_le_of_gt htime)
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh
  have jG := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr oD) hκ
  have aWY := vJI p b lift j5 hlift hright
    hKU hκ atg hc.1 (by simp) hc.2 hsrc
  have lqu : κ * ‖(lift (p.curve (c ^ 2))).2.val - (lift x).2.val‖ ^ 2 ≤
      Real.sqrt τ * (∫ s in 0..Real.sqrt τ, aFz p s) := by
    simpa only [Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0), p.aTy, sub_zero]
      using aWY
  exact (not_lt_of_ge (jG.trans lqu)) zQ
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle NNReal Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
private noncomputable local instance cIM :
    Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qh
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qo ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qh (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vJn
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (p q : zH G T τ₁ τ₂ x y)
    (F : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p F)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b) (x₀ : G.jN.wA b)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ z ∈ U, (G.jN.cylinder b).tol9 (lift z) = z)
    {D : Set ℝ} (hD : UniqueDiffOn ℝ D) (hsub : nU τ₁ τ₂ ⊆ D)
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ D)
    (lB : ∀ s ∈ D, (θ s).val = T - s ^ 2)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hSU : S ⊆ G.jN.wA b) {m M : ℝ} (hm : 0 < m) (K : ℝ≥0)
    (hp : ∀ s ∈ nU τ₁ τ₂,
      p.curve (s ^ 2) ∈ U ∧ (lift (p.curve (s ^ 2))).2.val ∈ S)
    (hq : ∀ s ∈ nU τ₁ τ₂,
      q.curve (s ^ 2) ∈ U ∧ (lift (q.curve (s ^ 2))).2.val ∈ S)
    (oM : ∀ s ∈ nU τ₁ τ₂,
      ‖derivWithin (fun r => (lift (p.curve (r ^ 2))).2.val)
        (nU τ₁ τ₂) s‖ ≤ M) :
    let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgL b θ x₀
    (∀ z ∈ D ×ˢ S, ∀ v : EuclideanSpace ℝ (Fin n), m * ‖v‖ ^ 2 ≤ B z v v) →
    (∀ s ∈ D, LipschitzOnWith K (fun z => B (s, z)) S ∧
      LipschitzOnWith K (fun z => M08.auF D (G.jN.wA b) B (s, z)) S ∧
      LipschitzOnWith K (fun z => M08.auF D (G.jN.wA b) V (s, z)) S) →
    0 < m / 4 - ((K : ℝ) * M ^ 2 / 2 + K + ((K : ℝ) * M) ^ 2 / m) *
      (Real.sqrt τ₂ - Real.sqrt τ₁) ^ 2 →
    ag5 G p ≤ ag5 G q ∧
      (ag5 G q ≤ ag5 G p → EqOn q.curve p.curve (Icc τ₁ τ₂)) := by
  dsimp only
  intro hpos zO tO
  let C := nU τ₁ τ₂
  let u := fun s => (lift (p.curve (s ^ 2))).2.val
  let z := fun s => (lift (q.curve (s ^ 2))).2.val
  let v := derivWithin u C
  let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgL b θ x₀
  let DB := M08.auF D (G.jN.wA b) B
  let DV := M08.auF D (G.jN.wA b) V
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hu := o1G p b lift v8 j5 F atM hU hlift hright
    hab le_rfl le_rfl (fun s hs => (hp s hs).1)
  have hv : ContinuousOn v C := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hvd (s : ℝ) (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) : v s = deriv u s :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨hz, hzd, eQ5⟩ := lxE q b lift j5 hlift hright
    hab le_rfl le_rfl (fun s hs => (hq s hs).1)
  have hB : ContDiffOn ℝ ∞ B (D ×ˢ (G.jN.wA b : Set _)) :=
    gAE (G.jN.wA b) (G.jN.metric b).metric
      (G.jN.metric b).smooth T x₀ (fun s hs => by
        rw [← lB s hs]
        exact (θ s).property)
  have hV : ContDiffOn ℝ ∞ V (D ×ˢ (G.jN.wA b : Set _)) :=
    ijQ b θ x₀ j5 hθ
  have cQ : C ×ˢ S ⊆ D ×ˢ (G.jN.wA b : Set _) := prod_mono hsub hSU
  have boN := vJo p b lift x₀ v8 j5 F
    atM hU hlift hright (fun s hs => (hp s hs).1) hsub θ hθ lB v hvd
  have hpa := o1T p b lift x₀ j5 θ hlift hright
    (fun s hs => (hp s hs).1) (fun s hs => lB s (hsub hs))
  have hqa := o1T q b lift x₀ j5 θ hlift hright
    (fun s hs => (hq s hs).1) (fun s hs => lB s (hsub hs))
  have hpa' : (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      B (s, u s) (v s) (v s) / 2 + V (s, u s)) = ag5 G p := by
    rw [← hpa.2]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    dsimp only
    rw [hvd s hs]
  have hstart : z (Real.sqrt τ₁) = u (Real.sqrt τ₁) := by
    dsimp only [z, u]
    rw [Real.sq_sqrt p.akW, q.aTy, p.aTy]
  have j6 : z (Real.sqrt τ₂) = u (Real.sqrt τ₂) := by
    dsimp only [z, u]
    rw [Real.sq_sqrt (p.akW.trans p.ad4.le), q.aQy, p.aQy]
  have hcomp := vDM hab.le hm hS K B V DB DV
    (hB.continuousOn.mono cQ) (hV.continuousOn.mono cQ)
    ((M08.btF hD (G.jN.wA b).isOpen B hB).continuousOn.mono
      cQ)
    ((M08.btF hD (G.jN.wA b).isOpen V hV).continuousOn.mono
      cQ)
    (fun s hs y hy => (M08.bdT (G.jN.wA b).isOpen
      B hB (hsub hs) (hSU hy)).hasFDerivWithinAt)
    (fun s hs y hy => (M08.bdT (G.jN.wA b).isOpen
      V hV (hsub hs) (hSU hy)).hasFDerivWithinAt)
    (fun s hs => (zO s (hsub hs)).1)
    (fun s hs => (zO s (hsub hs)).2.1)
    (fun s hs => (zO s (hsub hs)).2.2)
    (fun z hz v w => by
      rcases z with ⟨s, y⟩
      dsimp only [B]
      rw [show y = (⟨y, hSU hz.2⟩ : G.jN.wA b).val from rfl,
        fQK, fQK]
      exact ((G.jN.metric b).metric (T - s ^ 2)).symm _ v w)
    (fun z hz => hpos z ⟨hsub hz.1, hz.2⟩) u v hu.continuousOn hv
    (fun s hs => (hp s hs).2) oM
    (fun s hs => by
      rw [hvd s hs]
      exact (((hu s (Ioo_subset_Icc_self hs)).contDiffAt
        (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)).hasDerivAt)
    boN tO z (deriv z) hz (fun s hs => (hq s hs).2) hzd eQ5 hstart j6 hqa.1
  rw [hpa', hqa.2] at hcomp
  refine ⟨hcomp.1, ?_⟩
  intro afT t ht
  have hs : Real.sqrt t ∈ C := ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩
  have heq := hcomp.2 afT hs
  have hsp : (lift (q.curve t)).2 = (lift (p.curve t)).2 := by
    apply Subtype.ext
    simpa only [z, u, Real.sq_sqrt (p.akW.trans ht.1)] using heq
  have hqt : q.curve t ∈ U := by
    simpa only [Real.sq_sqrt (p.akW.trans ht.1)] using (hq (Real.sqrt t) hs).1
  have hpt : p.curve t ∈ U := by
    simpa only [Real.sq_sqrt (p.akW.trans ht.1)] using (hp (Real.sqrt t) hs).1
  have htime : (lift (q.curve t)).1 = (lift (p.curve t)).1 := Subtype.ext
    ((c1u q b lift hright ht hqt).trans
      (c1u p b lift hright ht hpt).symm)
  exact (hright _ hqt).symm.trans
    ((congrArg (G.jN.cylinder b).tol9 (Prod.ext htime hsp)).trans (hright _ hpt))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem vAq (jo : kD.{u})
    (j5 : aaM.{u} n)
    (P : Fin n → ∀ s, G.Horizontal (R.curve s))
    (hP : ∀ i, bFV R (Real.sqrt a) (Real.sqrt b) (P i))
    (EP : ∀ i, ahK G R.curve (nU a b) (P i))
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b))
    (horth : ∀ i j, G.e9.q8.inner (R.curve s) (P i s) (P j s) =
      if i = j then 1 else 0)
    (hscalar : let q := aOx G.slices (R.curve s)
      let D := G.wC.at1 (G.e9.rW (R.curve s))
      aQB G (afA G.wC) (R.curve s) =
        -D.laplacian D.aF q - 2 * D.z6 q) :
    (∑ i, aIn R (bmN (EP i))
      (bmN (EP i)) s) =
      ((n : ℝ) - derivWithin (d87 R) (nU a b) s -
        2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * ct5 G p
          (fun t => aQB G (afA G.wC)
            (p.curve t)) (s ^ 2)) / (Real.sqrt b - Real.sqrt a) ^ 2 := by
  let q := aOx G.slices (R.curve s)
  let D := G.wC.at1 (G.e9.rW (R.curve s))
  have hcancel : 4 * s ^ 2 * D.z6 q +
      2 * s ^ 2 * D.laplacian D.aF q =
        -(2 * s ^ 2) *
          aQB G (afA G.wC) (R.curve s) := by
    rw [hscalar]
    ring
  rw [vAr R jo P hP EP (Ioo_subset_Icc_self hs) horth, hcancel]
  congr 1
  linear_combination vAs j5 R hs
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
open Poincare.Geometry.bY.ad8
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qk M] [Qy M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wpw
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ t ≤ 0, ∀ x,
      0 ≤ (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x := by
  intro t ht x
  obtain ⟨dR, hdR, hineq⟩ :=
    F.lHw hC hcomplete yZ hK hbound t ht x 0
  have hid : dR = (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x :=
    (hdR.derivWithin (uniqueDiffOn_Iic 0 t ht)).symm.trans
      ((hC.ay4 n M (Iic 0) F t ht x).derivWithin (uniqueDiffOn_Iic 0 t ht))
  rw [← hid]
  have hzero : (F.connection t).e4 x 0 0 = 0 := by
    rw [(F.connection t).emT x 0 0]
    simp
  simpa only [hzero, map_zero, mul_zero, add_zero] using hineq
theorem ioP
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ x : M, MonotoneOn (fun t => (F.connection t).aF x) (Iic 0) := by
  intro x
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
    (evs hC (Iic 0) F x)
    (f' := fun t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x)
  · intro t ht
    exact (hC.ay4 n M (Iic 0) F t (interior_subset ht) x).mono interior_subset
  · intro t ht
    exact wpw hC F hcomplete yZ hK hbound
      t (show t ∈ Iic (0 : ℝ) from interior_subset ht) x
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qk M] [Qy M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [SecondCountableTopology M] [Qy M] in
private theorem wpv
    (g : RiemannianMetric n M) (p x : M) {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → M, γ a = p ∧ γ b = x ∧
      Ql (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hfinite : Manifold.riemannianEDist (𝓡 n) p x < ⊤ :=
    lt_top_iff_ne_top.mpr (g.edist_ne_top p x)
  obtain ⟨γ, hγa, hγb, hγ, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfinite hab
  exact ⟨γ, hγa, hγb, hγ⟩
theorem jL2
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p) :
    ∀ t ≤ 0, ∀ x : M, 0 < (F.connection t).aF x := by
  intro t ht x
  obtain ⟨p, hp⟩ := F.lyu
    hC hcomplete yZ hK hbound aBm (t - 1) (by linarith)
  obtain ⟨γ, hγa, hγb, hγ⟩ :=
    wpv (F.metric t) p x (a := t - 1) (b := t) (by linarith)
  have hi := Poincare.Geometry.bY.ad8.lGT
    hC F yZ (F.lHw hC hcomplete yZ hK hbound)
    (by linarith : t - 1 < t) ht γ hγ.contMDiffOn hγa hγb
  exact (mul_pos hp (Real.exp_pos _)).trans_le hi
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.air.alU
private theorem wrj
    {F : ℝ → ℝ} {a c : ℝ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, Qu ℝ F t)
    (kJ : Qq (deriv F) a 0)
    (afR : ∀ t ∈ Icc (0 : ℝ) 1,
      F t = (1 - t) * F 0 + t * F 1 - t * (1 - t) * c / 2) : a = c := by
  let b := F 1 - F 0 - c / 2
  let P : ℝ → ℝ := fun t => F 0 + t * b + t ^ 2 * c / 2
  have hvalue : EqOn F P (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [afR t ht]
    dsimp [P, b]
    ring
  have hP (t : ℝ) : Qq P (b + t * c) t := by
    convert! (((hasDerivAt_const t (F 0)).add ((hasDerivAt_id t).mul_const b)).add
      (((hasDerivAt_id t).pow 2).mul_const c |>.div_const 2)) using 1
    dsimp [P]
    ring
  have hderiv : EqOn (deriv F) (fun t => b + t * c) (Icc (0 : ℝ) 1) := by
    intro t ht
    have ars := (hP t).hasDerivWithinAt.congr hvalue (hvalue ht)
    exact ((hF t ht).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
        (ars.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
  have ibQ : Qq (fun t : ℝ => b + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add b
  exact (uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv (Icc (0 : ℝ) 1)
    kJ.hasDerivWithinAt
    (ibQ.hasDerivWithinAt.congr hderiv (hderiv (by simp)))
end Poincare.air.alU
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wrk
    (D : aO g) {f : M → ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) :
    Qq (deriv (f ∘ γ))
      (D.k8 f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t := by
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  let c := extChartAt (𝓡 n) p
  let F := f ∘ c.symm
  have hF (x : Qa ℝ (Fin n)) (hx : x ∈ c.target) :
      ContDiffAt ℝ ∞ F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf (c.symm x)).comp x
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hx).contMDiffAt
        (extChartAt_target_mem_nhds' hx))
  have fO : ∀ᶠ u in 𝓝 t,
      Qq (f ∘ γ) (fderiv ℝ F (q u) (w u)) u := by
    filter_upwards [hlocal, hlocal.eventually_nhds] with u hu hue
    have hd := ((hF (q u) hu.2.1).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt u hu.2.2.1
    apply hd.congr_of_eventuallyEq
    filter_upwards [hue] with v hv
    exact congrArg f hv.1
  have hqt := hlocal.self_of_nhds
  have kJ := (((hF (q t) hqt.2.1).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hqt.2.2.1
  have aaL := kJ.clm_apply hqt.2.2.2
  have hH := D.gmn p hqt.2.1 (hf _) (w t) (w t)
  have hL5 : Qq (deriv (f ∘ γ))
      (D.k8 f (c.symm (q t))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (w t))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (w t))) t := by
    rw [hH]
    have hd : Qq (fun u => fderiv ℝ F (q u) (w u))
        (fderiv ℝ (fderiv ℝ F) (q t) (w t) (w t) -
          fderiv ℝ F (q t)
            (abq.aaZ
              (g.c7 c.symm) (q t) (w t) (w t))) t := by
      simpa +instances only [Function.comp_def, map_neg, ← sub_eq_add_neg,
        abq.cem] using aaL
    exact hd.congr_of_eventuallyEq (fO.mono fun _ hu => hu.deriv)
  have aak : γ =ᶠ[𝓝 t] fun u => c.symm (q u) := hlocal.mono fun _ hu => hu.1
  have hc := ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hqt.2.1).contMDiffAt
    (extChartAt_target_mem_nhds' hqt.2.1)).mdifferentiableAt (by simp)
  have hv := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp t hc hqt.2.2.1.differentiableAt.mdifferentiableAt)
  rw [mfderiv_eq_fderiv] at hv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u => c.symm (q u)) t 1 =
    mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (deriv q t) at hv
  rw [hqt.2.2.1.deriv] at hv
  rw [aak.mfderiv_eq, aak.self_of_nhds, hv]
  exact hL5
private theorem wrl
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → M} (hγ : g.og γ (Ioo (-1 : ℝ) 2))
    {p : M} (hp : γ 0 = p) {v : Qa ℝ (Fin n)}
    (hv : Qq (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    (afR : ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ^ 2 / 2) :
    D.k8 f p v v = g.inner p v v := by
  subst p
  have hγd := (hγ.contMDiffAt (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 by norm_num)).mdifferentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have lC := mdifferentiableAt_extChartAt (I := 𝓡 n) (mem_chart_source _ (γ 0))
  have heq := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 lC hγd)
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun t => extChartAt (𝓡 n) (γ 0) (γ t)) 0 = _ at heq
  rw [hv.deriv, mfderiv_extChartAt_self] at heq
  change v = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 at heq
  have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qu ℝ (f ∘ γ) t := by
    have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfs : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f (γ t) := (hf _).of_le (by simp)
    exact (contMDiffAt_iff_contDiffAt.mp (hfs.comp t (hγ.contMDiffAt ht'))).differentiableAt
      (by norm_num)
  have h := Poincare.air.alU.wrj
    hdiff (D.wrk hf hγ (by norm_num)) afR
  rw [← heq] at h
  have hnonneg : 0 ≤ g.inner (γ 0) v v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (g.pos (γ 0) v hv0).le
  simpa only [RiemannianMetric.cV, Real.sq_sqrt hnonneg] using h
theorem pjh
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (afR : ∀ (γ : ℝ → M) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ^ 2 / 2)
    (x : M) (u v : Qc (𝓡 n) x) :
    D.k8 f x u v = g.inner x u v := by
  have hdiag (w : Qc (𝓡 n) x) : D.k8 f x w w = g.inner x w w := by
    obtain ⟨δ, hδ, _, γ, hγ, hp, hw⟩ := g.enw x w
    let a : ℝ := δ / 2
    have ha : 0 < a := by dsimp [a]; positivity
    let η : ℝ → M := fun t => γ (a * t)
    have hη : g.og η (Ioo (-1 : ℝ) 2) := by
      intro t ht
      apply hγ.comp_mul a t
      change -δ < a * t ∧ a * t < δ
      dsimp [a]
      constructor <;> nlinarith [ht.1, ht.2]
    have hη0 : η 0 = x := by simpa only [η, mul_zero] using hp
    have hηw : Qq (fun t => extChartAt (𝓡 n) x (η t)) (a • w) 0 := by
      have hw' : Qq (fun t => extChartAt (𝓡 n) x (γ t)) w (a * 0) := by
        simpa only [mul_zero] using hw
      simpa only [η, Function.comp_def, id_eq, mul_one] using!
        hw'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
    have h := D.wrl hf hη hη0 hηw
      (afR η 1 (by norm_num) (by convert! hη using 1; norm_num))
    rw [D.aHf (hf x)] at h ⊢
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ ha.ne' (mul_left_cancel₀ ha.ne' h)
  have hsum := hdiag (u + v)
  have hu := hdiag u
  have hv := hdiag v
  have hs := D.dL0 hf x u v
  have hgs := g.symm x u v
  simp only [D.aHf (hf x), map_add,
    add_apply] at hsum hu hv hs ⊢
  linarith
theorem oPL
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (afR : ∀ (γ : ℝ → M) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ^ 2 / 2) :
    Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.gradient f)) ∧
      ∀ x, ∀ v : Qc (𝓡 n) x, D.connection (D.gradient f) x v = v := by
  refine ⟨D.bp1 hf, ?_⟩
  intro x v
  apply (g.akx x).injective
  ext w
  rw [← D.aHf (hf x)]
  exact D.pjh hf afR x v w
end PoincareMT.aO
namespace PoincareMT.bY
universe u
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter Manifold VectorField
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
theorem wqN
    {n : ℕ} {M : Type} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (V : (x : M) → Qc (𝓡 n) x)
    (bhe : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    {c : ℝ} (hc : c ≠ 0)
    (hV : ∀ x, ∀ v : Qc (𝓡 n) x,
      (F.connection 0).connection V x v = c • v) :
    ∀ x, (F.connection 0).iQ x = 0 := by
  let : Qd (Qa ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qe (𝓡 n) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 n) M
  let e := Poincare.Manifold.bdh (𝓡 n) M
  let H : bY n (ULift.{u} M) (Iic 0) := F.ulift
  have hinv (x : ULift.{u} M) : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible :=
    ⟨e.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  let W := mpullback (𝓡 n) (𝓡 n) e V
  have hW : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) :=
    bhe.mpullback_vectorField e.contMDiff hinv (by simp)
  have aum (x : ULift.{u} M) (v : Qc (𝓡 n) x) :
      (H.connection 0).connection W x v = c • v := by
    rw [(H.connection 0).bZP
      (F.connection 0) (e.contMDiff x) (Eventually.of_forall hinv)
      (Eventually.of_forall (fun _ _ _ => rfl))
      (bhe.mdifferentiable (by simp) (e x)) v, hV]
    rw [map_smul, (hinv x).inverse_apply_self]
  have hzero := H.wrw
    hC (fun t ht x => (F.cAl t x).mpr
      (yZ t ht x.down)) W hW hc aum
  intro x
  simpa only [H, F.b0V] using hzero (ULift.up.{u} x)
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY
variable {m : ℕ} {M : Type u} [Qb M]
  [T3Space M] [SecondCountableTopology M] [Qk M]
  [Qi M] [Qp M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem plB
    (hC : ai0.{u}) (hm : 0 < m)
    (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (p : M) (z9 : 0 < (F.metric 0).aEt p) :
    ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (((F.metric 0).aEt p / 2 ^ (m + 1)) *
        r ^ (m + 1)) ≤ (F.metric t).e6 ((F.metric t).ball x r) := by
  intro t ht x r hr
  apply (F.metric t).jLV
    (F.connection t) (by omega) (hcomplete t ht)
    (fun y v => ((F.connection t).aH9
      (hC.acO (m + 1) M (F.metric t) (F.connection t))
        y (yZ t ht y) v).1)
    p x ((F.metric t).edist_ne_top p x) z9.le hr
  exact F.plF hC hm
    hcomplete yZ hK hbound p ht (by simp) ht
theorem wnq
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (p : M) (z9 : 0 < (F.metric 0).aEt p) :
    let κ := (F.metric 0).aEt p / 2 ^ (m + 1)
    0 < κ ∧ ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤
        (F.metric t).e6 ((F.metric t).ball x r) := by
  refine ⟨div_pos z9 (by positivity), ?_⟩
  intro t ht x r hr _
  exact F.plB
    hC hm hcomplete yZ hK hbound p z9 t ht x r hr
end PoincareMT.bY
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
theorem wx9
    {n : ℕ} {M : Type u} [Qb M]
    [Qi M] [Qp M] [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p y : M) (hy : g.edist p y ≠ ⊤)
    (z9 : 0 < g.aEt p)
    (Q : ℝ) (hQ : 0 < Q) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((g.aEt p / 2 ^ n) * r ^ n) ≤
      (ac3 g Q hQ).e6 ((ac3 g Q hQ).ball y r) := by
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hbase := g.jLV D hn hc m5
    p y hy z9.le (div_pos hr yT) le_rfl
  rw [cJj, djz,
    Measure.smul_apply, smul_eq_mul]
  have jg := mul_le_mul_right hbase (ENNReal.ofReal (Real.sqrt Q) ^ n)
  apply le_trans _ jg
  rw [← ENNReal.ofReal_pow yT.le,
    ← ENNReal.ofReal_mul (pow_nonneg yT.le n)]
  apply le_of_eq
  congr 1
  rw [div_pow]
  field_simp
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qw M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qw M] in
theorem wnK
    (hC : kD.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁)) (p : M) {a b : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ Ioo T₀ T₁)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (kq : ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).aaO x)
    (sO : ∀ t ∈ Icc a b, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ connectedComponent p,
        aO.bEA (F.connection t) K x)
    (hright : ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
      ∀ t ∈ Icc c d, ∀ x ∈ connectedComponent p,
        (F.connection t).iQ x ≤ K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).iQ x ≤ K := by
  apply wmZ
    hC F (connectedComponent p) hab hJ kq sO hright
  intro c hc hbounded x hx t ht
  obtain ⟨K, hb⟩ := hbounded
  let G := F.baq p
  let x' : Poincare.atD (Qa ℝ (Fin n)) p := ⟨x, hx⟩
  have hpos := wmH hC G hc.1
    ((Icc_subset_Icc_right hc.2).trans hJ)
    (fun s hs => F.ffz p s
      (hcomplete s ⟨hs.1, hs.2.trans hc.2⟩))
    (fun s hs y => by
      rw [F.ffA]
      exact hb s hs y y.property)
    (fun s hs y => (F.er4 p s y).mpr
      (kq s ⟨hs.1, hs.2.trans hc.2⟩ y y.property)) t ht x'
  have htJ := hJ ⟨ht.1.le, ht.2.le.trans hc.2⟩
  have hD := hC.ay4 n _ (Ioo T₀ T₁) G t htJ x'
  simp only [G, F.c0u] at hD
  have heq := (hD.hasDerivAt (isOpen_Ioo.mem_nhds htJ)).unique
    ((hC.ay4 n M (Ioo T₀ T₁) F t htJ x).hasDerivAt
      (isOpen_Ioo.mem_nhds htJ))
  simp only [G, F.c0u] at hpos
  rw [heq] at hpos
  exact hpos
omit [Qw M] in
theorem wnC
    (hC : kD.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁))
    (hcomplete : ∀ t ∈ Ioo T₀ T₁, mC (F.metric t))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x,
      (F.connection t).aaO x)
    (sO : ∀ t ∈ Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x, aO.bEA (F.connection t) K x)
    (hright : ∀ p : M, ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
      ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
        ∀ t ∈ Icc c d, ∀ x ∈ connectedComponent p,
          (F.connection t).iQ x ≤ K) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qc (𝓡 n) x,
      ∃ dR : ℝ,
        Qx (fun s => (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  apply wnL hC F hcomplete kq
  intro p a b hab hJ
  obtain ⟨K, _, hb⟩ :=
    wnK
      hC F p hab hJ (fun t ht => hcomplete t (hJ ht))
      (fun t ht x _ => kq t (hJ ht) x)
      (fun t ht => by
        obtain ⟨K, hK, hb⟩ := sO t (hJ ht)
        exact ⟨K, hK, fun x _ => hb x⟩) (hright p a b hab hJ)
  exact ⟨K, hb⟩
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
private theorem wph
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (M : Type u) [Qb M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M]
        (J : Set ℝ) (F : bY (m + 1) M J),
        Icc (-2 : ℝ) 0 ⊆ interior J →
        (∀ t ∈ Icc (-2 : ℝ) 0, mC (F.metric t)) →
        (∀ t ∈ Icc (-2 : ℝ) 0, ∀ y : M,
          (F.connection t).aaO y) →
        ∀ p : M,
        (∀ t ∈ Icc (-2 : ℝ) 0,
          ∀ y ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
            (F.connection t).aF y ≤ 4) →
        ∀ j, ∀ t ∈ Icc (-1 : ℝ) 0, ∀ y : M,
          (F.metric 0).edist p y ≤ ENNReal.ofReal (16 * (((m + 1 : ℕ) : ℝ) + 8)) →
          (F.connection t).aah j y ≤ K j := by
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  choose K hK hbound using fun j => piv hC hm j
    (S := 4) (A := 8 * n ^ 2) (r := 64 * (n + 8)) (scale := 1)
    (by norm_num) (by positivity) (by positivity) (by norm_num)
  refine ⟨K, fun j => (hK j).le, ?_⟩
  intro M _ _ _ _ _ J F hJ hcomplete yZ p hscalar j t ht y hy
  have htime : (0 : ℝ) - (-2) ≤ (8 * n ^ 2) / (n ^ 2 * 4) := by
    apply (le_div_iff₀ (by positivity)).mpr
    ring_nf
    rfl
  have o8 : 64 * (n + 8) / 4 + (4 * n * 1 + 8 * 4 / 1) * (0 - (-2)) <
      64 * (n + 8) / 2 := by linarith
  have hy' : (F.metric 0).edist p y ≤ ENNReal.ofReal (64 * (n + 8) / 4) := by
    convert hy using 1
    congr 1
    dsimp [n]
    ring
  have h := hbound j M J F (-2) 0 (by norm_num) hJ hcomplete yZ p
    htime o8 hscalar t ⟨by linarith [ht.1], ht.2⟩ y hy'
  have hden : (1 : ℝ) ≤ (t - (-2)) ^ ((j : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [ht.1]) (by positivity)
  exact h.trans ((div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by nlinarith [hK j]))
private theorem wpi
    {m : ℕ} (hC : kD.{u})
    {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M]
    {J : Set ℝ} (F : bY (m + 1) M J)
    (hJ : Icc (-2 : ℝ) 0 ⊆ J)
    (yZ : ∀ t ∈ Icc (-2 : ℝ) 0, ∀ y : M,
      (F.connection t).aaO y)
    (p : M)
    (hscalar : ∀ t ∈ Icc (-2 : ℝ) 0,
      ∀ y ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
        (F.connection t).aF y ≤ 4)
    {δ : ℝ} (hδ : 0 < δ) (aBe : δ ≤ 1)
    (e : Qa ℝ (Fin (m + 1)) → M) (x : Qa ℝ (Fin (m + 1)))
    (hx : (F.metric 0).edist p (e x) ≤
      ENNReal.ofReal (16 * (((m + 1 : ℕ) : ℝ) + 8)))
    {a b : ℝ}
    (oC : ∀ v, a * ‖v‖ ^ 2 ≤ (F.metric (-δ)).c7 e x v v ∧
      (F.metric (-δ)).c7 e x v v ≤ b * ‖v‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc (-δ) 0) (v : Qa ℝ (Fin (m + 1))) :
    (Real.exp (-8) * a) * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
      (F.metric t).c7 e x v v ≤ (Real.exp 8 * b) * ‖v‖ ^ 2 := by
  have hsub : Icc (-δ) 0 ⊆ Icc (-2 : ℝ) 0 := Icc_subset_Icc (by linarith) le_rfl
  have apn : e x ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)) :=
    hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by
      have hdim : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      linarith))
  let w := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e x v
  have hn (s : ℝ) : 0 ≤ (F.metric s).inner (e x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric s).pos _ _ hw).le
  have m5 (s : ℝ) (hs : s ∈ Icc (-δ) 0) :
      |(F.connection s).e4 (e x) w w| ≤ 4 * (F.metric s).inner (e x) w w := by
    have h := (F.connection s).aH9
      (hC.acO (m + 1) M (F.metric s) (F.connection s)) (e x)
      (yZ s (hsub hs) (e x)) w
    rw [abs_of_nonneg h.1]
    exact h.2.trans (mul_le_mul_of_nonneg_right (hscalar s (hsub hs) (e x) apn) (hn s))
  have hcomp := F.cHo (convex_Icc (-δ) 0)
    (fun _ hs => hJ (hsub hs)) (e x) w 4 m5 ⟨le_rfl, by linarith⟩ ht
  have htime : |t - (-δ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hl : Real.exp (-8) ≤ Real.exp (-(2 * 4) * |t - (-δ)|) :=
    Real.exp_le_exp.mpr (by linarith)
  have hu : Real.exp ((2 * 4) * |t - (-δ)|) ≤ Real.exp 8 :=
    Real.exp_le_exp.mpr (by linarith)
  constructor
  · calc
      _ = Real.exp (-8) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-8) * (F.metric (-δ)).inner (e x) w w :=
        mul_le_mul_of_nonneg_left (oC v).1 (Real.exp_nonneg _)
      _ ≤ Real.exp (-(2 * 4) * |t - (-δ)|) * (F.metric (-δ)).inner (e x) w w :=
        mul_le_mul_of_nonneg_right hl (hn (-δ))
      _ ≤ _ := hcomp.1
  · calc
      _ ≤ Real.exp ((2 * 4) * |t - (-δ)|) * (F.metric (-δ)).inner (e x) w w := hcomp.2
      _ ≤ Real.exp 8 * (F.metric (-δ)).inner (e x) w w :=
        mul_le_mul_of_nonneg_right hu (hn (-δ))
      _ ≤ Real.exp 8 * (b * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (oC v).2 (Real.exp_nonneg _)
      _ = _ := by ring
theorem wo9
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (d : ℕ) (Z : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : Type u) [Qb M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M]
        (J : Set ℝ), IsOpen J → ∀ F : bY (m + 1) M J,
        Icc (-2 : ℝ) 0 ⊆ J →
        (∀ t ∈ Icc (-2 : ℝ) 0, mC (F.metric t)) →
        (∀ t ∈ Icc (-2 : ℝ) 0, ∀ y : M,
          (F.connection t).aaO y) →
        ∀ p : M,
        (∀ t ∈ Icc (-2 : ℝ) 0,
          ∀ y ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
            (F.connection t).aF y ≤ 4) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {U : Set (Qa ℝ (Fin (m + 1)))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin (m + 1)) → M},
          Qj (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U →
          (∀ y ∈ U, (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y).IsInvertible) →
        ∀ {x : Qa ℝ (Fin (m + 1))}, x ∈ U →
        (F.metric 0).edist p (e x) ≤
          ENNReal.ofReal (16 * (((m + 1 : ℕ) : ℝ) + 8)) →
        (∀ v, a * ‖v‖ ^ 2 ≤ (F.metric (-δ)).c7 e x v v ∧
          (F.metric (-δ)).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric (-δ)).c7 e) x‖ ≤ Z j) →
        ∀ j ≤ d, ∀ s ∈ Icc (-δ) 0, ∀ t ∈ Icc (-δ) 0,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ B * |t - s| := by
  obtain ⟨K, hK, acn⟩ := wph hC hm
  obtain ⟨B, hB, htime⟩ := aaI.jL0
    (m + 1) d K Z hK (a := Real.exp (-8) * a) (b := Real.exp 8 * b)
    (by positivity) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ J hJ F hsub hcomplete yZ p hscalar δ hδ aBe U hU e he hi x hx hdist hell oC j hj s hs t ht
  have wpj : Icc (-δ) 0 ⊆ Icc (-2 : ℝ) 0 := Icc_subset_Icc (by linarith) le_rfl
  have kq := acn M J F (by simpa only [hJ.interior_eq] using hsub)
    hcomplete yZ p hscalar
  have h := htime F hJ hU he hi (fun _ hu => hsub (wpj hu))
    (by linarith : (0 : ℝ) - (-δ) ≤ 1) (show -δ ∈ Icc (-δ) 0 by constructor <;> linarith)
    hx (fun u hu v => wpi hC F hsub yZ p hscalar
      hδ aBe e x hdist hell hu v)
    (fun k _ u hu => kq k u ⟨by linarith [hu.1], hu.2⟩ (e x) hdist) oC
  exact (h j hj).2 s hs t ht
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem pit
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qb M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M] (J : Set ℝ)
        (F : bY (m + 1) M J),
        Icc (-2 : ℝ) 0 ⊆ interior J →
        (∀ t ∈ Icc (-2 : ℝ) 0, mC (F.metric t)) →
        (∀ t ∈ Icc (-2 : ℝ) 0, ∀ x : M,
          (F.connection t).aaO x) →
        ∀ p : M,
          (∀ t ∈ Icc (-2 : ℝ) 0,
            ∀ x ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
              (F.connection t).aF x ≤ 4) →
          ∀ t ∈ Icc (-1 : ℝ) 0,
            (F.connection 0).aF p - (F.connection t).aF p ≤
              D * (0 - t) := by
  let N : ℝ := (m + 1 : ℕ)
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨C, hCpos, axL⟩ := piv hC hm 2
    (S := 4) (A := 2 * (N ^ 2 * 4)) (r := 64 * (N + 8)) (scale := 1)
    (by norm_num) (by positivity) (by positivity) (by norm_num)
  let D := N ^ 3 * C + 32
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro M _ _ _ _ _ J F hJ hcomplete yZ p hscalar t ht
  let : Bundle.RiemannianBundle (Qc (𝓡 (m + 1)) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  have htime : (0 : ℝ) - (-2) ≤ (2 * (N ^ 2 * 4)) / (N ^ 2 * 4) := by
    rw [mul_div_cancel_right₀ _ (by positivity : N ^ 2 * 4 ≠ 0)]
    norm_num
  have o8 : (64 * (N + 8)) / 4 + (4 * N * 1 + 8 * 4 / 1) * (0 - (-2)) <
      (64 * (N + 8)) / 2 := by nlinarith
  have hderiv (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      (F.connection s).aah 2 p ≤ C := by
    have h := axL M J F (-2) 0 (by norm_num) hJ hcomplete yZ p htime
      o8 hscalar s ⟨by linarith [hs.1], hs.2⟩ p
      (by simp [RiemannianMetric.edist, Manifold.riemannianEDist_self])
    norm_num at h
    exact h.trans (div_le_self hCpos.le (by linarith [hs.1]))
  have hp : p ∈ (F.metric 0).ball p (64 * (N + 8)) := by
    change (F.metric 0).edist p p < ENNReal.ofReal (64 * (N + 8))
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self, ENNReal.ofReal_pos]
    positivity
  have hsub : Icc (-1 : ℝ) 0 ⊆ Icc (-2 : ℝ) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hdiff (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      Qu ℝ (fun q => (F.connection q).aF p) s :=
    ((hC.ay4 (m + 1) M J F s (interior_subset (hJ (hsub hs))) p).hasDerivAt
      (mem_interior_iff_mem_nhds.mp (hJ (hsub hs)))).differentiableAt
  have hslope (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      deriv (fun q => (F.connection q).aF p) s ≤ D := by
    have aJ9 := hC.acO (m + 1) M (F.metric s) (F.connection s)
    have hnonneg := ((F.connection s).eay
      aJ9 p (yZ s (hsub hs) p)).1
    have j4 := hscalar s (hsub hs) p hp
    have ab7 := ((F.connection s).fS2 aJ9 p).trans
      (mul_le_mul_of_nonneg_left (hderiv s hs) (by positivity))
    have aoC := F.wnS
      hC (hJ (hsub hs)) p (yZ s (hsub hs) p)
    dsimp only [D, N] at *
    nlinarith [le_abs_self ((F.connection s).laplacian (F.connection s).aF p)]
  exact (convex_Icc (-1 : ℝ) 0).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s (interior_subset hs)).differentiableWithinAt)
    (fun s hs => hslope s (interior_subset hs)) t ht 0 (by norm_num) ht.2
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ccf
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem b1X
    (hC : kD.{u}) (L : ccf 3)
    (s : ℝ) (hs : s < 0) (x : L.carrier.carrier) :
    (L.flow.connection s).iQ x ≤
      9 * (L.flow.connection s).aF x := by
  let : Qd (Qa ℝ (Fin 3)) (ULift.{u} L.carrier.carrier) :=
    Poincare.Manifold.aMS _ L.carrier.carrier
  let : Qe (𝓡 3) ∞ (ULift.{u} L.carrier.carrier) :=
    Poincare.Manifold.aTa (𝓡 3) L.carrier.carrier
  let G : bY 3 (ULift.{u} L.carrier.carrier) (Iio 0) := L.flow.ulift
  have yZ := (L.flow.cAl s (ULift.up.{u} x)).mpr
    (L.au2 s hs x)
  have hbound := (G.connection s).b1X
    (hC.acO 3 _ (G.metric s) (G.connection s)) (ULift.up.{u} x) yZ
  simp only [G, L.flow.b0V, L.flow.bWR] at hbound
  norm_num at hbound
  exact hbound
theorem eXR
    (L : ccf 3)
    (aYO : ∀ t : ℝ, t < 0 → ∀ x : L.carrier.carrier,
      ∃ dR : ℝ, Qx
        (fun s => (L.flow.connection s).aF x) dR (Iio 0) t ∧ 0 ≤ dR)
    (x : L.carrier.carrier) :
    MonotoneOn (fun t => (L.flow.connection t).aF x) (Iio 0) := by
  classical
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0)
    (fun s hs => (aYO s hs x).choose_spec.1.continuousWithinAt)
    (f' := fun s => if hs : s < 0 then (aYO s hs x).choose else 0)
  · intro s hs
    have hs' : s ∈ Iio (0 : ℝ) := interior_subset hs
    simpa only [dif_pos (show s < 0 from hs')] using
      (aYO s hs' x).choose_spec.1.mono interior_subset
  · intro s hs
    have hs' : s ∈ Iio (0 : ℝ) := interior_subset hs
    simpa only [dif_pos (show s < 0 from hs')] using (aYO s hs' x).choose_spec.2
theorem j3F
    (hC : kD.{u}) (L : ccf 3)
    {κ : ℝ} (hκ : 0 < κ) (ark : mb0 L κ)
    (aYO : ∀ t : ℝ, t < 0 → ∀ x : L.carrier.carrier,
      ∃ dR : ℝ, Qx
        (fun s => (L.flow.connection s).aF x) dR (Iio 0) t ∧ 0 ≤ dR)
    {t : ℝ} (ht : t < 0) :
    a9p (L.flow.metric t) (L.flow.connection t) (κ / 729) := by
  classical
  let : Qw L.carrier.carrier := ⟨L.carrier.connected.isPreconnected⟩
  let : Nonempty L.carrier.carrier := ⟨L.base⟩
  let : Qk L.carrier.carrier := ⟨inferInstance⟩
  apply bY.zdX L.flow hκ
    (L.b1X hC)
  · exact L.eXR aYO
  · intro s hs p r hr hbound
    exact ark r hr s hs p r hr le_rfl hbound
  · exact ht
end PoincareMT.ccf
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [CompactSpace M] [Qk M] {g : RiemannianMetric 2 M}
theorem qjN
    (D : aO g) {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (eaz : ∀ x, 0 ≤ D.aF x) :
    aC7 g D := by
  let : Qi M := borel M
  let : Qp M := ⟨rfl⟩
  by_contra hnot
  have hfs := D.dGu hf adR
  obtain ⟨p, z, hbounds, hp, hz, hpz, hRp, hRz, hsum⟩ :=
    D.zlz aaY hf adR hnot
  have hc : mC g := by
    unfold mC
    infer_instance
  have huniq (x : M) (hx : f x = f p) : x = p :=
    (D.zlg hc aaY hf adR hnot hp hx.symm).symm
  let a : ℝ := lambda - D.aF p / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have agQ (v w : Qc (𝓡 2) p) :
      D.k8 f p v w = a * g.inner p v w := by
    rw [D.gM7 adR]
    dsimp [a]
    ring
  have abE := D.s6W hfs (fun x => (hbounds x).1)
    huniq hp ha agQ
  obtain ⟨c, hcpos, abC⟩ :=
    D.zlv aaY hf adR eaz hp hpz
  have hconst : (fun t : ℝ => (g.e6 (f ⁻¹' Ioo (f p) t)).toReal / (t - f p))
      =ᶠ[𝓝[>] f p] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpz)] with t ht htz
    change g.e6.real (f ⁻¹' Ioo (f p) t) / (t - f p) = c
    rw [g.zli abC ht htz.le,
      mul_div_cancel_right₀ _ (sub_pos.mpr ht).ne']
  have ccw : c = 2 * Real.pi / a :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) abE
  have ajC := D.zlq hf adR eaz hpz abC
  rw [ccw, div_mul_eq_mul_div, div_le_iff₀ ha] at ajC
  have hstrict : 4 * a < D.aF z - D.aF p := by
    dsimp [a]
    linarith
  have hpi := Real.pi_pos
  nlinarith
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd E M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem pIZ (N : d9 g) {z a : ℝ}
    (hz : -N.epsilon⁻¹ < z) (hright : z + 1 < N.epsilon⁻¹)
    (ha : 0 ≤ a) (dTb : a ≤ 1 / 3) {p : E} (hp : p ∈ ew9 a) :
    segment ℝ 0 p ⊆ eU5 N z := by
  rw [segment_eq_image_lineMap]
  rintro w ⟨t, ht, rfl⟩
  simpa only [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    eU5, mem_inter_iff, mem_ofPred_eq] using
    xzD N hz hright ha dTb hp ht
theorem xzE (N : d9 g) (q : aZ) {z a : ℝ}
    (hz : -N.epsilon⁻¹ < z) (hright : z + 1 < N.epsilon⁻¹)
    (ha : 0 ≤ a) (dTb : a ≤ 1 / 3) {p : E} (hp : p ∈ ew9 a) :
    g.edist (N.cO (q, z)) (fnd N q z p) ≤
      ENNReal.ofReal (2 * N.scale * ‖p‖) := by
  have jg := N.iO
  have acW := pIZ N hz hright ha dTb hp
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K : ℝ≥0 := ⟨2 * N.scale, by positivity⟩
  have hdist : g.edist (aku N q z 0) (aku N q z p) ≤
      (K : ℝ≥0∞) * edist (0 : E) p := by
    apply Poincare.dNp (I := 𝓡 3)
      (f := aku N q z) (convex_segment 0 p) ?_ ?_
      (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p)
    · intro w hw
      exact (a9g N q z (acW hw).1).of_le (by simp)
    · intro w hw
      let L : E →L[ℝ] Qc (𝓡 3) (aku N q z w) :=
        mfderiv (𝓡 3) (𝓡 3) (aku N q z) w
      change ‖L‖ₑ ≤ (K : ℝ≥0∞)
      rw [← ofReal_norm, ENNReal.ofReal_le_coe]
      apply ContinuousLinearMap.opNorm_le_bound _ K.property
      intro v
      change g.cV (aku N q z w)
        (mfderiv (𝓡 3) (𝓡 3) (aku N q z) w v) ≤ 2 * N.scale * ‖v‖
      exact (pI0 N q z (acW hw).1 (acW hw).2.le v).2
  rw [cJg, edist_dist, dist_zero_left,
    ← ENNReal.ofReal_coe_nnreal] at hdist
  change g.edist (N.cO (q, z)) (aku N q z p) ≤
    ENNReal.ofReal (2 * N.scale) * ENNReal.ofReal ‖p‖ at hdist
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * N.scale)] at hdist
  exact hdist
theorem xzF (N : d9 g) (q : aZ) {z r : ℝ}
    (hz : -N.epsilon⁻¹ < z) (hright : z + 1 < N.epsilon⁻¹)
    (hr : 0 < r) (bn5 : r ≤ 2 * N.scale) :
    fnd N q z '' ew9 (r / (6 * N.scale)) ⊆
      g.ball (N.cO (q, z)) r := by
  have jg := N.iO
  have ha : 0 ≤ r / (6 * N.scale) := by positivity
  have dTb : r / (6 * N.scale) ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * N.scale)).mpr
    linarith
  rintro y ⟨p, hp, rfl⟩
  have hd := xzE N q hz hright ha dTb hp
  have hn := pI1 ha hp
  have hlen : 2 * N.scale * ‖p‖ < r := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * N.scale)
    have hcancel : 2 * N.scale * (2 * (r / (6 * N.scale))) = 2 * r / 3 := by
      field_simp
      ring
    rw [hcancel] at hmul
    linarith
  exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hlen)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance afeI : Qh (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeJ : Qo ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
  {J : Set ℝ} {U : Set (F.slice t).carrier}
  (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
  (initial : asT F t hT i A)
  (G : rH.a6X e (aVT initial))
  (hmap : (aVT initial).target ⊆ U)
  (p : (⟨(aVT initial).target,
    (aVT initial).open_target⟩ : Opens (F.slice t).carrier))
include hmap
theorem xDy (s : ℝ) (hs : s ∈ J)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A) :
    (G.flow.metric s).c7
      (rH.atK (aVT initial) p) x =
        a6Z e initial.chart s hs x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact (G.lL6 hmap p s hs hx v w).trans
    (ect e initial.chart s hs x v w).symm
theorem pKi (s : ℝ) (hs : s ∈ J)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A) :
    aax ((G.flow.metric s).c7
      (rH.atK (aVT initial) p)) x =
        aax (a6Z e initial.chart s hs) x := by
  have heq : (G.flow.metric s).c7
      (rH.atK (aVT initial) p) =ᶠ[𝓝 x]
        a6Z e initial.chart s hs := by
    filter_upwards [(aVT initial).open_source.mem_nhds hx] with y hy
    exact xDy e initial G hmap p s hs hy
  simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
    (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem pKU {g0 : k5}
    (P : bTO.{u} g0) {K : agd}
    (bsQ : P.dTO.constants = K)
    (p : afC K) (aPF : p.setup.n5 = g0)
    (r : ℝ) (hr : 0 < r) (akr : r ≤ p.r (Fin.last p.i))
    (A eta theta : ℝ) (hA : 0 < A) (jh : 0 < eta)
    (lX : 0 < theta) (chP : theta < 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        O.H ≤ wO (p.i + 1) →
        ∀ old : apF p F O,
          ayj F → ai7 F →
          aJk p F O r cutoff →
          apl F (abg O) r →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          Proofs.wI.cCv p O old A eta theta := by
  subst K
  obtain ⟨aKn, hdelta, daK⟩ :=
    P.lKI p r aPF hr akr A eta theta
      hA jh lX chP
  refine ⟨min (p.Delta (Fin.last p.i)) aKn,
    lt_min (p.cna _) hdelta, min_le_left _ _, ?_⟩
  intro F O hH old aGd aLl next ae8 overlap
  have lZN := next.bwg (min_le_right (p.Delta (Fin.last p.i)) aKn)
  have lZO : ∀ t ∈ abg O ∩ aOG p,
      F.parameters.delta t ≤ aKn :=
    fun t ht => (overlap t ht).trans (min_le_right _ _)
  have scales := old.eTx hH akr lZN lZO
  have lZP : cbR p.setup F
      (O.aUS old.alW)
      (wO (p.i - 1)) r aKn := {
    alW := scales.alW
    aZ0 := scales.aZ0
    aaX := scales.aaX
    C_eq := scales.C_eq
    iqh := scales.iqh
    bcC := scales.bcC
    h_eq := scales.h_eq }
  intro t hT _ ht hstart i
  exact daK F (O.aUS old.alW)
    (Proofs.wI.b2q O old.alW)
    lZP aGd aLl ae8 t hT ht hstart
    (scales.bcC t ⟨ht, hstart⟩) i
theorem ivY
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    (r : ℝ) (hr : 0 < r) (akr : r ≤ p.r (Fin.last p.i))
    (A eta theta : ℝ) (hA : 0 < A) (jh : 0 < eta)
    (lX : 0 < theta) (chP : theta < 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        O.H ≤ wO (p.i + 1) →
        ∀ old : apF p F O,
          ayj F → ai7 F →
          aJk p F O r cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          ∀ (base : ℝ) (hbase : 0 < base) (bfD : base ≤ O.H),
            apl F (abg O ∩ Iio base) r →
            let short := O.ecp base hbase bfD
            let lZQ : apF p F short :=
              old.cnD bfD
            Proofs.wI.cCv p short lZQ A eta theta := by
  obtain ⟨cutoff, aix, bT6, daK⟩ :=
    pKU S.apM S.gH8 p
      (by simpa only [hp.ayk] using S.brb)
      r hr akr A eta theta hA jh lX chP
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O hH old aGd aLl next overlap base hbase bfD ae8
  let short := O.ecp base hbase bfD
  let lZQ : apF p F short := old.cnD bfD
  have hsubset : abg short ⊆
      abg O ∩ Iio base :=
    fun _ ht => ⟨⟨ht.1, ht.2.trans_le bfD⟩, ht.2⟩
  exact daK F short (bfD.trans hH) lZQ aGd aLl
    (next.cnD bfD) (ae8.restrict hsubset)
    (fun t ht => overlap t ⟨(hsubset ht.1).1, ht.2⟩)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.je
open aaI Proofs.wI
local notation "E" => cZ
local notation "V" => aaT 3
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afft : Qh V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affu : Qo ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem xES {g0 : k5}
    (S : anL g0) {theta : ℝ} (lX : theta < S.base.lifetime)
    {K : Set E} (hK : Qr K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 theta,
      ∀ U : Set E, IsOpen U → ∀ A : E → V, Qt ℝ ∞ A U →
      ∀ x ∈ K, x ∈ U → ∀ rho : ℝ, 0 ≤ rho →
      (∀ j ≤ m, (S.metric t).acp
        ((S.connection t).aaC (k := 2)
          (fun y v => A y (v 0) (v 1) - (S.metric t).inner y (v 0) (v 1)) j) x ≤ rho) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j A x -
        iteratedFDeriv ℝ j (S.metric t).jd x‖ ≤ C * rho := by
  classical
  obtain ⟨a, ha, B, oq⟩ :=
    rH.iq0 S.base lX hK (m + 1)
  let L : ℝ := max B 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL : 0 < L := zero_lt_one.trans_le hL1
  choose C hC hbound using fun j : Fin (m + 1) =>
    rH.lLs j ha hL B
  let C0 : ℝ := 1 + ∑ j : Fin (m + 1), C j
  have hC0 : 0 < C0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hC j).le)
    dsimp only [C0]
    linarith
  refine ⟨C0, hC0, ?_⟩
  intro t ht U hU A hA x hx hxU rho jD hnorm
  obtain ⟨hell, qO⟩ := oq t ht x hx
  have hframe (b : Fin 3) : (S.metric t).cV x (e b) ≤ L := by
    have hzero := qO 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at hzero
    have hinner : (S.metric t).inner x (e b) (e b) ≤ B := by
      calc
        _ ≤ ‖(S.metric t).jd x (e b) (e b)‖ := le_abs_self _
        _ ≤ ‖(S.metric t).jd x‖ * ‖e b‖ * ‖e b‖ :=
          ((S.metric t).jd x).le_opNorm₂ (e b) (e b)
        _ = ‖(S.metric t).jd x‖ := by
          rw [OrthonormalBasis.norm_eq_one, mul_one, mul_one]
        _ ≤ B := hzero
    unfold RiemannianMetric.cV
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hL.le, ?_⟩
    have hBL : B ≤ L := le_max_left _ _
    nlinarith
  intro j hj
  have fnp : C ⟨j, by omega⟩ ≤ C0 := by
    have hs := Finset.single_le_sum (f := C) (fun k _ => (hC k).le)
      (Finset.mem_univ (⟨j, by omega⟩ : Fin (m + 1)))
    dsimp only [C0]
    linarith
  have eaw := hbound ⟨j, by omega⟩ (S.connection t) A U hU hA rho jD x hxU hell
    (fun k hk => qO k (by omega)) hframe (fun k hk => hnorm k (hk.trans hj))
  change ‖iteratedFDeriv ℝ j (fun y => A y - (S.metric t).jd y) x‖ ≤
    C ⟨j, by omega⟩ * rho at eaw
  rw [fun_iteratedFDeriv_sub_apply
    ((hA.contDiffAt (hU.mem_nhds hxU)).of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
    (((S.metric t).afL x).of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))] at eaw
  exact eaw.trans (mul_le_mul_of_nonneg_right fnp jD)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afe9 : Qh Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affa : Qo ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem xGl
    {g0 : k5} (S : anL g0)
    {M : Type u} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {d c : ℝ} (G : bY 3 M (Ico 0 d))
    (hc : 0 < c) (hcd : c < d) (hcS : c < S.base.lifetime)
    {U : Set E} (hU : IsOpen U) (chart : E → M)
    (lC : Qj (𝓡 3) (𝓡 3) ∞ chart U)
    (m : ℕ) {x : E} (hx : x ∈ U) :
    Qv (fun s : ℝ => aYV (S.metric s) (S.connection s)
      (fun y v => (G.metric s).c7 chart y (v 0) (v 1)) m x) c := by
  let J : Set ℝ := Ioo 0 (min d S.base.lifetime)
  have hcJ : c ∈ J := ⟨hc, lt_min hcd hcS⟩
  have hJS : J ⊆ Ico 0 S.base.lifetime := by
    intro s hs
    exact ⟨hs.1.le, hs.2.trans_le (min_le_right _ _)⟩
  have hJG : J ⊆ Ico 0 d := by
    intro s hs
    exact ⟨hs.1.le, hs.2.trans_le (min_le_left _ _)⟩
  let model : bY 3 E J := {
    metric := S.base.flow.metric
    connection := S.base.flow.connection
    interval := ordConnected_Ioo
    nontrivial := ⟨c / 2, ⟨half_pos hc, (half_lt_self hc).trans hcJ.2⟩,
      c, hcJ, (half_lt_self hc).ne⟩
    smooth := S.base.flow.smooth.mono (prod_mono hJS Subset.rfl)
    equation := fun s hs y v w => (S.base.flow.equation s (hJS hs) y v w).mono hJS }
  let A := fun p : ℝ × E => (G.metric p.1).c7 chart p.2
  have hA (s : ℝ) : Qt ℝ ∞ (fun y => A (s, y)) U := by
    intro y hy
    exact ((G.metric s).aii
      (lC.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hAJ : Qt ℝ ∞ A (J ×ˢ U) :=
    (rH.bdY G hU lC).mono
      (prod_mono hJG Subset.rfl)
  have zQ := xGg model hU A hA hAJ m
  have abf : Qg (fun s : ℝ => (s, x)) J :=
    (continuous_id.prodMk continuous_const).continuousOn
  have htime := zQ.comp abf (fun _ hs => ⟨hs, hx⟩)
  simpa only [Function.comp_def, model, A,
    anL.metric, anL.connection]
    using htime.continuousAt (isOpen_Ioo.mem_nhds hcJ)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
section Operator
variable {V E : Type*} [Qh V] [Qo ℝ V]
  [Qh E] [Qo ℝ E] [CompleteSpace E]
theorem iv7 (A : V → E →L[ℝ] E) {x : V}
    (hA : Qu ℝ A x) (hi : (A x).IsInvertible) (v : V) :
    fderiv ℝ (fun y => (A y).inverse) x v =
      -((A x).inverse * (fderiv ℝ A x v) * (A x).inverse) := by
  let a : (E →L[ℝ] E)ˣ :=
    { val := A x
      inv := (A x).inverse
      val_inv := by
        exact hi.self_comp_inverse
      inv_val := by
        exact hi.inverse_comp_self }
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) a).comp x hA.hasFDerivAt
  have hd := congrArg (fun L : V →L[ℝ] E →L[ℝ] E => L v) h.fderiv
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at hd
  exact hd
theorem xxo (A : V → E →L[ℝ] E) {x : V}
    (hA : Qu ℝ A x) (hi : (A x).IsInvertible)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ‖(A x).inverse‖ ≤ a) (v : V) :
    ‖fderiv ℝ (fun y => (A y).inverse) x v‖ ≤
      a ^ 2 * ‖fderiv ℝ A x v‖ := by
  rw [iv7 A hA hi v, norm_neg]
  calc
    _ ≤ (‖(A x).inverse‖ * ‖fderiv ℝ A x v‖) * ‖(A x).inverse‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (a * ‖fderiv ℝ A x v‖) * a :=
      mul_le_mul (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
        hbound (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))
    _ = _ := by ring
end Operator
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem cCk (g0 g1 : RiemannianMetric n M) :
    vX
      (fun x (v : Fin 2 → Qc (𝓡 n) x) =>
        g1.inner x (v 0) (v 1) - g0.inner x (v 0) (v 1)) := by
  classical
  constructor
  · intro x
    refine ⟨MultilinearMap.mk' (R := ℝ)
      (fun v : Fin 2 → Qc (𝓡 n) x =>
        g1.inner x (v 0) (v 1) - g0.inner x (v 0) (v 1)) ?_ ?_, fun _ => rfl⟩
    · intro v i a b
      fin_cases i <;>
        simp [Function.update, map_add, add_apply] <;> ring
    · intro v i r a
      fin_cases i <;>
        simp [Function.update, map_smul, smul_apply, smul_eq_mul] <;> ring
  · intro U _ X hX
    have d7 (g : RiemannianMetric n M) :
        Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
          (fun x => g.inner x (X 0 x) (X 1 x)) U := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact (hX 0).inner_bundle (hX 1)
    exact (d7 g1).sub (d7 g0)
set_option backward.isDefEq.respectTransparency false in
theorem lYD (g0 g1 : RiemannianMetric n M)
    (x : M) (v : Qc (𝓡 n) x) :
    |g1.inner x v v - g0.inner x v v| ≤
      g0.acp (fun y (w : Fin 2 → Qc (𝓡 n) y) =>
        g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)) x * g0.inner x v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g0.toRiemannianMetric⟩
  let H : r6 n M 2 :=
    fun y w => g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)
  have hb := M04.dMZ g0
    (cCk g0 g1) x ![v, v]
  change _ ≤ g0.acp H x * g0.inner x v v
  have hN : 0 ≤ g0.acp H x := Real.sqrt_nonneg _
  have hV : 0 ≤ g0.inner x v v := real_inner_self_nonneg (x := v)
  have hs : (g1.inner x v v - g0.inner x v v) ^ 2 ≤
      (g0.acp H x * g0.inner x v v) ^ 2 := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_two, mul_pow] using hb
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hN hV)).mp (by rwa [sq_abs])
theorem xGk (g0 g1 : RiemannianMetric n M)
    (x : M) (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w)
    {gamma : ℝ}
    (yJ : g0.acp (fun y (w : Fin 2 → Qc (𝓡 n) y) =>
        g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)) x ≤ gamma)
    (v : Qa ℝ (Fin n)) :
    (1 - gamma) * ‖v‖ ^ 2 ≤ g1.inner x (e v) (e v) := by
  have h := lYD g0 g1 x (e v)
  rw [he, real_inner_self_eq_norm_sq] at h
  have hmul := mul_le_mul_of_nonneg_right yJ (sq_nonneg ‖v‖)
  have hlo := neg_abs_le (g1.inner x (e v) (e v) - ‖v‖ ^ 2)
  linarith
theorem pIR (g0 g1 : RiemannianMetric n M)
    (x : M) (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w)
    {gamma : ℝ} (kN : gamma < 1)
    (yJ : g0.acp (fun y (w : Fin 2 → Qc (𝓡 n) y) =>
        g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)) x ≤ gamma) :
    ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖ ≤
      (1 - gamma)⁻¹ :=
  pIf g1 x e kN
    (xGk g0 g1 x e he yJ)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xA4 (q : aZ) (s : ℝ) (i j : Fin 3) :
    M04.aXd (lN.ayN 0 (by norm_num))
      (lN.wP.symm (0, s)) (ContinuousLinearMap.id ℝ E₃) i j =
      (ab6 0 (chartAt E₂ q) (chartAt E₂ q q, s))⁻¹ i j := by
  let g := lN.ayN 0 (by norm_num)
  let x := lN.wP.symm ((0, s) : n6)
  let A := M04.aSO g x (ContinuousLinearMap.id ℝ E₃)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi : A.IsInvertible :=
    M04.c0v g x (ContinuousLinearEquiv.refl ℝ E₃)
  have hpair := fng g x (ContinuousLinearMap.id ℝ E₃)
    (A.inverse (b j)) (b i)
  change inner ℝ (A (A.inverse (b j))) (b i) = g.inner x (A.inverse (b j)) (b i) at hpair
  rw [hi.self_apply_inverse] at hpair
  have d7 := lN.itO 0 (by norm_num) x (A.inverse (b j)) i
  dsimp only [x] at d7
  rw [lN.wP.apply_symm_apply] at d7
  norm_num at d7
  change inner ℝ (b i) (A.inverse (b j)) = _
  rw [nD.ebr (by norm_num : (0 : ℝ) ≠ 1)]
  have jU : inner ℝ (b i) (A.inverse (b j)) = (A.inverse (b j)) i := by
    simp [b, EuclideanSpace.inner_single_left]
  rw [jU]
  have hp : inner ℝ (b j) (b i) = (![2, 2, 1] i : ℝ) * (A.inverse (b j)) i :=
    hpair.trans (by simpa only [g, x, b, EuclideanSpace.basisFun_apply] using d7)
  fin_cases i <;> fin_cases j <;>
    norm_num [b, EuclideanSpace.inner_single_left, Matrix.diagonal] at hp ⊢ <;> linarith
theorem xA5 (q : aZ) (s : ℝ) {r : ℕ}
    (T : r6 3 E₃ r)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin r => E₃) ℝ,
      ∀ v, T (lN.wP.symm (0, s)) v = A v) :
    ((lN.ayN 0 (by norm_num)).acp T
      (lN.wP.symm (0, s))) ^ 2 =
      akP 0 (chartAt E₂ q) (chartAt E₂ q q, s)
        (fun a => T (lN.wP.symm (0, s))
          (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) := by
  have h := M04.fMm
    (lN.ayN 0 (by norm_num)) T
    (lN.wP.symm (0, s)) hT (ContinuousLinearEquiv.refl ℝ E₃)
  dsimp only at h
  rw [h]
  unfold akP
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change T _ (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) *
    T _ (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (b j)) *
      (∏ j, M04.aXd (lN.ayN 0 (by norm_num))
        (lN.wP.symm (0, s)) (ContinuousLinearMap.id ℝ E₃) (a j) (b j)) = _
  simp only [xA4 q s]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T2Space M]
theorem pLm
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    D.aF x = ∑ i, ∑ j,
      M04.aXd g x e.toContinuousLinearMap i j *
        D.e4 x (e (b0 i)) (e (b0 j)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let b := g.orthonormalBasis x
  let c (i : Fin n) (v : TangentSpace (𝓡 n) x) := inner ℝ (b0 i) (e.symm v)
  have hrec (v : TangentSpace (𝓡 n) x) : (∑ i, c i v • e (b0 i)) = v := by
    calc
      _ = e (∑ i, c i v • b0 i) := by simp only [map_sum, map_smul]
      _ = e (e.symm v) := congrArg e (b0.sum_repr' (e.symm v))
      _ = v := e.apply_symm_apply v
  have hpair (v : TangentSpace (𝓡 n) x) :
      D.e4 x v v = ∑ i, ∑ j, c i v * c j v * D.e4 x (e (b0 i)) (e (b0 j)) := by
    rw [← M13.cGF D x]
    conv_lhs => rw [← hrec v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [M13.cGF, M04.ricci_symm D x (e (b0 j)) (e (b0 i))]
    ring
  change D.aF x = _
  calc
    _ = ∑ a, D.e4 x (b a) (b a) := rfl
    _ = ∑ a, ∑ i, ∑ j, c i (b a) * c j (b a) *
        D.e4 x (e (b0 i)) (e (b0 j)) := Finset.sum_congr rfl (fun a _ => hpair (b a))
    _ = ∑ i, ∑ j, (∑ a, c i (b a) * c j (b a)) *
        D.e4 x (e (b0 i)) (e (b0 j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.sum_mul _ _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact M04.ibq g x e i j
theorem xCQ
    {g0 g1 : RiemannianMetric n M} (D0 : aO g0) (D1 : aO g1)
    (x : M) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let A0 := M04.aXd g0 x e.toContinuousLinearMap
    let A1 := M04.aXd g1 x e.toContinuousLinearMap
    D1.aF x - D0.aF x =
      (∑ i, ∑ j, (A1 i j - A0 i j) * D0.e4 x (e (b i)) (e (b j))) +
      ∑ i, ∑ j, A1 i j * (D1.e4 x (e (b i)) (e (b j)) -
        D0.e4 x (e (b i)) (e (b j))) := by
  dsimp only
  rw [pLm D1 x e, pLm D0 x e]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance afeO : Qh (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeP : Qo ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afeQ : Qh (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance afeR : Qo ℝ (afh 3) :=
  Prod.normedSpace
theorem pKs {g0 : k5}
    (standard : agj g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 < A →
      ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 2 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ U, (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs x) ≤ K := by
  obtain ⟨M, hM, oq⟩ := rH.pox standard aWv lX
  refine ⟨M + 1, by linarith, ?_⟩
  intro A hA
  obtain ⟨C, hC, htwo⟩ := jUh.{u} standard lX hA
  obtain ⟨delta, hdelta, aby⟩ := rH.poz
    standard lX oq (M36.byJ g0 hA.le)
  let adu : ℝ := min (1 / 2) (delta / C)
  have aqQ : 0 < adu := lt_min (by norm_num) (div_pos hdelta hC)
  refine ⟨adu, aqQ, min_le_left _ _, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU comparison hh s hs hst x hx
  have a5R : eta ≤ 1 / 2 := auU.trans (min_le_left _ _)
  have iwT : C * eta ≤ delta := by
    have := (le_div_iff₀ hC).mp (auU.trans (min_le_right _ _))
    nlinarith
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hx
  have iJ := (htwo F z5 S hS t hT hn i J U e initial eta jh a5R comparison
    s hs hst z hz).trans iwT
  have hclosed : z ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    change F.n5.metric.edist 0 z ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 z < ENNReal.ofReal A at hz
    exact le_of_lt hz
  have htime : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have hscalar : rH.aFc
      (aax (a6Z e initial.chart s hs) z) < M + 1 := by
    cases z5
    cases hS
    exact aby s htime z hclosed _ iJ
  rw [pKt e initial comparison hh s hs hz] at hscalar
  exact hscalar.le
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
section Arrays
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem dqG (T : ι → ℝ) :
    ‖(WithLp.toLp 2 T : Qa ℝ ι)‖ ^ 2 = ∑ i, T i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
theorem fm9 (e : ι ≃ κ) (T : κ → ℝ) :
    ‖(WithLp.toLp 2 (fun i => T (e i)) : Qa ℝ ι)‖ =
      ‖(WithLp.toLp 2 T : Qa ℝ κ)‖ := by
  have hs := e.sum_comp (fun i => T i ^ 2)
  have hnorm : ‖(WithLp.toLp 2 (fun i => T (e i)) : Qa ℝ ι)‖ ^ 2 =
      ‖(WithLp.toLp 2 T : Qa ℝ κ)‖ ^ 2 := by
    simpa only [dqG] using hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm
theorem xye (T : ι → ℝ) (S : κ → ℝ) :
    ‖(WithLp.toLp 2 (fun p : ι × κ => T p.1 * S p.2) : Qa ℝ (ι × κ))‖ =
      ‖(WithLp.toLp 2 T : Qa ℝ ι)‖ *
        ‖(WithLp.toLp 2 S : Qa ℝ κ)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, dqG, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
end Arrays
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def a1X (L : E₃ →L[ℝ] E₃) :
    Qa ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 (fun p => inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ p.1)
    (L (EuclideanSpace.basisFun (Fin 3) ℝ p.2)))
theorem jTU (L : E₃ →L[ℝ] E₃) :
    ‖a1X L‖ ^ 2 =
      ∑ j : Fin 3, ‖L (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2 := by
  rw [a1X, dqG, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Real.norm_eq_abs, sq_abs] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_norm_inner_right
      (L (EuclideanSpace.basisFun (Fin 3) ℝ j))
theorem xyh :
    ‖a1X (ContinuousLinearMap.id ℝ E₃)‖ = Real.sqrt 3 := by
  have hs : ‖a1X (ContinuousLinearMap.id ℝ E₃)‖ ^ 2 = 3 := by
    rw [jTU]
    simp only [ContinuousLinearMap.id_apply,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one,
      one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]
theorem pIy (L : E₃ →L[ℝ] E₃) :
    ‖a1X L‖ ≤ Real.sqrt 3 * ‖L‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [jTU, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  calc
    _ ≤ ∑ _j : Fin 3, ‖L‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := L.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ j)
      rw [(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one, mul_one] at h
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    _ = _ := by simp
theorem lX9 (L K : E₃ →L[ℝ] E₃) :
    ‖a1X (L.comp K)‖ ≤ ‖L‖ * ‖a1X K‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, jTU, jTU, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖L (K (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ^ 2 ≤ _
  have h := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg L) (norm_nonneg _))).mpr
      (L.le_opNorm (K (EuclideanSpace.basisFun (Fin 3) ℝ j)))
  simpa only [mul_pow] using h
theorem pIz (L : E₃ →L[ℝ] E₃) :
    a1X (-L) = -a1X L := by
  ext p
  simp only [a1X, WithLp.ofLp_toLp, neg_apply,
    inner_neg_right, PiLp.neg_apply]
theorem xyi
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (x : M)
    (e : E₃ ≃L[ℝ] TangentSpace (𝓡 3) x) :
    let A := M04.aSO g x e.toContinuousLinearMap
    ‖a1X (A.inverse - ContinuousLinearMap.id ℝ E₃)‖ ≤
      ‖A.inverse‖ * ‖a1X (A - ContinuousLinearMap.id ℝ E₃)‖ := by
  dsimp only
  rw [xyj, pIz, norm_neg]
  exact lX9 _ _
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
noncomputable def pIC
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g} {C C' : ℝ}
    (N : aBD g D C) (hC : C ≤ C') : aBD g D C' := by
  have yQ : C'⁻¹ ≤ C⁻¹ := inv_anti₀ N.an2 hC
  have hscalar : 0 ≤ aem g D N.carrier := by
    apply Real.sSup_nonneg
    rintro _ ⟨x, rfl⟩
    exact (fWT N x.property).le
  have aao : ∀ r ∈ range (fun x : N.carrier =>
      D.aF x.val ^ (-1 / 2 : ℝ)), 0 ≤ r := by
    rintro _ ⟨x, rfl⟩
    exact Real.rpow_nonneg (fWT N x.property).le _
  exact {
    an2 := N.an2.trans_le hC
    basepoint := N.basepoint
    carrier := N.carrier
    arX := N.arX
    compact := N.compact
    topology := N.topology
    bPk := N.bPk
    a6h := fun x hx v w hvw =>
      (mul_le_mul_of_nonneg_right yQ hscalar).trans_lt
        (N.a6h x hx v w hvw)
    bIJ :=
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right yQ (Real.sSup_nonneg aao))).trans_lt
          N.bIJ
    bvH := N.bvH.trans_le
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC (Real.sInf_nonneg aao)))
  }
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xyJ
    {g0 : k5} (P : bTO.{u} g0)
    (K : agd) :
    ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧
      ∀ (F : kW.{u}), F.n5 = g0 → F.aj5 = K →
      ∀ (t : ℝ) (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        F.parameters.delta t ≤ delta → ∀ i : Fin (F.event t hT).w6,
          ∀ y ∈ ((F.event t hT).caps i).carrier,
            c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF y := by
  obtain ⟨c, hc, apU⟩ := (Classical.choice P.eba).clO
  let A := g0.s9.radius + 6
  have hA : 0 < A := by dsimp only [A]; linarith [g0.s9.radius_pos]
  obtain ⟨eta, jh, _hetaHalf, hscalar⟩ :=
    Proofs.wI.jUk P hc
      (by norm_num : (1 / 2 : ℝ) < 1) hA apU
  obtain ⟨delta, hdelta, ahL⟩ := lYY g0 K hA jh
  refine ⟨c, delta, hc, hdelta, ?_⟩
  intro F z5 hK t hT hn cQ i y hy
  let S : anL F.n5 := z5.symm ▸ P.agW.flow
  have hS : HEq S P.agW.flow := by subst g0; rfl
  have bMt : S.base.lifetime = 1 := by
    subst g0
    exact P.agW.aNY
  obtain ⟨e, initial, comparison, based⟩ := ahL F z5 hK S bMt t hT cQ i
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have azk : y ∈ (F.metric t).ball ((F.event t hT).caps i).tip
      (A * F.parameters.h t) := by
    have o9 := ((F.event t hT).caps i).bTI hy
    change (F.metric t).edist ((F.event t hT).caps i).tip y ≤
      ENNReal.ofReal (F.parameters.h t * (F.n5.s9.radius + 5)) at o9
    change (F.metric t).edist ((F.event t hT).caps i).tip y < ENNReal.ofReal (A * F.parameters.h t)
    apply o9.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hA hh)).mpr
    have aao : F.n5.s9.radius = g0.s9.radius :=
      congrArg (fun g : k5 => g.s9.radius) z5
    dsimp only [A]
    rw [aao]
    nlinarith only [hh]
  obtain ⟨z, hz, hzy⟩ := comparison.choose_spec.2.2.2.1.symm ▸ azk
  let hzero : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  have h := hscalar F z5 S hS t hT hn i (Icc 0 0)
    ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t))
    e initial comparison hh 0 hzero (by norm_num) z hz
  have hpoint : (⟨t + 0 / ((F.parameters.h t)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ : Σ s, (F.slice s).carrier) = ⟨t, y⟩ :=
    Sigma.ext (by simp) ((based hzero _ (hzy.symm ▸ azk)).trans (heq_of_eq hzy))
  have yA := congrArg
    (fun p : Σ s, (F.slice s).carrier => (F.connection p.1).aF p.2) hpoint
  change (F.connection (t + 0 / ((F.parameters.h t)⁻¹ ^ 2))).aF
    (e.forward 0 hzero (initial.chart z)) = (F.connection t).aF y at yA
  rw [yA] at h
  simpa only [sub_zero, mul_one] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem lYQ
    {F : kW.{u}} {C D : l5.{u}}
    {origin scale a b : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set D.carrier}
    (e : rJ F C origin scale I U)
    (f : rJ F D origin scale J V)
    (hab : a ≤ b) (hI : Icc a b ⊆ I) (hJ : Icc a b ⊆ J)
    (x : C.carrier) (hx : x ∈ U) (y : D.carrier) (hy : y ∈ V)
    (yP : e.forward b (hI ⟨hab, le_rfl⟩) x =
      f.forward b (hJ ⟨hab, le_rfl⟩) y) :
    e.forward a (hI ⟨le_rfl, hab⟩) x = f.forward a (hJ ⟨le_rfl, hab⟩) y := by
  let c := (a - b) / scale
  let phi := fun s : ℝ => b + scale * s
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) e.iO.le
  have bKZ : phi c = a := by
    dsimp only [phi, c]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ e.iO.ne']
    ring
  have aW0 : phi 0 = b := by simp only [phi, mul_zero, add_zero]
  have hmono : StrictMono phi := by
    intro s t hst
    simpa only [phi, add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left hst e.iO) b
  have hmem : MapsTo phi (Icc c 0) (Icc a b) := by
    intro s hs
    constructor
    · simpa only [bKZ] using hmono.monotone hs.1
    · simpa only [aW0] using hmono.monotone hs.2
  have lB : ∀ s ∈ Icc c 0,
      (origin + b / scale) + s / 1 = origin + phi s / scale := by
    intro s _hs
    dsimp only [phi]
    rw [div_one, add_div, mul_div_cancel_left₀ _ e.iO.ne']
    ring
  let E := Proofs.je.bm9 e (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc phi (fun _ hs => hI (hmem hs)) (hmono.strictMonoOn _) lB
  let G := Proofs.je.bm9 f (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc phi (fun _ hs => hJ (hmem hs)) (hmono.strictMonoOn _) lB
  have he (s : ℝ) (hs : s ∈ Icc c 0) (t : ℝ) (ht : t ∈ I) (hst : phi s = t) :
      HEq (E.forward s hs x) (e.forward t ht x) := by
    have h := Proofs.je.bo7 e
      (by norm_num : (0 : ℝ) < 1) ordConnected_Icc phi
      (fun _ hs => hI (hmem hs)) (hmono.strictMonoOn _) lB s hs x
    subst t
    exact h
  have hf (s : ℝ) (hs : s ∈ Icc c 0) (t : ℝ) (ht : t ∈ J) (hst : phi s = t) :
      HEq (G.forward s hs y) (f.forward t ht y) := by
    have h := Proofs.je.bo7 f
      (by norm_num : (0 : ℝ) < 1) ordConnected_Icc phi
      (fun _ hs => hJ (hmem hs)) (hmono.strictMonoOn _) lB s hs y
    subst t
    exact h
  have hzero : (0 : ℝ) ∈ Icc c 0 := ⟨hc, le_rfl⟩
  have evD : E.forward 0 hzero x = G.forward 0 hzero y :=
    eq_of_heq ((he 0 hzero b (hI ⟨hab, le_rfl⟩) aW0).trans
      ((heq_of_eq yP).trans (hf 0 hzero b (hJ ⟨hab, le_rfl⟩) aW0).symm))
  have heq := fXl E G hc (Subset.refl _) (Subset.refl _)
    x hx y hy evD
  have acR : c ∈ Icc c 0 := ⟨le_rfl, hc⟩
  exact eq_of_heq ((he c acR a (hI ⟨le_rfl, hab⟩) bKZ).symm.trans
    ((heq_of_eq heq).trans (hf c acR a (hJ ⟨le_rfl, hab⟩) bKZ)))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xzj
    {F : kW.{u}} (O : adG F)
    {C : l5.{u}} {Q b c d L rate A eta theta : ℝ}
    {V : Set C.carrier}
    (E : rJ F C O.H Q (Icc b 0) V)
    (hV : IsOpen V) (hc : c < 0) (hb : b ∈ Icc (c - d) c)
    (hL : 0 < L) (lX : 0 < theta)
    (ddv : 16 * L * d ≤ rate * theta)
    (hT : O.H + b / Q ∈ F.lG)
    [Nonempty (F.slice (O.H + b / Q)).carrier]
    (i : Fin (F.event (O.H + b / Q) hT).w6)
    (hA : F.n5.s9.radius + 5 < A)
    (x : C.carrier) (hx : x ∈ V)
    (hcap : E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x ∈
      ((F.event (O.H + b / Q) hT).caps i).carrier)
    (hscalar : (F.connection (O.H + b / Q)).aF
      (E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x) ≤ 4 * L * Q)
    (hbound : ∀ (J : Set ℝ) (U : Set (F.slice (O.H + b / Q)).carrier)
      (f : rJ F (F.slice (O.H + b / Q)) (O.H + b / Q)
        ((F.parameters.h (O.H + b / Q))⁻¹ ^ 2) J U)
      (initial : asT F (O.H + b / Q) hT i A),
      atT F O.anT A eta f initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ z ∈ F.n5.metric.ball 0 A,
        rate / (2 * (1 - s) * (F.parameters.h (O.H + b / Q)) ^ 2) ≤
          (F.connection ((O.H + b / Q) +
            s / ((F.parameters.h (O.H + b / Q))⁻¹ ^ 2))).aF
              (f.forward s hs (initial.chart z)))
    (aSc : bJn F O (O.H + b / Q) hT i A eta theta) :
    let birth := O.H + b / Q
    let h := F.parameters.h birth
    let sigma := (c - b) / (Q * h ^ 2)
    rate / (8 * L) ≤ Q * h ^ 2 ∧
      ∃ e : rJ F (F.slice birth) birth (h⁻¹ ^ 2)
          (Ico 0 (bXI birth O.H h theta))
          ((F.metric birth).ball ((F.event birth hT).caps i).tip (A * h)),
        ∃ initial : asT F birth hT i A,
          atT F O.anT A eta e initial.chart ∧
          (∀ hs y, y ∈ (F.metric birth).ball ((F.event birth hT).caps i).tip
            (A * h) → HEq (e.forward 0 hs y) y) ∧
          ∃ dE5 : sigma ∈ Ico 0 (bXI birth O.H h theta),
            sigma ≤ theta / 2 ∧
            (⟨birth + sigma / (h⁻¹ ^ 2),
              e.forward sigma dE5 (E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x)⟩ :
                Σ t, (F.slice t).carrier) =
              ⟨O.H + c / Q, E.forward c ⟨hb.2, hc.le⟩ x⟩ := by
  let birth := O.H + b / Q
  let h := F.parameters.h birth
  let sigma := (c - b) / (Q * h ^ 2)
  let bottom : b ∈ Icc b 0 := ⟨le_rfl, hb.2.trans hc.le⟩
  let y := E.forward b bottom x
  have hQ := E.iO
  have fXj : b < 0 := hb.2.trans_lt hc
  have ahL : birth < O.H := add_lt_of_neg_right _ (div_neg_of_neg_of_pos fXj hQ)
  have hh : 0 < h :=
    F.parameters.h_pos birth (F.ao7 (F.aiI hT))
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hfloor : rate / (8 * L) ≤ Q * h ^ 2 := by
    have h := xzk O hT i lX hA ahL
      (show 0 < 4 * L by positivity) hbound aSc y hcap hscalar
    convert h using 1
    ring
  have fIM : d ≤ rate * theta / (16 * L) := by
    apply (le_div_iff₀ (show 0 < 16 * L by positivity)).mpr
    nlinarith only [ddv]
  have xzl : rate * theta / (16 * L) ≤ (theta / 2) * (Q * h ^ 2) := by
    calc
      _ = (theta / 2) * (rate / (8 * L)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)
  have iwl : 0 ≤ sigma := div_nonneg (sub_nonneg.mpr hb.2) (mul_pos hQ hsq).le
  have fXL : sigma ≤ theta / 2 := by
    apply (div_le_iff₀ (mul_pos hQ hsq)).mpr
    exact (show c - b ≤ d by linarith only [hb.1]).trans (fIM.trans xzl)
  have xzm : sigma < theta := fXL.trans_lt (by linarith only [lX])
  have lB : birth + sigma * h ^ 2 = O.H + c / Q := by
    dsimp only [birth, sigma]
    field_simp [hQ.ne', hsq.ne']
    ring
  have pIO : birth + sigma * h ^ 2 < O.H := by
    rw [lB]
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos hc hQ)
  have xzn : birth + sigma * h ^ 2 < birth + theta * h ^ 2 := by
    linarith only [mul_lt_mul_of_pos_right xzm hsq]
  have dE5 : sigma ∈ Ico 0 (bXI birth O.H h theta) := by
    refine ⟨iwl, ?_⟩
    change sigma < (min O.H (birth + theta * h ^ 2) - birth) / h ^ 2
    apply (lt_div_iff₀ hsq).mpr
    have hmin := lt_min pIO xzn
    linarith only [hmin]
  have lYm : sigma ∈ Icc 0 ((O.H - birth) / h ^ 2) := by
    refine ⟨iwl, (le_div_iff₀ hsq).mpr ?_⟩
    linarith only [pIO]
  obtain ⟨hmem, f, cJV, xzo⟩ := jTK E hV fXj h hh
  have hyV : y ∈ E.forward b bottom '' V := mem_image_of_mem _ hx
  obtain ⟨e, initial, comparison, fm6⟩ :=
    lXO O hT i hA _ f cJV y hyV hcap aSc
  refine ⟨hfloor, e, initial, comparison, fm6, dE5, fXL, ?_⟩
  have hyU : y ∈ (F.metric birth).ball ((F.event birth hT).caps i).tip (A * h) :=
    iwm hT i hA hcap
  have hI : Icc 0 sigma ⊆ Ico 0 (bXI birth O.H h theta) :=
    fun _ hr => ⟨hr.1, hr.2.trans_lt dE5.2⟩
  have hJ : Icc 0 sigma ⊆ Icc 0 ((O.H - birth) / h ^ 2) :=
    fun _ hr => ⟨hr.1, hr.2.trans lYm.2⟩
  have heq := rH.ebb e f iwl hI hJ y hyU hyV
    (eq_of_heq ((fm6 _ _ hyU).trans (cJV _ _ hyV).symm))
  have u7 : b + Q * sigma * h ^ 2 = c := by
    dsimp only [sigma]
    field_simp [hQ.ne', hsq.ne']
    ring
  have hlast (r : ℝ) (hr : r ∈ Icc b 0) (hrc : r = c) :
      (⟨O.H + r / Q, E.forward r hr x⟩ : Σ t, (F.slice t).carrier) =
        ⟨O.H + c / Q, E.forward c ⟨hb.2, hc.le⟩ x⟩ := by
    subst r
    rfl
  have aap : (⟨birth + sigma / (h⁻¹ ^ 2), e.forward sigma dE5 y⟩ :
      Σ t, (F.slice t).carrier) =
        ⟨birth + sigma / (h⁻¹ ^ 2), f.forward sigma lYm y⟩ :=
    Sigma.ext rfl (heq_of_eq heq)
  exact aap.trans ((xzo sigma lYm x hx).trans (hlast _ _ u7))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xBN (p : E) :
    |ahr p| ≤ ‖p‖ := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A p p)
    dcO
  change inner ℝ (aDs p) (aDs p) +
    ahr p * ahr p = inner ℝ p p at hsplit
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsplit
  nlinarith only [hsplit, norm_nonneg p, abs_nonneg (ahr p),
    sq_abs (ahr p), sq_nonneg ‖aDs p‖]
private noncomputable def xBO
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier) (q : U) :
    Qm (𝓡 3) (𝓡 3) U C.carrier ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨q⟩
  have hi : Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hx
    intro y hy
    exact e.right_inv hy
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
private noncomputable def xBP
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier)
    (dQ : Qm (𝓡 3) (𝓡 3) E U ∞) :
    Qm (𝓡 3) (𝓡 3) E U ∞ := by
  let e := dQ.toOpenPartialHomeomorph.restrOpen (Metric.ball 0 (1 / 2)) Metric.isOpen_ball
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := dQ.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun := dQ.symm.contMDiffOn.mono inter_subset_left }
theorem xBQ
    {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
    (N : d9 g) {R c : ℝ} (hc : |c| ≤ R)
    (adr : R + 1 < N.epsilon⁻¹)
    (U : TopologicalSpace.Opens C.carrier)
    (hU : (U : Set C.carrier) = N.region (-(R + 1)) (R + 1))
    (theta : aZ) :
    ∃ dQ : Qm (𝓡 3) (𝓡 3) E U ∞,
      dQ.source = Metric.ball 0 (1 / 2) ∧
      (∀ p ∈ Metric.ball (0 : E) (1 / 2),
        (dQ p).val = aku N theta c p) ∧
      (dQ 0).val = N.cO (theta, c) := by
  have aAW (p : E) (hp : p ∈ Metric.ball (0 : E) (1 / 2)) :
      p ∈ eU5 N c ∧ aku N theta c p ∈ U := by
    have hp' : ‖p‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hp
    have hh : |ahr p| < 1 / 2 :=
      (xBN p).trans_lt hp'
    have hsum : |ahr p + c| < R + 1 :=
      (abs_add_le _ _).trans_lt (by linarith only [hh, hc])
    have aa9 := abs_lt.mp hsum
    have hdomain : p ∈ aL0 N c := by
      change ahr p + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
      constructor <;> linarith only [aa9.1, aa9.2, adr]
    refine ⟨⟨hdomain, (lYw p).trans_lt (by linarith only [hp'])⟩, ?_⟩
    change aku N theta c p ∈ (U : Set C.carrier)
    rw [hU]
    refine ⟨chI N theta c hdomain, ?_⟩
    have yQ := bPV N (aw9 theta c p)
      ⟨mem_univ _, hdomain⟩
    change -(R + 1) < (N.dD (N.cO
      (aw9 theta c p))).2 ∧
      (N.dD (N.cO (aw9 theta c p))).2 < R + 1
    rw [yQ]
    exact aa9
  let q : U := ⟨aku N theta c 0,
    (aAW 0 (Metric.mem_ball_self (by norm_num))).2⟩
  let i := xBO U q
  let raw := (fnd N theta c).trans i.symm
  have pJO : i.target = (U : Set C.carrier) :=
    U.openPartialHomeomorphSubtypeCoe_target ⟨q⟩
  have adx : raw.source = eU5 N c ∩ aku N theta c ⁻¹' U := by
    change ((fnd N theta c).toOpenPartialHomeomorph.trans
      i.symm.toOpenPartialHomeomorph).source = _
    rw [OpenPartialHomeomorph.trans_source]
    change eU5 N c ∩ aku N theta c ⁻¹' i.target = _
    rw [pJO]
  have hsub : Metric.ball (0 : E) (1 / 2) ⊆ raw.source := by
    intro p hp
    rw [adx]
    exact aAW p hp
  let dQ := xBP U raw
  have hsource : dQ.source = Metric.ball 0 (1 / 2) := inter_eq_right.mpr hsub
  have hmap (p : E) (hp : p ∈ Metric.ball (0 : E) (1 / 2)) :
      (dQ p).val = aku N theta c p := by
    have hy : aku N theta c p ∈ i.target := by
      rw [pJO]
      exact (aAW p hp).2
    exact i.right_inv hy
  refine ⟨dQ, hsource, hmap, ?_⟩
  rw [hmap 0 (Metric.mem_ball_self (by norm_num)), cJg]
theorem pJP
    {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
    (N : d9 g) (U : TopologicalSpace.Opens C.carrier)
    (theta : aZ) (c : ℝ)
    (dQ : Qm (𝓡 3) (𝓡 3) E U ∞)
    (hsource : dQ.source = Metric.ball 0 (1 / 2))
    (hmap : ∀ p ∈ Metric.ball (0 : E) (1 / 2),
      (dQ p).val = aku N theta c p)
    {p : E} (hp : p ∈ Metric.ball 0 (1 / 2)) :
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (dQ p)).comp
        (mfderiv (𝓡 3) (𝓡 3) dQ p) =
      mfderiv (𝓡 3) (𝓡 3) (aku N theta c) p := by
  have heq : (fun y => (dQ y).val) =ᶠ[𝓝 p] aku N theta c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
    exact hmap y hy
  have hd := mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    (dQ.mdifferentiableAt (by simp) (hsource.symm ▸ hp))
  exact hd.symm.trans heq.mfderiv_eq
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.je
theorem xHq
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x v w : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x w) = g.inner x v w)
    (v : cZ) :
    D.e4 0 v v = (D.aF 0 / 3) * g.inner 0 v v := by
  let b := g.orthonormalBasis 0
  have hdim : Module.finrank ℝ (Qc (𝓡 3) (0 : cZ)) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have hunit (i : Fin (Module.finrank ℝ (Qc (𝓡 3) (0 : cZ)))) :
      g.inner 0 (b i) (b i) = 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : cZ → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have htrace : 3 * D.e4 0 v v = D.aF 0 * g.inner 0 v v := by
    calc
      _ = ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 3)
          (0 : cZ))), D.e4 0 v v := by simp [hdim]
      _ = ∑ i, D.e4 0 (b i) (b i) * g.inner 0 v v := by
        apply Finset.sum_congr rfl
        intro i _
        have h := Proofs.je.pHW D nY v (b i)
        simpa only [hunit, mul_one] using h
      _ = _ := by rw [← Finset.sum_mul]; rfl
  linarith only [htrace]
theorem xFS {g0 : k5}
    (P : bTO.{u} g0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ico 0 P.agW.flow.base.lifetime,
      ∀ v : cZ,
        (c / 3) * (P.agW.flow.metric s).inner 0 v v ≤
          (P.agW.flow.connection s).e4 0 v v := by
  obtain ⟨c, hc, apU⟩ := (Classical.choice P.eba).clO
  refine ⟨c, hc, ?_⟩
  intro s hs v
  have fUD : s < 1 := by simpa only [P.agW.aNY] using hs.2
  have hdenom : 0 < 1 - s := sub_pos.mpr fUD
  have hfloor : c ≤ c / (1 - s) := by
    apply (le_div_iff₀ hdenom).mpr
    nlinarith only [mul_nonneg hc.le hs.1]
  have hscalar := hfloor.trans (apU s hs 0)
  have d7 : 0 ≤ (P.agW.flow.metric s).inner 0 v v := by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact ((P.agW.flow.metric s).pos 0 v hv).le
  rw [xHq (P.agW.flow.connection s)
    (P.agW.apb s hs)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hscalar]) d7
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Qp M] [T3Space M] [CompactSpace M]
theorem xt8
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) {C : ℝ}
    (N : aBD (F.metric t.val) (F.connection t.val) C) :
    ∀ᶠ s : Icc a b in 𝓝 t,
      ENNReal.ofReal (C⁻¹ * sSup (range (fun x : N.carrier =>
        (F.connection s.val).aF x.val ^ (-1 / 2 : ℝ)))) <
          aog (F.metric s.val) N.carrier ∧
      aog (F.metric s.val) N.carrier <
        ENNReal.ofReal (C * sInf (range (fun x : N.carrier =>
          (F.connection s.val).aF x.val ^ (-1 / 2 : ℝ)))) := by
  let D := fun s : Icc a b => aog (F.metric s.val) N.carrier
  let L := fun s : Icc a b => C⁻¹ * sSup (range (fun x : N.carrier =>
    (F.connection s.val).aF x.val ^ (-1 / 2 : ℝ)))
  let U := fun s : Icc a b => C * sInf (range (fun x : N.carrier =>
    (F.connection s.val).aF x.val ^ (-1 / 2 : ℝ)))
  obtain ⟨hsup, hinf⟩ := xt9 hC F t N.compact
    (fun _ hx => PoincareMT.je.fWT N hx) (-1 / 2 : ℝ)
  have hL : Qv L t := continuousAt_const.mul hsup
  have hU : Qv U t := continuousAt_const.mul hinf
  obtain ⟨K, _, acM⟩ := ivE F
  let E := fun s : Icc a b => Real.exp (K * |s.val - t.val|)
  have hE : Qn E :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs))
  have hdiam (s v : Icc a b) :
      D v ≤ ENNReal.ofReal (Real.exp (K * |v.val - s.val|)) * D s := by
    have hnorm := (acM s.val s.property v.val v.property).1
    have h := (F.metric s.val).lOO (F.metric v.val)
      id N.carrier (fun _ _ => contMDiffAt_id) (Real.exp_pos (K * |v.val - s.val|))
      (fun x _ w => by
        simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using hnorm x w)
    simpa only [image_id] using h
  have hboth (s : Icc a b) :
      D s ≤ ENNReal.ofReal (E s) * D t ∧ D t ≤ ENNReal.ofReal (E s) * D s := by
    refine ⟨hdiam t s, ?_⟩
    simpa only [E, abs_sub_comm] using hdiam s t
  have hfinite : D t ≠ ⊤ := ne_of_lt (N.bvH.trans_le le_top)
  have xua : Qv (fun s : Icc a b => ENNReal.ofReal (E s * L s)) t :=
    ENNReal.continuous_ofReal.continuousAt.comp (hE.continuousAt.mul hL)
  have nW : ∀ᶠ s : Icc a b in 𝓝 t, ENNReal.ofReal (E s * L s) < D t :=
    xua.eventually_lt continuousAt_const (by
      simpa only [E, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul]
        using N.bIJ)
  have xub : Qv (fun s : Icc a b => ENNReal.ofReal (E s) * D t) t :=
    (ENNReal.continuous_mul_const hfinite).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp hE.continuousAt)
  have tW : ∀ᶠ s : Icc a b in 𝓝 t,
      ENNReal.ofReal (E s) * D t < ENNReal.ofReal (U s) :=
    xub.eventually_lt (ENNReal.continuous_ofReal.continuousAt.comp hU) (by
      simpa only [E, sub_self, abs_zero, mul_zero, Real.exp_zero,
        ENNReal.ofReal_one, one_mul] using N.bvH)
  filter_upwards [nW, tW] with s pG0 xuc
  change ENNReal.ofReal (L s) < D s ∧ D s < ENNReal.ofReal (U s)
  constructor
  · rw [ENNReal.ofReal_mul (Real.exp_pos (K * |s.val - t.val|)).le] at pG0
    by_contra hnot
    have hle : D s ≤ ENNReal.ofReal (L s) := le_of_not_gt hnot
    exact (not_lt_of_ge ((hboth s).2.trans (mul_le_mul' le_rfl hle))) pG0
  · exact (hboth s).1.trans_lt xuc
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.M04
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M]
theorem pG1 {g : RiemannianMetric 3 M}
    (D : aO g) (x : M) (A : ℝ)
    (hA : ∀ v w : Qc (𝓡 3) x,
      aO.afl g x v w → A < D.oH x v w)
    (u v : Qc (𝓡 3) x) (hlin : LinearIndependent ℝ ![u, v]) :
    A < D.oH x u v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨p, q, hp, hq, hpq, hvalue⟩ :=
    rH.jNV (M13.crx D x)
      (fun a b c d => D.awa x a b c d)
      (fun a b c d => D.ayW x a b c d) u v
      (cAr g x u v hlin)
  change g.inner x p p = 1 at hp
  change g.inner x q q = 1 at hq
  change g.inner x p q = 0 at hpq
  change D.jW x p q p q = D.oH x u v at hvalue
  have h := hA p q ⟨hp, hq, hpq⟩
  simpa only [aO.oH, hp, hq, hpq, one_mul,
    zero_pow (by decide : 2 ≠ 0), sub_zero, div_one, hvalue] using h
theorem xug [CompactSpace M]
    {J : Set ℝ} (F : bY 3 M J) (t : J) {K : Set M} (hK : Qr K)
    (A : ℝ) (hA : ∀ x ∈ K, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric t.val) x v w →
        A < (F.connection t.val).oH x v w) :
    ∃ m : ℝ, A < m ∧ ∀ᶠ s : J in 𝓝 t, ∀ x ∈ K,
      ∀ v w : Qc (𝓡 3) x,
        aO.afl (F.metric s.val) x v w →
          m ≤ (F.connection s.val).oH x v w := by
  obtain ⟨P⟩ := wI.iuY F
  let Z : Set P.carrier := P.point ⁻¹' K
  have hZ : Qr Z := (hK.isClosed.preimage P.ivF).isCompact
  let q : J → P.carrier → ℝ := fun s z =>
    (F.connection s.val).jW (P.point z) (P.left z) (P.right z)
      (P.left z) (P.right z) /
      aj1 (F.metric s.val) (P.point z) (P.left z) (P.right z)
  have hq : Qn (Function.uncurry q) := by
    have hmap : Continuous (fun p : J × P.carrier => (p.1.val, p.2)) := by fun_prop
    have h := P.gHh.comp_continuous hmap
      (fun p => ⟨p.1.property, mem_univ p.2⟩)
    exact h
  have hqt : Qn (q t) := hq.comp (continuous_const.prodMk continuous_id)
  have hstrict (z : P.carrier) (hz : z ∈ Z) : A < q t z := by
    simpa only [q, aO.oH, aj1] using
      pG1 (F.connection t.val) (P.point z) A
        (hA (P.point z) hz) (P.left z) (P.right z) (P.independent z)
  obtain ⟨q0, hq0, jG⟩ := hZ.exists_forall_le' hqt.continuousOn hstrict
  let m := (A + q0) / 2
  have hm : A < m := by dsimp only [m]; linarith
  have hmin (z : P.carrier) (hz : z ∈ Z) : m < q t z := by
    dsimp only [m]
    linarith [jG z hz]
  have iJ : ∀ᶠ s : J in 𝓝 t, ∀ z ∈ Z, m < q s z := by
    apply hZ.eventually_forall_of_forall_eventually
    intro z hz
    exact hq.continuousAt.eventually (Ioi_mem_nhds (hmin z hz))
  refine ⟨m, hm, ?_⟩
  filter_upwards [iJ] with s hs
  have kL := P.ivG K s.val m (fun z hz =>
    (le_div_iff₀ (cAr (F.metric s.val)
      (P.point z) (P.left z) (P.right z) (P.independent z))).mp (hs z hz).le)
  intro x hx v w hpair
  have h := kL x hx v w
  simpa only [aO.oH, aj1, hpair.1, hpair.2.1,
    hpair.2.2, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one, mul_one] using h
theorem xue [CompactSpace M]
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J) (t : J)
    {C : ℝ} (N : aBD (F.metric t.val) (F.connection t.val) C) :
    ∀ᶠ s : J in 𝓝 t,
      (∀ x ∈ N.carrier, ∀ v w : Qc (𝓡 3) x,
        aO.afl (F.metric s.val) x v w →
          0 < (F.connection s.val).oH x v w) ∧
      ∀ x ∈ N.carrier, ∀ v w : Qc (𝓡 3) x,
        aO.afl (F.metric s.val) x v w →
          C⁻¹ * aem (F.metric s.val) (F.connection s.val) N.carrier <
            (F.connection s.val).oH x v w := by
  have hbase : N.basepoint ∈ N.carrier := by
    rw [N.arX]
    exact mem_connectedComponent
  have hsup : 0 < aem (F.metric t.val) (F.connection t.val) N.carrier :=
    (PoincareMT.je.fWT N hbase).trans_le
      (PoincareMT.je.pEn N hbase)
  let A := C⁻¹ * aem (F.metric t.val) (F.connection t.val) N.carrier
  have hA : 0 < A := mul_pos (inv_pos.mpr N.an2) hsup
  obtain ⟨m, hm, iJ⟩ := xug
    F t N.compact A N.a6h
  have hscalar : Qn (fun s : J =>
      C⁻¹ * aem (F.metric s.val) (F.connection s.val) N.carrier) :=
    continuous_const.mul (lVP hC F N.compact)
  have aby := hscalar.continuousAt.eventually_lt continuousAt_const hm
  filter_upwards [iJ, aby] with s hs ap3
  exact ⟨fun x hx v w hp => (hA.trans hm).trans_le (hs x hx v w hp),
    fun x hx v w hp => ap3.trans_le (hs x hx v w hp)⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xuI [CompactSpace M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hD : Qn D.aF) (A : Set M) :
    aem g D A = aem g D (closure A) := by
  classical
  by_cases hA : A.Nonempty
  · have hsubset : D.aF '' A ⊆ D.aF '' closure A :=
      image_mono subset_closure
    have hb : BddAbove (D.aF '' closure A) :=
      isClosed_closure.isCompact.bddAbove_image hD.continuousOn
    have xuJ := (isLUB_iff_of_subset_of_subset_closure hsubset
      (image_closure_subset_closure_image hD)).mp (isLUB_csSup (hA.image _) (hb.mono hsubset))
    have heq := xuJ.csSup_eq ((hA.mono subset_closure).image D.aF)
    simpa only [aem, ← image_eq_range] using heq.symm
  · have jTz : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    simp only [jTz, closure_empty]
theorem pHf [CompactSpace M]
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J)
    (A : Set M) :
    Qn (fun t : J => aem (F.metric t.val) (F.connection t.val) A) := by
  have aap (t : J) : aem (F.metric t.val) (F.connection t.val) A =
      aem (F.metric t.val) (F.connection t.val) (closure A) := by
    have hD : Qn (F.connection t.val).aF := by
      have h := (hC.azp 3 M J F).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id : Qn (fun x : M => (t.val, x)))
        (fun x => ⟨t.property, mem_univ x⟩)
      exact h
    exact xuI _ _ hD A
  exact (lVP hC F isClosed_closure.isCompact).congr
    (fun t => (aap t).symm)
variable [Qi M] [Qp M] [T3Space M]
private theorem pHg {g : RiemannianMetric 3 M} (N : nJ g) :
    0 < aem g N.connection N.carrier := by
  obtain ⟨x, hx⟩ := N.aA1
  have bDp : x ∈ N.carrier := by
    rw [N.ar6] at hx
    have hclosed := interior_subset hx
    rw [N.al8] at hclosed
    exact hclosed.1
  obtain ⟨b, _, hratio⟩ := N.aKj
  have hb : BddAbove (range (fun y : N.carrier => N.connection.aF y.val)) := by
    refine ⟨b * N.connection.aF x, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hratio x bDp y.val y.property
  exact (N.ahx x bDp).trans_le (le_csSup hb ⟨⟨x, bDp⟩, rfl⟩)
theorem xuK [CompactSpace M]
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : nJ (F.metric t.val))
    (aeS : N.connection = F.connection t.val) :
    ∀ᶠ s : Icc a b in 𝓝 t,
      aog (F.metric s.val) N.carrier <
        ENNReal.ofReal (N.aan *
          aem (F.metric s.val) (F.connection s.val)
            N.carrier ^ (-1 / 2 : ℝ)) := by
  let S := fun s : Icc a b =>
    aem (F.metric s.val) (F.connection s.val) N.carrier
  let D := aog (F.metric t.val) N.carrier
  have hS : Qn S := pHf hC F N.carrier
  have aAO : 0 < S t := by
    simpa only [S, ← aeS] using pHg N
  have hold : D < ENNReal.ofReal (N.aan * S t ^ (-1 / 2 : ℝ)) := by
    simpa only [D, S, ← aeS] using N.aPT
  have ivK : D ≠ ⊤ := ne_of_lt (hold.trans_le le_top)
  have hG5 : 0 < N.aan * S t ^ (-1 / 2 : ℝ) :=
    mul_pos N.axN (Real.rpow_pos_of_pos aAO _)
  have lXg : D.toReal < N.aan * S t ^ (-1 / 2 : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal ivK ENNReal.ofReal_ne_top).mpr hold
    simpa only [ENNReal.toReal_ofReal hG5.le] using h
  obtain ⟨K, _, acM⟩ := ivE F
  let E := fun s : Icc a b => Real.exp (K * |s.val - t.val|)
  have hE : Qn E :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs))
  have hright : Qv (fun s : Icc a b => N.aan * S s ^ (-1 / 2 : ℝ)) t :=
    continuousAt_const.mul (hS.continuousAt.rpow_const (Or.inl aAO.ne'))
  have aby : ∀ᶠ s : Icc a b in 𝓝 t,
      E s * D.toReal < N.aan * S s ^ (-1 / 2 : ℝ) :=
    (hE.continuousAt.mul continuousAt_const).eventually_lt hright (by
      change E t * D.toReal < N.aan * S t ^ (-1 / 2 : ℝ)
      simpa only [E, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul] using lXg)
  filter_upwards [aby] with s hs
  have hnorm := (acM t.val t.property s.val s.property).1
  have hdiam := (F.metric t.val).lOO (F.metric s.val)
    id N.carrier (fun _ _ => contMDiffAt_id) (Real.exp_pos (K * |s.val - t.val|))
    (fun x _ v => by
      simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using hnorm x v)
  simp only [image_id] at hdiam
  apply hdiam.trans_lt
  have mo : 0 < N.aan * S s ^ (-1 / 2 : ℝ) :=
    (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg).trans_lt hs
  have hof := (ENNReal.ofReal_lt_ofReal_iff mo).mpr hs
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal ivK] at hof
  exact hof
theorem xuL [CompactSpace M]
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : nJ (F.metric t.val))
    (aeS : N.connection = F.connection t.val) :
    ∀ᶠ s : Icc a b in 𝓝 t,
      m7 (F.metric s.val) N.carrier <
        ENNReal.ofReal N.aan *
          ENNReal.ofReal (aem (F.metric s.val) (F.connection s.val)
            N.carrier ^ (-3 / 2 : ℝ)) := by
  let S := fun s : Icc a b =>
    aem (F.metric s.val) (F.connection s.val) N.carrier
  let V := m7 (F.metric t.val) N.carrier
  have hS : Qn S := pHf hC F N.carrier
  have aAO : 0 < S t := by
    simpa only [S, ← aeS] using pHg N
  have hold : V < ENNReal.ofReal (N.aan * S t ^ (-3 / 2 : ℝ)) := by
    simpa only [V, S, ← aeS, ENNReal.ofReal_mul N.axN.le]
      using N.aUB
  have ecn : V ≠ ⊤ := ne_of_lt (hold.trans_le le_top)
  have hG5 : 0 < N.aan * S t ^ (-3 / 2 : ℝ) :=
    mul_pos N.axN (Real.rpow_pos_of_pos aAO _)
  have lXg : V.toReal < N.aan * S t ^ (-3 / 2 : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal ecn ENNReal.ofReal_ne_top).mpr hold
    simpa only [ENNReal.toReal_ofReal hG5.le] using h
  obtain ⟨K, _, acM⟩ := ivE F
  let E := fun s : Icc a b => Real.exp (K * |s.val - t.val|)
  have hE : Qn E :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs))
  have hright : Qv (fun s : Icc a b => N.aan * S s ^ (-3 / 2 : ℝ)) t :=
    continuousAt_const.mul (hS.continuousAt.rpow_const (Or.inl aAO.ne'))
  have aby : ∀ᶠ s : Icc a b in 𝓝 t,
      E s ^ 3 * V.toReal < N.aan * S s ^ (-3 / 2 : ℝ) :=
    ((hE.pow 3).continuousAt.mul continuousAt_const).eventually_lt hright (by
      change E t ^ 3 * V.toReal < N.aan * S t ^ (-3 / 2 : ℝ)
      simpa only [E, sub_self, abs_zero, mul_zero, Real.exp_zero, one_pow, one_mul] using lXg)
  filter_upwards [aby] with s hs
  apply ((acM t.val t.property s.val s.property).2.2 N.carrier).trans_lt
  have mo : 0 < N.aan * S s ^ (-3 / 2 : ℝ) :=
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le 3) ENNReal.toReal_nonneg).trans_lt hs
  have hof := (ENNReal.ofReal_lt_ofReal_iff mo).mpr hs
  rw [ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le 3),
    ENNReal.ofReal_pow (Real.exp_pos _).le, ENNReal.ofReal_toReal ecn,
    ENNReal.ofReal_mul N.axN.le] at hof
  exact hof
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xwg
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A)
    (v : TangentSpace (𝓡 3) x) :
    let gQ : RiemannianMetric 3 (F.slice t).carrier :=
      M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hh))
    gQ.cV (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) ≤
        (101 / 100 : ℝ) * F.n5.metric.cV x v ∧
      F.n5.metric.cV x v ≤
        (101 / 100 : ℝ) * gQ.cV (initial.chart x)
          (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
  let gQ : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr hh))
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hxU : initial.chart x ∈ U := himage ▸ mem_image_of_mem initial.chart hx
  have hcoeff : a6Z e initial.chart 0 hzero x v v =
      gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
    rw [ect,
      fXA hU e hzero hbase hxU]
    rfl
  obtain ⟨hl, hu⟩ := fXB e initial.chart comparison jh 0 hzero hx v
  have oq : S.metric 0 = F.n5.metric := S.base.aPW
  rw [oq, hcoeff] at hl hu
  let B := F.n5.metric.inner x v v
  let V := gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
    (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
  have hB : 0 ≤ B := by
    by_cases hv : v = 0
    · simp [B, hv]
    · exact (F.n5.metric.pos x v hv).le
  have hV : 0 ≤ V := by
    dsimp only [V]
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) initial.chart x v = 0
    · simp [hv]
    · exact (gQ.pos _ _ hv).le
  change (1 - eta) * B ≤ V at hl
  change V ≤ (1 + eta) * B at hu
  have fmZ : eta * B ≤ B / 1000 := by
    have h := mul_le_mul_of_nonneg_right auU hB
    linarith only [h]
  have j4 : V ≤ (101 / 100 : ℝ) ^ 2 * B := by
    nlinarith only [hu, fmZ, hB]
  have jG : B ≤ (101 / 100 : ℝ) ^ 2 * V := by
    nlinarith only [hl, fmZ, hB]
  change Real.sqrt V ≤ (101 / 100 : ℝ) * Real.sqrt B ∧
    Real.sqrt B ≤ (101 / 100 : ℝ) * Real.sqrt V
  constructor
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hB]⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hV]⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xwk {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) (ht : t ∈ Icc (-1 : ℝ) 0)
    {B : abl} (hB : acF epsilon t B)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (v : E) :
    amj B z.1 z.2 0 v v ≤ 5 * ‖v‖ ^ 2 := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have oq : apG t 0 v v ≤ 4 * ‖v‖ ^ 2 := by
    rw [eTK]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    have htime : 2 * (1 - t) ≤ 4 := by linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_right htime hH,
      sq_nonneg (ahr v)]
  have zL : |amj B z.1 z.2 0 v v -
      apG t 0 v v| ≤ 36 * epsilon * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖amj B z.1 z.2 0 - apG t 0‖ *
          ‖v‖ * ‖v‖ :=
        (amj B z.1 z.2 0 - apG t 0).le_opNorm₂ v v
      _ ≤ (36 * epsilon) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (lXA hepsilon ht hB z hz) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have aEn : 36 * epsilon ≤ 1 := by linarith
  nlinarith [(abs_le.mp zL).2,
    mul_le_mul_of_nonneg_right aEn (sq_nonneg ‖v‖)]
theorem xwl
    {M : Type u} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g0 : RiemannianMetric 3 M} (N : d9 g0) (cQ : N.epsilon ≤ 1 / 200)
    (g : RiemannianMetric 3 M) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0)
    (lZ : acF N.epsilon t
      (fun z v w => (N.scale⁻¹ ^ 2) * oP g N.cO z v w))
    (x : M) (hx : x ∈ N.carrier) (v : Qc (𝓡 3) x) :
    g.inner x v v ≤ 10 * g0.inner x v v := by
  let Q := N.scale⁻¹ ^ 2
  have hQ : 0 < Q := pow_pos (inv_pos.mpr N.iO) 2
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  let f := aku N z.1 z.2
  have hzero : (0 : E) ∈ aL0 N z.2 := bmU N hz
  have hcoeff := fXv N g hQ z.1 z.2 hzero
  have hcoeff0 := fXv N g0 hQ z.1 z.2 hzero
  have hold : acF N.epsilon 0
      (fun z v w => Q * oP g0 N.cO z v w) :=
    N.aj0.close
  have hlocal (w : E) :
      g.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w) (mfderiv (𝓡 3) (𝓡 3) f 0 w) ≤
        10 * g0.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w)
          (mfderiv (𝓡 3) (𝓡 3) f 0 w) := by
    have hu := xwk N.epsilon_pos cQ ht lZ z hz w
    have hl := pHC N.epsilon_pos cQ
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num) hold z hz w
    rw [← hcoeff] at hu
    rw [← hcoeff0] at hl
    change Q * g.inner (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 w)
      (mfderiv (𝓡 3) (𝓡 3) f 0 w) ≤ 5 * ‖w‖ ^ 2 at hu
    change (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ Q * g0.inner (f 0)
      (mfderiv (𝓡 3) (𝓡 3) f 0 w) (mfderiv (𝓡 3) (𝓡 3) f 0 w) at hl
    apply (mul_le_mul_iff_right₀ hQ).mp
    nlinarith only [hu, hl]
  have hfzero : f 0 = x := by
    rw [show f 0 = N.cO (z.1, z.2) from cJg N z.1 z.2]
    exact bk7 N hx
  obtain ⟨e, he⟩ := chv N z.1 z.2 hzero
  have hsur : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) f 0) := by
    rw [← he]
    exact e.surjective
  obtain ⟨w, hw⟩ := hsur v
  calc
    g.inner x v v = g.inner (f 0) v v :=
      (congrArg (fun y : M => g.inner y v v) hfzero).symm
    _ ≤ 10 * g0.inner (f 0) v v := by simpa only [hw] using hlocal w
    _ = 10 * g0.inner x v v := congrArg (fun y : M => 10 * g0.inner y v v) hfzero
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem xw0
    {F : kW.{u}} {C : l5.{u}}
    {origin a : ℝ} {U : Set C.carrier}
    (e : rJ F C origin 1 (Ioc a 0) U)
    (ha : a < 0) (hU : IsOpen U) (acR : origin + a ∈ F.vO) :
    ∃ E : rJ F C origin 1 (Icc a 0) U,
      ∀ s (hs : s ∈ Ioc a 0) (hs' : s ∈ Icc a 0), ∀ x ∈ U,
        E.forward s hs' x = e.forward s hs x := by
  have hzero : (0 : ℝ) ∈ Ioc a 0 := ⟨ha, le_rfl⟩
  have horigin : origin ∈ F.vO := by
    simpa only [zero_div, add_zero] using e.afN (mem_image_of_mem _ hzero)
  obtain ⟨b, hab, hbt, hfree⟩ := rH.dpK F acR
    (show origin + a < origin by linarith only [ha])
  let c := b - origin
  have hac : a < c := by dsimp only [c]; linarith only [hab]
  have hc : c < 0 := by dsimp only [c]; linarith only [hbt]
  have hsub : Icc c 0 ⊆ Ioc a 0 :=
    fun _ hs => ⟨hac.trans_le hs.1, hs.2⟩
  let f := e.restrict hsub ordConnected_Icc (Subset.refl U)
  have lB : origin + c / 1 = b := by simp only [c, div_one, add_sub_cancel]
  have hJ : Icc (origin + a / 1) (origin + c / 1) ⊆ F.vO := by
    rw [div_one, lB]
    exact (Icc_subset_Icc le_rfl hbt.le).trans
      (F.aJc.out acR horigin)
  have aGM : Disjoint F.lG
      (Ioc (origin + a / 1) (origin + c / 1)) := by
    simpa only [div_one, c, add_sub_cancel] using hfree
  obtain ⟨E, hE⟩ := wI.fmO
    f hU hc.le hac hJ aGM
  refine ⟨E, ?_⟩
  intro s hs hs' x hx
  apply PoincareMT.je.fXl E e hs.2
    (fun _ ht => ⟨hs'.1.trans ht.1, ht.2⟩)
    (fun _ ht => ⟨hs.1.trans_le ht.1, ht.2⟩) x hx x hx
  exact hE 0 ⟨hc.le, le_rfl⟩ ⟨ha.le, le_rfl⟩ x
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "B" => E →L[ℝ] E →L[ℝ] ℝ
theorem xxp
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {length : ℝ} {center : cZ} (N : ah5 length center)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-length) length)
    (htip : N.coordinate (q, s) = 0) :
    ∃ (g1 : RiemannianMetric 3 E) (D1 : aO g1) (W : Set E),
      IsOpen W ∧ lN.wP.symm (0, s) ∈ W ∧
      (∀ z ∈ W, ∀ i j : Fin 3,
        g1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        vh (oP g N.coordinate)
          (chartAt E2 q) (lN.wP z) i j) ∧
      (∀ u v : E,
        D1.e4 (lN.wP.symm (0, s)) u u *
            g1.inner (lN.wP.symm (0, s)) v v =
          D1.e4 (lN.wP.symm (0, s)) v v *
            g1.inner (lN.wP.symm (0, s)) u u) := by
  let p := lN.wP.symm ((0, s) : n6)
  let f := N.coordinate ∘ lN.ak1 q
  let U : Set E := {z | (lN.wP z).2 ∈ Ioo (-length) length}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)
  have hp : p ∈ U := by
    simpa only [U, mem_ofPred_eq, p, ContinuousLinearEquiv.apply_symm_apply] using hs
  have hf (z : E) (hz : z ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z :=
    N.fWo q hz
  have hi (z : E) (hz : z ∈ U) : (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible :=
    N.fmu q hz
  obtain ⟨g1, D1, W, hW, hpW, hWU, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun z hz => (g.aii (hf z hz)).contDiffWithinAt)
      (fun z _ u v => g.symm (f z) _ _)
      (fun z hz v hv => by
        apply g.pos (f z)
        intro h
        apply hv
        exact (hi z hz).injective (h.trans (map_zero _).symm))
  have hm : ∀ᶠ z in 𝓝 p, ∀ u v : E, g1.inner z u v =
      g.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) := by
    filter_upwards [hW.mem_nhds hpW] with z hz u v
    exact congrArg (fun A : B => A u v) (hcoeff z hz)
  have hfp : f p = 0 := by
    have hc : lN.ak1 q p = (q, s) := by
      change ((chartAt E2 q).symm (lN.wP p).1,
        (lN.wP p).2) = _
      dsimp only [p]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext
      · have h := (chartAt E2 q).left_inv (mem_chart_source E2 q)
        simpa only [lN.aLa] using h
      · rfl
    simpa only [f, Function.comp_apply, hc] using htip
  refine ⟨g1, D1, W, hW, hpW, ?_, ?_⟩
  · intro z hz i j
    have h := congrArg (fun A : B =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) (hcoeff z hz)
    exact h.trans (N.gGv g q (hWU hz) i j)
  · let A := mfderiv (𝓡 3) (𝓡 3) f p
    have d7 (u v : E) : g1.inner p u v = g.inner 0 (A u) (A v) := by
      have h := hm.self_of_nhds u v
      change g1.inner p u v = g.inner (f p) (A u) (A v) at h
      rwa [hfp] at h
    have asQ (u v : E) : D1.e4 p u v = D.e4 0 (A u) (A v) := by
      have h := D1.ewE D (hf p hp)
        (Filter.mem_of_superset (hU.mem_nhds hp) hi) hm u v
      change D1.e4 p u v = D.e4 (f p) (A u) (A v) at h
      rwa [hfp] at h
    intro u v
    change D1.e4 p u u * g1.inner p v v = D1.e4 p v v * g1.inner p u u
    rw [asQ, asQ, d7, d7]
    exact pHW D nY (A u) (A v)
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [CompactSpace M]
theorem pG3
    (g h : RiemannianMetric 3 M) (Dg : aO g) (Dh : aO h)
    (x : M) {r s A c m eta : ℝ} (hr : 0 < r) (hs : 0 < s)
    (pG4 : aem g Dg (g.ball x r) = r⁻¹ ^ 2)
    (xuk : aem h Dh (h.ball x s) = s⁻¹ ^ 2)
    (hA : 1 ≤ A) (hc : 1 < c) (_hm : 0 < m)
    (hcenter : m ≤ Dg.aF x)
    (hdist : ∀ y : M, h.edist x y ≤ ENNReal.ofReal A * g.edist x y)
    (hscalar : ∀ y : M, Dg.aF y ≤ Dh.aF y + eta)
    (jh : eta ≤ m * (1 - c⁻¹ ^ 2)) :
    s ≤ A * c * r := by
  have agt : 0 < A := zero_lt_one.trans_le hA
  have hcpos : 0 < c := zero_lt_one.trans hc
  have a6y : 0 < c⁻¹ := inv_pos.mpr hcpos
  have xul : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  have xg : 0 < 1 - c⁻¹ ^ 2 := by nlinarith
  have hx : x ∈ g.ball x r := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hb (D : aO g) : BddAbove (D.aF '' g.ball x r) :=
    (isCompact_univ.bddAbove_image (nD.atH D).continuous.continuousOn).mono
      (image_mono (subset_univ _))
  have eUT : BddAbove (Dh.aF '' h.ball x s) :=
    (isCompact_univ.bddAbove_image (nD.atH Dh).continuous.continuousOn).mono
      (image_mono (subset_univ _))
  have hfloor : m ≤ r⁻¹ ^ 2 := by
    have h := hcenter.trans (le_csSup (hb Dg) (mem_image_of_mem Dg.aF hx))
    simpa only [← pG4, aem, image_eq_range] using h
  by_contra hnot
  have abo : A * c * r < s := lt_of_not_ge hnot
  have hAr : A * r < s := by
    have h := mul_lt_mul_of_pos_left hc (mul_pos agt hr)
    nlinarith
  have ahJ : g.ball x r ⊆ h.ball x s := by
    intro y hy
    have hle : h.edist x y ≤ ENNReal.ofReal (A * r) :=
      (hdist y).trans (by
        rw [ENNReal.ofReal_mul agt.le]
        exact mul_le_mul' le_rfl (show g.edist x y ≤ ENNReal.ofReal r from hy.le))
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hAr)
  have hsup : r⁻¹ ^ 2 ≤ s⁻¹ ^ 2 + eta := by
    rw [← pG4, aem, ← image_eq_range]
    apply csSup_le ⟨Dg.aF x, mem_image_of_mem Dg.aF hx⟩
    rintro _ ⟨y, hy, rfl⟩
    have hnew := le_csSup eUT (mem_image_of_mem Dh.aF (ahJ hy))
    have dUJ : Dh.aF y ≤ s⁻¹ ^ 2 := by
      simpa only [← xuk, aem, image_eq_range] using hnew
    exact (hscalar y).trans (add_le_add dUJ le_rfl)
  have yJ : eta ≤ r⁻¹ ^ 2 * (1 - c⁻¹ ^ 2) :=
    jh.trans (mul_le_mul_of_nonneg_right hfloor xg.le)
  have hsq : ((c * r)⁻¹) ^ 2 ≤ (s⁻¹) ^ 2 := by
    rw [mul_inv, mul_pow]
    nlinarith
  have hinv := (sq_le_sq₀ (inv_nonneg.mpr (mul_pos hcpos hr).le)
    (inv_nonneg.mpr hs.le)).mp hsq
  have tO : s ≤ c * r := (inv_le_inv₀ (mul_pos hcpos hr) hs).mp hinv
  have xum : c * r ≤ A * c * r := by
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hA (mul_pos hcpos hr).le
  exact abo.not_ge (tO.trans xum)
variable [Qi M] [Qp M] [T3Space M]
theorem xun
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : nJ (F.metric t.val))
    (aeS : N.connection = F.connection t.val) {Lambda : ℝ} (aA9 : 1 < Lambda) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ y ∈ N.core, ∀ r : ℝ, 0 < r →
      aem (F.metric s.val) (F.connection s.val)
        ((F.metric s.val).ball y r) = r⁻¹ ^ 2 →
      r ≤ Lambda * N.ajj y ∧ N.ajj y ≤ Lambda * r := by
  obtain ⟨m, hm, _, _, _, jG, _⟩ := gHD N
  rw [aeS] at jG
  let c := Real.sqrt Lambda
  have hc : 1 < c := by
    apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr
    simpa only [one_pow] using aA9
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hcc : c * c = Lambda := by
    simpa only [← pow_two] using Real.sq_sqrt (zero_lt_one.trans aA9).le
  have a6y : 0 < c⁻¹ := inv_pos.mpr hcpos
  have xul : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  have xg : 0 < 1 - c⁻¹ ^ 2 := by nlinarith
  let eta := min (m / 2) ((m / 2) * (1 - c⁻¹ ^ 2))
  have jh : 0 < eta := lt_min (half_pos hm) (mul_pos (half_pos hm) xg)
  have dEX : eta ≤ m / 2 := min_le_left _ _
  have a5R : eta ≤ (m / 2) * (1 - c⁻¹ ^ 2) := min_le_right _ _
  have xuo : eta ≤ m * (1 - c⁻¹ ^ 2) :=
    a5R.trans (mul_le_mul_of_nonneg_right (by linarith) xg.le)
  have hscalar := lXa hC F isCompact_univ t jh
  obtain ⟨K, _, acM⟩ := ivE F
  have hE : Qn (fun s : Icc a b => Real.exp (K * |s.val - t.val|)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs))
  have d7 : ∀ᶠ s : Icc a b in 𝓝 t, Real.exp (K * |s.val - t.val|) < c :=
    hE.continuousAt.eventually (Iio_mem_nhds (by
      simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero] using hc))
  filter_upwards [hscalar, d7] with s hs dbq
  intro y hy r hr hnorm
  have gx9 : y ∈ N.carrier := by
    rw [N.ar6] at hy
    have hclosed := interior_subset hy
    rw [N.al8] at hclosed
    exact hclosed.1
  have xup : m / 2 ≤ (F.connection s.val).aF y := by
    have hdiff := (abs_lt.mp (hs y (mem_univ y))).1
    linarith [jG y gx9]
  have pG5 : aem (F.metric t.val) (F.connection t.val)
      ((F.metric t.val).ball y (N.ajj y)) = (N.ajj y)⁻¹ ^ 2 := by
    simpa only [← aeS] using N.a28 y hy
  have hdist (x z : M) :
      (F.metric s.val).edist x z ≤ ENNReal.ofReal c * (F.metric t.val).edist x z :=
    ((acM t.val t.property s.val s.property).2.1 x z).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal dbq.le) le_rfl)
  have xuq (x z : M) :
      (F.metric t.val).edist x z ≤ ENNReal.ofReal c * (F.metric s.val).edist x z := by
    have h := (acM s.val s.property t.val t.property).2.1 x z
    rw [abs_sub_comm t.val s.val] at h
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal dbq.le) le_rfl)
  constructor
  · have h := pG3 (F.metric t.val) (F.metric s.val)
      (F.connection t.val) (F.connection s.val) y (N.aOC y hy) hr
      pG5 hnorm hc.le hc hm (jG y gx9) (hdist y)
      (fun z => by have h := (abs_lt.mp (hs z (mem_univ z))).1; linarith) xuo
    simpa only [hcc] using h
  · have h := pG3 (F.metric s.val) (F.metric t.val)
      (F.connection s.val) (F.connection t.val) y hr (N.aOC y hy)
      hnorm pG5 hc.le hc (half_pos hm) xup (xuq y)
      (fun z => by have h := (abs_lt.mp (hs z (mem_univ z))).2; linarith) a5R
    simpa only [hcc] using h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.Proofs.je
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem lX5 (c : M) (v : EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (fun y ↦ e.symmL ℝ y v)) e.baseSet := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  apply (M04.avC (e.symmL ℝ c v)).congr
  intro y hy
  apply congrArg (Bundle.TotalSpace.mk y)
  change e.symmL ℝ y v = e.symm y (e ⟨c, e.symmL ℝ c v⟩).2
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hc,
    e.continuousLinearMapAt_symmL hc, e.symmL_apply hy]
theorem xxC (g : RiemannianMetric n M)
    (c : M) (i j : Fin n) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
    ContinuousOn (fun y ↦ M04.aXd g y (e.symmL ℝ y) i j) e.baseSet := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (g.inner y).bilinearComp (e.symmL ℝ y) (e.symmL ℝ y)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : M → E →L[ℝ] E := fun y ↦ M04.aSO g y (e.symmL ℝ y)
  have hB : ContinuousOn B e.baseSet := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact ((lX5 c v).inner_bundle
      (lX5 c w)).continuousOn
  have hA : ContinuousOn A e.baseSet := continuousOn_const.clm_comp hB
  change ContinuousOn (fun y ↦ inner ℝ (b0 i) ((A y).inverse (b0 j))) e.baseSet
  intro y hy
  let ep := (e.continuousLinearEquivAt ℝ y hy).symm
  have hep : ep.toContinuousLinearMap = e.symmL ℝ y :=
    e.symm_continuousLinearEquivAt_eq' hy
  have hInv : (A y).IsInvertible := by
    have h := M04.c0v g y ep
    rwa [hep] at h
  have hAi : ContinuousWithinAt (fun z ↦ (A z).inverse) e.baseSet y :=
    (hInv.contDiffAt_map_inverse (n := ∞)).continuousAt.comp_continuousWithinAt (hA y hy)
  exact continuousWithinAt_const.inner (hAi.clm_apply continuousWithinAt_const)
theorem xxD (g : RiemannianMetric n M) {r : ℕ}
    (T : ℝ → r6 n M r)
    (hT : ∀ s, vX (T s))
    (aLS : ∀ U : Set M, IsOpen U →
      ∀ X : Fin r → (y : M) → Qc (𝓡 n) y,
        (∀ i, Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (X i)) U) →
        Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ X i p.2)) (J ×ˢ U)) :
    Qg (fun p : ℝ × M ↦ (g.acp (T p.1) p.2) ^ 2) (J ×ˢ univ) := by
  classical
  intro p0 hp0
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) p0.2
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let V := J ×ˢ e.baseSet
  let C (a : Fin r → Fin n) := fun p : ℝ × M ↦
    T p.1 p.2 (fun j ↦ e.symmL ℝ p.2 (b0 (a j)))
  let H := fun p : ℝ × M ↦ ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
    C a p * C b p * ∏ j : Fin r, M04.aXd g p.2 (e.symmL ℝ p.2) (a j) (b j)
  have hc : p0.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hC (a : Fin r → Fin n) : Qg (C a) V :=
    (aLS e.baseSet e.open_baseSet (fun j y ↦ e.symmL ℝ y (b0 (a j)))
      (fun j ↦ lX5 p0.2 (b0 (a j)))).continuousOn
  have hG (i j : Fin n) : Qg
      (fun p : ℝ × M ↦ M04.aXd g p.2 (e.symmL ℝ p.2) i j) V :=
    (xxC g p0.2 i j).comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hH : Qg H V := by
    apply continuousOn_finsetSum
    intro a _
    apply continuousOn_finsetSum
    intro b _
    apply (hC a |>.mul (hC b)).mul
    apply continuousOn_finsetProd
    intro j _
    exact hG (a j) (b j)
  have hnorm : Qg (fun p : ℝ × M ↦ (g.acp (T p.1) p.2) ^ 2) V := by
    apply hH.congr
    intro p hp
    let ep := (e.continuousLinearEquivAt ℝ p.2 hp.2).symm
    have hep : ep.toContinuousLinearMap = e.symmL ℝ p.2 :=
      e.symm_continuousLinearEquivAt_eq' hp.2
    have hev (v : E) : ep v = e.symmL ℝ p.2 v :=
      congrArg (fun L : E →L[ℝ] Qc (𝓡 n) p.2 ↦ L v) hep
    have h := M04.fMm g (T p.1) p.2 ((hT p.1).1 p.2) ep
    change (g.acp (T p.1) p.2) ^ 2 =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        T p.1 p.2 (fun j ↦ ep (b0 (a j))) * T p.1 p.2 (fun j ↦ ep (b0 (b j))) *
          ∏ j, M04.aXd g p.2 ep.toContinuousLinearMap (a j) (b j) at h
    rw [hep] at h
    have aLJ (a : Fin r → Fin n) : T p.1 p.2 (fun j ↦ ep (b0 (a j))) = C a p := by
      apply congrArg (T p.1 p.2)
      funext j
      exact hev (b0 (a j))
    simpa only [aLJ] using h
  apply (hnorm p0 ⟨hp0.1, hc⟩).mono_of_mem_nhdsWithin
  exact nhdsWithin_prod self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds hc))
theorem xt7 (g : RiemannianMetric n M)
    (D : aO g) {r : ℕ} (T : ℝ → r6 n M r)
    (hT : ∀ s, vX (T s))
    (aLS : ∀ U : Set M, IsOpen U →
      ∀ X : Fin r → (y : M) → Qc (𝓡 n) y,
        (∀ i, Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (X i)) U) →
        Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ X i p.2)) (J ×ˢ U))
    (k : ℕ) :
    Qg (fun p : ℝ × M ↦ ∑ j ∈ Finset.range (k + 1),
      (g.acp (D.aaC (T p.1) j) p.2) ^ 2)
      (J ×ˢ univ) := by
  apply continuousOn_finsetSum
  intro j _
  have hsmooth (s : ℝ) (m : ℕ) :
      vX (D.aaC (T s) m) := by
    induction m with
    | zero => exact hT s
    | succ m ih => exact M04.aBA D ih
  exact xxD g (fun s ↦ D.aaC (T s) j)
    (fun s ↦ hsmooth s j)
    (fun U hU X hX ↦ xxE D hT aLS j hU hX)
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem pEq (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (F : kW.{u}) (t : ℝ) (p q z : (F.slice t).carrier),
        q ∈ connectedComponent p → z ∈ connectedComponent p →
        (C / 6) * (F.connection t).aF q ≤
          (F.connection t).aF p →
        ajR F t z F.parameters.epsilon C →
        bhI (F.metric t) (F.connection t) z B := by
  let A := M45.pEr.{u}
  let B := max 1 (max C (max A.dER A.dUE))
  have hC : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have ach : A.dER ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have aeV : A.dUE ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _), ?_⟩
  intro F t p q z hq hz o8 ae8
  have hmono {a : ℝ} (ha : a ≤ B)
      (h : bhI (F.metric t) (F.connection t) z a) :
      bhI (F.metric t) (F.connection t) z B :=
    ⟨h.1,
      h.2.1.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h.1.le _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))⟩
  cases ae8 with
  | b9 N hcenter =>
      have h := A.b9 (F.metric t) (F.connection t) N.b9
        (N.aaX.le.trans F.parameters.a3g)
      rw [hcenter] at h
      exact hmono ach h
  | cap N _ hconstant aeS eoI =>
      have ca6 : z ∈ N.carrier := by
        rw [N.ar6] at eoI
        have hclosed := interior_subset eoI
        rw [N.al8] at hclosed
        exact hclosed.1
      have hR := N.ahx z ca6
      obtain ⟨pEs, e8B, oR⟩ := N.aND
      obtain ⟨pEt, eTO, aoC⟩ := N.aUC
      have hg := oR z ca6
      have he := aoC z ca6
      rw [aeS] at hR hg he
      exact ⟨hR,
        hg.trans (mul_le_mul_of_nonneg_right
          ((e8B.le.trans hconstant).trans hC) (Real.rpow_nonneg hR.le _)),
        he.trans (mul_le_mul_of_nonneg_right
          ((eTO.le.trans hconstant).trans hC) (sq_nonneg _))⟩
  | component N ca6 =>
      have cbq : z ∈ connectedComponent N.basepoint := by
        rwa [← N.arX]
      have xO : N.carrier = connectedComponent p :=
        N.arX.trans ((connectedComponent_eq cbq).trans
          (connectedComponent_eq hz).symm)
      have hpN : p ∈ N.carrier := xO.symm ▸ mem_connectedComponent
      have hqN : q ∈ N.carrier := xO.symm ▸ hq
      exact (not_lt_of_ge o8 (pEo N hqN hpN)).elim
  | round N ca6 =>
      exact hmono aeV (A.round (F.metric t) (F.connection t)
        F.parameters.epsilon N F.parameters.a3g z ca6)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
theorem xl2
    {F : kW.{u}} {origin C Q : ℝ} {I : Set ℝ}
    (N : aBD (F.metric origin) (F.connection origin) (2 * C))
    {x : (F.slice origin).carrier} (hx : x ∈ N.carrier)
    (hxQ : (F.connection origin).aF x = Q)
    (U : TopologicalSpace.Opens (F.slice origin).carrier)
    (hU : (U : Set (F.slice origin).carrier) = N.carrier)
    (e : rJ F (F.slice origin) origin 1 I U)
    (s : ℝ) (hs : s ∈ I)
    (baf : ∀ y ∈ U, ∀ v : Qc (𝓡 3) y,
      e.abL s hs y v v ≤ 2 * (F.metric origin).inner y v v) :
    aog (F.metric (origin + s / 1)) (e.forward s hs '' (U : Set _)) <
      ENNReal.ofReal (4 * C / Real.sqrt Q) := by
  have hQ : 0 < Q := hxQ ▸ fWT N hx
  have hbound : ∀ y ∈ U, ∀ v : Qc (𝓡 3) y,
      (F.metric (origin + s / 1)).cV (e.forward s hs y)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) y v) ≤
          2 * (F.metric origin).cV y v := by
    intro y hy v
    have afR := baf y hy v
    simp only [rJ.abL, one_mul] at afR
    have hnonneg : 0 ≤ (F.metric origin).inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((F.metric origin).pos y v hv).le
    change Real.sqrt _ ≤ 2 * Real.sqrt _
    calc
      _ ≤ Real.sqrt (4 * (F.metric origin).inner y v v) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hmap := (F.metric origin).gFR
    (F.metric (origin + s / 1)) (e.forward s hs) U.isOpen
    ((e.aa6 s hs).of_le (by simp)) (by norm_num : (0 : ℝ) < 2) hbound
  have hdiam := lVC N hx
  rw [← hU] at hdiam
  rw [hxQ] at hdiam
  have aao : (2 * C) * Q ^ (-1 / 2 : ℝ) = 2 * C / Real.sqrt Q := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    exact hQ.le
  rw [aao] at hdiam
  have hstrict := ENNReal.mul_lt_mul_right
    (show (ENNReal.ofReal 2) ≠ 0 by norm_num) ENNReal.ofReal_ne_top hdiam
  have hvalue : ENNReal.ofReal 2 * ENNReal.ofReal (2 * C / Real.sqrt Q) =
      ENNReal.ofReal (4 * C / Real.sqrt Q) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  exact hmap.trans_lt (hstrict.trans_eq hvalue)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xmb
    (P : cnA.{u})
    (rescale : avd.{u} 3)
    (K a : ℝ) (hK : 0 < K) (ha : 0 < a) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ (s t H : ℝ), s < t → 0 < H →
      ∀ (F : bY 3 M (Icc s t)) (p : M),
        Qr (closure ((F.metric s).ball p (a / Real.sqrt H))) →
        (∀ u ∈ Icc s t, ∀ x ∈ (F.metric s).ball p (a / Real.sqrt H),
          (F.connection u).iQ x ≤ K * H) →
        (∀ u ∈ Icc s t, ∀ x ∈ (F.metric s).ball p (a / Real.sqrt H),
          -H ≤ (F.connection u).aF x) →
        (∀ x ∈ (F.metric s).ball p (a / Real.sqrt H),
          3 * H / 4 ≤ (F.connection s).aF x) →
        H * (t - s) ≤ tau → H / 4 ≤ (F.connection t).aF p := by
  obtain ⟨tau, kB, btj, aSc⟩ := pEw P K a hK ha
  refine ⟨tau, kB, btj, ?_⟩
  intro M _ _ _ _ _ s t H hst hH F p hcompact acn hfloor z5 tO
  let I : mO := {
    domain := Icc s t
    ordConnected := ordConnected_Icc
    nontrivial := F.nontrivial
  }
  obtain ⟨R⟩ := rescale.a4h M I F H hH s
  let T := H * (t - s)
  have hT : 0 < T := mul_pos hH (sub_pos.mpr hst)
  have lB (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      am6 H s u ∈ Icc s t := by
    dsimp only [am6]
    constructor
    · linarith [div_nonneg hu.1 hH.le]
    · have hd : u / H ≤ t - s := (div_le_iff₀ hH).2 (by
        have h := hu.2
        dsimp only [T] at h
        nlinarith)
      linarith
  have hsub : Icc (0 : ℝ) T ⊆ (alD H hH s I).domain := by
    intro u hu
    exact (a4i H hH s I u).2 (lB u hu)
  let G : bY 3 M (Icc 0 T) := {
    metric := R.flow.metric
    connection := R.flow.connection
    interval := ordConnected_Icc
    nontrivial := ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
    smooth := R.flow.smooth.mono (Set.prod_mono hsub Subset.rfl)
    equation := fun u hu x v w => (R.flow.equation u (hsub hu) x v w).mono hsub
  }
  have hscalar (u : ℝ) (x : M) :
      (G.connection u).aF x =
        (F.connection (am6 H s u)).aF x / H := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      M13.bgV _ _ (Diffeomorph.refl (𝓡 3) M ∞)
        H hH (R.bkE u) (F.connection _) (R.flow.connection u) x
  have hnorm (u : ℝ) (x : M) :
      (G.connection u).iQ x =
        (F.connection (am6 H s u)).iQ x / H := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      M13.b4W _ _ (Diffeomorph.refl (𝓡 3) M ∞)
        H hH (R.bkE u) (F.connection _) (R.flow.connection u) x
  have aao : Real.sqrt H * (a / Real.sqrt H) = a := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hH)]
  have hball : (G.metric 0).ball p a = (F.metric s).ball p (a / Real.sqrt H) := by
    have hb := M13.homothety_ball_image _ _ (Diffeomorph.refl (𝓡 3) M ∞)
      H hH (R.bkE 0) p (a / Real.sqrt H)
    simpa only [Diffeomorph.coe_refl, Set.image_id', id_eq,
      am6, zero_div, add_zero, aao] using hb.symm
  have xmc : Qr (closure ((G.metric 0).ball p a)) := by
    rw [hball]
    exact hcompact
  have xmd : ∀ u ∈ Icc 0 T, ∀ x ∈ (G.metric 0).ball p a,
      (G.connection u).iQ x ≤ K := by
    intro u hu x hx
    rw [hnorm]
    exact (div_le_iff₀ hH).2 (acn _ (lB u hu) x (hball ▸ hx))
  have xme : ∀ u ∈ Icc 0 T, ∀ x ∈ (G.metric 0).ball p a,
      -1 ≤ (G.connection u).aF x := by
    intro u hu x hx
    rw [hscalar]
    apply (le_div_iff₀ hH).2
    simpa only [neg_one_mul] using hfloor _ (lB u hu) x (hball ▸ hx)
  have xmf : ∀ x ∈ (G.metric 0).ball p a,
      3 / 4 ≤ (G.connection 0).aF x := by
    intro x hx
    rw [hscalar, show am6 H s 0 = s from by simp [am6]]
    apply (le_div_iff₀ hH).2
    linarith [z5 x (hball ▸ hx)]
  have hfinal := aSc M T hT G p xmc xmd xme xmf T
    ⟨hT.le, le_min le_rfl tO⟩
  rw [hscalar] at hfinal
  have j6 : am6 H s T = t := by
    dsimp only [T, am6]
    field_simp
    ring
  rw [j6] at hfinal
  have := (le_div_iff₀ hH).1 hfinal
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem gHc
    {F : kW.{u}}
    {C : l5.{u}} {origin scale c d : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Icc c 0) U)
    (hU : IsOpen U) (hc : c ≤ 0) (_hdc : d < c)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hd : (F.event (origin + c / scale) hT).kQ ≤ origin + d / scale)
    (hret : e.forward c ⟨le_rfl, hc⟩ '' U ⊆
      interior (F.event (origin + c / scale) hT).at5) :
    ∃ E : rJ F C origin scale (Icc d 0) U,
      ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc d 0) x,
        E.forward s hs' x = e.forward s hs x := by
  classical
  let event := F.event (origin + c / scale) hT
  let abT := rH.dTQ event.abT
  let bridge := (rH.aWD e hU c ⟨le_rfl, hc⟩).trans abT.symm
  have bix : bridge.source = U := by
    change U ∩ (e.forward c ⟨le_rfl, hc⟩) ⁻¹' interior event.at5 = U
    exact inter_eq_left.mpr (fun x hx => hret (mem_image_of_mem _ hx))
  have lVQ (x : C.carrier) (hx : x ∈ U) :
      bridge x ∈ interior event.acu :=
    abT.map_target (hret (mem_image_of_mem _ hx))
  have lVR (x : C.carrier) (hx : x ∈ U) :
      event.abT.map (bridge x) = e.forward c ⟨le_rfl, hc⟩ x :=
    abT.right_inv (hret (mem_image_of_mem _ hx))
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right e.iO).mpr hst) origin
  have b6V (s : ℝ) (hds : d ≤ s) (hsc : s < c) :
      origin + s / scale ∈ Ico event.kQ (origin + c / scale) :=
    ⟨hd.trans (lB.monotone hds), lB hsc⟩
  let chart (s : ℝ) (hs : s ∈ Icc d 0) :
      Qm (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hcs : c ≤ s then rH.aWD e hU s ⟨hcs, hs.2⟩
    else bridge.trans (event.abr
      ⟨origin + s / scale, b6V s hs.1 (lt_of_not_ge hcs)⟩).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Icc d 0) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change bridge.source ∩ bridge ⁻¹' (univ : Set (F.slice event.kQ).carrier) = U
      simp only [preimage_univ, inter_univ, bix]
  have hold (s : ℝ) (hs : s ∈ Icc d 0) (hcs : c ≤ s) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hcs, hs.2⟩ x := by
    dsimp only [chart]
    rw [dif_pos hcs]
    rfl
  have hnew (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c) (x : C.carrier) :
      chart s hs x = event.abr
        ⟨origin + s / scale, b6V s hs.1 hsc⟩ (bridge x) := by
    dsimp only [chart]
    rw [dif_neg (not_le_of_gt hsc)]
    rfl
  have fWV (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c)
      (hS : origin + s / scale ∈ F.lG) : s = d := by
    apply le_antisymm _ hs.1
    by_contra hsd
    exact Set.disjoint_left.mp (pEJ F hT) hS
      ⟨hd.trans_lt (lB (lt_of_not_ge hsd)), lB hsc⟩
  have iuT (s : ℝ) (hcs : c < s)
      (hS : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier]
      (t : ℝ) (htc : t < c)
      (ht' : origin + t / scale ∈ Ico
        (F.event (origin + s / scale) hS).kQ (origin + s / scale)) : False :=
    Set.disjoint_left.mp (pEJ F hS) hT
      ⟨ht'.1.trans_lt (lB htc), lB hcs⟩
  have hprefix : Icc 0 (origin + c / scale) ⊆ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
  let E : rJ F C origin scale (Icc d 0) U := {
    iO := e.iO
    aJd := ordConnected_Icc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hcs : c ≤ s
      · exact e.afN (mem_image_of_mem _ ⟨hcs, hs.2⟩)
      · have ht := b6V s hs.1 (lt_of_not_ge hcs)
        exact hprefix ⟨event.ayz.trans ht.1, ht.2.le⟩
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := by
      intro s hs x hx
      exact (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      intro s hs y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro a b hab hJ hfree s hs t ht hs' ht' x hx
      by_cases hcs : c ≤ s
      · by_cases hct : c ≤ t
        · rw [hold s hs hcs x, hold t ht hct x]
          exact e.aNd a b hab hJ hfree
            s ⟨hcs, hs.2⟩ t ⟨hct, ht.2⟩ hs' ht' x hx
        · exact (Set.disjoint_left.mp hfree hT
            ⟨ht'.1.trans_lt (lB (lt_of_not_ge hct)),
              (lB.monotone hcs).trans hs'.2⟩).elim
      · by_cases hct : c ≤ t
        · exact (Set.disjoint_left.mp hfree hT
            ⟨hs'.1.trans_lt (lB (lt_of_not_ge hcs)),
              (lB.monotone hct).trans ht'.2⟩).elim
        · rw [hnew s hs (lt_of_not_ge hcs) x, hnew t ht (lt_of_not_ge hct) x]
          exact F.cH5 _ hT a b hab hJ hfree
            _ _ hs' ht' (b6V s hs.1 (lt_of_not_ge hcs))
            (b6V t ht.1 (lt_of_not_ge hct)) (bridge x)
    bcA := by
      intro s hs hS _ aXo
      by_cases hcs : c ≤ s
      · rintro _ ⟨x, hx, rfl⟩
        rw [hold s hs hcs x]
        rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          exact hret (mem_image_of_mem _ hx)
        · exact e.bcA s ⟨hcs, hs.2⟩ hS
            ⟨c, ⟨le_rfl, hc⟩, hlt⟩ (mem_image_of_mem _ hx)
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        obtain ⟨t, ht, hts⟩ := aXo
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
    aVR := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hcs : c ≤ s
      · rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          rw [hnew t ht hts x, Diffeomorph.symm_apply_apply]
          exact lVQ x hx
        · by_cases hct : c ≤ t
          · rw [hold t ht hct x]
            exact e.aVR s ⟨hcs, hs.2⟩ hS
              t ⟨hct, ht.2⟩ ht' x hx
          · exact (iuT s hlt hS t (lt_of_not_ge hct) ht').elim
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
    aY5 := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hcs : c ≤ s
      · rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          rw [hnew t ht hts x, Diffeomorph.symm_apply_apply, hold c hs le_rfl x]
          exact lVR x hx
        · by_cases hct : c ≤ t
          · rw [hold t ht hct x, hold s hs hcs x]
            exact e.aY5 s ⟨hcs, hs.2⟩ hS
              t ⟨hct, ht.2⟩ ht' x hx
          · exact (iuT s hlt hS t (lt_of_not_ge hct) ht').elim
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
  }
  exact ⟨E, fun s hs hs' x => hold s hs' hs.1 x⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem jSQ
    (P : alX.{u}) {F : kW.{u}}
    {C : l5.{u}} {origin a : ℝ} (ha : a < 0)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (e : rJ F C origin 1 (Icc a 0) U) :
    ∃ G : bY 3 U (Ioc (origin + a) origin),
      ∀ (s : ℝ) (hs : s ∈ Ioc a 0) (x : U),
        (∀ v w : Qc (𝓡 3) x,
          (F.metric (origin + s / 1)).inner (e.forward s ⟨hs.1.le, hs.2⟩ x.val)
            (mfderiv (𝓡 3) (𝓡 3)
              (fun y : U => e.forward s ⟨hs.1.le, hs.2⟩ y.val) x v)
            (mfderiv (𝓡 3) (𝓡 3)
              (fun y : U => e.forward s ⟨hs.1.le, hs.2⟩ y.val) x w) =
                (G.metric (origin + s / 1)).inner x v w) ∧
        (G.connection (origin + s / 1)).aF x =
          (F.connection (origin + s / 1)).aF
            (e.forward s ⟨hs.1.le, hs.2⟩ x.val) ∧
        (G.connection (origin + s / 1)).iQ x =
          (F.connection (origin + s / 1)).iQ
            (e.forward s ⟨hs.1.le, hs.2⟩ x.val) := by
  have haI : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  have h0I : 0 ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
  have hstart : origin + a ∈ F.vO := by
    simpa only [div_one] using e.afN (mem_image_of_mem _ haI)
  have yP : origin ∈ F.vO := by
    simpa only [zero_div, add_zero] using e.afN (mem_image_of_mem _ h0I)
  have horigin : 0 < origin := by
    have aKe := F.ao7 hstart
    change 0 ≤ origin + a at aKe
    linarith
  obtain ⟨x0, _hx0⟩ := hne
  have hnonempty : Nonempty (F.slice origin).carrier := by
    have h : Nonempty (F.slice (origin + 0 / 1)).carrier := ⟨e.forward 0 h0I x0⟩
    simpa only [zero_div, add_zero] using h
  let W := F.fkU origin horigin yP hnonempty
  obtain ⟨H⟩ := P.dpz F W
  let J : mO := {
    domain := Ioc a 0
    ordConnected := ordConnected_Ioc
    nontrivial := ⟨a / 2, ⟨by linarith, by linarith⟩,
      0, ⟨ha, le_rfl⟩, by linarith⟩
  }
  let short := e.restrict Ioc_subset_Icc_self J.ordConnected (Subset.refl (U : Set C.carrier))
  have htime : ∀ s ∈ J.domain, origin + s / 1 ∈ W.interval := by
    intro s hs
    have ht := e.afN (mem_image_of_mem _ (Ioc_subset_Icc_self hs))
    exact ⟨F.ao7 ht, by
      have h := hs.2
      change origin + s / 1 ≤ origin
      simp only [div_one]
      linarith⟩
  have l7 : ∀ s hs, short.forward s hs '' (U : Set C.carrier) ⊆
      aUP F (origin + s / 1) := by
    intro s hs
    exact e.dds (Ioc_subset_Icc_self hs) ⟨a, haI, hs.1⟩
  obtain ⟨G0, d7⟩ := xmi P H short htime l7
  have hsub : Ioc (origin + a) origin ⊆
      (fun s : ℝ => origin + s / 1) '' J.domain := by
    intro t ht
    refine ⟨t - origin, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [div_one, add_sub_cancel]
  let G : bY 3 U (Ioc (origin + a) origin) := {
    metric := G0.metric
    connection := G0.connection
    interval := ordConnected_Ioc
    nontrivial := ⟨origin + a / 2, ⟨by linarith, by linarith⟩,
      origin, ⟨by linarith, le_rfl⟩, by linarith⟩
    smooth := G0.smooth.mono (Set.prod_mono hsub Subset.rfl)
    equation := fun t ht x v w => (G0.equation t (hsub ht) x v w).mono hsub
  }
  refine ⟨G, ?_⟩
  intro s hs x
  have hf : Ql (𝓡 3) (𝓡 3) ∞
      (fun y : U => e.forward s ⟨hs.1.le, hs.2⟩ y.val) := by
    intro y
    exact ((e.aa6 s ⟨hs.1.le, hs.2⟩ y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val (n := ∞) y)
  have hm : ∀ y : U, ∀ v w : Qc (𝓡 3) y,
      (G.metric (origin + s / 1)).inner y v w =
        (F.metric (origin + s / 1)).inner (e.forward s ⟨hs.1.le, hs.2⟩ y.val)
          (mfderiv (𝓡 3) (𝓡 3)
            (fun z : U => e.forward s ⟨hs.1.le, hs.2⟩ z.val) y v)
          (mfderiv (𝓡 3) (𝓡 3)
            (fun z : U => e.forward s ⟨hs.1.le, hs.2⟩ z.val) y w) :=
    fun y v w => (d7 s hs y v w).symm
  refine ⟨fun v w => (hm x v w).symm, ?_, ?_⟩
  · exact (G.connection (origin + s / 1)).av9
      (F.connection (origin + s / 1)) isOpen_univ hf.contMDiffOn
      (fun y _hy => hm y) (mem_univ x)
  · exact (G.connection (origin + s / 1)).bj7
      (F.connection (origin + s / 1)) isOpen_univ hf.contMDiffOn
      (fun y _hy => hm y) (mem_univ x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => cZ
noncomputable local instance : Qh (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qo ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem xmG (g₀ : k5) :
    (3 / 4 : ℝ) < g₀.connection.aF 0 := by
  obtain ⟨r, hr, htip⟩ := g₀.gEB
  have hzero : (0 : E) ∈ g₀.metric.ball 0 r := by
    change g₀.metric.edist 0 0 < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have h := gG8 g₀.connection 0 (1 / 8)
    (fun v w hvw => by rw [htip 0 hzero v w hvw]; norm_num)
  norm_num at h
  exact h
private theorem xmH
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContDiffAt ℝ ∞ B 0)
    (j : ℕ) (a b : Fin 3) :
    ‖iteratedFDeriv ℝ j (fun y => B y (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0‖ ≤ ‖iteratedFDeriv ℝ j B 0‖ := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h1 := norm_iteratedFDeriv_clm_apply_const hB hj
    (c := EuclideanSpace.basisFun (Fin 3) ℝ a)
  have h2 := norm_iteratedFDeriv_clm_apply_const
    (hB.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))) hj
    (c := EuclideanSpace.basisFun (Fin 3) ℝ b)
  simp only [OrthonormalBasis.norm_eq_one, one_mul] at h1 h2
  exact h2.trans h1
theorem xmp (g₀ : k5) :
    ∃ ecc : ℝ, 0 < ecc ∧ ecc ≤ 1 / 4 ∧
      ∀ (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
        (D : aO g) (tip : S.carrier) (scale eta : ℝ)
        (_Q : azy g₀ S g tip scale eta),
        eta ≤ ecc → (3 / 4 : ℝ) < scale ^ 2 * D.aF tip := by
  have hbase := xmG g₀
  obtain ⟨zeta, axi, hscalar⟩ := nD.prN
    g₀.connection (0 : E) (sub_pos.mpr hbase)
  choose B hB hbound using fun j : Fin 3 =>
    azy.jOv.{u}
      g₀ (K := ({0} : Set E)) isCompact_singleton j.1
  let iuS := max (B 0) (max (B 1) (B 2))
  have hBmax : 0 < iuS := (hB 0).trans_le (le_max_left _ _)
  have hBj (j : Fin 3) : B j ≤ iuS := by
    fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let ecc := min (1 / 4 : ℝ) (zeta / (iuS + 1))
  have lVH : 0 < ecc := lt_min (by norm_num) (div_pos axi (by positivity))
  refine ⟨ecc, lVH, min_le_left _ _, ?_⟩
  intro S g D tip scale eta Q jh
  have cQ : eta ≤ 1 / 4 := jh.trans (min_le_left _ _)
  have horder : 2 ≤ ⌊eta⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ Q.aIP]
    linarith
  have hzero : (0 : E) ∈ g₀.metric.ball 0 eta⁻¹ := by
    change g₀.metric.edist 0 0 < ENNReal.ofReal eta⁻¹
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr Q.aIP)
  have bHA : ({0} : Set E) ⊆ g₀.metric.ball 0 eta⁻¹ := by
    simpa only [singleton_subset_iff] using hzero
  have xmI : iuS * eta ≤ zeta := by
    have hb := (le_div_iff₀ (show 0 < iuS + 1 by positivity)).1
      (jh.trans (min_le_right _ _))
    nlinarith [Q.aIP]
  have hinv (y : E) (hy : y ∈ g₀.metric.ball 0 eta⁻¹) :
      (mfderiv (𝓡 3) (𝓡 3) Q.map y).IsInvertible :=
    ⟨(Q.toPartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  obtain ⟨gE, DE, V, hV, aNU, asj, d7⟩ :=
    RiemannianMetric.aIZ Q.toPartialDiffeomorph.open_source hzero
      Q.a0U Q.flx
      (fun y _ v w => by
        simp only [azy.lMu, g.symm])
      (fun y hy v hv => by
        change 0 < scale⁻¹ ^ 2 * g.inner (Q.map y)
          (mfderiv (𝓡 3) (𝓡 3) Q.map y v) (mfderiv (𝓡 3) (𝓡 3) Q.map y v)
        apply mul_pos (sq_pos_of_pos (inv_pos.mpr Q.iO))
        apply g.pos
        intro hz
        apply hv
        exact (hinv y hy).injective (by simpa only [map_zero] using hz))
  have hcoeff : gE.jd =ᶠ[𝓝 (0 : E)] Q.a0U :=
    eventually_of_mem (hV.mem_nhds aNU) d7
  have hdiff : (gE.jd - g₀.metric.jd) =ᶠ[𝓝 (0 : E)]
      (Q.a0U - g₀.metric.jd) :=
    hcoeff.sub Filter.EventuallyEq.rfl
  have nQ (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (gE.jd - g₀.metric.jd) 0‖ ≤
        zeta := by
    rw [(hdiff.iteratedFDeriv (𝕜 := ℝ) (n := j)).self_of_nhds]
    have h := hbound ⟨j, by omega⟩ S g tip scale eta Q (hj.trans horder)
      bHA 0 (mem_singleton 0)
    exact h.trans ((mul_le_mul_of_nonneg_right (hBj ⟨j, by omega⟩) Q.aIP.le).trans
      xmI)
  have lZ := hscalar gE DE (fun j hj a b =>
    (xmH
      ((gE.afL 0).sub
        (g₀.metric.afL 0)) j a b).trans (nQ j hj))
  have mo : (3 / 4 : ℝ) < DE.aF 0 := by
    have h := (abs_lt.1 lZ).1
    linarith
  have bEK (y : E) (hy : y ∈ V) (v w : E) :
      g.inner (Q.map y) (mfderiv (𝓡 3) (𝓡 3) Q.map y v)
          (mfderiv (𝓡 3) (𝓡 3) Q.map y w) = scale ^ 2 * gE.inner y v w := by
    have hm := congrArg (fun A => A v w) (d7 y hy)
    change gE.inner y v w = scale⁻¹ ^ 2 * g.inner (Q.map y)
      (mfderiv (𝓡 3) (𝓡 3) Q.map y v) (mfderiv (𝓡 3) (𝓡 3) Q.map y w) at hm
    rw [hm]
    field_simp [Q.iO.ne']
  have abK := rH.lLy DE D hV
    (Q.agA.mono asj) (fun y hy => hinv y (asj hy))
    (sq_pos_of_pos Q.iO) bEK aNU
  rw [Q.cuI] at abK
  have heq : scale ^ 2 * D.aF tip = DE.aF 0 := by
    rw [abK]
    field_simp [Q.iO.ne']
  rwa [heq]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem xMa
    (g h : RiemannianMetric n M) (q : M) {R r K : ℝ}
    (hR : 0 < R) (hK : 0 < K) (jg : K * r ≤ R)
    (hbound : ∀ x ∈ closure (g.ball q R), ∀ w : Qc (𝓡 n) x,
      g.cV x w ≤ K * h.cV x w) :
    h.ball q r ⊆ g.ball q R := by
  let : PseudoEMetricSpace M := g.btQ
  have hopen : IsOpen (g.ball q R) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hq : q ∈ g.ball q R := by
    change edist q q < ENNReal.ofReal R
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hR
  intro y hy
  by_contra aoF
  obtain ⟨gamma, hzero, hone, hsmooth, uj, _⟩ := h.cY5 q y hy
  obtain ⟨t, ht, cW, aeP⟩ := hsmooth.continuousOn.ir4 zero_le_one
    hopen (hzero.symm ▸ hq) (hone.symm ▸ aoF)
  have hclosure : MapsTo gamma (Icc (0 : ℝ) t) (closure (g.ball q R)) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hut
    · exact frontier_subset_closure cW
    · exact subset_closure (aeP u ⟨hu.1, hut⟩)
  have mK := h.dxh g gamma 0 t K hK.le
    (fun u hu => hbound (gamma u) (hclosure hu))
  have hmono : h.pathELength gamma 0 t ≤ h.pathELength gamma 0 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_mono le_rfl ht.2
  have hdist : g.edist q (gamma t) ≤ g.pathELength gamma 0 t := by
    simpa only [hzero] using g.crT
      (hsmooth.mono (Icc_subset_Icc_right ht.2)) (show t ∈ Icc (0 : ℝ) t from ⟨ht.1.le, le_rfl⟩)
  have hstrict := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne'
    ENNReal.ofReal_ne_top uj
  rw [← ENNReal.ofReal_mul hK.le] at hstrict
  have lU : gamma t ∈ g.ball q R :=
    ((hdist.trans mK).trans (mul_le_mul_right hmono _)).trans_lt
      (hstrict.trans_le (ENNReal.ofReal_le_ofReal jg))
  exact cW.2 (hopen.interior_eq.symm ▸ lU)
omit [T3Space M] in
theorem pMQ
    (g h : RiemannianMetric n M) (x : M) (w : Qc (𝓡 n) x)
    (jG : Real.exp (-1 / 4 : ℝ) * g.inner x w w ≤ h.inner x w w) :
    g.cV x w ≤ 2 * h.cV x w := by
  have hg : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos x w hw).le
  have hh : 0 ≤ h.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (h.pos x w hw).le
  have hexp : (1 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  have afR : g.inner x w w ≤ 4 * h.inner x w w := by
    have h := mul_le_mul_of_nonneg_right hexp hg
    linarith
  change Real.sqrt (g.inner x w w) ≤ 2 * Real.sqrt (h.inner x w w)
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hh]⟩
theorem pMR
    (g h : RiemannianMetric n M) (q : M) {R : ℝ} (hR : 0 < R)
    (j4 : ∀ x : M, ∀ w : Qc (𝓡 n) x, h.inner x w w ≤ g.inner x w w)
    (jG : ∀ x ∈ closure (g.ball q R), ∀ w : Qc (𝓡 n) x,
      Real.exp (-1 / 4 : ℝ) * g.inner x w w ≤ h.inner x w w) :
    g.ball q (R / 2) ⊆ h.ball q (R / 2) ∧ h.ball q (R / 2) ⊆ g.ball q R := by
  constructor
  · have h := g.dxi h q (R / 2) 1 zero_lt_one
      (fun x _hx w => by
        change Real.sqrt (h.inner x w w) ≤ 1 * Real.sqrt (g.inner x w w)
        simpa only [one_mul] using Real.sqrt_le_sqrt (j4 x w))
    simpa only [one_mul] using h
  · exact xMa g h q hR (by norm_num : (0 : ℝ) < 2)
      (by linarith) (fun x hx w => pMQ g h x w (jG x hx w))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J}
theorem xMe
    (jo : kD.{u}) (T d b0 c : ℝ) (hd : 0 < d)
    (ko : Icc (T - d) T ⊆ J) (hc : 0 < c) (hcb : c < b0)
    (hb : b0 < Real.sqrt d) (alpha beta : ℝ → M) {Da Db : Set ℝ}
    (hDa : IsOpen Da) (hDb : IsOpen Db) (hIa : Icc 0 b0 ⊆ Da)
    (hIb : Icc 0 (Real.sqrt d) ⊆ Db)
    (aal : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha Da)
    (aam : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ beta Db)
    (heq : alpha c = beta c) (error : ℝ) (yJ : 0 < error) :
    ∃ path : adA F T 0 d,
      path.curve 0 = alpha 0 ∧ path.curve d = beta (Real.sqrt d) ∧
      ag4 F T 0 d path.curve ≤
        (∫ s in 0..c, Proofs.M09.aM7 F T alpha s) +
          (∫ s in c..Real.sqrt d, Proofs.M09.aM7 F T beta s) + error := by
  let U := (Da ∩ Db) ∩ Ioo (-Real.sqrt d) (Real.sqrt d)
  have hU : IsOpen U := (hDa.inter hDb).inter isOpen_Ioo
  have hbpos : 0 < b0 := hc.trans hcb
  have hIU : Icc 0 b0 ⊆ U := by
    intro s hs
    exact ⟨⟨hIa hs, hIb ⟨hs.1, hs.2.trans hb.le⟩⟩,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr hd)).trans_le hs.1, hs.2.trans_lt hb⟩
  have pNv := aal.mono (show U ⊆ Da from fun _ hs => hs.1.1)
  have xMf := aam.mono (show U ⊆ Db from fun _ hs => hs.1.2)
  obtain ⟨r, hr, hrc, hcr, B, hB, hjoin⟩ := Proofs.M09.l1N
    F jo T d hd ko alpha beta U hU pNv xMf inter_subset_right
      b0 c hIU ⟨hc, hcb⟩ heq
  let w := min (r / 2) (error / (8 * (B + 1)))
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hwr : w < r := (min_le_left _ _).trans_lt (by linarith)
  have aed : 4 * B * w ≤ error := by
    have hden : 0 < 8 * (B + 1) := by positivity
    have cQ : w * (8 * (B + 1)) ≤ error := (le_div_iff₀ hden).1 (min_le_right _ _)
    nlinarith [mul_nonneg hB hw.le]
  obtain ⟨gamma, kN, hleft, hright, hbound⟩ := hjoin w hw hwr
  let V := U ∪ (Db ∩ Ioi (c + w))
  have hV : IsOpen V := hU.union (hDb.inter isOpen_Ioi)
  have hIV : Icc 0 (Real.sqrt d) ⊆ V := by
    intro s hs
    by_cases hsb : s ≤ b0
    · exact Or.inl (hIU ⟨hs.1, hsb⟩)
    · refine Or.inr ⟨hIb hs, ?_⟩
      change c + w < s
      linarith [lt_of_not_ge hsb]
  have d8U : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma V := by
    intro s hs
    rcases hs with hs | hs
    · exact (kN.contMDiffAt (hU.mem_nhds hs)).contMDiffWithinAt
    · have hagree : gamma =ᶠ[𝓝 s] beta := by
        filter_upwards [Ioi_mem_nhds hs.2] with z hz
        exact hright (show z ∈ Ici (c + w) by
          change c + w ≤ z
          exact (show c + w < z from hz).le)
      exact ((aam.contMDiffAt (hDb.mem_nhds hs.1)).congr_of_eventuallyEq
        hagree).contMDiffWithinAt
  obtain ⟨path, abf, afT⟩ := xMg
    (F := F) jo T d hd ko gamma hV hIV d8U
  let f : ℝ → ℝ := fun s => Proofs.M09.aM7 F T alpha (min s b0)
  have hbase : Qg (Proofs.M09.aM7 F T alpha) (Icc 0 b0) :=
    (Proofs.M09.ix1 F jo T d hd ko
      alpha U hU pNv inter_subset_right).continuousOn.mono hIU
  have aKo : MapsTo (fun s : ℝ => min s b0) (Icc 0 (Real.sqrt d)) (Icc 0 b0) :=
    fun s hs => ⟨le_min hs.1 hbpos.le, min_le_right _ _⟩
  have hfi : IntervalIntegrable f volume 0 (Real.sqrt d) :=
    (hbase.comp ((continuous_id.min continuous_const).continuousOn) aKo).intervalIntegrable_of_Icc
      (Real.sqrt_nonneg d)
  have hbi := jU5
    (F := F) jo T d hd ko beta hDb hIb aam
  have hgi := jU5
    (F := F) jo T d hd ko gamma hV hIV d8U
  have k6V : EqOn (Proofs.M09.aM7 F T gamma) f (Ioo 0 (c - w)) := by
    intro s hs
    have hagree : gamma =ᶠ[𝓝 s] alpha := by
      filter_upwards [Iio_mem_nhds hs.2] with z hz
      exact hleft (show z ∈ Iic (c - w) by
        change z ≤ c - w
        exact (show z < c - w from hz).le)
    rw [Proofs.M09.gIx F T gamma alpha s hagree]
    dsimp [f]
    rw [min_eq_left (by linarith [hs.2] : s ≤ b0)]
  have k6W : EqOn (Proofs.M09.aM7 F T gamma)
      (Proofs.M09.aM7 F T beta) (Ioo (c + w) (Real.sqrt d)) := by
    intro s hs
    apply Proofs.M09.gIx
    filter_upwards [Ioi_mem_nhds hs.1] with z hz
    exact hright (show z ∈ Ici (c + w) by
      change c + w ≤ z
      exact (show c + w < z from hz).le)
  have sW : ∀ s ∈ Icc (c - w) (c + w), |f s| ≤ B ∧
      |Proofs.M09.aM7 F T beta s| ≤ B ∧
      |Proofs.M09.aM7 F T gamma s| ≤ B := by
    intro s hs
    dsimp [f]
    rw [min_eq_left (by linarith [hs.2] : s ≤ b0)]
    exact hbound s hs
  have aWf := Proofs.M09.l1O f
    (Proofs.M09.aM7 F T beta)
    (Proofs.M09.aM7 F T gamma) 0 (Real.sqrt d) c w B hw
    (by linarith) (by linarith) hfi hbi hgi k6V k6W sW
  have xMh : (∫ s in 0..c, f s) =
      ∫ s in 0..c, Proofs.M09.aM7 F T alpha s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc.le
    intro s hs
    dsimp [f]
    rw [min_eq_left (hs.2.le.trans hcb.le)]
  rw [xMh] at aWf
  refine ⟨path, ?_, ?_, ?_⟩
  · simp only [abf, Real.sqrt_zero]
    exact hleft (show (0 : ℝ) ∈ Iic (c - w) by change 0 ≤ c - w; linarith)
  · rw [abf]
    exact hright (show Real.sqrt d ∈ Ici (c + w) by change c + w ≤ Real.sqrt d; linarith)
  · rw [afT]
    have hdiff := (le_abs_self ((∫ s in 0..Real.sqrt d,
      Proofs.M09.aM7 F T gamma s) -
      ((∫ s in 0..c, Proofs.M09.aM7 F T alpha s) +
        ∫ s in c..Real.sqrt d, Proofs.M09.aM7 F T beta s))).trans
        (aWf.trans aed)
    linarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
theorem xL4 {d v s : ℝ}
    (hv : 0 < v) (hvd : v < d)
    (hs : s ∈ Icc (Real.sqrt (d - v)) (Real.sqrt (d - v / 2))) :
    0 ≤ s ∧ d - v ≤ s ^ 2 ∧ s ^ 2 ≤ d - v / 2 ∧
      2 * (s ^ 2 - (d - v)) / v ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < d - v := sub_pos.mpr hvd
  have lX : 0 < d - v / 2 := by linarith
  have agR : 0 ≤ s := (Real.sqrt_nonneg _).trans hs.1
  have bkN : d - v ≤ s ^ 2 := by
    simpa only [Real.sq_sqrt hpos.le] using
      (sq_le_sq₀ (Real.sqrt_nonneg (d - v)) agR).2 hs.1
  have btx : s ^ 2 ≤ d - v / 2 := by
    simpa only [Real.sq_sqrt lX.le] using
      (sq_le_sq₀ agR (Real.sqrt_nonneg (d - v / 2))).2 hs.2
  refine ⟨agR, bkN, btx, div_nonneg (by linarith) hv.le, ?_⟩
  apply (div_le_one hv).2
  linarith
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
theorem pNu (gamma : ℝ → M)
    (kN : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma) (d v : ℝ) :
    Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s => gamma (2 * (s ^ 2 - (d - v)) / v)) :=
  kN.comp
    (((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).div_const v).contMDiff)
set_option backward.isDefEq.respectTransparency false in
theorem xL5 (gamma : ℝ → M)
    (kN : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma) (d v s : ℝ) :
    jV (n := n) (fun z => gamma (2 * (z ^ 2 - (d - v)) / v)) s =
      (4 * s / v) • jV (n := n) gamma (2 * (s ^ 2 - (d - v)) / v) := by
  let phi (z : ℝ) := 2 * (z ^ 2 - (d - v)) / v
  have jw : Qq phi (4 * s / v) s := by
    convert! ((((hasDerivAt_id s).pow 2).sub_const (d - v)).const_mul 2).div_const v using 1
    dsimp only [id]
    ring
  have anc : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) phi s 1 = 4 * s / v := by
    rw [mfderiv_eq_fderiv]
    exact jw.deriv
  have hchain := mfderiv_comp_apply s (f := phi) (g := gamma)
    ((kN (phi s)).mdifferentiableAt (by simp))
    jw.differentiableAt.mdifferentiableAt (1 : Qc (𝓘(ℝ, ℝ)) s)
  rw [anc, show 4 * s / v = (4 * s / v) • (1 : ℝ) by simp, map_smul] at hchain
  exact hchain
variable [Qe (𝓡 n) ∞ M]
theorem xL6
    (g : RiemannianMetric n M) (gamma : ℝ → M)
    (kN : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma) {d v s r : ℝ} (hr : 0 ≤ r)
    (oM : g.cV (gamma (2 * (s ^ 2 - (d - v)) / v))
      (jV (n := n) gamma (2 * (s ^ 2 - (d - v)) / v)) ≤ r) :
    g.inner (gamma (2 * (s ^ 2 - (d - v)) / v))
      (jV (n := n) (fun z => gamma (2 * (z ^ 2 - (d - v)) / v)) s)
      (jV (n := n) (fun z => gamma (2 * (z ^ 2 - (d - v)) / v)) s) ≤
        (4 * s / v) ^ 2 * r ^ 2 := by
  let x := gamma (2 * (s ^ 2 - (d - v)) / v)
  let w := jV (n := n) gamma (2 * (s ^ 2 - (d - v)) / v)
  have hnonneg : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos x w hw).le
  have aek : g.inner x w w ≤ r ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hr).2 oM
    change (Real.sqrt (g.inner x w w)) ^ 2 ≤ r ^ 2 at h
    rwa [Real.sq_sqrt hnonneg] at h
  rw [xL5 gamma kN d v s]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left aek (sq_nonneg (4 * s / v))
  dsimp only [x, w] at h
  nlinarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem l1r
    (P : cnA.{u})
    {J : Set ℝ} (F : bY 3 M J) {a b A L : ℝ} (q : M)
    (hab : a ≤ b) (hJ : Icc a b ⊆ J) (hA : 0 ≤ A) (hL : 0 < L)
    (yP : (F.connection b).aF q ≤ L)
    (aWf : ∀ s ∈ Ioo a b, L < (F.connection s).aF q →
      |(F.connection s).laplacian (F.connection s).aF q +
          2 * (F.connection s).z6 q| ≤
        A * (F.connection s).aF q ^ 2)
    (tO : A * L * (b - a) ≤ 1 / 4) :
    ∀ s ∈ Icc a b, (F.connection s).aF q ≤ 4 * L / 3 := by
  have hcont : Qg (fun s => (F.connection s).aF q) (Icc a b) := by
    intro s hs
    exact (P.ay4 M J F s (hJ hs) q).continuousWithinAt.mono hJ
  apply lYR
    (u := fun s => (F.connection s).aF q) (a := a) (b := b) (A := A) (L := L)
    hab hA hL hcont yP ?_ tO
  intro s hs tW
  refine ⟨(F.connection s).laplacian (F.connection s).aF q +
    2 * (F.connection s).z6 q, ?_, aWf s hs tW⟩
  exact (P.ay4 M J F s (hJ (Ioo_subset_Icc_self hs)) q).hasDerivAt
    (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) hJ)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
theorem xNt
    (h04 : kD.{u})
    (L : akC.{u} (acV ⊤)) :
    ∀ t : ℝ, t ≤ 0 → ∃ x : L.rS.carrier,
      ((dUX L).connection t).iQ x ≠ 0 := by
  classical
  let : Qk L.rS.carrier := L.connectedSpace
  intro a ha
  by_contra hnot
  have hflat (x : L.rS.carrier) :
      ((dUX L).connection a).iQ x = 0 :=
    Classical.not_not.mp (not_exists.mp hnot x)
  have yP : ((dUX L).connection 0).iQ L.base = 0 := by
    rcases lt_or_eq_of_le ha with ha | rfl
    · obtain ⟨K, hK, hbound⟩ := pNW L (Icc (a - 1) 0)
        isCompact_Icc (fun _ ht => ht.2)
      exact xNu h04 (dUX L) L.base
        (pNX L) (pNY L)
        a K ha hK (fun t ht x => (le_abs_self _).trans (hbound t ht x)) hflat
        0 ⟨ha.le, le_rfl⟩ L.base
    · exact hflat L.base
  have hscalar := ((dUX L).connection 0).bkD
    L.base
  rw [xNv, yP, mul_zero] at hscalar
  norm_num at hscalar
noncomputable def xNw
    (h04 : kD.{u})
    (L : akC.{u} (acV ⊤)) (κ : ℝ) (hκ : 0 < κ)
    (hnc : cCy L κ) :
    letI : ConnectedSpace L.rS.carrier := L.connectedSpace
    oz 3 L.rS.carrier := by
  letI : ConnectedSpace L.rS.carrier := L.connectedSpace
  exact
    { flow := dUX L
      kappa := κ
      aqS := hκ
      complete := pNX L
      au2 := pNY L
      a72 := xNx L
      a6N := xNt h04 L
      asd := xNy L κ hnc }
noncomputable def exB
    (h04 : kD.{u})
    (L : akC.{u} (acV ⊤)) (κ : ℝ) (hκ : 0 < κ)
    (hnc : cCy L κ) : cS4 L κ where
  certificate :=
    { solution := xNw h04 L κ hκ hnc
      dct := rfl
      ahN := fun _ _ => rfl }
  domain_eq := fYA
  a9U := fun _ _ => HEq.rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xRm
    (P : aqZ.{u}) {F : kW.{u}}
    {C : l5.{u}} (ab5 : ai7 F)
    {base Q a K : ℝ} {U : Set C.carrier}
    (e : rJ F C base Q (Icc a 0) U) (hU : IsOpen U) (ha : a ≤ 0)
    (hRm : ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
      (F.connection (base + s / Q)).iQ (e.forward s hs x) ≤ K * Q) :
    ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U, ∀ v : Qc (𝓡 3) x,
      e.abL s hs x v v ≤
        Real.exp (6 * K * (-s)) * e.abL 0 ⟨ha, le_rfl⟩ x v v := by
  classical
  have hQ := e.iO
  have hmem : MapsTo (fun z : ℝ => Q * z) (Icc (a / Q) 0) (Icc a 0) := by
    intro z hz
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hQ).mp hz.1,
      mul_nonpos_of_nonneg_of_nonpos hQ.le hz.2⟩
  have hmono : StrictMonoOn (fun z : ℝ => Q * z) (Icc (a / Q) 0) :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h hQ
  have lB (z : ℝ) (_hz : z ∈ Icc (a / Q) 0) :
      base + z / 1 = base + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let f : rJ F C base 1 (Icc (a / Q) 0) U :=
    Proofs.je.bm9 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB
  have lY1 (z : ℝ) (hz : z ∈ Icc (a / Q) 0) (x : C.carrier) (hx : x ∈ U) :
      (F.connection (base + z / 1)).iQ (f.forward z hz x) ≤ K * Q :=
    Proofs.je.jUa e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB hRm z hz x hx
  intro s hs x hx v
  have hsQ : s / Q ∈ Icc (a / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 hQ.le, div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le⟩
  have hzero : (0 : ℝ) ∈ Icc (a / Q) 0 :=
    ⟨div_nonpos_of_nonpos_of_nonneg ha hQ.le, le_rfl⟩
  let value (z : ℝ) : ℝ := if hz : z ∈ Icc a 0 then e.abL z hz x v v else 0
  have yA (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      bec f x v z = Q⁻¹ * value (Q * z) := by
    simp only [bec, dif_pos hz, value, dif_pos (hmem hz)]
    simpa only [one_div] using Proofs.je.eUY e
      (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB z hz x v v
  have hbounds := pOJ P ab5 f hU hx v hsQ hzero hsQ.2
    (fun z hz => lY1 z ⟨hsQ.1.trans hz.1, hz.2⟩ x hx)
  have aoK : 6 * (K * Q) * (0 - s / Q) = 6 * K * (-s) := by
    field_simp [hQ.ne']
    ring
  have abH : -(6 * (K * Q)) * (0 - s / Q) = -(6 * K * (-s)) := by
    rw [neg_mul, aoK]
  rw [abH] at hbounds
  have wL := mul_le_mul_of_nonneg_left hbounds.1 (Real.exp_pos (6 * K * (-s))).le
  have hcancel : Real.exp (6 * K * (-s)) * Real.exp (-(6 * K * (-s))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul, yA _ hsQ, yA _ hzero,
    mul_div_cancel₀ s hQ.ne', mul_zero] at wL
  have abK : Q⁻¹ * value s ≤ Q⁻¹ * (Real.exp (6 * K * (-s)) * value 0) := by
    simpa only [mul_left_comm] using wL
  have h := (mul_le_mul_iff_right₀ (inv_pos.mpr hQ)).mp abK
  simpa only [value, dif_pos hs, dif_pos (show (0 : ℝ) ∈ Icc a 0 from ⟨ha, le_rfl⟩)]
    using h
theorem xRn
    (P : aqZ.{u}) {F : kW.{u}}
    {C : l5.{u}} (ab5 : ai7 F)
    {base Q a T K : ℝ} {U : Set C.carrier}
    (e : rJ F C base Q (Icc a 0) U) (hU : IsOpen U)
    (ha : a ∈ Icc (-T) 0) (hK : 0 ≤ K)
    (hRm : ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
      (F.connection (base + s / Q)).iQ (e.forward s hs x) ≤ K * Q) :
    ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U, ∀ v : Qc (𝓡 3) x,
      e.abL s hs x v v ≤
        Real.exp (6 * K * T) * e.abL 0 ⟨ha.2, le_rfl⟩ x v v := by
  intro s hs x hx v
  have yP : 0 ≤ e.abL 0 ⟨ha.2, le_rfl⟩ x v v := by
    unfold rJ.abL
    apply mul_nonneg e.iO.le
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) (e.forward 0 ⟨ha.2, le_rfl⟩) x v = 0
    · simp only [hv, map_zero, le_refl]
    · exact ((F.metric (base + 0 / Q)).pos _ _ hv).le
  have htime : -s ≤ T := by linarith only [ha.1, hs.1]
  have xg : Real.exp (6 * K * (-s)) ≤ Real.exp (6 * K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity))
  exact (xRm P ab5 e hU ha.2 hRm s hs x hx v).trans
    (mul_le_mul_of_nonneg_right xg yP)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.aO.eIN D
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
theorem xNq
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M] [T2Space M]
    (h04 : kD.{u}) {J : Set ℝ} (F : bY 3 M J)
    (hcompact : Qr (univ : Set M)) {a b c : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (oC : ∀ x, c ≤ (F.connection a).aF x) :
    ∀ t ∈ Icc a b, ∀ x, c ≤ (F.connection t).aF x := by
  let f := fun t x => (F.connection t).aF x - c
  let v := fun t x => (F.connection t).laplacian (F.connection t).aF x +
    2 * (F.connection t).z6 x
  have hf : Qg (Function.uncurry f) (Icc a b ×ˢ (univ : Set M)) :=
    ((h04.azp 3 M J F).continuousOn.mono
      (prod_mono hJ Subset.rfl)).sub continuousOn_const
  have hderiv : ∀ t ∈ Icc a b, ∀ x ∈ (univ : Set M),
      Qx (fun s => f s x) (v t x) (Icc a b) t := by
    intro t ht x _hx
    exact ((h04.ay4 3 M J F t (hJ ht) x).mono hJ).sub_const c
  have hmin : ∀ t ∈ Ioc a b, ∀ x ∈ (univ : Set M),
      (∀ y ∈ (univ : Set M), f t x ≤ f t y) → f t x < 0 →
        -(0 : ℝ) * f t x ≤ v t x := by
    intro t _ht x _hx hmin _hneg
    have hlocal : IsLocalMin (F.connection t).aF x :=
      Eventually.of_forall (fun y => (sub_le_sub_iff_right c).mp (hmin y (mem_univ y)))
    have ab7 := (F.connection t).laplacian_nonneg_of_isLocalMin
      (h04.acO 3 M (F.metric t) (F.connection t)).atH.contMDiffAt
      hlocal
    have awc : 0 ≤ (F.connection t).z6 x :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    dsimp only [v]
    nlinarith
  have akj := M04.gFI hcompact hab f v hf
    hderiv hmin (fun x _hx => sub_nonneg.mpr (oC x))
  intro t ht x
  exact sub_nonneg.mp (akj t ht x (mem_univ x))
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T2Space L.carrier.carrier := L.carrier.t2Space
theorem xNg
    (h04 : kD.{u}) {H : ℝ≥0∞}
    (L : akC.{u} (acV H))
    (hcompact : Qr (univ : Set L.carrier.carrier))
    (t : ℝ) (ht : t ∈ acV H) :
    ∃ y : L.carrier.carrier, (L.flow.connection t).aF y ≤ 1 := by
  by_cases ht0 : t = 0
  · subst t
    exact ⟨L.base, L.bC9.le⟩
  have aOw : t < 0 := lt_of_le_of_ne ht.1 ht0
  have hcont := (h04.acO 3 L.carrier.carrier
    (L.flow.metric t) (L.flow.connection t)).atH.continuous
  obtain ⟨y, _hy, hmin⟩ := hcompact.exists_isMinOn ⟨L.base, mem_univ _⟩ hcont.continuousOn
  have hJ : Icc t 0 ⊆ acV H := L.flow.interval.out ht L.zero_mem
  have hbound := xNq h04 L.flow hcompact
    aOw hJ (fun x => hmin (mem_univ x)) 0 ⟨ht.1, le_rfl⟩ L.base
  exact ⟨y, hbound.trans_eq L.bC9⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKp
section Geometry
variable {M N : Type u} [Qb M] [Qb N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N} {f : M → N}
theorem xnJ
    (D : aO g) (D' : aO h) (hD' : D'.adt)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ y : M, ∀ v w : Qc (𝓡 3) y,
      g.inner y v w = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w)) (x : M) :
    aje g D x = aje h D' (f x) := by
  have hR : D.aF = D'.aF ∘ f := by
    funext y
    exact D.av9 D' isOpen_univ hf.contMDiff.contMDiffOn
      (fun z _hz => d7 z) (mem_univ y)
  have hinv : (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible :=
    ⟨hf.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  have awQ := D.cX1 D'
    (hf.contMDiff.mdifferentiable (by simp) x)
    (hD'.atH.mdifferentiable (by simp) (f x)) hinv (d7 x)
  have hnorm : g.inner x (D.gradient D.aF x) (D.gradient D.aF x) =
      h.inner (f x) (D'.gradient D'.aF (f x))
        (D'.gradient D'.aF (f x)) := by
    rw [hR, awQ, d7]
    simp only [mpullback, hinv.self_apply_inverse]
  rw [dEm, dEm]
  exact congrArg Real.sqrt hnorm
theorem pER
    (D : aO g) (D' : aO h) (hD' : D'.adt)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ y : M, ∀ v w : Qc (𝓡 3) y,
      g.inner y v w = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w)) (x : M) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) := by
  have hR : D.aF = D'.aF ∘ f := by
    funext y
    exact D.av9 D' isOpen_univ hf.contMDiff.contMDiffOn
      (fun z _hz => d7 z) (mem_univ y)
  have hinv : ∀ y : M, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun y => ⟨hf.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩
  have ab7 : D.laplacian D.aF x = D'.laplacian D'.aF (f x) := by
    rw [hR]
    exact D.b89 D' (hf.contMDiff x)
      (Eventually.of_forall hinv) (Eventually.of_forall d7)
      (hD'.atH (f x))
  rw [ab7, D.eQn D' hD' isOpen_univ
    hf.contMDiff.contMDiffOn (fun z _hz => d7 z) (mem_univ x)]
theorem pES
    (D : aO g) (D' : aO h) (hD' : D'.adt)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (d7 : ∀ y : M, ∀ v w : Qc (𝓡 3) y,
      g.inner y v w = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w))
    {x : M} {A : ℝ} (hbound : bhI h D' (f x) A) :
    bhI g D x A := by
  have hR := D.av9 D' isOpen_univ
    hf.contMDiff.contMDiffOn (fun z _hz => d7 z) (mem_univ x)
  rw [bhI, hR,
    xnJ D D' hD' hf d7 x,
    pER D D' hD' hf d7 x]
  exact hbound
end Geometry
theorem pET
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (U : TopologicalSpace.Opens C.carrier)
    (e : rJ F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (g : RiemannianMetric 3 U) (D : aO g)
    (hD : (F.connection (origin + s / scale)).adt)
    (d7 : ∀ y : U, ∀ v w : Qc (𝓡 3) y,
      (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) = g.inner y v w)
    {x : U} {A : ℝ}
    (hbound : bhI (F.metric (origin + s / scale))
      (F.connection (origin + s / scale)) (e.forward s hs x.val) A) :
    bhI g D x A := by
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun y : U => e.forward s hs y.val) := by
    intro y
    exact (Poincare.auM (𝓡 3) U y).comp
      (𝓡 3) (F.slice (origin + s / scale)).carrier
      ((rH.aWD e U.isOpen s hs).isLocalDiffeomorphAt
        (𝓡 3) (𝓡 3) ∞ y.property)
  exact pES D
    (F.connection (origin + s / scale)) hD hf (fun y v w => (d7 y v w).symm) hbound
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKp
open PoincareMT.M04 Proofs.wI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [SecondCountableTopology M]
theorem xoc {b T : ℝ} (hbT : b < T)
    (F : bY 3 M (Icc b T))
    (hpos : ∀ x : M, ∀ u v : Qc (𝓡 3) x,
      aO.afl (F.metric T) x u v →
        0 < (F.connection T).oH x u v) :
    ∃ a ∈ Ico b T,
      (∀ x : M, ∀ u v : Qc (𝓡 3) x,
        0 ≤ (F.connection a).jW x u v u v) ∧
      (∀ t ∈ Ioc a T, ∀ x : M, ∀ u v : Qc (𝓡 3) x,
        aO.afl (F.metric t) x u v →
          0 < (F.connection t).oH x u v) ∧
      (∀ t ∈ Ico b a, ¬ (∀ x : M, ∀ u v : Qc (𝓡 3) x,
        aO.afl (F.metric t) x u v →
          0 < (F.connection t).oH x u v)) ∧
      (a = b ∨ ¬ (∀ x : M, ∀ u v : Qc (𝓡 3) x,
        aO.afl (F.metric a) x u v →
          0 < (F.connection a).oH x u v)) := by
  classical
  let Pos (t : ℝ) : Prop := ∀ x : M, ∀ u v : Qc (𝓡 3) x,
    aO.afl (F.metric t) x u v →
      0 < (F.connection t).oH x u v
  let A : Set ℝ := {t | t ∈ Icc b T ∧ Pos t}
  have hTA : T ∈ A := ⟨⟨hbT.le, le_rfl⟩, hpos⟩
  have hne : A.Nonempty := ⟨T, hTA⟩
  have hbelow : BddBelow A := ⟨b, fun _ ht => ht.1.1⟩
  let a := sInf A
  have hba : b ≤ a := le_csInf hne (fun _ ht => ht.1.1)
  obtain ⟨s, hs, hsp⟩ := pEM F hbT le_rfl hpos
  have hsa : s ∈ A := ⟨⟨hs.1.le, hs.2.le⟩, hsp⟩
  have haT : a < T := (csInf_le hbelow hsa).trans_lt hs.2
  have aw7 : ∀ t ∈ Ioc a T, Pos t := by
    intro t ht
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hne ht.1
    exact xnf F hr.1
      ⟨hba.trans ht.1.le, ht.2⟩ hrt.le hr.2
  have aeP : ∀ t ∈ Ico b a, ¬ Pos t := by
    intro t ht htp
    have htA : t ∈ A := ⟨⟨ht.1, ht.2.le.trans haT.le⟩, htp⟩
    exact (not_le_of_gt ht.2) (csInf_le hbelow htA)
  have ece : a = b ∨ ¬ Pos a := by
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      intro hap
      have hba' : b < a := lt_of_le_of_ne hba (Ne.symm hab)
      obtain ⟨r, hr, hrp⟩ := pEM F hba' haT.le hap
      exact aeP r ⟨hr.1.le, hr.2⟩ hrp
  refine ⟨a, ⟨hba, haT⟩, ?_, aw7, aeP, ece⟩
  obtain ⟨P⟩ := iuY F
  let q : ℝ × P.carrier → ℝ := fun p =>
    (F.connection p.1).jW (P.point p.2) (P.left p.2) (P.right p.2)
      (P.left p.2) (P.right p.2) /
      aj1 (F.metric p.1) (P.point p.2) (P.left p.2) (P.right p.2)
  have acN (t : ℝ) (z : P.carrier) :
      0 < aj1 (F.metric t) (P.point z) (P.left z) (P.right z) :=
    cAr (F.metric t) _ _ _ (P.independent z)
  have hqpos (t : ℝ) (ht : t ∈ Ioc a T) (z : P.carrier) : 0 < q (t, z) :=
    div_pos (pE3 (F.connection t) (P.point z)
      (aw7 t ht (P.point z)) _ _ (P.independent z)) (acN t z)
  have abE (z : P.carrier) : 0 ≤ q (a, z) := by
    have hqc : Qg (fun t => q (t, z)) (Icc a T) :=
      P.gHh.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨⟨hba.trans ht.1, ht.2⟩, mem_univ z⟩)
    have hlim : Tendsto (fun t => q (t, z)) (𝓝[>] a) (𝓝 (q (a, z))) :=
      ((hqc a ⟨le_rfl, haT.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE haT)).mono Ioi_subset_Ici_self
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT haT] with t ht
    exact (hqpos t ht z).le
  have hbound := P.complete a 0 (fun z =>
    (le_div_iff₀ (acN a z)).mp (abE z))
  simpa only [zero_mul] using hbound
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
open PoincareMT.bfX
open PoincareMT.M04
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M]
theorem xnB
    {J : Set ℝ} (F : bY 3 M J) {a : ℝ} (ha : a ∈ J)
    (hD : (F.connection a).adt)
    (hpos : ∀ x : M, ∀ v w : TangentSpace (𝓡 3) x,
      aO.afl (F.metric a) x v w →
        0 < (F.connection a).oH x v w) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ x : M,
        letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
          ⟨(F.metric a).toRiemannianMetric⟩
        (F.connection a).a4s hD x ∈ a1Q c := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  obtain ⟨m, hm, jG⟩ := PoincareMT.Proofs.wI.gHf
    F ha isClosed_univ (fun x _ => hpos x)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
    (F.atH a ha).continuous.continuousOn
  let B' := max 1 B
  have hB' : 0 ≤ B' := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hscalar (x : M) : (F.connection a).aF x ≤ B' :=
    (hB ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)
  let c := max 1 (B' / m)
  have hc : 1 ≤ c := le_max_left _ _
  have hcm : B' ≤ c * m := (div_le_iff₀ hm).mp (le_max_right _ _)
  refine ⟨c, hc, fun x => (pEQ _ hD x c).mpr ?_⟩
  have hsec (v w : TangentSpace (𝓡 3) x) :
      0 ≤ (F.connection a).jW x v w v w := by
    have acN : 0 ≤ aj1 (F.metric a) x v w := by
      change 0 ≤ inner ℝ v v * inner ℝ w w - (inner ℝ v w) ^ 2
      nlinarith only [real_inner_mul_inner_self_le v w]
    exact (mul_nonneg hm.le acN).trans (jG x (mem_univ x) v w)
  have hmin (v : TangentSpace (𝓡 3) x) (hv : (F.metric a).inner x v v = 1) :
      m ≤ (F.connection a).bed x ![v, v] :=
    xnC _ hD x m
      (jG x (mem_univ x)) v hv
  refine ⟨fun v hv => hm.le.trans (hmin v hv), fun v w hv hw => ?_⟩
  have hmax := xnD (F.connection a) x hsec v hv
  calc
    (F.connection a).bed x ![v, v] ≤ B' := by
      linarith [hscalar x]
    _ ≤ c * m := hcm
    _ ≤ c * (F.connection a).bed x ![w, w] :=
      mul_le_mul_of_nonneg_left (hmin w hw) (by linarith)
theorem xnE
    (hC : kD.{u}) {T c : ℝ}
    (F : bY 3 M (Ico 0 T)) (hc : 1 ≤ c)
    (oC : ∀ x : M,
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(F.metric 0).toRiemannianMetric⟩
      (F.connection 0).a4s
        (hC.acO 3 M (F.metric 0) (F.connection 0)) x ∈ a1Q c) :
    ∀ t ∈ Ico 0 T, ∀ x : M,
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(F.metric t).toRiemannianMetric⟩
      (F.connection t).a4s
        (hC.acO 3 M (F.metric t) (F.connection t)) x ∈ a1Q c := by
  intro t ht x
  exact lEU F
    (fun s => hC.acO 3 M (F.metric s) (F.connection s))
    (hC.azp 3 M (Ico 0 T) F)
    (hC.bSP 3 M (Ico 0 T) F) hc oC ht x
theorem lVX
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ 1 / 3 ∧
      ∀ t ∈ Ico 0 T, ∀ x : M, ∀ v : Qc (𝓡 3) x,
        (F.metric t).inner x v v = 1 →
          epsilon * (F.connection t).aF x ≤
            (F.connection t).e4 x v v := by
  obtain ⟨c, hc, oC⟩ := xnB F ⟨le_rfl, hT⟩
    (hC.acO 3 M (F.metric 0) (F.connection 0)) hpos
  have hden : 0 < c + 2 := by linarith
  refine ⟨1 / (c + 2), div_pos zero_lt_one hden, ?_, ?_⟩
  · apply (div_le_iff₀ hden).mpr
    linarith
  · intro t ht x v hv
    have ab5 := xnE hC F hc oC t ht x
    have h := xnF (F.connection t)
      (hC.acO 3 M (F.metric t) (F.connection t)) x hc ab5 v hv
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h
theorem jSV [SecondCountableTopology M]
    {T : ℝ} (hT : 0 < T) (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ico 0 T, ∀ x : M,
      r ≤ (F.connection t).aF x := by
  obtain ⟨m, hm, oC⟩ := PoincareMT.Proofs.wI.gHf
    F ⟨le_rfl, hT⟩ isClosed_univ (fun x _ => hpos x)
  refine ⟨6 * m, mul_pos (by norm_num) hm, ?_⟩
  intro t ht x
  apply PoincareMT.Proofs.wI.lVY (F.connection t) x m
  rcases eq_or_lt_of_le ht.1 with heq | htime
  · subst t
    exact oC x (mem_univ x)
  · exact PoincareMT.Proofs.wI.jST F htime hm.le
      (fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)
      isOpen_univ isClosed_univ oC t ⟨ht.1, le_rfl⟩ x (mem_univ x)
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLx (g0 : k5)
    {A0 aZH : ℝ} (hA0 : 0 < A0) (fJN : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qi M] [Qp M] [T3Space M] [SecondCountableTopology M],
      ∀ (g : RiemannianMetric 3 M) (e : OpenPartialHomeomorph cZ M),
        Qj (𝓡 3) (𝓡 3) 1 e e.source →
        Qj (𝓡 3) (𝓡 3) 1 e.symm e.target →
        ∀ A : ℝ, A0 + aZH ≤ A → e.source = g0.metric.ball 0 A →
          (∀ x ∈ e.source, ∀ v : Qc (𝓡 3) x,
            g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
              2 * g0.metric.cV x v) →
          (∀ x ∈ e.source, ∀ v : Qc (𝓡 3) x,
            g0.metric.cV x v ≤
              2 * g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)) →
          ∀ x ∈ g0.metric.ball 0 A0, ∀ r : ℝ, 0 < r → r ≤ aZH →
            ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball (e x) r) := by
  obtain ⟨k0, hk0, oq⟩ := xLy g0 hA0 fJN
  refine ⟨k0 / 64, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g e hf hi A hA hsource j4 jG x hx r hr ck0
  have hball : g0.metric.ball x (r / 2) ⊆ e.source := by
    rw [hsource]
    intro y hy
    calc
      g0.metric.edist 0 y ≤ g0.metric.edist 0 x + g0.metric.edist x y :=
        M36.cuN g0.metric 0 x y
      _ < ENNReal.ofReal A0 + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add hx hy
      _ = ENNReal.ofReal (A0 + r / 2) := (ENNReal.ofReal_add hA0.le (by positivity)).symm
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (by linarith only [hA, ck0, hr])
  have hvol := nD.jPO g0.metric g e hf hi
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    j4 jG hball (by linarith : 2 * (r / 2) ≤ r)
  have aqD := oq x hx (r / 2) (half_pos hr) (by linarith only [hr, ck0])
  have h8 : ENNReal.ofReal (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [h8] at hvol
  apply (ENNReal.mul_le_mul_iff_right (a := (8 : ℝ≥0∞))
    (by norm_num) (by norm_num)).mp
  have isg : ENNReal.ofReal (8 : ℝ) = 8 := by norm_num
  rw [← isg, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), isg]
  have aJ9 : 8 * (k0 / 64 * r ^ 3) = k0 * (r / 2) ^ 3 := by ring
  rw [aJ9]
  exact aqD.trans hvol
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJi
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    {nO cutoff T : ℝ} (hT : 0 < T) (hTO : T ≤ O.H)
    (hstart : wO p.i < T)
    (hnext : bMw p O)
    (old : apF p F O)
    (admissible : ayj F) (amQ : ai7 F)
    (policy : aIo F (abg O))
    (scales : aJk p F O nO cutoff)
    (overlap : ∀ t ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H, F.parameters.delta t ≤ cutoff)
    (past : apl F (Ico 0 T) nO) :
    a4C p nO cutoff F (O.ecp T hT hTO) := by
  refine {
    b62 := hnext.cnD hTO hstart
    old := old.cnD hTO
    admissible := admissible
    amQ := amQ
    a6U := policy.cnD hTO
    scales := scales.cnD hTO
    canonical := past
    overlap := ?_ }
  intro t ht
  have auN : t ∈ abg O := ⟨ht.1.1, ht.1.2.trans_le hTO⟩
  exact overlap t ⟨auN, ht.2.1, auN.2⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.wI
theorem l0p (P : aBn.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {W : al9 F} (R : cnN W)
    {T tau : ℝ} {x y : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 tau x y)
    (ko : Icc (T - tau) T ⊆ R.history.generalized.interval) :
    ∀ s ∈ Icc 0 tau,
      -6 ≤ afA R.geometry.toacL.wC (path.curve s) := by
  intro s hs
  have lB : (path.curve s).1 = T - s := path.ay6 s hs
  have ht : (path.curve s).1 ∈ R.history.generalized.interval := by
    apply ko
    rw [lB]
    constructor <;> linarith [hs.1, hs.2]
  have hp := ab5 (path.curve s).1 (W.afN (R.history.aPg ▸ ht))
  have hden : 0 < 1 + 4 * (path.curve s).1 := by linarith [hp.1]
  have hfloor : -6 ≤ -6 / (1 + 4 * (path.curve s).1) :=
    (le_div_iff₀ hden).mpr (by nlinarith [hp.1])
  change -6 ≤ afA R.geometry.wC
    (⟨(path.curve s).1, (path.curve s).2⟩ : R.history.generalized.point)
  rw [Proofs.M13.dFd R.geometry P.m13 _ (path.curve s).2,
    ← R.history.aBH _ ht (path.curve s).2]
  exact hfloor.trans (hp.2.1 _ (mem_univ _))
theorem ixd (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} (H : cJ5 T hT hTF x r)
    (ab5 : ai7 F) (aR9 : T ≤ wO (p.i + 1))
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL T 0 tau
      ((H.e9.geometry.ag2 T).identification H.center).val y)
    (kB : tau ≤ T - wO (p.i - 1))
    (abf : ag5 H.e9.geometry.toacL path < aPZ p) :
    (∫ s in 0..tau, Real.sqrt s * bwk path s) ≤ ddE p := by
  have hstart : 0 ≤ wO (p.i - 1) := by unfold wO; positivity
  have jUE : tau ≤ T := by linarith
  have ko : Icc (T - tau) T ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hscalar := l0p P ab5 H.e9 path ko
  have hbound := pLN P.m12 path (K := 6) (by norm_num)
    (fun s hs => hscalar s ⟨hs.1.le, hs.2.le⟩)
  have ixe : tau ≤ wO (p.i + 1) := jUE.trans aR9
  have hH : 0 ≤ wO (p.i + 1) := by unfold wO; positivity
  have bHJ := mul_le_mul ixe (Real.sqrt_le_sqrt ixe)
    (Real.sqrt_nonneg tau) hH
  unfold ddE
  nlinarith
theorem pLO (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} (H : cJ5 T hT hTF x r)
    (ab5 : ai7 F) (aR9 : T ≤ wO (p.i + 1))
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL T 0 tau
      ((H.e9.geometry.ag2 T).identification H.center).val y)
    (kB : tau ≤ T - wO (p.i - 1))
    (abf : ag5 H.e9.geometry.toacL path < aPZ p) :
    IntervalIntegrable (k6.aFz path) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz path s) ≤
        2 * ddE p := by
  refine ⟨?_, (l0q P.m12 path).trans ?_⟩
  · change IntervalIntegrable (fun s =>
      H.e9.geometry.toacL.e9.q8.inner (path.curve (s ^ 2))
        ((2 * s) • path.zP (s ^ 2))
        ((2 * s) • path.zP (s ^ 2))) volume 0 (Real.sqrt tau)
    simpa only [Real.sqrt_zero] using k6.d9k path P.m12
  · exact mul_le_mul_of_nonneg_left
      (ixd P p H ab5 aR9 path kB abf) (by norm_num)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Function
universe u
namespace PoincareMT.je
open Proofs.M12 Proofs.wI
private theorem l0A {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
private theorem xIT {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {p q : G.point} (h : p = q) (hp : p.1 ∈ G.interval) (hq : q.1 ∈ G.interval) :
    HEq (H.forward p.1 hp p.2) (H.forward q.1 hq q.2) := by
  cases h
  rfl
theorem pLX
    {F : kW.{u}} {W : al9 F}
    (R : cnN W) {T b S : ℝ}
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qr (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (ahM : Icc (T + b) T ⊆ R.history.generalized.interval)
    (agZ : ∀ h z, z ∈ U → HEq (e.forward 0 h z) z)
    (hT : T ∈ R.history.generalized.interval)
    (center : (R.history.generalized.slice T).carrier) (x0 : U)
    (hcenter : R.history.history.forward T hT center = x0.val)
    {endpoint : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S
      ((R.geometry.ag2 T).identification center).val endpoint)
    {tau : ℝ} (kB : tau ∈ Icc 0 S) (aw7 : b < -tau)
    (htime : (path.curve tau).1 ∈ R.history.generalized.interval) :
    ∃ s : ℝ, ∃ hs : s ∈ Icc b 0, ∃ z : U,
      s = -tau ∧ HEq
        (R.history.history.forward (path.curve tau).1 htime (path.curve tau).2)
        (e.forward s hs z.val) := by
  have hb : b < 0 := aw7.trans_le (neg_nonpos.mpr kB.1)
  obtain ⟨c, hbc, dSh⟩ := exists_between aw7
  have hc : c < 0 := dSh.trans_le (neg_nonpos.mpr kB.1)
  let J : mO := {
    domain := Icc c 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨c, ⟨le_rfl, hc.le⟩, 0, ⟨hc.le, le_rfl⟩, hc.ne⟩ }
  have hsub : J.domain ⊆ Icc b 0 := Icc_subset_Icc hbc.le le_rfl
  let short := e.restrict hsub J.ordConnected (Subset.refl (U : Set (F.slice T).carrier))
  have lB : ∀ s ∈ J.domain, T + s / 1 ∈ R.history.generalized.interval := by
    intro s hs
    apply ahM
    simp only [div_one]
    exact ⟨by linarith [(hsub hs).1], by linarith [hs.2]⟩
  have l7 : ∀ s hs, short.forward s hs '' (U : Set (F.slice T).carrier) ⊆
      aUP F (T + s / 1) := by
    intro s hs
    exact e.dds (hsub hs)
      ⟨b, ⟨le_rfl, hb.le⟩, hbc.trans_le hs.1⟩
  obtain ⟨d, hd, _⟩ := R.history.cJP (F.slice T) T 1
    J.domain U U.isOpen lB short l7
  have aar : (ap5 T 1 d.iO J).domain ⊆
      R.history.generalized.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact lB s hs
  have hzero : 0 ∈ J.domain := ⟨hc.le, le_rfl⟩
  have hbase : d.aaF 0 hzero x0.val =
      (⟨T, center⟩ : R.history.generalized.point) := by
    apply Sigma.ext (by simp [abI.aaF])
    exact l0A R.history.history (lB 0 hzero) hT (by simp)
      ((heq_of_eq (hd 0 hzero x0.val x0.property)).trans
        ((agZ (hsub hzero) x0.val x0.property).trans (heq_of_eq hcenter.symm)))
  let gamma : Icc 0 tau → R.geometry.realization.e9.Point := fun s => path.curve s.val
  let : Qw (Icc 0 tau) := Subtype.preconnectedSpace isPreconnected_Icc
  have hcont : Qn gamma := continuousOn_iff_continuous_domRestrict.mp
    (path.bqM.mono (Icc_subset_Icc le_rfl kB.2))
  have l0B : ∀ s, R.geometry.realization.e9.rW (gamma s) ∈
      (ap5 T 1 d.iO J).domain := by
    intro s
    refine ⟨-s.val, ⟨by linarith [s.property.2], neg_nonpos.mpr s.property.1⟩, ?_⟩
    change T + (-s.val) / 1 = (path.curve s.val).1
    have ixj : (path.curve s.val).1 = T - s.val :=
      path.ay6 s.val ⟨s.property.1, s.property.2.trans kB.2⟩
    rw [ixj]
    ring
  have hin : ∃ s, gamma s ∈ range (ato R.geometry.realization d) := by
    refine ⟨⟨0, ⟨le_rfl, kB.1⟩⟩,
      ⟨((bCH T 1 d.iO J).symm ⟨0, hzero⟩, x0), ?_⟩⟩
    rw [dUR, hbase]
    change (⟨T, center⟩ : R.history.generalized.point) = path.curve 0
    rw [path.aTy]
    exact ((R.geometry.ag2 T).b5T center).symm
  obtain ⟨p, hp⟩ := pL8 R.geometry.realization d isCompact_Icc
    hcompact aar gamma hcont l0B hin ⟨tau, ⟨kB.1, le_rfl⟩⟩
  let q := bCH T 1 d.iO J p.1
  have heq : d.aaF q.val q.property p.2.val = path.curve tau := hp
  have u7 : q.val = -tau := by
    have h := congrArg Sigma.fst heq
    change T + q.val / 1 = (path.curve tau).1 at h
    have ixj : (path.curve tau).1 = T - tau := path.ay6 tau kB
    rw [ixj] at h
    linarith
  refine ⟨q.val, hsub q.property, p.2, u7, ?_⟩
  exact (xIT R.history.history heq.symm htime (lB q.val q.property)).trans
    (heq_of_eq (hd q.val q.property p.2.val p.2.property))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
theorem l0o
    {F : kW.{u}} {W : al9 F}
    (R : cnN W) {T S : ℝ}
    {x y : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S x y)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hst : s ≤ t)
    (hpos : cJ7 R.history.history (path.curve t)) :
    cJ7 R.history.history (path.curve s) := by
  let gamma : ℝ → R.history.generalized.point := fun r => path.curve (t - r)
  have hmaps : MapsTo (fun r : ℝ => t - r) (Icc 0 (t - s)) (Icc 0 S) := by
    intro r hr
    exact ⟨by linarith [hr.2, hs.1], by linarith [hr.1, ht.2]⟩
  have hcont : Qg gamma (Icc 0 (t - s)) := path.bqM.comp
    (continuous_const.sub continuous_id).continuousOn hmaps
  have lB : MonotoneOn (fun r => (gamma r).1) (Icc 0 (t - s)) := by
    intro a ha b hb hab
    have hca := path.ay6 (t - a) (hmaps ha)
    have hcb := path.ay6 (t - b) (hmaps hb)
    change (gamma a).1 = T - (t - a) at hca
    change (gamma b).1 = T - (t - b) at hcb
    change (gamma a).1 ≤ (gamma b).1
    rw [hca, hcb]
    linarith
  have hstart : cJ7 R.history.history (gamma 0) := by
    simpa only [gamma, sub_zero] using hpos
  have j6 := pLM R.history.history (sub_nonneg.mpr hst)
    gamma hcont lB hstart
  simpa only [gamma, sub_sub_cancel] using j6
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
open Proofs.je
theorem xIM
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {auO l0 V epsilon age : ℝ} (U : bvJ.{u} 3 auO l0 V)
    (hepsilon : 0 < epsilon) (aoM : 0 < age)
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qi M] [Qp M]
    [CompactSpace M] [Qk M]
    {b T tau r : ℝ} (hbt : b < T) (F : bY 3 M (Icc b T)) (x : M)
    (exu : tau < T - b) (ecE : tau ≤ auO) (jUK : age ≤ tau)
    (A : Set M) (hA : IsOpen A)
    (cb4 : ∀ q ∈ A, aat F T x q tau ≤ l0)
    (z9 : ENNReal.ofReal V ≤ m7 (F.metric (T - tau)) A)
    (hr : 0 < r) (byH : r ≤ epsilon)
    (kq : ∀ s ∈ Icc b T, T - r ^ 2 ≤ s → ∀ q ∈ (F.metric T).ball x r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal ((U.kappa * ew7 epsilon age ^ 3) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  let theta := ew7 epsilon age
  have lX : 0 < theta ∧ theta ≤ 1 := lX7 hepsilon aoM
  have azm : 0 < theta * r := mul_pos lX.1 hr
  have bxh : theta * r ≤ r := mul_le_of_le_one_left hr.le lX.2
  have bOk : (theta * r) ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ azm.le hr.le).mpr bxh
  have fYf : (theta * r) ^ 2 ≤ tau :=
    (xxN hepsilon aoM hr byH).trans
      ((half_le_self aoM.le).trans jUK)
  have ahJ : (F.metric T).ball x (theta * r) ⊆ (F.metric T).ball x r := by
    intro q hq
    exact hq.trans_le (ENNReal.ofReal_le_ofReal bxh)
  have jUO : ∀ s ∈ Icc (T - (theta * r) ^ 2) T,
      ∀ q ∈ (F.metric T).ball x (theta * r),
        (F.connection s).iQ q ≤ (theta * r)⁻¹ ^ 2 := by
    intro s hs q hq
    have hsI : s ∈ Icc b T := ⟨by linarith [hs.1], hs.2⟩
    apply (kq s hsI (by linarith [hs.1]) q (ahJ hq)).trans
    exact (sq_le_sq₀ (inv_nonneg.mpr hr.le) (inv_nonneg.mpr azm.le)).mpr
      ((inv_le_inv₀ hr azm).mpr bxh)
  exact pIu (F.metric T) x hr.le lX.2
    (pLS j5 acC bPo cH9 U hbt F x
      (aoM.trans_le jUK) exu ecE A hA cb4 z9 azm fYf jUO)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xJo
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {l0 V : ℝ} (U : bvJ.{u} 3 1 l0 V)
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qi M] [Qp M]
    [CompactSpace M] [Qk M]
    {b T tau r : ℝ} (hbt : b < T) (F : bY 3 M (Icc b T)) (x : M)
    (kB : 0 < tau) (exu : tau < T - b)
    (E : Set M) (hE : IsOpen E)
    (cb4 : ∀ y ∈ E, aat F T x y tau ≤ l0)
    (z9 : ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) ≤
      m7 (F.metric (T - tau)) E)
    (hr : 0 < r) (fYf : r ^ 2 ≤ tau)
    (kq : ∀ s ∈ Icc (T - r ^ 2) T, ∀ y ∈ (F.metric T).ball x r,
      (F.connection s).iQ y ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (U.kappa * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  have hd : 0 < T - b := sub_pos.mpr hbt
  have yT : 0 < Real.sqrt (T - b) := Real.sqrt_pos.mpr hd
  have c09 : Real.sqrt (T - b) ^ 2 = T - b := Real.sq_sqrt hd.le
  let sigma := tau / (T - b)
  let rho := r / Real.sqrt (T - b)
  have oO : 0 < sigma := div_pos kB hd
  have ixt : sigma < 1 := (div_lt_one hd).mpr exu
  have jD : 0 < rho := div_pos hr yT
  have lB : (T - b) * sigma = tau := by dsimp only [sigma]; field_simp
  have eHY : (T - b) * rho ^ 2 = r ^ 2 := by
    dsimp only [rho]
    rw [div_pow, c09, mul_div_cancel₀ _ hd.ne']
  have xJp : rho ^ 2 ≤ sigma := by nlinarith [fYf]
  obtain ⟨G, hG⟩ := xJl acC hbt F
  have wL (s : ℝ) : b + (T - b) * (1 - s) = T - (T - b) * s := by ring
  have d7 (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) sigma)
      (y : M) (v w : Qc (𝓡 3) y) :
      (G.metric (1 - s)).inner y v w =
        (T - b)⁻¹ * (F.metric (T - (T - b) * s)).inner y v w := by
    simpa only [wL] using (hG (1 - s)).1 y v w
  have hscalar (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) sigma) (y : M) :
      (G.connection (1 - s)).aF y =
        (T - b) * (F.connection (T - (T - b) * s)).aF y := by
    exact ((hG (1 - s)).2.1 y).trans
      (congrArg (fun t : ℝ => (T - b) * (F.connection t).aF y) (wL s))
  have xJq (y : M) (hy : y ∈ E) : aat G 1 x y sigma ≤ l0 := by
    have h := xJr cH9 hbt oO ixt.le
      F G d7 hscalar x y
    rw [lB] at h
    exact h.trans (cb4 y hy)
  have xJs : b + (T - b) * (1 - sigma) = T - tau := by rw [wL, lB]
  have l0M : 0 < (Real.sqrt (T - b))⁻¹ ^ 3 := by positivity
  have xJt : ENNReal.ofReal V ≤
      m7 (G.metric (1 - sigma)) E := by
    rw [(hG (1 - sigma)).2.2.2.2 E, xJs]
    calc
      ENNReal.ofReal V = ENNReal.ofReal ((Real.sqrt (T - b))⁻¹ ^ 3) *
          ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) := by
        rw [← ENNReal.ofReal_mul l0M.le]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right z9 _
  have yP : b + (T - b) * (1 : ℝ) = T := by ring
  have hball : (G.metric 1).ball x rho = (F.metric T).ball x r := by
    simpa only [rho, yP] using (hG 1).2.2.2.1 x r
  have xJu : ∀ s ∈ Icc (1 - rho ^ 2) 1,
      ∀ y ∈ (G.metric 1).ball x rho, (G.connection s).iQ y ≤ rho⁻¹ ^ 2 := by
    intro s hs y hy
    rw [hball] at hy
    have ht : b + (T - b) * s ∈ Icc (T - r ^ 2) T := by
      constructor <;> nlinarith [hs.1, hs.2]
    rw [(hG s).2.2.1 y]
    calc
      _ ≤ (T - b) * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (kq _ ht y hy) hd.le
      _ = rho⁻¹ ^ 2 := by
        dsimp only [rho]
        rw [inv_div, div_pow, c09]
        simp only [inv_pow, div_eq_mul_inv]
  have hbound := PoincareMT.je.pLS j5 acC bPo cH9 U
    (by norm_num : (0 : ℝ) < 1) G x oO (by simpa only [sub_zero] using ixt)
    ixt.le E hE xJq xJt jD xJp xJu
  rw [hball, (hG 1).2.2.2.2, yP] at hbound
  have hleft : ENNReal.ofReal (U.kappa * rho ^ 3) =
      ENNReal.ofReal ((Real.sqrt (T - b))⁻¹ ^ 3) * ENNReal.ofReal (U.kappa * r ^ 3) := by
    rw [← ENNReal.ofReal_mul l0M.le]
    congr 1
    dsimp only [rho]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  rw [hleft] at hbound
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr l0M).ne'
    ENNReal.ofReal_ne_top).mp hbound
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem jTS
    {F : kW.{u}} {t : ℝ} {x y : (F.slice t).carrier}
    (mo : ¬ auT F t x)
    (hy : y ∈ connectedComponent x) :
    ¬ auT F t y := by
  intro hpos
  apply mo
  intro z hz
  exact hpos z (by simpa only [connectedComponent_eq hy] using hz)
theorem xLl
    (S : afB.{u}) {H B : ℝ}
    (hH : 0 < H) (hB : wI.bcJ S ≤ B) :
    0 < (Real.sqrt H)⁻¹ / (8 * B) :=
  div_pos (inv_pos.mpr (Real.sqrt_pos.mpr hH))
    (mul_pos (by norm_num) ((wI.exy S).trans_le hB))
theorem pNp
    (S : afB.{u}) (F : kW.{u})
    (t : ℝ) {rho H B : ℝ} (hH : 0 < H)
    (oW : rho⁻¹ ^ 2 ≤ H) (hB : wI.bcJ S ≤ B)
    (ae8 : ∀ y : (F.slice t).carrier,
      rho⁻¹ ^ 2 ≤ (F.connection t).aF y →
        ajR F t y F.parameters.epsilon S.setup.C)
    (x : (F.slice t).carrier)
    (mo : ¬ auT F t x)
    (hcenter : (F.connection t).aF x ≤ H) :
    ∀ y ∈ (F.metric t).ball x ((Real.sqrt H)⁻¹ / (8 * B)),
      (F.connection t).aF y ≤ 2 * H := by
  have hr : 0 < (Real.sqrt H)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  have hsq : ((Real.sqrt H)⁻¹)⁻¹ ^ 2 = H := by
    rw [inv_inv, Real.sq_sqrt hH.le]
  have h := wI.l1K S F t x hB hr mo
    (by simpa only [hsq] using hcenter)
    (fun y _ hy => ae8 y (oW.trans (by simpa only [hsq] using hy)))
  simpa only [hsq] using h
theorem pIt (P : alX.{u})
    (S : afB.{u}) (F : kW.{u})
    (t : ℝ) {rho H B : ℝ} (hH : 0 < H)
    (oW : rho⁻¹ ^ 2 ≤ H) (hB : wI.bcJ S ≤ B)
    (ae8 : ∀ y : (F.slice t).carrier,
      rho⁻¹ ^ 2 ≤ (F.connection t).aF y →
        ajR F t y F.parameters.epsilon S.setup.C)
    (ab5 : aUJ (F.connection t) t)
    (x : (F.slice t).carrier)
    (mo : ¬ auT F t x)
    (hcenter : (F.connection t).aF x ≤ H) :
    ∀ y ∈ (F.metric t).ball x ((Real.sqrt H)⁻¹ / (8 * B)),
      (F.connection t).iQ y ≤ 13 * max (2 * H) (Real.exp 4) := by
  intro y hy
  have hscalar := pNp S F t hH oW hB ae8
    x mo hcenter y hy
  exact (wI.gHb P.towI ab5 (mem_univ y)).trans
    (mul_le_mul_of_nonneg_left (max_le_max_right _ hscalar) (by norm_num))
theorem xLo (P : alX.{u})
    (S : afB.{u}) (F : kW.{u})
    (t : ℝ) {rho H B : ℝ} (hH : 0 < H)
    (oW : rho⁻¹ ^ 2 ≤ H) (hB : wI.bcJ S ≤ B)
    (ae8 : ∀ y : (F.slice t).carrier,
      rho⁻¹ ^ 2 ≤ (F.connection t).aF y →
        ajR F t y F.parameters.epsilon S.setup.C)
    (ab5 : aUJ (F.connection t) t)
    (gamma : ℝ → (F.slice t).carrier) (kN : Qg gamma (Icc 0 1))
    (mo : ¬ auT F t (gamma 0))
    (hscalar : ∀ s ∈ Icc (0 : ℝ) 1, (F.connection t).aF (gamma s) ≤ H) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ (F.metric t).ball (gamma s) ((Real.sqrt H)⁻¹ / (8 * B)),
        (F.connection t).aF y ≤ 2 * H ∧
        (F.connection t).iQ y ≤ 13 * max (2 * H) (Real.exp 4) := by
  intro s hs y hy
  have xO : gamma s ∈ connectedComponent (gamma 0) :=
    (isPreconnected_Icc.image gamma kN).subset_connectedComponent
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨s, hs, rfl⟩
  have fXF := jTS mo xO
  exact ⟨pNp S F t hH oW hB ae8
      (gamma s) fXF (hscalar s hs) y hy,
    pIt P S F t hH oW hB ae8 ab5
      (gamma s) fXF (hscalar s hs) y hy⟩
theorem iwc
    (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) {t : ℝ}
    (ht : t ∈ abg O ∩ cu7 p)
    (y : (F.slice t).carrier)
    (hscalar : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ (F.connection t).aF y) :
    ajR F t y F.parameters.epsilon S.setup.C := by
  have h := old.jSP (p.r_pos _) le_rfl t ht
    (O.adn ht.1) y hscalar
  rw [old.C_eq, compatible.ayk] at h
  exact h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem jTu
    {F : kW.{u}} {C : l5.{u}}
    {origin Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin Q I U) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s = t) (x : C.carrier) :
    HEq (e.forward s hs x) (e.forward t ht x) := by
  cases hst
  rfl
theorem ivo
    {F : kW.{u}} {C D : l5.{u}}
    {origin Q a : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set D.carrier}
    (e : rJ F C origin Q I U)
    (f : rJ F D origin Q J V)
    (ha : a ≤ 0) (hI : Icc a 0 ⊆ I) (hJ : Icc a 0 ⊆ J)
    (x : C.carrier) (hx : x ∈ U) (y : D.carrier) (hy : y ∈ V)
    (yP : e.forward 0 (hI ⟨ha, le_rfl⟩) x =
      f.forward 0 (hJ ⟨ha, le_rfl⟩) y) :
    e.forward a (hI ⟨le_rfl, ha⟩) x = f.forward a (hJ ⟨le_rfl, ha⟩) y := by
  have hQ := e.iO
  have hmem : MapsTo (fun z : ℝ => Q * z) (Icc (a / Q) 0) (Icc a 0) := by
    intro z hz
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hQ).mp hz.1,
      mul_nonpos_of_nonneg_of_nonpos hQ.le hz.2⟩
  have hmono : StrictMonoOn (fun z : ℝ => Q * z) (Icc (a / Q) 0) :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h hQ
  have lB (z : ℝ) (_hz : z ∈ Icc (a / Q) 0) :
      origin + z / 1 = origin + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let e' := Proofs.je.bm9 e (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc (fun z => Q * z) (fun _ hz => hI (hmem hz)) hmono lB
  let f' := Proofs.je.bm9 f (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc (fun z => Q * z) (fun _ hz => hJ (hmem hz)) hmono lB
  have pGP (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      HEq (e'.forward z hz x) (e.forward (Q * z) (hI (hmem hz)) x) :=
    Proofs.je.bo7 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) (fun _ hz => hI (hmem hz)) hmono lB z hz x
  have pGQ (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      HEq (f'.forward z hz y) (f.forward (Q * z) (hJ (hmem hz)) y) :=
    Proofs.je.bo7 f (by norm_num) ordConnected_Icc
      (fun z => Q * z) (fun _ hz => hJ (hmem hz)) hmono lB z hz y
  have haQ : a / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hQ.le
  have hzero : (0 : ℝ) ∈ Icc (a / Q) 0 := ⟨haQ, le_rfl⟩
  have he0 : HEq (e'.forward 0 hzero x) (e.forward 0 (hI ⟨ha, le_rfl⟩) x) := by
    exact (pGP 0 hzero).trans (jTu e _ _ (mul_zero Q) x)
  have hf0 : HEq (f'.forward 0 hzero y) (f.forward 0 (hJ ⟨ha, le_rfl⟩) y) := by
    exact (pGQ 0 hzero).trans (jTu f _ _ (mul_zero Q) y)
  have hagree := fXl e' f' haQ (Subset.refl _)
    (Subset.refl _) x hx y hy (eq_of_heq (he0.trans ((heq_of_eq yP).trans hf0.symm)))
  have u7 : Q * (a / Q) = a := by field_simp
  have hea : HEq (e'.forward (a / Q) ⟨le_rfl, haQ⟩ x)
      (e.forward a (hI ⟨le_rfl, ha⟩) x) := by
    exact (pGP (a / Q) ⟨le_rfl, haQ⟩).trans (jTu e _ _ u7 x)
  have hfa : HEq (f'.forward (a / Q) ⟨le_rfl, haQ⟩ y)
      (f.forward a (hJ ⟨le_rfl, ha⟩) y) := by
    exact (pGQ (a / Q) ⟨le_rfl, haQ⟩).trans (jTu f _ _ u7 y)
  exact eq_of_heq (hea.symm.trans ((heq_of_eq hagree).trans hfa))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFa
    {M : Type u} [Qb M] [Qd E M]
    [Qe (𝓡 3) ∞ M]
    {X : Type v} [Qb X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T2Space X] [Qk X]
    (phi : Qm (𝓡 3) (𝓡 3) X M ∞)
    {V : Set M} {q : M} (hV : V = connectedComponent q)
    (hcompact : Qr V) (w7 : V ⊆ phi.target) :
    Qr (univ : Set X) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  let S := phi.symm '' V
  have hScompact : Qr S :=
    hcompact.image_of_continuousOn (phi.contMDiffOn_invFun.continuousOn.mono w7)
  have hVopen : IsOpen V := by
    rw [hV]
    exact isOpen_connectedComponent
  have hSopen : IsOpen S :=
    phi.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target hVopen w7
  have hSne : S.Nonempty := by
    refine ⟨phi.symm q, mem_image_of_mem _ ?_⟩
    rw [hV]
    exact mem_connectedComponent
  have lV8 : IsClopen S := ⟨hScompact.isClosed, hSopen⟩
  have fMR : S = univ := lV8.eq_univ hSne
  rwa [fMR] at hScompact
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
open nD
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoY
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2) :
    Nat.floor (2 * epsilon)⁻¹ + 1 ≤ Nat.floor epsilon⁻¹ := by
  have hi : (1 / 2 : ℝ)⁻¹ ≤ epsilon⁻¹ := inv_anti₀ hepsilon (by linarith)
  norm_num at hi
  have o8 : (2 * epsilon)⁻¹ + 1 ≤ epsilon⁻¹ := by
    rw [mul_inv_rev]
    norm_num
    linarith
  simpa only [Nat.floor_add_one (by positivity : 0 ≤ (2 * epsilon)⁻¹)] using
    Nat.floor_mono                   o8
theorem xom
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    {b K : ℝ} (hb : 0 < b) (hK : 1 ≤ K) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ 1 / 2 ∧
      ∀ (M : Type u) (X : Type v) [TopologicalSpace M] [TopologicalSpace X]
        [ChartedSpace E M] [ChartedSpace E X]
        [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ X] [T2Space M]
        (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
        (N : d9 g), N.epsilon = epsilon →
      ∀ (D : aO h) (psi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞),
      N.carrier ⊆ psi.source →
      (∀ (q : aZ) (s : ℝ), s ∈ Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ →
        ∃ c : PartialDiffeomorph (𝓡 3) (𝓡 3) M E ∞,
          N.cO (q, s) ∈ c.source ∧ ‖c (N.cO (q, s))‖ ≤ K ∧
          let B := RiemannianMetric.c7
            (M13.ado g (N.scale⁻¹ ^ 2)
              (sq_pos_of_pos (inv_pos.mpr N.iO))) c.symm
          let T := fun y => N.scale⁻¹ ^ 2 •
            (h.c7 (psi ∘ c.symm) y - g.c7 c.symm y)
          (∀ j ≤ Nat.floor (2 * epsilon)⁻¹ + 1,
            ‖iteratedFDeriv ℝ j B (c (N.cO (q, s)))‖ ≤ K) ∧
          (∀ v, b * ‖v‖ ^ 2 ≤ B (c (N.cO (q, s))) v v) ∧
          (∀ j ≤ Nat.floor (2 * epsilon)⁻¹,
            ‖iteratedFDeriv ℝ j T (c (N.cO (q, s)))‖ ≤ delta)) →
      |N.scale ^ 2 * D.aF (psi N.center) - 1| ≤ sigma →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.center = psi N.center ∧ W.connection = D ∧
        W.carrier = psi '' N.region (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ∧
        W.cO = psi ∘ N.cO := by
  let m := Nat.floor (2 * epsilon)⁻¹
  have hm : m + 1 ≤ Nat.floor epsilon⁻¹ :=
    xoY hepsilon cQ
  obtain ⟨D0, hD0, hmap⟩ :=
    xoZ.{u} m hm hb hK
  obtain ⟨C, hC, yJ⟩ :=
    xoi.{u, v} m hD0
  obtain ⟨rho, jD, sigma, oO, dqv, himage⟩ :=
    xo0.{u, v} hepsilon cQ
  let delta := rho / (C + 1)
  have hdelta : 0 < delta := div_pos jD (by positivity)
  have lV5 : C * delta ≤ rho := by
    have heq : (C + 1) * delta = rho := by dsimp only [delta]; field_simp
    nlinarith
  refine ⟨delta, hdelta, sigma, oO, dqv, ?_⟩
  intro M X _ _ _ _ _ _ _ g h N hN D psi hsource abp hscalar
  apply himage M X g h N hN D psi hsource ?_ hscalar
  intro q s hs j hj a d
  obtain ⟨c, hc, hcenter, hBj, hfloor, hTj⟩ := abp q s hs
  have hinv : (2 * epsilon)⁻¹ ≤ epsilon⁻¹ := inv_anti₀ hepsilon (by linarith)
  have cA8 : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨(neg_le_neg hinv).trans_lt hs.1, hs.2.trans_le hinv⟩
  have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simpa only [hN] using cA8
  have lWd := hmap M g N hN c q s cA8 hc hcenter hBj hfloor
  have hf0 : ((c : M → E) ∘ N.bhF q s) 0 =
      c (N.cO (q, s)) :=
    congrArg c (congrArg N.cO (dT5 q s))
  apply (yJ M X g N h psi hsource c q s hsN hc
    (fun l hl => lWd l (by omega)) delta hdelta.le (fun l hl => ?_)
    j hj a d).trans lV5
  rw [hf0]
  exact hTj l hl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
theorem xoW
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qk M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {V : (x : M) → Qc (𝓡 n) x} {dQ : ℝ → M → M}
    (hV : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (hs : Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => dQ z.1 z.2))
    (aaV : ∀ x, IsMIntegralCurve (fun t => dQ t x) V)
    (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    {K : Set M} (hK : Qr K) (hne : K.Nonempty)
    (hopen : IsOpen {x | ∃ t : ℝ, ∃ k ∈ K, dQ t k = x}) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  let := g.toMetricSpace
  obtain ⟨B, hB⟩ := xoP
    dQ hzero hadd (xp1 D hV aum hs aaV hzero hadd)
    hK hne hopen D.iQ (pFj D).continuousOn
    (fun t x => (pFP D hV aum hs aaV hzero hadd t).2.1 x)
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x => (hB x).trans (le_max_right _ _)⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpb
    {α : Type*} {l : Filter α} [l.NeBot]
    {aa1 : α → RiemannianMetric 3 E} {g : RiemannianMetric 3 E}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g) (x : E)
    (nQ : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (aa1 k).inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) x)))
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in l, ∀ v w : E,
      -eta ≤ (aiq k).oH x v w) :
    D.aaO x := by
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.em9 x
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis nQ
  have hinner (v w : E) : Tendsto (fun k => (aa1 k).inner x v w) l
      (𝓝 (g.inner x v w)) := by
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.continuousAt.tendsto.comp hzero)
  have horth : ∀ v w : E, g.inner x v v = 1 → g.inner x w w = 1 →
      g.inner x v w = 0 → 0 ≤ D.oH x v w := by
    intro v w hv hw hvw
    have hnum := aO.fDi
      aiq D x v w v w hzero hone htwo
    have acN := ((hinner v v).mul (hinner w w)).sub ((hinner v w).pow 2)
    have hnonzero : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 := by
      simp only [hv, hw, hvw]
      norm_num
    have b1Q : Tendsto (fun k => (aiq k).oH x v w) l
        (𝓝 (D.oH x v w)) := hnum.div acN hnonzero
    apply le_of_forall_pos_le_add
    intro eta jh
    have hle : -eta ≤ D.oH x v w :=
      ge_of_tendsto b1Q ((jG eta jh).mono fun k hk => hk v w)
    linarith
  exact D.jQW
    D.bRZ x
    (D.jf6 x horth)
theorem pFt
    {α : Type*} {l : Filter α} [l.NeBot]
    {M : Type*} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {aa1 : α → RiemannianMetric 3 M} {g : RiemannianMetric 3 M}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g) (x : M)
    (nQ : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => (aa1 k).c7 (extChartAt (𝓡 3) x).symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
          (extChartAt (𝓡 3) x x)) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => g.c7 (extChartAt (𝓡 3) x).symm y
            (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
          (extChartAt (𝓡 3) x x))))
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in l, ∀ (y : M)
      (v w : Qc (𝓡 3) y), -eta ≤ (aiq k).oH y v w) :
    D.aaO x := by
  classical
  let c := extChartAt (𝓡 3) x
  let p := c x
  have hp : p ∈ c.target := mem_extChartAt_target x
  have hc : IsOpen c.target := isOpen_extChartAt_target x
  have hf : Qj (𝓡 3) (𝓡 3) ∞ c.symm c.target :=
    fun y hy => contMDiffWithinAt_extChartAt_symm_target x hy
  have hinj (y : E) (hy : y ∈ c.target) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) c.symm y) := by
    have h := isInvertible_mfderivWithin_extChartAt_symm hy
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h.injective
  choose G DG V hVo hpV hVU hcoeff using fun k =>
    (aa1 k).eT0 c.symm hc hp hf hinj
  obtain ⟨gE, DE, Z, hZo, hpZ, hZU, hE⟩ :=
    g.eT0 c.symm hc hp hf hinj
  have hgj (h : RiemannianMetric 3 E) (g' : RiemannianMetric 3 M)
      (heq : h.jd =ᶠ[𝓝 p] g'.c7 c.symm)
      (r : ℕ) (a b : Fin 3) :
      iteratedFDeriv ℝ r (fun y => h.inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p =
        iteratedFDeriv ℝ r (fun y => g'.c7 c.symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p := by
    have heq' : (fun y => h.inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p]
        (fun y => g'.c7 c.symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) :=
      heq.mono fun y hy => congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ =>
        B (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) hy
    exact (heq'.iteratedFDeriv ℝ r).self_of_nhds
  have xpc (k : α) : (G k).jd =ᶠ[𝓝 p]
      (aa1 k).c7 c.symm :=
    Filter.mem_of_superset ((hVo k).mem_nhds (hpV k)) (hcoeff k)
  have lWh : gE.jd =ᶠ[𝓝 p] g.c7 c.symm :=
    Filter.mem_of_superset (hZo.mem_nhds hpZ) hE
  have xpd : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (G k).inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => gE.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
    intro r hr a b
    simpa only [hgj (G _) _ (xpc _) r a b, hgj gE g lWh r a b]
      using nQ r hr a b
  have xpe : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in l, ∀ v w : E,
      -eta ≤ (DG k).oH p v w := by
    intro eta jh
    filter_upwards [jG eta jh] with k hk v w
    rw [M36.cyk (DG k) (aiq k)
      (hVo k) (hf.mono (hVU k)) (fun y hy a b =>
        congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B a b) (hcoeff k y hy)) (hpV k) v w]
    exact hk _ _ _
  have yZ := xpb DG DE p xpd xpe
  have htarget := (DE.bOd D
    (f := c.symm) (U := Z) hZo (hf.mono hZU) (fun y hy a b =>
      congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B a b) (hE y hy)) hpZ).mp yZ
  have hpx : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  exact hpx ▸ htarget
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
theorem pFf
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hcompact : Qr (univ : Set M)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (pFj D).continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  exact (hB (mem_image_of_mem D.iQ (mem_univ x))).trans (le_max_right _ _)
theorem xpt
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {iva : ℝ} (cmb : 0 < iva) (jg : iva ≤ N.scale) :
    N.connection.aF N.center ≤ iva⁻¹ ^ 2 := by
  have aC5 : N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
    rw [N.aye, inv_pow,
      ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  rw [← aC5]
  exact pow_le_pow_left₀ (inv_nonneg.mpr N.iO.le)
    ((inv_le_inv₀ N.iO cmb).mpr jg) 2
theorem pE9
    {M : Type*} [Qb M] [Qi M] [Qp M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {x : M} (hx : x ∈ N.core) :
    N.connection.aF x ≤
      N.aan * N.j9.connection.aF N.j9.center := by
  have bty : x ∈ N.vQ :=
    interior_subset (N.ar6 ▸ hx)
  have bDp : x ∈ N.carrier := by
    rw [N.al8] at bty
    exact bty.1
  have j6 : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  obtain ⟨b, hb, hratio⟩ := N.aKj
  rw [N.baK]
  exact (hratio _ j6 _ bDp).trans
    (mul_le_mul_of_nonneg_right hb.le (N.ahx _ j6).le)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrj
    {X : Type u} {Y : Type v} {M : Type w}
    [Qb X] [Qb Y] [Qb M]
    [Qd E X] [Qd E Y] [Qd E M]
    [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y] [Qe (𝓡 3) ∞ M]
    (gY : RiemannianMetric 3 Y) (gM : RiemannianMetric 3 M)
    (j : Qm (𝓡 3) (𝓡 3) Y M ∞) (hj : j.source = univ)
    (d7 : ∀ z (v w : Qc (𝓡 3) z),
      gY.inner z v w = gM.inner (j z)
        (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w))
    (phi : Qm (𝓡 3) (𝓡 3) X Y ∞) (f : X → M)
    (xg : ∀ x ∈ phi.source, j (phi x) = f x)
    (c : Qm (𝓡 3) (𝓡 3) X E ∞)
    {y : E} (hy : y ∈ c.target) (w7 : c.symm y ∈ phi.source) :
    (gY.c7 (phi ∘ c.symm) =ᶠ[𝓝 y]
      gM.c7 (f ∘ c.symm)) ∧
    ∀ m : ℕ, iteratedFDeriv ℝ m (gY.c7 (phi ∘ c.symm)) y =
      iteratedFDeriv ℝ m (gM.c7 (f ∘ c.symm)) y := by
  let q := c.symm.trans phi
  have hyq : y ∈ q.source := ⟨hy, w7⟩
  have fPr : gY.c7 q =ᶠ[𝓝 y]
      gM.c7 (j ∘ q) := by
    filter_upwards [q.open_source.mem_nhds hyq] with z hz
    have hq := q.contMDiffOn_toFun.contMDiffAt (q.open_source.mem_nhds hz)
    have hjs : q z ∈ j.source := hj.symm ▸ mem_univ _
    have hjq := j.contMDiffOn_toFun.contMDiffAt (j.open_source.mem_nhds hjs)
    have hd := mfderiv_comp z (hjq.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))
    ext v w
    change gY.inner (q z) (mfderiv (𝓡 3) (𝓡 3) q z v)
      (mfderiv (𝓡 3) (𝓡 3) q z w) =
        gM.inner (j (q z)) (mfderiv (𝓡 3) (𝓡 3) (j ∘ q) z v)
          (mfderiv (𝓡 3) (𝓡 3) (j ∘ q) z w)
    rw [hd]
    exact d7 (q z) _ _
  have hmaps : j ∘ q =ᶠ[𝓝 y] f ∘ c.symm := by
    filter_upwards [q.open_source.mem_nhds hyq] with z hz
    exact xg (c.symm z) hz.2
  have hcoeff := fPr.trans (pFH gM hmaps)
  refine ⟨hcoeff, ?_⟩
  intro m
  exact (hcoeff.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
variable {M : Type u} {N : Type v} [Qb M] [Qb N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
  [T3Space M] [T3Space N] [Qi M] [Qp M]
  [Qi N] [Qp N]
  [SecondCountableTopology M] [SecondCountableTopology N]
theorem xsQ
    (g : RiemannianMetric 3 M) (cCm : RiemannianMetric 3 N)
    (e : Qm (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    {Q : ℝ} (hQ : 0 < Q)
    (d7 : ∀ x (v w : Qc (𝓡 3) x),
      g.inner x v w = Q * cCm.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p : M) (r : ℝ) (hcover : cCm.ball (e p) (r / Real.sqrt Q) ⊆ e.target) :
    m7 g (g.ball p r) = ENNReal.ofReal (Real.sqrt Q ^ 3) *
      m7 cCm (cCm.ball (e p) (r / Real.sqrt Q)) := by
  let h : RiemannianMetric 3 N := M13.ado cCm Q hQ
  have hm (x : M) (v w : Qc (𝓡 3) x) :
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := d7 x v w
  have hball : h.ball (e p) r = cCm.ball (e p) (r / Real.sqrt Q) :=
    eUQ cCm hQ (e p) r
  rw [pGz g h e hsource hm p r (hball.symm ▸ hcover), hball]
  exact pGA cCm hQ _
theorem pGB
    (g : RiemannianMetric 3 M) (D : aO g)
    (cCm : RiemannianMetric 3 N) (pGC : aO cCm)
    (e : Qm (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    {Q R r K v : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hrR : r ≤ R)
    (d7 : ∀ x (v w : Qc (𝓡 3) x),
      g.inner x v w = Q * cCm.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (hnorm : ∀ x, D.iQ x = pGC.iQ (e x) / Q)
    (p0 : M) (hcompact : Qr (univ : Set N))
    (hcover : cCm.ball (e p0) (6 * R / Real.sqrt Q) ⊆ e.target)
    (kq : ∀ x ∈ cCm.ball (e p0) (5 * R / Real.sqrt Q),
      pGC.iQ x ≤ K * Q)
    (hvol : ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤
      m7 cCm (cCm.ball (e p0) (r / Real.sqrt Q))) :
    Qr (closure (g.ball p0 (5 * R))) ∧
      (∀ x ∈ g.ball p0 (5 * R), D.iQ x ≤ K) ∧
      ENNReal.ofReal v ≤ g.e6 (g.ball p0 r) := by
  let h : RiemannianMetric 3 N := M13.ado cCm Q hQ
  have hm (x : M) (v w : Qc (𝓡 3) x) :
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := d7 x v w
  have hball (s : ℝ) : h.ball (e p0) s = cCm.ball (e p0) (s / Real.sqrt Q) :=
    eUQ cCm hQ (e p0) s
  have asK : h.ball (e p0) (6 * R) ⊆ e.target := (hball _).symm ▸ hcover
  have hp0 : e p0 ∈ h.ball (e p0) (R / 2) := by
    change h.edist (e p0) (e p0) < ENNReal.ofReal (R / 2)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hcl : closure (h.ball (e p0) (5 * R)) ⊆ h.ball (e p0) (6 * R) :=
    h.gE9 (by positivity : 0 ≤ R / 2)
      (by positivity) (by linarith) hp0
  refine ⟨pGb g h e hsource hm p0 (5 * R)
    (hcompact.of_isClosed_subset isClosed_closure (subset_univ _)) (hcl.trans asK), ?_, ?_⟩
  · intro x hx
    have hmem : e x ∈ h.ball (e p0) (5 * R) :=
      (gHC g h e hsource hm p0 x).trans_lt hx
    rw [hnorm]
    exact (div_le_iff₀ hQ).mpr (kq (e x) (hball _ ▸ hmem))
  · have hcr : h.ball (e p0) r ⊆ e.target := fun x hx =>
      asK (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : r ≤ 6 * R)))
    have hfloor := xsR cCm hQ (e p0) hvol
    rw [← pGz g h e hsource hm p0 r hcr] at hfloor
    simpa only [Proofs.M15.auP] using hfloor
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace bTN
variable {A B C D : l5.{u}}
noncomputable def region
    {U : Set A.carrier} {V : Set B.carrier}
    (r : ak4 A B U V)
    (p : Qs (𝓡 3) (𝓡 3) C.carrier A.carrier ∞)
    (q : Qs (𝓡 3) (𝓡 3) B.carrier D.carrier ∞) :
    ak4 C D (p ⁻¹' U) (q.symm ⁻¹' V) where
  map := q ∘ r.map ∘ p
  inverse := p.symm ∘ r.inverse ∘ q.symm
  aoi := by
    rw [Set.image_comp, Set.image_comp,
      Set.image_preimage_eq (f := (p : C.carrier → A.carrier)) _ p.surjective,
      r.aoi, q.image_eq_preimage_symm]
  axZ := by
    rw [Set.image_comp, Set.image_comp,
      Set.image_preimage_eq (f := (q.symm : D.carrier → B.carrier)) _ q.symm.surjective,
      r.axZ, p.symm.image_eq_preimage_symm]
    rfl
  tA := by
    intro x hx
    change p.symm (r.inverse (q.symm (q (r.map (p x))))) = x
    rw [q.symm_apply_apply, r.tA hx]
    exact p.symm_apply_apply x
  z7 := by
    intro x hx
    change q (r.map (p (p.symm (r.inverse (q.symm x))))) = x
    rw [p.apply_symm_apply, r.z7 hx, q.apply_symm_apply]
  agA := q.contMDiff.comp_contMDiffOn (r.agA.comp p.contMDiff.contMDiffOn
    (fun _ hx => hx))
  yF := p.symm.contMDiff.comp_contMDiffOn
    (r.yF.comp q.symm.contMDiff.contMDiffOn (fun _ hx => hx))
@[simp] theorem jNc
    {U : Set A.carrier} {V : Set B.carrier}
    (r : ak4 A B U V)
    (p : Qs (𝓡 3) (𝓡 3) C.carrier A.carrier ∞)
    (q : Qs (𝓡 3) (𝓡 3) B.carrier D.carrier ∞)
    (x : C.carrier) :
    (region r p q).map x = q (r.map (p x)) := rfl
@[simp] theorem ae76
    {U : Set A.carrier} {V : Set B.carrier}
    (r : ak4 A B U V)
    (p : Qs (𝓡 3) (𝓡 3) C.carrier A.carrier ∞)
    (q : Qs (𝓡 3) (𝓡 3) B.carrier D.carrier ∞)
    (x : D.carrier) :
    (region r p q).inverse x = p.symm (r.inverse (q.symm x)) := rfl
end bTN
namespace amG
variable {g₀ : k5} {K : agd}
    {P : aEX} {slice a0T : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier}
    {bXH : ∀ t, RiemannianMetric 3 (a0T t).carrier} {T : ℝ}
noncomputable def transport
    (E : amG g₀ K P slice metric T)
    (φ : ∀ t : Set.Ico E.kQ T,
      Qs (𝓡 3) (𝓡 3) (slice t.1).carrier (a0T t.1).carrier ∞)
    (ψ : Qs (𝓡 3) (𝓡 3) (slice T).carrier (a0T T).carrier ∞)
    (hφ : ∀ (t : Set.Ico E.kQ T) (x : (slice t.1).carrier) v w,
      (bXH t.1).inner (φ t x)
        (mfderiv (𝓡 3) (𝓡 3) (φ t) x v)
        (mfderiv (𝓡 3) (𝓡 3) (φ t) x w) =
        (metric t.1).inner x v w)
    (hψ : ∀ (x : (slice T).carrier) v w,
      (bXH T).inner (ψ x)
        (mfderiv (𝓡 3) (𝓡 3) ψ x v)
        (mfderiv (𝓡 3) (𝓡 3) ψ x w) =
        (metric T).inner x v w)
    (D : bTN.ipQ E
      (φ ⟨E.kQ, ⟨le_rfl, E.ag9⟩⟩)) :
    amG g₀ K P a0T bXH T := by
  let t₀ : Set.Ico E.kQ T := ⟨E.kQ, ⟨le_rfl, E.ag9⟩⟩
  let p := φ t₀
  let F := E.aiO.a5z p.symm
  let wEj : Set (a0T E.kQ).carrier := p.symm ⁻¹' E.aBF
  let aUK : Set (a0T E.kQ).carrier := p.symm ⁻¹' E.acu
  let wEk : ∀ t : Set.Ico E.kQ T,
      Qs (𝓡 3) (𝓡 3) (a0T E.kQ).carrier (a0T t.1).carrier ∞ :=
    fun t => p.symm.trans ((E.abr t).trans (φ t))
  let cap : ∀ i : Fin E.w6,
      cm6 g₀ (a0T T) (bXH T) (P.h T) :=
    fun i => (E.caps i).transport ψ hψ
  refine {
    kQ := E.kQ
    ayz := E.ayz
    ag9 := E.ag9
    pnk_close := E.pnk_close
    aiO := F
    abr := wEk
    clU := by
      intro x
      change φ t₀ (E.abr t₀ (p.symm x)) = x
      rw [show φ t₀ = p from rfl, E.clU, p.apply_symm_apply]
    bhk := by
      intro t x v w
      change (bXH t.1).inner (φ t (E.abr t (p.symm x)))
        (mfderiv (𝓡 3) (𝓡 3) (φ t ∘ (E.abr t ∘ p.symm)) x v)
        (mfderiv (𝓡 3) (𝓡 3) (φ t ∘ (E.abr t ∘ p.symm)) x w) =
        (F.metric t.1).inner x v w
      rw [(φ t).mfderiv_comp (by simp), p.symm.lKw (by simp)]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [hφ t (E.abr t (p.symm x)) _ _, E.bhk t (p.symm x)]
      exact (E.aiO.eOe p.symm t.1 x v w).symm
    aBF := wEj
    aBF_eq := by
      ext x
      change p.symm x ∈ E.aBF ↔ _
      rw [E.aBF_eq]
      simp only [F, bY.fMk]
      rfl
    aBF_open := by
      exact E.aBF_open.preimage p.symm.continuous
    terminal := E.terminal
    aaA := bTN.region E.aaA p.symm
      (Diffeomorph.refl (𝓡 3) E.terminal.carrier ∞)
    ani := E.ani
    aZZ := E.aZZ
    cm7 := D.cm7
    acu := aUK
    bq8 := by
      exact p.symm.toHomeomorph.isCompact_preimage.mpr E.bq8
    bjp := by
      intro x hx
      change p.symm x ∈ E.aBF
      exact E.bjp hx
    eTa := by
      intro x hx
      change x ∈ (fun y => E.aaA.map (p.symm y)) ''
        (p.symm ⁻¹' E.acu)
      rw [bTN.jNz E p E.acu]
      exact E.eTa hx
    at5 := ψ.symm ⁻¹' E.at5
    eaR := by
      exact ψ.symm.toHomeomorph.isCompact_preimage.mpr E.eaR
    abT := bTN.region E.abT p.symm ψ
    bTJ := by
      intro x hx v w
      change (bXH T).inner (ψ (E.abT.map (p.symm x)))
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ (E.abT.map ∘ p.symm)) x v)
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ (E.abT.map ∘ p.symm)) x w) =
        E.ani.inner (E.aaA.map (p.symm x))
          (mfderiv (𝓡 3) (𝓡 3) (E.aaA.map ∘ p.symm) x v)
          (mfderiv (𝓡 3) (𝓡 3) (E.aaA.map ∘ p.symm) x w)
      rw [ψ.mfderiv_comp (by simp), p.symm.lKw (by simp),
        p.symm.lKw (by simp)]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [hψ, E.bTJ (p.symm x) hx]
    w6 := E.w6
    caps := cap
    dTJ := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      rcases hxi with ⟨xi, hxi, rfl⟩
      rcases hxj with ⟨xj, hxj, hq⟩
      have hq' : xj = xi := ψ.injective hq
      exact Set.disjoint_left.mp (E.dTJ i j hij) hxi (hq' ▸ hxj)
    b13 := by
      have hcover := congrArg (Set.image ψ) E.b13
      rw [image_union, image_iUnion] at hcover
      simpa only [cap, cm6.wEh,
        ψ.image_eq_preimage_symm, preimage_univ] using hcover
    bTK := by
      intro i
      change (ψ.symm ⁻¹' E.at5) ∩ ψ '' (E.caps i).carrier =
        frontier (ψ '' (E.caps i).carrier)
      rw [← ψ.image_eq_preimage_symm,
        ← Set.image_inter (f := (ψ : (slice T).carrier → (a0T T).carrier)) ψ.injective,
        E.bTK i]
      exact ψ.toHomeomorph.image_frontier _
    vP := E.vP
    dD0 := E.dD0
    eTb := E.eTb
    bTL := E.bTL
    chg := E.chg
    bm0 := by
      change frontier (p.symm ⁻¹' E.acu) =
        ⋃ i, (p ∘ E.aaA.inverse) '' (E.vP i).b9.lK
      change frontier (p.toHomeomorph.symm ⁻¹' E.acu) = _
      rw [← p.toHomeomorph.image_eq_preimage_symm,
        ← p.toHomeomorph.image_frontier, E.bm0, image_iUnion]
      apply iUnion_congr
      intro i
      exact (image_comp _ _ _).symm
    cJp := by
      intro i
      rw [show (bTN.region E.abT p.symm ψ).map =
          ψ ∘ E.abT.map ∘ p.symm from rfl]
      rw [show (bTN.region E.aaA p.symm
          (Diffeomorph.refl (𝓡 3) E.terminal.carrier ∞)).inverse =
          p ∘ E.aaA.inverse from rfl]
      rw [image_comp, image_comp, image_comp, p.symm_image_image,
        E.cJp i]
      exact ψ.toHomeomorph.image_frontier _
    cSM := by
      intro i
      rw [show (bTN.region E.aaA p.symm
          (Diffeomorph.refl (𝓡 3) E.terminal.carrier ∞)).map '' aUK =
          E.aaA.map '' E.acu by
        exact bTN.jNz E p E.acu]
      exact E.cSM i
    dD1 := by
      intro i
      rw [show (bTN.region E.aaA p.symm
          (Diffeomorph.refl (𝓡 3) E.terminal.carrier ∞)).map '' aUK =
          E.aaA.map '' E.acu by
        exact bTN.jNz E p E.acu]
      exact E.dD1 i
    ah7 := E.ah7
    atJ := fun i => ψ ∘ E.atJ i
    bJh := by
      intro i
      exact ψ.contMDiff.comp (E.bJh i)
    cJq := by
      intro i x y hxy
      apply (E.cJq i)
      exact ψ.injective hxy
    chj := by
      intro i x v w
      have he := E.chj i x v w
      change (bXH T).inner (ψ (E.atJ i x))
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ E.atJ i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ E.atJ i) x w) = _
      rw [mfderiv_comp x
        (ψ.contMDiff.mdifferentiable (by simp) _)
        ((E.bJh i).mdifferentiable (by simp) _)]
      change (bXH T).inner (ψ (E.atJ i x))
        (mfderiv (𝓡 3) (𝓡 3) ψ (E.atJ i x)
          (mfderiv (𝓡 3) (𝓡 3) (E.atJ i) x v))
        (mfderiv (𝓡 3) (𝓡 3) ψ (E.atJ i x)
          (mfderiv (𝓡 3) (𝓡 3) (E.atJ i) x w)) = _
      rw [hψ (E.atJ i x) _ _]
      exact he
    cSN := by
      intro i
      change ψ (E.atJ i (E.ah7 i).tip) =
        ψ (E.caps i).tip
      rw [E.cSN]
    b6F := by
      intro i
      change (ψ ∘ E.atJ i) '' _ = ψ '' (E.caps i).carrier
      rw [image_comp, E.b6F]
    cJr := by
      intro i x hx
      change ψ (E.atJ i ((E.ah7 i).collapse x)) =
        ψ (E.abT.map (p.symm (p (E.aaA.inverse x))))
      rw [p.symm_apply_apply, E.cJr i x hx]
    aRp := E.aRp
    bF7 := E.bF7
    cm8 := by
      intro L hL
      obtain ⟨s, hs, hsT, kq⟩ := E.cm8 L hL
      refine ⟨s, hs, hsT, ?_⟩
      intro t ht x hx
      have bl8 := kq t ht (p.symm x) ?_
      · simpa only [F, bY.fMk] using bl8
      · intro lU
        apply hx
        change x ∈ interior (p.symm.toHomeomorph ⁻¹' E.acu)
        rw [← p.symm.toHomeomorph.preimage_interior]
        exact lU
    b14 := by
      intro t ht x hx
      have bJj : t ∈ Ico E.kQ T :=
        ⟨E.bF7.1.le.trans ht.1, ht.2⟩
      have hsource := E.b14 t ht (p.symm x) ?_
      · rcases hsource with hN | hcap | hcomp
        · obtain ⟨N, hcenter, oQ⟩ := hN
          let e := p.symm
          let he : ame (F.metric t) (E.aiO.metric t) e 1 :=
            bTN.lKx E e ⟨t, bJj⟩
          let H : aI5 (F.metric t) (E.aiO.metric t) e 1 :=
            M13.b4U _ _ e 1 (by norm_num) he
          refine Or.inl ⟨N.boV he H (F.connection t), ?_, ?_⟩
          · change p N.center = x
            rw [hcenter, p.apply_symm_apply]
          · exact oQ
        · obtain ⟨N, lP, oQ, hconstant⟩ := hcap
          let e := p.symm
          let he : ame (F.metric t) (E.aiO.metric t) e 1 :=
            bTN.lKx E e ⟨t, bJj⟩
          let H : aI5 (F.metric t) (E.aiO.metric t) e 1 :=
            M13.b4U _ _ e 1 (by norm_num) he
          refine Or.inr (Or.inl ⟨N.boV he H (F.connection t), ?_, ?_, ?_⟩)
          · exact lP
          · exact oQ
          · exact hconstant
        · obtain ⟨U, hxU, hUeq, mo⟩ := hcomp
          refine Or.inr (Or.inr ⟨connectedComponent x, ?_, rfl, ?_⟩)
          · exact mem_connectedComponent
          · intro y hy v w hpair
            let e := p.symm
            let he : ame (F.metric t) (E.aiO.metric t) e 1 :=
              bTN.lKx E e ⟨t, bJj⟩
            let H : aI5 (F.metric t) (E.aiO.metric t) e 1 :=
              M13.b4U _ _ e 1 (by norm_num) he
            have hy' : p.symm y ∈ U := by
              rw [hUeq]
              exact p.symm.continuous.mapsTo_connectedComponent x hy
            have hp' : aO.afl (E.aiO.metric t)
                (p.symm y)
                (mfderiv (𝓡 3) (𝓡 3) p.symm y v)
                (mfderiv (𝓡 3) (𝓡 3) p.symm y w) := by
              change aO.afl (E.aiO.metric t)
                (e y) (mfderiv (𝓡 3) (𝓡 3) e y v)
                (mfderiv (𝓡 3) (𝓡 3) e y w)
              unfold aO.afl
              rw [he y v v, he y w w, he y v w]
              simpa only [aO.afl, one_mul] using hpair
            have hpos := mo (p.symm y) hy' _ _ hp'
            have hsec := H.fbi (F.connection t)
              (E.aiO.connection t) y v w
            dsimp only [e] at hsec
            rw [hsec, div_one] at hpos
            exact hpos
      · intro lU
        apply hx
        change x ∈ interior (p.symm.toHomeomorph ⁻¹' E.acu)
        rw [← p.symm.toHomeomorph.preimage_interior]
        exact lU }
end amG
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bTN
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Bil3" => V3 →L[ℝ] V3 →L[ℝ] ℝ
local instance : Qh (V3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qo ℝ (V3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : Qh (Bil3) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qo ℝ (Bil3) := ContinuousLinearMap.toNormedSpace
theorem wEn
    {ι : Type*} {l : Filter ι} {K : Set V3}
    {B : ι → V3 → Bil3} {B₀ : V3 → Bil3}
    (hB : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (B i) x)
    (hB₀ : ∀ x ∈ K, ContDiffAt ℝ ∞ B₀ x)
    (m : ℕ)
    (hscalar : ∀ a b : Fin 3,
      TendstoUniformlyOn
        (fun i => iteratedFDeriv ℝ m (fun x => B i x
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)))
        (iteratedFDeriv ℝ m (fun x => B₀ x
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b))) l K) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (B i))
      (iteratedFDeriv ℝ m B₀) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eta jh
  have dbG : ∀ᶠ i in l, ∀ a b : Fin 3, ∀ x ∈ K,
      dist (iteratedFDeriv ℝ m (fun y => B₀ y
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) x)
        (iteratedFDeriv ℝ m (fun y => B i y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) x) < eta / 10 := by
    simp only [Filter.eventually_all]
    intro a b
    exact Metric.tendstoUniformlyOn_iff.mp (hscalar a b) (eta / 10) (by positivity)
  filter_upwards [dbG] with i hi x hx
  have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hbound := aaI.es5
    (EuclideanSpace.basisFun (Fin 3) ℝ) ((hB i x hx).sub (hB₀ x hx)) m
    (C := eta / 10) ?_
  · rw [fun_iteratedFDeriv_sub_apply ((hB i x hx).of_le hm)
      ((hB₀ x hx).of_le hm)] at hbound
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt hbound (by norm_num; linarith)
  · intro a b
    change ‖iteratedFDeriv ℝ m ((fun y => B i y
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) - (fun y => B₀ y
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b))) x‖ ≤ eta / 10
    rw [iteratedFDeriv_sub_apply
      ((((hB i x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le hm)
      ((((hB₀ x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le hm)]
    simpa only [dist_eq_norm, norm_sub_rev] using (hi a b x hx).le
def ip3 (A : l5.{u})
    (q : A.carrier) (U : Set A.carrier) : Set V3 :=
  (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U
theorem lKv (A : l5.{u})
    (q : A.carrier) {U : Set A.carrier} (hU : IsOpen U) :
    IsOpen (ip3 A q U) :=
  (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
theorem pnV
    {A B : l5.{u}} (gT : RiemannianMetric 3 B.carrier)
    {f : A.carrier → B.carrier} {U : Set A.carrier} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U) (q : A.carrier) :
    Qt ℝ ∞
      (gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm))
      (ip3 A q U) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  apply gT.aii
  exact (hf.contMDiffAt (hU.mem_nhds hx.2)).comp x
    ((contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hx.1))
theorem wEm
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hlim : a6T A B g gT f U T)
    (q : A.carrier) (hq : q ∈ U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[<] T))
    (m : ℕ) (K : Set V3) (hK : Qr K)
    (hKU : K ⊆ ip3 A q U) :
    TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ m
        ((g (t i)).c7 (extChartAt (𝓡 3) q).symm))
      (iteratedFDeriv ℝ m
        (gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm))) atTop K := by
  apply wEn
    (fun i x hx => ((g (t i)).apf q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hKU hx).1))
    (fun x hx => (pnV gT hU hf q).contDiffAt
      ((lKv A q hU).mem_nhds (hKU hx)))
  intro a b
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eta jh
  obtain ⟨d, hd, hbound⟩ := hlim q hq K hK (fun x hx => (hKU hx).1)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hKU hx).2) m a b eta jh
  have htime : Ioo (T - d) T ∈ 𝓝[<] T :=
    (nhdsLT_basis T).mem_of_mem (by linarith)
  filter_upwards [ht htime] with i hi x hx
  change dist (iteratedFDeriv ℝ m
      (bd6 gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b) x)
    (iteratedFDeriv ℝ m (bmZ (g (t i)) q a b) x) < eta
  simpa only [dist_eq_norm, norm_sub_rev] using hbound (t i) hi.1 hi.2 x hx
end PoincareMT.bTN
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.amG
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem wBp
    (E : amG g₀ K P slice metric T) (hzero : E.w6 = 0) :
    IsClopen E.acu := by
  apply isClopen_iff_frontier_eq_empty.mpr
  rw [E.bm0]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  exact Nat.not_lt_zero i.val (hzero ▸ i.isLt)
theorem wBq
    (E : amG g₀ K P slice metric T)
    (hzero : E.w6 = 0) (kZ : E.acu ≠ Set.univ) :
    ∃ x : (slice E.kQ).carrier,
      connectedComponent x ⊆ E.acuᶜ ∧
      0 < m7 (E.aiO.metric E.kQ) (connectedComponent x) := by
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr kZ
  exact ⟨x, (E.wBp hzero).compl.connectedComponent_subset hx,
    M51.wBr _ x⟩
end PoincareMT.amG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  (j : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j) (x0 : G.jN.wA j)
include x0 in
theorem ynK {U K : Set G.Point}
    (hlift : Qj (gI 3) (gI 3) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder j).tol9 (lift q) = q)
    (hK : Qr K) (hKU : K ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T tau : ℝ} {x y : G.Point}
      (p : zH G T 0 tau x y) {a b D : ℝ},
      0 ≤ a → b ≤ Real.sqrt tau → a ≤ b →
      IntervalIntegrable (k6.aFz p) volume 0 (Real.sqrt tau) →
      (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤ D →
      (∀ s ∈ Icc a b, p.curve (s ^ 2) ∈ K) →
      ∃ hLp : MemLp (deriv (fun s => (lift (p.curve (s ^ 2))).2.val)) 2
          (volume.restrict (Icc a b)),
        ‖hLp.toLp (deriv (fun s => (lift (p.curve (s ^ 2))).2.val))‖ ≤
          Real.sqrt (c⁻¹ * D) := by
  obtain ⟨c, hc, atg⟩ := ynP j lift x0 hlift hK hKU
  refine ⟨c, hc, ?_⟩
  intro T tau x y p a b D ha hb hab zQ hbound hsrc
  let d := deriv (fun s => (lift (p.curve (s ^ 2))).2.val)
  have hd : AEStronglyMeasurable d (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_deriv _ _
  have hint := zQ.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (Real.sqrt_nonneg tau)]
    exact Icc_subset_Icc ha hb)
  have hq : IntegrableOn (k6.aFz p) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint
  have hpoint : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖d s‖ ^ 2 ≤ c⁻¹ * k6.aFz p s := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h := atg (p.curve (s ^ 2)) (hsrc s (Ioo_subset_Icc_self hs)) (d s)
    rw [p0a j lift x0 p hlift hright ha hb hs
      (fun r hr => hKU (hsrc r hr))] at h
    calc
      ‖d s‖ ^ 2 = c⁻¹ * (c * ‖d s‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * k6.aFz p s :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
  have hd2 : Integrable (fun s => ‖d s‖ ^ 2) (volume.restrict (Icc a b)) := by
    apply (hq.const_mul c⁻¹).mono' (hd.norm.pow 2)
    filter_upwards [hpoint] with s hs
    change |‖d s‖ ^ 2| ≤ c⁻¹ * k6.aFz p s
    simpa only [abs_of_nonneg (sq_nonneg ‖d s‖)] using hs
  have hLp : MemLp d 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hd).mpr hd2
  refine ⟨hLp, Real.le_sqrt_of_sq_le ?_⟩
  have hnorm : ‖hLp.toLp d‖ ^ 2 = ∫ s in Icc a b, ‖d s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with s hs
    rw [hs, real_inner_self_eq_norm_sq]
  rw [hnorm]
  calc
    _ ≤ ∫ s in Icc a b, c⁻¹ * k6.aFz p s :=
      integral_mono_ae hd2 (hq.const_mul c⁻¹) hpoint
    _ = c⁻¹ * ∫ s in a..b, k6.aFz p s := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    _ ≤ c⁻¹ * D := mul_le_mul_of_nonneg_left
      ((intervalIntegral.integral_mono_interval ha hab hb
        (ae_of_all _ (jYt p)) zQ).trans hbound) (inv_pos.mpr hc).le
omit x0 in
theorem ynL {T tau : ℝ} {x y : G.Point}
    (p : zH G T 0 tau x y) {U : Set G.Point}
    (hlift : ContMDiffOn (gI 3) (gI 3) ∞ lift U)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.sqrt tau)
    (hsrc : ∀ s ∈ Icc a b, p.curve (s ^ 2) ∈ U) :
    let u := fun s => (lift (p.curve (s ^ 2))).2.val
    ContinuousOn u (Icc a b) ∧ ∀ s ∈ Ioo a b, HasDerivAt u (deriv u s) s := by
  have hsub : Icc a b ⊆ nU 0 tau := by
    simpa only [nU, Real.sqrt_zero] using Icc_subset_Icc ha hb
  have cgJ : Ioo a b ⊆ Ioo (Real.sqrt 0) (Real.sqrt tau) := by
    simpa only [Real.sqrt_zero] using Ioo_subset_Ioo ha hb
  have hL := hlift.continuousOn.comp ((k6.cug p).mono hsub) hsrc
  refine ⟨continuous_subtype_val.comp_continuousOn hL.snd, ?_⟩
  have csX := (hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    ((k6.gAD p).mono cgJ) (fun s hs => hsrc s (Ioo_subset_Icc_self hs))
  have hu : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1
      (fun s => (lift (p.curve (s ^ 2))).2) (Ioo a b) := fun s hs => (csX s hs).snd
  have hval : ContMDiff (𝓡 3) (𝓡 3) 1
      (Subtype.val : G.jN.wA j → EuclideanSpace ℝ (Fin 3)) := contMDiff_subtype_val
  have dmI := (hval.comp_contMDiffOn hu).contDiffOn
  intro s hs
  exact ((dmI s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by simp) |>.hasDerivAt
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
private theorem yog {E h : ℝ} (hE : 0 ≤ E) (hh : 0 < h) :
    (E + h * (Real.sqrt (E + 1) / Real.sqrt h) ^ 2) /
      (2 * (Real.sqrt (E + 1) / Real.sqrt h)) ≤
        Real.sqrt (E + 1) * Real.sqrt h := by
  have hP : 0 < E + 1 := by linarith
  have hsP := Real.sqrt_pos.mpr hP
  have hsh := Real.sqrt_pos.mpr hh
  have afR : h * (Real.sqrt (E + 1) / Real.sqrt h) ^ 2 = E + 1 := by
    rw [div_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hh.le]
    field_simp
  have hprod : (Real.sqrt (E + 1) * Real.sqrt h) *
      (2 * (Real.sqrt (E + 1) / Real.sqrt h)) = 2 * (E + 1) := by
    calc
      _ = 2 * Real.sqrt (E + 1) ^ 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt hP.le]
  apply (div_le_iff₀ (by positivity :
    0 < 2 * (Real.sqrt (E + 1) / Real.sqrt h))).mpr
  rw [afR, hprod]
  linarith
theorem pYK (p : zH G T 0 tau x y)
    {D a b : ℝ} (hD : 0 ≤ D)
    (aOh : IntervalIntegrable (k6.aFz p) volume 0 (Real.sqrt tau))
    (hbound : (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤ D)
    (ha : a ∈ Icc 0 (Real.sqrt tau)) (hb : b ∈ Icc 0 (Real.sqrt tau)) :
    k6.cbi G.e9 (p.curve (a ^ 2)) (p.curve (b ^ 2)) ≤
      ENNReal.ofReal (Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) * Real.sqrt |b - a|) := by
  have hE : 0 ≤ D + 4 * tau * Real.sqrt tau :=
    add_nonneg hD (mul_nonneg (mul_nonneg (by norm_num) p.ad4.le) (Real.sqrt_nonneg tau))
  have aj4 (s t : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau))
      (ht : t ∈ Icc 0 (Real.sqrt tau)) (hst : s < t) :
      k6.cbi G.e9 (p.curve (s ^ 2)) (p.curve (t ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) * Real.sqrt (t - s)) := by
    have hd : 0 < t - s := sub_pos.mpr hst
    have h := yn9 p aOh hbound hs.1 ht.2 hst.le
      (show 0 < Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) / Real.sqrt (t - s) by
        positivity)
    exact h.trans (ENNReal.ofReal_le_ofReal (yog hE hd))
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab.le)]
    exact aj4 a b ha hb hab
  · subst b
    rw [k6.lt6]
    exact bot_le
  · rw [k6.oXU, abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub]
    exact aj4 b a hb ha hab
theorem yoh
    (p : ℕ → zH G T 0 tau x y) {D : ℝ} (hD : 0 ≤ D)
    (zQ : ∀ k, IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz (p k) s) ≤ D) :
    let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
      ⟨(k6.bCY G.e9).toRiemannianMetric⟩
    let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
    Equicontinuous (fun k (s : Icc 0 (Real.sqrt tau)) => (p k).curve (s.val ^ 2)) := by
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  change Equicontinuous (fun k (s : Icc 0 (Real.sqrt tau)) => (p k).curve (s.val ^ 2))
  intro s
  rw [uniformity_basis_edist.equicontinuousAt_iff_right]
  intro epsilon hepsilon
  have hlim : Tendsto (fun t : Icc 0 (Real.sqrt tau) =>
      ENNReal.ofReal (Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) *
        Real.sqrt |t.val - s.val|)) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t : Icc 0 (Real.sqrt tau) =>
        ENNReal.ofReal (Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) *
          Real.sqrt |t.val - s.val|)) := ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_subtype_val.sub continuous_const).abs)))
    simpa only [sub_self, abs_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
      using hc.continuousAt.tendsto (x := s)
  filter_upwards [hlim.eventually (Iio_mem_nhds hepsilon)] with t ht
  intro k
  exact (pYK (p k) hD (zQ k).1 (zQ k).2
    s.property t.property).trans_lt ht
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pLJ
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {rho : ℝ} (jD : 0 < rho)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qc (𝓡 3) z.val),
      scale * ((1 / 2 : ℝ) * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (rho / 2))
    {T tau b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (_hb : 0 < b) (a8a : b ≤ Real.sqrt tau)
    (lB : ∀ s ∈ Icc 0 b,
      G.realization.e9.rW (p.curve (s ^ 2)) ∈
        (ap5 origin scale e.iO J).domain)
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (hbase : p.curve 0 = ato G.realization e z) (hcenter : z.2.val = center)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) < rho ^ 2 / (16 * b)) :
    MapsTo (fun s => p.curve (s ^ 2)) (Icc 0 b) (range (ato G.realization e)) := by
  have hcont : Qg (fun s => p.curve (s ^ 2)) (Icc 0 b) := by
    apply (k6.cug p).mono
    simpa only [nU, Real.sqrt_zero] using Icc_subset_Icc le_rfl a8a
  have bkK : IsOpen {s : Icc (0 : ℝ) b |
      p.curve (s.val ^ 2) ∈ range (ato G.realization e)} :=
    pMn G.realization e hI (fun s : Icc (0 : ℝ) b =>
      p.curve (s.val ^ 2)) (continuousOn_iff_continuous_domRestrict.mp hcont)
      (fun s => lB s.val s.property)
  have hstart : p.curve ((0 : ℝ) ^ 2) ∈ range (ato G.realization e) := by
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact ⟨z, hbase.symm⟩
  by_contra hnot
  have eNm : ∃ s ∈ Icc 0 b,
      p.curve (s ^ 2) ∉ range (ato G.realization e) := by
    simpa only [MapsTo, not_forall, Classical.not_imp, exists_prop] using hnot
  obtain ⟨d, hd, eNd, lU, _⟩ :=
    yiB hcont bkK hstart eNm
  have bqV := yiC G j5 e hI aMI jD hbound
    center hsource p hd.1 (hd.2.trans a8a)
    (lU.mono_left Ioo_subset_Ico_self) (lB d ⟨hd.1.le, hd.2⟩) eNd z hbase hcenter
  have hden : rho ^ 2 / (16 * b) ≤ rho ^ 2 / (16 * d) := by
    exact div_le_div_of_nonneg_left (sq_nonneg rho) (mul_pos (by norm_num) hd.1)
      (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
  exact (not_lt_of_ge (hden.trans bqV)) aed
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qb M] [Qi M] [Qp M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] [CompactSpace M] [Qk M]
set_option synthInstance.maxHeartbeats 800000 in
theorem xVZ
    {a b : ℝ} (hab : a < b) (H : bY 2 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (H.connection t).aaO x)
    (p : M) (hp : 0 < (H.connection b).aF p) :
    ∀ t ∈ Ioc a b, ∀ x, 0 < (H.connection t).aF x := by
  classical
  obtain ⟨oF, alb, bED⟩ := xR3
    (H.metric b) (H.connection b) (yZ b ⟨hab.le, le_rfl⟩) p hp
  have pPa : 0 < (oF : ℝ) := by
    rcases alb with rfl | rfl <;> norm_num
  have xWT (s : ℝ) :
      0 < ∫ x, (H.connection s).aF x ∂(H.metric s).e6 := by
    rw [bED (H.metric s) (H.connection s)]
    positivity
  have aqD (s : ℝ) : ∃ q : M, 0 < (H.connection s).aF q := by
    by_contra h
    push Not at h
    exact (not_le_of_gt (xWT s)) (integral_nonpos h)
  let f : ℝ → M → ℝ := fun t x => (H.connection t).aF x
  let v : ℝ → M → ℝ := fun t x =>
    (H.connection t).laplacian (H.connection t).aF x +
      2 * (H.connection t).z6 x
  have hf : Qg (Function.uncurry f) (Icc a b ×ˢ univ) :=
    H.bAa.continuousOn
  have hnonneg (t : ℝ) (ht : t ∈ Icc a b) (x : M) : 0 ≤ f t x := by
    dsimp only [f]
    unfold aO.aF aO.e4
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (H.connection t).aLF
        x (yZ t ht x) _ _
  have aoC (t : ℝ) (x : M) : (H.connection t).laplacian (f t) x ≤ v t x := by
    have hnorm : 0 ≤ (H.connection t).z6 x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    dsimp only [f, v]
    linarith
  intro t ht x
  let s := (a + t) / 2
  have has : a ≤ s := by dsimp only [s]; linarith [ht.1]
  have hst : s < t := by dsimp only [s]; linarith [ht.1]
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has ht.2
  obtain ⟨q, hq⟩ := aqD s
  exact M04.ljt hst H hsub f v
    (hf.mono (prod_mono hsub Subset.rfl))
    (fun tau kB y => (H.dQG tau (hsub kB) y).mono hsub)
    (fun tau kB => H.atH tau (hsub kB))
    (fun tau kB y => hnonneg tau (hsub kB) y)
    (fun tau _ y => aoC tau y) q hq x
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qi M] [Qp M]
theorem wWw
    {J : Set ℝ} [Qk M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T)) :
    Nonempty (dRc F T iE) := by
  rcases jP9 F T iE hT aaJ ko acn with ⟨hL⟩
  rcases pvH F T iE
      hT aaJ ko acn with ⟨akk⟩
  exact pvK F T iE hT aaJ ko acn hL akk
end PoincareMT
end
section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Manifold ContDiff ENNReal
noncomputable section
namespace PoincareMT.q6
open abq
local instance aeYt {E F : Type*} [Qh E] [Qo ℝ E]
    [Qh F] [Qo ℝ F] :
    Qh (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeYu {E F : Type*} [Qh E] [Qo ℝ E]
    [Qh F] [Qo ℝ F] :
    Qo ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
local instance aeYv {n : ℕ} :
    Qh (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYw {n : ℕ} :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def kM4
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (x : aW) :
    Qa ℝ (Fin n) :=
  let B := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  let v := fun i => V i x
  let d := alG x + ∑ i : Fin 2, B (u x) (v i) (v i)
  dMS (aaZ B (u x)) (B (u x)) (fderiv ℝ B (u x)) v
    (alG x)
    (fun i => fderiv ℝ alG x (EuclideanSpace.single i 1)) d (alpha - 1)
set_option maxHeartbeats 1000000 in
theorem bB4.sS6
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (S : aRJ g b alpha u V center R) :
    MemLp (kM4 g b alpha u V) 4
      (volume.restrict (Metric.ball center G.radius)) := by
  let E := Qa ℝ (Fin n)
  let B := g.c7 (chartAt E b).symm
  let Gamma := aaZ B
  let mu := volume.restrict (Metric.ball center G.radius)
  let Q := fun x => ∑ i : Fin 2, B (u x) (V i x) (V i x)
  let d := fun x => alG x + Q x
  let dl := fun (i : Fin 2) x => fderiv ℝ alG x (EuclideanSpace.single i 1)
  have hmap : MapsTo u (Metric.closedBall center G.radius) (extChartAt (𝓡 n) b).target :=
    fun x hx => S.b9b (Metric.closedBall_subset_closedBall G.bgR.le hx)
  have hB := (g.apf b).continuousOn.comp G.a8N hmap
  have hDG := ((g.apf b).continuousOn_fderiv_of_isOpen
    (isOpen_extChartAt_target b) (by simp)).comp G.a8N hmap
  have ahj := (sS7 (isOpen_extChartAt_target b)
    (g.apf b)
    (fun _ hx => g.aDh b hx)).continuousOn
    |>.comp G.a8N hmap
  have dxS : MemLp (fun x => B (u x)) ⊤ mu := bxA hB
  have sS8 : MemLp (fun x => fderiv ℝ B (u x)) ⊤ mu := bxA hDG
  have sS9 : MemLp (fun x => Gamma (u x)) ⊤ mu := bxA ahj
  have hcol (p : ℕ) (hp : 1 ≤ p) (i : Fin 2) : MemLp (V i) (p : ℝ≥0∞) mu := by
    simpa using G.bgN (p : ℝ) (by exact_mod_cast hp) i
  let : ENNReal.HolderTriple 32 32 16 := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num, by norm_num, by norm_num⟩
  let : ENNReal.HolderTriple 16 16 8 := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num, by norm_num, by norm_num⟩
  let : ENNReal.HolderTriple 8 8 4 := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num, by norm_num, by norm_num⟩
  have afR (i : Fin 2) : MemLp (fun x => B (u x) (V i x) (V i x)) 8 mu := by
    have hb : MemLp (fun x => B (u x) (V i x)) 16 mu :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := 16) (q := ⊤) 16 (hcol 16 (by norm_num) i) dxS
    simpa only using! (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
      (p := 16) (q := 16) 8 (hcol 16 (by norm_num) i) hb
  have hQ : MemLp Q 8 mu := memLp_finsetSum _ (fun i _ => afR i)
  have nWd : Qn (fun x => (alG x)⁻¹) :=
    buW.1.continuous.inv₀ (fun x => (buW.2 x).ne')
  have hInv : MemLp (fun x => (alG x)⁻¹) ⊤ mu :=
    bxA nWd.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall center G.radius).bddAbove_image nWd.norm.continuousOn
  obtain ⟨kappa, _, hk, _, hb⟩ := S.jiz
  have sTa : MemLp (fun x => (d x)⁻¹) ⊤ mu := by
    apply memLp_top_of_bound
      ((buW.1.continuous.aemeasurable.add
        hQ.aestronglyMeasurable.aemeasurable).inv.aestronglyMeasurable) C
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxr := Metric.closedBall_subset_closedBall G.bgR.le
      (Metric.ball_subset_closedBall hx)
    have hQ0 : 0 ≤ Q x := Finset.sum_nonneg fun i _ =>
      (mul_nonneg hk.le (sq_nonneg _)).trans ((hb x hxr).2.2 (V i x))
    have hl := buW.2 x
    calc
      _ = (d x)⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr (by dsimp [d]; positivity))
      _ ≤ (alG x)⁻¹ := inv_anti₀ hl (le_add_of_nonneg_right hQ0)
      _ ≤ C := (le_abs_self _).trans (hC (mem_image_of_mem _ (Metric.ball_subset_closedBall hx)))
  have hdl (i : Fin 2) : MemLp (dl i) ⊤ mu := bxA
    (((buW.1.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn)
  have hconn (i : Fin 2) : MemLp (fun x => Gamma (u x) (V i x) (V i x)) 4 mu :=
    (ContinuousLinearMap.apply ℝ E (E := E)).memLp_of_bilin (p := 8) (q := 8) 4
      (hcol 8 (by norm_num) i)
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (E := E)).memLp_of_bilin
        (p := 8) (q := ⊤) 8 (hcol 8 (by norm_num) i) sS9)
  have c7S (i j : Fin 2) :
      MemLp (fun x => fderiv ℝ B (u x) (V i x) (V j x) (V j x)) 8 mu := by
    have h1 : MemLp (fun x => fderiv ℝ B (u x) (V i x)) 32 mu := by
      simpa only using! (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := 32) (q := ⊤) 32 (hcol 32 (by norm_num) i) sS8
    have h2 : MemLp (fun x => fderiv ℝ B (u x) (V i x) (V j x)) 16 mu :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := 32) (q := 32) 16 (hcol 32 (by norm_num) j) h1
    exact (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
      (p := 16) (q := 16) 8 (hcol 16 (by norm_num) j) h2
  have jG (i : Fin 2) : MemLp (fun x =>
      ((∑ j : Fin 2, fderiv ℝ B (u x) (V i x) (V j x) (V j x)) -
        Q x * dl i x / alG x) • V i x) 4 mu := by
    have hs : MemLp (fun x => ∑ j : Fin 2, fderiv ℝ B (u x) (V i x) (V j x) (V j x)) 8 mu :=
      memLp_finsetSum _ (fun j _ => c7S i j)
    have hq : MemLp (fun x => Q x * dl i x / alG x) 8 mu := by
      simpa only [div_eq_mul_inv] using hInv.mul' (r := 8) ((hdl i).mul' (r := 8) hQ)
    exact (hcol 8 (by norm_num) i).smul (hs.sub hq)
  have h1 := memLp_finsetSum Finset.univ (fun i _ => hconn i)
  have h2 := memLp_finsetSum Finset.univ (fun i _ => jG i)
  have h := h1.neg.sub (h2.smul (sTa.const_mul (alpha - 1)))
  simpa only [kM4, dMS, Pi.sub_apply, Pi.neg_apply,
    Pi.smul_apply, div_eq_mul_inv, B, Gamma, Q, d, dl] using! h
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Manifold
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem j78
    (data : ayn M P p e)
    (Φ : Real → Real → Qs (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q))) (i : Fin 3) :
    range (fun q : S1 => E (g (a01 data i q))) =
      range (fun q : S1 => data.toalJ.aa7 (data.am9 i q)) := by
  have hrange := iI6 data Φ χ H hH hχ apm ae0 i
  have hfix (q : S1) : F (H (data.toalJ.flatten
      (g (a01 data i q)))) =
      H (data.toalJ.flatten (g (a01 data i q))) := by
    apply brA
    have hh : H (data.toalJ.flatten (g (a01 data i q))) ∈
        range (fun q : S1 => data.toalJ.flatten
          (data.toalJ.aa7 (data.am9 i q))) :=
      hrange ▸ mem_range_self q
    obtain ⟨r, hr⟩ := hh
    rw [← hr]
    have hb : data.toalJ.flatten
        (data.toalJ.aa7 (data.am9 i r)) ∈
        data.toalJ.awq i ∩ data.toalJ.aqh := by
      rw [data.cUq i]
      exact mem_image_of_mem _ r.property
    exact hb.2
  have hpoint (q : S1) : E (g (a01 data i q)) =
      data.toalJ.flatten.symm
        (H (data.toalJ.flatten (g (a01 data i q)))) := by
    have hh := bkx (a01 data i q)
    rw [hfix q] at hh
    simpa only [Diffeomorph.symm_apply_apply] using
      (congrArg data.toalJ.flatten.symm hh).symm
  rw [show (fun q : S1 => E (g (a01 data i q))) =
      (fun q : S1 => data.toalJ.flatten.symm
        (H (data.toalJ.flatten (g (a01 data i q))))) from
          funext hpoint]
  exact zOa data Φ χ H hH hχ apm ae0 i
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
