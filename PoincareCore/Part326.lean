/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part306
import PoincareCore.Part317
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem zB7
    (C : S1 → E2) (hC : ContMDiff (𝓡 1) (𝓡 2) ∞ C)
    (L : E2 → E2) (hL : ContDiff Real ∞ L)
    (hLC : ∀ q, L (C q) = (q : E2)) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ C := by
  apply bj0 hC
  · intro q r hqr
    apply Subtype.ext
    rw [← hLC q, ← hLC r, hqr]
  · intro q
    have heq : L ∘ C = ((↑) : S1 → E2) := funext hLC
    have hd : Injective (mfderiv (𝓡 1) (𝓡 2) ((↑) : S1 → E2) q) := by
      convert! injective_mvfderiv_subtypeVal_sphere (n := 1) q
    rw [← heq, mfderiv_comp q ((hL.contMDiff _).mdifferentiableAt (by simp))
      ((hC q).mdifferentiableAt (by simp))] at hd
    intro u v huv
    apply hd
    exact congrArg (mfderiv (𝓡 2) (𝓡 2) L (C q)) huv
private theorem qrc
    (C : Fin 2 → S1 → E2) (hi : ∀ i, Injective (C i))
    (hd : Disjoint (range (C 0)) (range (C 1))) :
    Injective (fun x : Fin 2 × S1 => C x.1 x.2) := by
  rintro ⟨i, q⟩ ⟨j, r⟩ heq
  have hij : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (disjoint_left.mp hd (mem_range_self q) ⟨r, heq.symm⟩)
    · exact False.elim (disjoint_left.mp hd ⟨r, heq.symm⟩ (mem_range_self q))
    · rfl
  subst j
  exact Prod.ext rfl (hi i heq)
private theorem qrd {r : Real} (hr : r < 1 / 2)
    {q : E2} (hq : ‖q‖ = r) : q ∈ Saddle.cKV := by
  have hr0 : 0 ≤ r := hq ▸ norm_nonneg q
  have hn : (q 0) ^ 2 + (q 1) ^ 2 = r ^ 2 := by
    rw [← Saddle.bBd, hq]
  have hy : -r ≤ q 1 := by nlinarith [sq_nonneg (q 0)]
  change (q 0) ^ 2 + (q 1 - 1 / 2) ^ 2 < 1
  nlinarith
private theorem zB8
    (T : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (c scale : Real) (jg : 0 < scale)
    (hT : ∀ y, T y 2 = c + scale * (y 2 + 1))
    {s : Real} (hs : 0 < s) (hsu : s < 1 / 4) :
    ∃ C : Fin 2 → S1 → E2,
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
      Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
      (⋃ i, range (C i)) =
        {x : E2 | Saddle.toE3 x (c - scale * s) ∈
          (Saddle.shear.trans T) '' sphere (0 : E3) 1} := by
  let r := Real.sqrt (1 / 4 - s)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have bOk : r ^ 2 = 1 / 4 - s := Real.sq_sqrt (by linarith)
  have hru : r < 1 / 2 := by nlinarith
  let σ : Fin 2 → Real := ![1, -1]
  have hσ (i : Fin 2) : σ i ^ 2 = 1 := by fin_cases i <;> norm_num [σ]
  let v (q : S1) : E2 := r • (q : E2)
  have hv (q : S1) : ‖v q‖ = r := by
    simp [v, norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere q]
  have cUr (q : S1) : v q ∈ Saddle.cKV :=
    qrd hru (hv q)
  let k (i : Fin 2) (q : S1) := T (Saddle.b2M (σ i) (v q))
  let C (i : Fin 2) : S1 → E2 := Saddle.toE2 ∘ k i
  have ezQ (i : Fin 2) (q : S1) : k i q 2 = c - scale * s := by
    dsimp [k]
    rw [hT, Saddle.j6n, hv, bOk]
    ring
  have hlift (i : Fin 2) (q : S1) :
      Saddle.toE3 (C i q) (c - scale * s) = k i q := by
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact (ezQ i q).symm
  have io8 : ContMDiff (𝓡 1) (𝓡 2) ∞ v :=
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(Real, Real) ∞ (fun _ : S1 => r)).smul
      (contMDiff_coe_sphere (n := 1))
  have zB9 (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 3) ∞ (k i) := by
    apply T.contMDiff.comp
    intro q
    exact ((Saddle.zCa (σ i) _ (cUr q)).contDiffAt
      (Saddle.zCb.mem_nhds (cUr q))).comp_contMDiffAt (io8 q)
  have r8 : ContDiff Real ∞ Saddle.toE2 := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  have zCc : ContDiff Real ∞ (fun x => Saddle.toE3 x (c - scale * s)) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
    · exact contDiff_const
  let L (x : E2) := r⁻¹ • Saddle.f3h (T.symm (Saddle.toE3 x (c - scale * s)))
  have hL : ContDiff Real ∞ L :=
    (contDiff_const : ContDiff Real ∞ (fun _ : E2 => r⁻¹)).smul
    (Saddle.zCd.comp (T.symm.contMDiff.contDiff.comp zCc))
  have hLC (i : Fin 2) (q : S1) : L (C i q) = (q : E2) := by
    dsimp [L]
    rw [hlift]
    change r⁻¹ • Saddle.f3h (T.symm (T _)) = _
    rw [T.symm_apply_apply, Saddle.zCe (hσ i) (cUr q)]
    simp [v, smul_smul, hr.ne']
  have hC (i : Fin 2) : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i) :=
    zB7 (C i) (r8.contMDiff.comp (zB9 i)) L hL (hLC i)
  have hdis : Disjoint (range (C 0)) (range (C 1)) := by
    apply disjoint_left.mpr
    rintro x ⟨q, rfl⟩ ⟨u, hu⟩
    have heq : k 1 u = k 0 q := by rw [← hlift, ← hlift, hu]
    have hc := congrArg (fun y : E3 => y 0) (T.injective heq)
    have hp (z : S1) : 0 < Real.sqrt (1 - (v z 0) ^ 2 - (v z 1 - 1 / 2) ^ 2) := by
      apply Real.sqrt_pos.2
      have := cUr z
      change (v z 0) ^ 2 + (v z 1 - 1 / 2) ^ 2 < 1 at this
      linarith
    change -1 * Real.sqrt _ = 1 * Real.sqrt _ at hc
    linarith [hp q, hp u]
  refine ⟨C, hC, qrc C (fun i => (hC i).isEmbedding.injective) hdis, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, q, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hx
    have hm : Saddle.b2M (σ i) (v q) ∈ Saddle.shear '' sphere (0 : E3) 1 := by
      rw [Saddle.f27]
      exact Saddle.qre (hσ i) (cUr q)
    obtain ⟨y, hy, heq⟩ := hm
    refine ⟨y, hy, ?_⟩
    change T (Saddle.shear y) = _
    rw [heq]
    exact (hlift i q).symm
  · rintro ⟨y, hy, heq⟩
    let p := Saddle.shear y
    have am5 : Saddle.polynomial p = 1 := by
      have hm : p ∈ Saddle.shear '' sphere (0 : E3) 1 := ⟨y, hy, rfl⟩
      rwa [Saddle.f27] at hm
    have aVM : p 2 = -1 - s := by
      have hh := congrArg (fun z : E3 => z 2) heq
      change T p 2 = c - scale * s at hh
      rw [hT] at hh
      nlinarith
    let u := Saddle.f3h p
    have hu : ‖u‖ = r := by
      have hn := Saddle.mrl am5
      rw [aVM] at hn
      change ‖u‖ ^ 2 = _ at hn
      nlinarith [norm_nonneg u]
    have afuC : u ∈ Saddle.cKV := qrd hru hu
    have hvq : ‖r⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hu, inv_mul_cancel₀ hr.ne']
    let q : S1 := ⟨r⁻¹ • u, mem_sphere_zero_iff_norm.mpr hvq⟩
    have hvu : v q = u := by simp [v, q, smul_smul, hr.ne']
    have hrad : 1 - (u 0) ^ 2 - (u 1 - 1 / 2) ^ 2 = (p 0) ^ 2 := by
      change 1 - (p 1) ^ 2 - (p 2 + (p 0) ^ 2 + 1 / 2 - 1 / 2) ^ 2 = _
      unfold Saddle.polynomial at am5
      nlinarith
    have hcap (i : Fin 2) (hi : σ i * |p 0| = p 0) : Saddle.b2M (σ i) (v q) = p := by
      rw [hvu]
      ext j
      fin_cases j
      · change σ i * Real.sqrt _ = p 0
        rw [hrad, Real.sqrt_sq_eq_abs, hi]
      · rfl
      · change Saddle.b2M (σ i) u 2 = p 2
        rw [Saddle.j6n, hu, bOk, aVM]
        ring
    have hmem (i : Fin 2) (hi : σ i * |p 0| = p 0) : x ∈ range (C i) := by
      refine ⟨q, ?_⟩
      change Saddle.toE2 (T (Saddle.b2M (σ i) (v q))) = x
      rw [hcap i hi]
      change Saddle.toE2 (T (Saddle.shear y)) = x
      change T (Saddle.shear y) = Saddle.toE3 x (c - scale * s) at heq
      rw [heq]
      ext j
      fin_cases j <;> rfl
    by_cases hp : 0 ≤ p 0
    · exact mem_iUnion.mpr ⟨0, hmem 0 (by simp [σ, abs_of_nonneg hp])⟩
    · exact mem_iUnion.mpr ⟨1, hmem 1 (by simp [σ, abs_of_neg (lt_of_not_ge hp)])⟩
private def mrm (c : Real) : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun y := y - c • (EuclideanSpace.single 2 1 : E3)
  invFun y := y + c • (EuclideanSpace.single 2 1 : E3)
  left_inv y := by simp
  right_inv y := by simp
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qqR
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ico (-ε) (0 : Real),
      ∃ C : Fin 2 → S1 → E2,
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
        (⋃ i, range (C i)) = d.B (inner Real (M.v : E3) (g p) + t) := by
  let c := inner Real (M.v : E3) (g p)
  rcases d.aqJ with oq | oq
  · let T := d.transport.trans d.flatten
    have hcenter := fq0 d oq zF
    have ju : d.model (d.ap8 0) 2 = -1 := by
      rw [oq, hcenter]
      exact Saddle.dWh
    have hT (y : E3) : T y 2 = c + d.scale * (y 2 + 1) := by
      change d.frame (d.D (d.transport y)) 2 = _
      rw [d.bjF, d.brz, d.bUz, ju]
      simp only [sub_neg_eq_add]
      rfl
    refine ⟨d.scale / 8, div_pos d.iO (by norm_num), ?_⟩
    intro t ht
    let s := -t / d.scale
    have hs : 0 < s := div_pos (neg_pos.mpr ht.2) d.iO
    have hsu : s < 1 / 4 := (div_lt_iff₀ d.iO).mpr (by linarith [ht.1, d.iO])
    have hst : c - d.scale * s = c + t := by
      dsimp [s]
      field_simp [d.iO.ne']; ring
    obtain ⟨C, hC, hi, hcover⟩ := zB8 T c d.scale d.iO hT hs hsu
    rw [hst] at hcover
    refine ⟨C, hC, hi, hcover.trans ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      refine ⟨d.transport (d.model y), ⟨y, hy, rfl⟩, ?_⟩
      change d.flatten (d.transport (d.model y)) = Saddle.toE3 x (c + t)
      rw [oq]
      exact heq
    · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
      refine ⟨y, hy, ?_⟩
      change d.flatten (d.transport (d.model y)) = Saddle.toE3 x (c + t) at heq
      rw [oq] at heq
      exact heq
  · let S := mrm c
    let T := (d.transport.trans d.flatten).trans S
    have hc := eeP d zF
    rw [oq] at hc
    have cvP (y : E3) : T y 2 =
        d.scale * (y 2 - Saddle.Nested.height (d.ap8 0)) := by
      change (d.frame (d.D (d.transport y)) - c • (EuclideanSpace.single 2 1 : E3)) 2 = _
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
        mul_one]
      rw [d.bjF, d.brz, d.bUz, oq]
      change c + d.scale * (y 2 - Saddle.Nested.height (d.ap8 0)) - c = _
      ring
    obtain ⟨ε, hε, a8Y⟩ := Saddle.Nested.qpC
      T (Diffeomorph.refl (𝓡 3) E3 (n := ∞)) (fun _ => rfl) hc
      (f3b d oq zF) d.iO cvP
    refine ⟨ε, hε, ?_⟩
    intro t ht
    obtain ⟨C, hC, _, hdis, hcover, _⟩ := a8Y t ht
    have hS (x : E2) : S (Saddle.toE3 x (c + t)) = Saddle.toE3 x t := by
      change Saddle.toE3 x (c + t) - c • EuclideanSpace.single 2 1 = _
      ext i
      fin_cases i <;> simp [Saddle.toE3]
    refine ⟨C, hC, qrc C (fun i => (hC i).isEmbedding.injective)
      hdis, hcover.trans ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      refine ⟨d.transport (d.model y), ⟨y, hy, rfl⟩, ?_⟩
      apply S.injective
      change S (d.flatten (d.transport (d.model y))) = S (Saddle.toE3 x (c + t))
      rw [hS, oq]
      exact heq
    · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
      change d.flatten (d.transport (d.model y)) = Saddle.toE3 x (c + t) at heq
      refine ⟨y, hy, ?_⟩
      change S (d.flatten (d.transport (Saddle.Nested.shear (3 / 10) y))) = _
      rw [← oq, heq, hS]
end Poincare.Manifold.kG.akl.Terminal
end
end
