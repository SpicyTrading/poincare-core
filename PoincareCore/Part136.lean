/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import PoincareCore.Part129
import PoincareCore.Part130
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => HasDerivAt
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => ContDiff
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => OpenPartialHomeomorph
local notation:max "Qp" => Diffeomorph
local notation:max "Qq" => IsCompact
local notation:max "Qr" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem lyF
    {n dH dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x
    letI : MeasurableSpace V := borel _
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (qH : FH ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
      (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS)),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (s : Finset M) (φ : M → V → ℝ),
          (∀ a ∈ s, Continuous (φ a) ∧ HasCompactSupport (φ a) ∧
            tsupport (φ a) ⊆ (chartAt V a).target) →
          ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
            (R R' : (t : ℝ) → (x : M) → BS x),
            (∀ t x u v w, R t x u v w =
              (F.connection t).curvature x u v w) →
            (∀ t x u v w, R' t x u v w =
              (F'.connection t).curvature x u v w) →
            let c := chartAt V
            let eH := trivializationAt FH BH
            let eS := trivializationAt FS BS
            let H : (t : ℝ) → (x : M) → BH x :=
              fun t x => (F.metric t).inner x - (F'.metric t).inner x
            let S : (t : ℝ) → (x : M) → BS x :=
              fun t x => R t x - R' t x
            let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
              qH ((eH a) (TotalSpace.mk' FH
                ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
            let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
              qS ((eS a) (TotalSpace.mk' FS
                ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
            let euv := fun {d : ℕ}
                (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
              ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
            let eRf := fun {d : ℕ}
                (f : M → Fin d → ℝ × V → ℝ) (t : ℝ) =>
              ∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
                fderiv ℝ (f a i) (t, z) (1, 0)
            ∀ t ∈ interior (J ∩ J'),
              eRf fH t ≤
                euv fH t + C * euv fS t := by
  let V := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] ℝ
  let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x
  let : NormedAddCommGroup FH := inferInstance
  let : NormedSpace ℝ FH := inferInstance
  let : NormedAddCommGroup FS := inferInstance
  let : NormedSpace ℝ FS := inferInstance
  let : ∀ x, AddCommGroup (BH x) := inferInstance
  let : ∀ x, Module ℝ (BH x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  let : MeasurableSpace V := borel _
  let : BorelSpace V := ⟨rfl⟩
  classical
  dsimp only
  intro qH qS
  let τ : FS →L[ℝ] FH := ∑ k : Fin n,
    (ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) (V →L[ℝ] ℝ)
      (ContinuousLinearMap.compL ℝ V V ℝ (EuclideanSpace.proj k))).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] V)
        (EuclideanSpace.single k 1))
  let L : EuclideanSpace ℝ (Fin dS) →L[ℝ] EuclideanSpace ℝ (Fin dH) :=
    qH.toContinuousLinearMap.comp (τ.comp qS.symm.toContinuousLinearMap)
  let C : ℝ := 4 * ‖L‖ ^ 2
  refine ⟨C, mul_nonneg (by norm_num) (sq_nonneg _), ?_⟩
  intro s φ hφ J J' F F' R R' hR hR'
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eS := trivializationAt FS BS
  let H : (t : ℝ) → (x : M) → BH x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
  let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
    qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
      (H p.1 ((c a).symm p.2)))).2 i
  let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
    qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
      (S p.1 ((c a).symm p.2)))).2 i
  obtain ⟨R₀, hR₀, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R₁, hR₁, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R₀ = R := by
    funext t x
    ext u v w
    exact (hR₀ t x u v w).trans (hR t x u v w).symm
  have dCQ : R₁ = R' := by
    funext t x
    ext u v w
    exact (hR₁ t x u v w).trans (hR' t x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  intro t ht
  have htJ : t ∈ J ∩ J' := interior_subset ht
  have htN : J ∩ J' ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  change (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * fH a i (t, z) *
    fderiv ℝ (fH a i) (t, z) (1, 0)) ≤
    (∑ a ∈ s, ∑ i, ∫ z, (φ a z * fH a i (t, z)) ^ 2) +
    C * ∑ a ∈ s, ∑ i, ∫ z, (φ a z * fS a i (t, z)) ^ 2
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  let hbar : ℝ × V → FH := fun p =>
    ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2
  let dCY : ℝ × V → FS := fun p =>
    ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2
  let h : ℝ × V → EuclideanSpace ℝ (Fin dH) := fun p => qH (hbar p)
  let r : ℝ × V → EuclideanSpace ℝ (Fin dS) := fun p => qS (dCY p)
  have bfD : (c a).source ⊆ (eH a).baseSet := by
    simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, mem_univ x⟩
  have btG : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, hx, hx⟩
  have hh : ContDiffOn ℝ ∞ h ((J ∩ J') ×ˢ (c a).target) := by
    have h₁ := (bvS (E := BH) qH
      (fun t x => (F.metric t).inner x) F.smooth a bfD).mono
      (Set.prod_mono (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
    have h₂ := (bvS (E := BH) qH
      (fun t x => (F'.metric t).inner x) F'.smooth a bfD).mono
      (Set.prod_mono (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
    apply (h₁.sub h₂).congr
    intro p hp
    have hx := bfD ((c a).map_target hp.2)
    change qH ((eH a) (TotalSpace.mk' FH _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _ hx, map_sub, map_sub]
    rfl
  have hr : ContDiffOn ℝ ∞ r ((J ∩ J') ×ˢ (c a).target) := by
    have h₁ := (bvS (E := BS) qS R b6h a
      btG).mono
      (Set.prod_mono (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
    have h₂ := (bvS (E := BS) qS R' bXj a
      btG).mono
      (Set.prod_mono (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
    apply (h₁.sub h₂).congr
    intro p hp
    have hx := btG ((c a).map_target hp.2)
    change qS ((eS a) (TotalSpace.mk' FS _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _ hx, map_sub, map_sub]
    rfl
  have htime (z : V) (hz : z ∈ (c a).target) (i : Fin dH) :
      fderiv ℝ (fH a i) (t, z) (1, 0) = -2 * L (r (t, z)) i := by
    let x := (c a).symm z
    let e := trivializationAt V (TangentSpace (𝓡 n)) a
    have hx : x ∈ e.baseSet := by
      simpa only [e, V, TangentBundle.trivializationAt_baseSet] using (c a).map_target hz
    let A := e.linearEquivAt ℝ x hx
    let b := (PiLp.basisFun 2 ℝ (Fin n)).map A.symm
    have gBg (v : TangentSpace (𝓡 n) x) (k : Fin n) :
        b.repr v k = (A v) k := by
      simp [b, Module.Basis.map_repr, PiLp.basisFun_repr]
    have hbeq (k : Fin n) : b k = A.symm (EuclideanSpace.single k 1) := by
      simp [b, PiLp.basisFun_apply]
    have hτ (T : FS) (u v : V) :
        τ T u v = ∑ k : Fin n, (T (EuclideanSpace.single k 1) u v) k := by
      simp [τ]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    have vS9 (t' : ℝ) (u v : V) : hbar (t', z) u v =
        (F.metric t').inner x (A.symm u) (A.symm v) -
          (F'.metric t').inner x (A.symm u) (A.symm v) := by
      dsimp only [hbar, eH]
      rw [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hx hx (mem_univ x)]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
      change H t' x (e.symm x u) (e.symm x v) = _
      rfl
    have vTa (u v w : V) : dCY (t, z) u v w =
        A ((R t x - R' t x) (A.symm u) (A.symm v) (A.symm w)) := by
      have dSt : x ∈ (trivializationAt (V →L[ℝ] V)
          (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) a).baseSet := by
        rw [hom_trivializationAt_baseSet]
        exact ⟨hx, hx⟩
      dsimp only [dCY, eS]
      rw [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
        hx hx dSt]
      rw [Trivialization.linearMapAt_apply, if_pos dSt, hom_trivializationAt_apply]
      change ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n)) V
        (TangentSpace (𝓡 n)) a x a x
        (S t x (e.symm x u) (e.symm x v)) w = _
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Trivialization.continuousLinearMapAt_apply]
      change e.linearMapAt ℝ x (S t x (e.symm x u) (e.symm x v) (e.symmL ℝ x w)) = _
      rw [Trivialization.symmL_apply (R := ℝ) e hx w]
      rw [Trivialization.linearMapAt_apply, if_pos hx]
      rfl
    have hpN : (J ∩ J') ×ˢ (c a).target ∈ 𝓝 (t, z) :=
      prod_mem_nhds htN ((c a).open_target.mem_nhds hz)
    have hhd : DifferentiableAt ℝ h (t, z) :=
      ((hh (t, z) ⟨htJ, hz⟩).contDiffAt hpN).differentiableAt (by simp)
    have aak : HasDerivAt (fun t' : ℝ => (t', z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have baO : DifferentiableAt ℝ (fun t' => hbar (t', z)) t := by
      have hd := qH.symm.differentiableAt.comp t (hhd.comp t aak.differentiableAt)
      simpa only [Function.comp_def, h, ContinuousLinearEquiv.symm_apply_apply] using hd
    have hn := baO.hasDerivAt
    have vTb : deriv (fun t' => hbar (t', z)) t = (-2 : ℝ) • τ (dCY (t, z)) := by
      ext u v
      have heval := (hn.clm_apply (hasDerivAt_const t u)).clm_apply
        (hasDerivAt_const t v)
      simp only [map_zero, add_zero] at heval
      have adD := (vSR F F' htJ x b
        (A.symm u) (A.symm v)).hasDerivAt htN
      have htrace : (∑ k, b.repr ((F.connection t).curvature x (b k) (A.symm u)
          (A.symm v) - (F'.connection t).curvature x (b k) (A.symm u) (A.symm v)) k) =
          τ (dCY (t, z)) u v := by
        rw [hτ]
        apply Finset.sum_congr rfl
        intro k _
        rw [gBg, hbeq, vTa]
        simp only [sub_apply, hR, hR']
      rw [htrace] at adD
      have heq := heval.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun t' => (vS9 t' u v).symm))
      simpa only [smul_apply, smul_eq_mul] using heq.unique adD
    rw [vTb] at hn
    have jU := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
      (qH.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hn)
    have hscalar := (EuclideanSpace.proj i).differentiableAt.comp (t, z) hhd
    have aox := hscalar.hasFDerivAt.comp_hasDerivAt t aak
    have heq := aox.unique jU
    simpa only [fH, h, hbar, L, r, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      map_smul, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using heq
  let u : V → EuclideanSpace ℝ (Fin dH) := fun z => φ a z • h (t, z)
  let v : V → EuclideanSpace ℝ (Fin dS) := fun z => φ a z • r (t, z)
  have hhc : ContinuousOn (fun z => h (t, z)) (c a).target :=
    hh.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨htJ, hz⟩)
  have hrc : ContinuousOn (fun z => r (t, z)) (c a).target :=
    hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨htJ, hz⟩)
  have hu : Continuous u := ((hφ a ha).1.continuousOn.smul hhc).continuous_of_tsupport_subset
    (c a).open_target ((tsupport_smul_subset_left _ _).trans (hφ a ha).2.2)
  have hv : Continuous v := ((hφ a ha).1.continuousOn.smul hrc).continuous_of_tsupport_subset
    (c a).open_target ((tsupport_smul_subset_left _ _).trans (hφ a ha).2.2)
  have huc : HasCompactSupport u := (hφ a ha).2.1.smul_right
  have hvc : HasCompactSupport v := (hφ a ha).2.1.smul_right
  have hui (i : Fin dH) : Continuous (fun z => u z i) :=
    (EuclideanSpace.proj i).continuous.comp hu
  have hvi (i : Fin dS) : Continuous (fun z => v z i) :=
    (EuclideanSpace.proj i).continuous.comp hv
  have o5e (i : Fin dH) : HasCompactSupport (fun z => u z i) :=
    huc.comp_left (show (EuclideanSpace.proj i) 0 = 0 from map_zero _)
  have vTc (i : Fin dS) : HasCompactSupport (fun z => v z i) :=
    hvc.comp_left (show (EuclideanSpace.proj i) 0 = 0 from map_zero _)
  have o5f (i : Fin dH) : Integrable (fun z => (u z i) ^ 2) := by
    apply ((hui i).pow 2).integrable_of_hasCompactSupport
    exact (o5e i).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have o5g (i : Fin dS) : Integrable (fun z => (v z i) ^ 2) := by
    apply ((hvi i).pow 2).integrable_of_hasCompactSupport
    exact (vTc i).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hDi (i : Fin dH) : Integrable (fun z => -4 * u z i * L (v z) i) := by
    apply ((continuous_const.mul (hui i)).mul
      ((EuclideanSpace.proj i).continuous.comp (L.continuous.comp hv))).integrable_of_hasCompactSupport
    exact ((o5e i).mul_left).mul_right
  have apU (i : Fin dH) (z : V) :
      2 * φ a z ^ 2 * fH a i (t, z) * fderiv ℝ (fH a i) (t, z) (1, 0) =
        -4 * u z i * L (v z) i := by
    by_cases hφz : φ a z = 0
    · simp [hφz, u, v]
    · have hz : z ∈ (c a).target :=
        (hφ a ha).2.2 (subset_tsupport _ (Function.mem_support.mpr hφz))
      rw [htime z hz]
      simp only [u, v, map_smul, PiLp.smul_apply, smul_eq_mul]
      change 2 * φ a z ^ 2 * h (t, z) i * (-2 * L (r (t, z)) i) = _
      ring
  have hpoint (z : V) : (∑ i, -4 * u z i * L (v z) i) ≤
      (∑ i, (u z i) ^ 2) + C * ∑ i, (v z i) ^ 2 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show -4 * u z i * L (v z) i ≤ (u z i) ^ 2 + 4 * (L (v z) i) ^ 2 by
        nlinarith [sq_nonneg (u z i + 2 * L (v z) i)])
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hop := L.le_opNorm (v z)
    have aek : ‖L (v z)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖v z‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self (norm_nonneg _) hop]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at aek
    dsimp only [C]
    nlinarith
  have hDH := integrable_finsetSum Finset.univ (fun i _ => hDi i)
  have hEH := integrable_finsetSum Finset.univ (fun i _ => o5f i)
  have hES := integrable_finsetSum Finset.univ (fun i _ => o5g i)
  have hint := integral_mono hDH (hEH.add (hES.const_mul C)) hpoint
  rw [integral_finsetSum _ (fun i _ => hDi i),
    integral_add' hEH (hES.const_mul C), integral_const_mul,
    integral_finsetSum _ (fun i _ => o5f i),
    integral_finsetSum _ (fun i _ => o5g i)] at hint
  simp_rw [apU]
  simpa only [u, v, h, r, hbar, dCY, fH, fS, PiLp.smul_apply, smul_eq_mul] using hint
end PoincareMT.bY.Local
end
section
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open ah8 aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem fC9
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (v w : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : t • v ∈ Metric.ball 0 R) :
    let q : ℝ → M := fun s => e (s • v)
    let J : (s : ℝ) → TangentSpace (𝓡 n) (q s) :=
      fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
        (fun u : ℝ => e (s • (v + u • w))) 0 1
    ContDiffAt ℝ ∞ (af5 q (q t) J) t := by
  let q : ℝ → M := fun s => e (s • v)
  let c := extChartAt (𝓡 n) (q t)
  let f := c ∘ e
  have het := he.contMDiffAt (Metric.isOpen_ball.mem_nhds ht)
  have hf : ContDiffAt ℝ ∞ f (t • v) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source _ _)).comp (t • v) het)
  have hsmooth : ContDiffAt ℝ ∞ (fun s : ℝ => s • fderiv ℝ f (s • v) w) t :=
    contDiffAt_id.smul
      (((hf.fderiv_right (by simp)).comp t (by fun_prop)).clm_apply contDiffAt_const)
  have w8 : ContinuousAt (fun s : ℝ => s • v) t := by fun_prop
  have iJ := w8.preimage_mem_nhds
    (inter_mem (Metric.isOpen_ball.mem_nhds ht)
      (het.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds
          (mem_extChartAt_source (I := 𝓡 n) _))))
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [iJ] with s hs
  have hes := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hs.1)).mdifferentiableAt
    (by simp)
  have hd := mfderiv_comp (s • v)
    (mdifferentiableAt_extChartAt (by
      simpa only [c, extChartAt_source, mem_preimage] using hs.2)) hes
  rw [mfderiv_eq_fderiv] at hd
  change mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (s • (v + u • w))) 0 1) = _
  rw [em4 v w s hes]
  have hdw := congrArg (fun L => L (s • w)) hd
  change fderiv ℝ f (s • v) (s • w) =
    mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
      (mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w)) at hdw
  rw [← hdw, map_smul]
theorem glr
    {E : Type*} [Qj E] [Qm ℝ E]
    {R : ℝ} {v : E} (hv : v ∈ Metric.ball 0 R) (w : E) :
    ∃ S : Set ℝ, ∃ a : ℝ, IsOpen S ∧ (0 : ℝ) ∈ S ∧ 1 < a ∧
      (∀ s ∈ S, v + s • w ∈ Metric.ball 0 R) ∧
      ∀ s ∈ S, ∀ t ∈ Ioo (-a) a, t • (v + s • w) ∈ Metric.ball 0 R := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  let a := 1 + δ
  let S : Set ℝ := {s | a * ‖v + s • w‖ < R}
  have ha : 1 < a := by dsimp [a]; linarith
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq, zero_smul, add_zero]
    dsimp [a]
    nlinarith
  refine ⟨S, a, hS, h0, ha, ?_, ?_⟩
  · intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) ha.le).trans_lt hs
  · intro s hs t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg _)).trans_lt hs
theorem tsn
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (he : Qc (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ u ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • u)) {t : ℝ | t • u ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hvr : ‖v‖ ≤ Poincare.ODE.Jacobi.a5b K)
    (kq : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) ≤ K)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    (w : Qa ℝ (Fin n)) :
    ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
      g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2 := by
  let q : ℝ → M := fun t => e (t • v)
  let J : (t : ℝ) → Qd (𝓡 n) (q t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  obtain ⟨S, a, hS, h0, ha, aev, hdomain⟩ := glr hv w
  have htv (t : ℝ) (ht : t ∈ Ioo (-a) a) : t • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdomain 0 h0 t ht
  have hq : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ q (Ioo (-a) a) :=
    he.comp (contMDiffOn_iff_contDiffOn.mpr (by fun_prop)) htv
  have hJ : ∀ t ∈ Ioo (-a) a, Qi ℝ ∞ (af5 q (q t) J) t :=
    fun t ht => fC9 he v w (htv t ht)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsmooth : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun z hz => hdomain z.1 hz.1 z.2 hz.2
  have be4 : ∀ s ∈ S,
      g.og (fun t : ℝ => e (t • (v + s • w))) (Ioo (-a) a) :=
    fun s hs t ht => ow _ (aev s hs) t (hdomain s hs t ht)
  have hjac : ∀ t ∈ Ioo (-a) a,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    intro t ht
    have h := eJo g D hS isOpen_Ioo h0 hsmooth be4 ht
    dsimp only at h
    rw [show v + (0 : ℝ) • w = v by simp] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨P, hP0, hPi, hP, hpair, aWf⟩ :=
    fa6.jjG D (by norm_num : (0 : ℝ) < 1)
      isOpen_Ioo hq hJ hsub hjac kq oM (dMn e v w)
  have cQ := Poincare.ODE.Jacobi.oaM hK
    (norm_nonneg v) hvr (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have h := (aWf 1 (by simp)).2 (by simpa only [mul_one] using cQ)
  have he0 := he.contMDiffAt (x := 0)
    (Metric.isOpen_ball.mem_nhds (by simpa using hR))
  have z5 := g.kOs he0 hnorm v w
  have hfinal := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at hfinal
  change g.cV (q 0) (afs g q J 1 0) = ‖w‖ at z5
  rw [z5, hfinal] at h
  have hvalue := congrArg (fun x : M => g.cV x
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
    (show q 1 = e v by simp [q])
  rw [hvalue] at h
  simpa only [one_mul, mul_one] using h
theorem jnB
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (v : Qa ℝ (Fin n))
    (jG : ∀ w, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v) := by
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e v
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have h := jG w
    change A w = 0 at hw
    change ‖w‖ / 2 ≤ g.cV (e v) (A w) at h
    rw [hw] at h
    simp only [cV, map_zero, Real.sqrt_zero] at h
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  exact ⟨hinj, hsurj⟩
theorem kUs [T2Space M]
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hcompact : IsCompact (closure (g.ball p R)))
    (kq : ∀ x ∈ g.ball p R, D.iQ x ≤ K) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ v w, g.c7 c.symm (c p) (L v) (L w) = inner ℝ v w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) L.toContinuousLinearMap 0 ∧
      (∀ v ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • v))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
          g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) ∧
      ∀ v ∈ Metric.ball 0 R, ‖v‖ ≤ Poincare.ODE.Jacobi.a5b K →
        Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v) ∧
        ∀ w, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
          g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2 := by
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p hR hcompact
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))) he0 hed hL
  refine ⟨L, e, hL, he, he0, hed, ow, ?_⟩
  intro v hv hvr
  have bl8 : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) ≤ K := by
    intro t ht
    apply kq
    change g.edist p (e (t • v)) < ENNReal.ofReal R
    have hvR : ‖v‖ < R := by simpa using hv
    have ht1 : ENNReal.ofReal t ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal ht.2
    exact ((ow v hv).2 t ht).2.trans_lt
      ((mul_le_of_le_one_right zero_le ht1).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hvR))
  have hbounds := g.tsn D hR hK he hnorm
    (fun u hu => (ow u hu).1) hv hvr bl8 (fun t ht => ((ow v hv).2 t ht).1)
  exact ⟨g.jnB v (fun w => (hbounds w).1), hbounds⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def a5c (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) : ℝ → M :=
  Classical.choose (g.g9a hc p v)
theorem b4y (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) :
    g.og (g.a5c hc p v) univ ∧
      g.a5c hc p v 0 = p ∧
      Qf (fun t => extChartAt (𝓡 n) p (g.a5c hc p v t)) v 0 :=
  Classical.choose_spec (g.g9a hc p v)
noncomputable def a91 (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) : M :=
  g.a5c hc p v 1
theorem hK7 (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n))
    {γ : ℝ → M} (hγ : g.og γ (Icc (0 : ℝ) 1))
    (hγ0 : γ 0 = p)
    (hγv : Qf (fun t => extChartAt (𝓡 n) p (γ t)) v 0) :
    g.a91 hc p v = γ 1 := by
  obtain ⟨ow, hzero, abx⟩ := g.b4y hc p v
  have cqJ : g.og (g.a5c hc p v) (Icc (0 : ℝ) 1) :=
    fun t _ => ow t (mem_univ t)
  have heq := cqJ.b4f hγ
    (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 0) (by norm_num) p
    (by rw [hzero]; exact mem_extChartAt_source p)
    (hzero.trans hγ0.symm) (abx.deriv.trans hγv.deriv.symm)
  exact (heq 1 (by norm_num)).self_of_nhds
theorem oa2
    (g : RiemannianMetric n M) (hc : mC g) (p : M) :
    ∃ e : Qo (Qa ℝ (Fin n)) M,
      (0 : Qa ℝ (Fin n)) ∈ e.source ∧ e 0 = p ∧
      Qc (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qr (fun v => extChartAt (𝓡 n) p (e v))
        (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0 ∧
      g.a91 hc p =ᶠ[𝓝 0] e := by
  exact g.nYA p (g.a5c hc p)
    (Eventually.of_forall fun v t _ => (g.b4y hc p v).1 t (mem_univ t))
    (Eventually.of_forall fun v => (g.b4y hc p v).2.1)
    (Eventually.of_forall fun v => (g.b4y hc p v).2.2)
theorem ttA (g : RiemannianMetric n M)
    (hc : mC g) (p : M) :
    ∃ r : ℝ, 0 < r ∧
      InjOn (g.a91 hc p) {v | g.cV p v < r} := by
  obtain ⟨e, he0, _, _, _, _, heq⟩ :=
    g.oa2 hc p
  obtain ⟨r, hr, hsub⟩ := g.hg8 p
    (inter_mem (e.open_source.mem_nhds he0) heq)
  refine ⟨r, hr, ?_⟩
  intro v hv w hw h
  apply e.injOn (hsub hv).1 (hsub hw).1
  exact (hsub hv).2.symm.trans (h.trans (hsub hw).2)
noncomputable def aVj (g : RiemannianMetric n M)
    (hc : mC g) (C : ℝ) (p : M) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ r ≤ C ∧
    InjOn (g.a91 hc p) {v | g.cV p v < r}}
theorem jnE (g : RiemannianMetric n M)
    (hc : mC g) {C r : ℝ} (p : M) (hr : 0 ≤ r) (hrC : r ≤ C)
    (hinj : InjOn (g.a91 hc p) {v | g.cV p v < r}) :
    r ≤ g.aVj hc C p :=
  le_csSup ⟨C, fun _ h => h.2.1⟩ ⟨hr, hrC, hinj⟩
theorem oa8 (g : RiemannianMetric n M)
    (hc : mC g) {C : ℝ} (hC : 0 ≤ C) (p : M) :
    g.aVj hc C p ≤ C := by
  apply csSup_le
  · refine ⟨0, le_rfl, hC, ?_⟩
    intro v hv
    exact False.elim ((not_lt_of_ge (Real.sqrt_nonneg _)) hv)
  · exact fun _ h => h.2.1
theorem jnF (g : RiemannianMetric n M)
    (hc : mC g) {C : ℝ} (hC : 0 < C) (p : M) :
    0 < g.aVj hc C p := by
  obtain ⟨r, hr, hinj⟩ := g.ttA hc p
  have hpos : 0 < min r C := lt_min hr hC
  have hinj' : InjOn (g.a91 hc p)
      {v | g.cV p v < min r C} :=
    hinj.mono fun _ hv => hv.trans_le (min_le_left r C)
  exact hpos.trans_le
    (g.jnE hc p hpos.le (min_le_right _ _) hinj')
theorem ttB
    (g : RiemannianMetric n M) (hc : mC g) {C r : ℝ}
    (hC : 0 ≤ C) (p : M) (hr : r < g.aVj hc C p) :
    InjOn (g.a91 hc p) {v | g.cV p v < r} := by
  have hne : ({s : ℝ | 0 ≤ s ∧ s ≤ C ∧
      InjOn (g.a91 hc p) {v | g.cV p v < s}}).Nonempty := by
    refine ⟨0, le_rfl, hC, ?_⟩
    intro v hv
    exact False.elim ((not_lt_of_ge (Real.sqrt_nonneg _)) hv)
  obtain ⟨s, hs, hrs⟩ := (lt_csSup_iff ⟨C, fun _ h => h.2.1⟩ hne).mp hr
  exact hs.2.2.mono fun _ hv => hv.trans hrs
theorem kUJ
    (g : RiemannianMetric n M) (hc : mC g) {C : ℝ}
    (hC : 0 ≤ C) (p : M) :
    InjOn (g.a91 hc p)
      {v | g.cV p v < g.aVj hc C p} := by
  intro v hv w hw heq
  change g.cV p v < g.aVj hc C p at hv
  change g.cV p w < g.aVj hc C p at hw
  obtain ⟨r, hr, hrρ⟩ := exists_between (max_lt hv hw)
  exact g.ttB hc hC p hrρ
    ((le_max_left _ _).trans_lt hr) ((le_max_right _ _).trans_lt hr) heq
theorem oa9
    (g : RiemannianMetric n M) (hc : mC g) {C : ℝ}
    (hC : 0 ≤ C) (p : M) {v w : Qa ℝ (Fin n)}
    (hne : v ≠ w) (heq : g.a91 hc p v = g.a91 hc p w) :
    g.aVj hc C p ≤ max (g.cV p v) (g.cV p w) := by
  by_contra h
  have hlt := lt_of_not_ge h
  exact hne (g.kUJ hc hC p
    ((le_max_left _ _).trans_lt hlt) ((le_max_right _ _).trans_lt hlt) heq)
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem jnD
    {e : Qa ℝ (Fin n) → M} {v : Qa ℝ (Fin n)}
    (he : Qk (𝓡 n) (𝓡 n) e v) :
    Qr (fun x => extChartAt (𝓡 n) (e v) (e x))
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) e v) v := by
  have hc := (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := e v)).mdifferentiableAt
    (by simp)
  have hd := (hc.comp v he).differentiableAt.hasFDerivAt
  apply hd.congr_fderiv
  have hchain := mfderiv_comp v hc he
  rw [mfderiv_eq_fderiv] at hchain
  apply ContinuousLinearMap.ext
  intro a
  have h := congrArg (fun A => A a) hchain
  have hid := congrArg (fun A => A (mfderiv (𝓡 n) (𝓡 n) e v a))
    (mfderiv_extChartAt_self (I := 𝓡 n) (x := e v))
  exact h.trans hid
theorem oat [T2Space M]
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qc (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {v w : Qa ℝ (Fin n)}
    (hv : 2 * ‖v‖ < R) (hw : ‖w‖ < R)
    (hgv : g.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Metric.ball 0 R})
    (hgw : g.og (fun t : ℝ => e (t • w))
      {t : ℝ | t • w ∈ Metric.ball 0 R})
    (heq : e v = e w)
    (abx : mfderiv (𝓡 n) (𝓡 n) e v v = -mfderiv (𝓡 n) (𝓡 n) e w w) :
    e ((2 : ℝ) • v) = e 0 := by
  have bE0 : v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg v]
  have gqp : w ∈ Metric.ball 0 R := by simpa using hw
  let γ : ℝ → M := fun t => e (t • v)
  let η : ℝ → M := fun t => e ((-1 * t + 2) • w)
  have hγ : g.og γ (Icc (1 : ℝ) 2) := by
    intro t ht
    apply hgv
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt hv
  have hη : g.og η (Icc (1 : ℝ) 2) := by
    intro t ht
    apply hgw.bip (-1) 2
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : -1 * t + 2 ≤ 1)
      (norm_nonneg w)).trans_lt (by simpa using hw)
  have tsL := jnD
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds bE0)).mdifferentiableAt (by simp))
  have tsM := jnD
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds gqp)).mdifferentiableAt (by simp))
  have hγd : Qf (fun t => extChartAt (𝓡 n) (e v) (γ t))
      (mfderiv (𝓡 n) (𝓡 n) e v v) 1 := by
    have tsN : Qr (fun x => extChartAt (𝓡 n) (e v) (e x))
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) e v) ((1 : ℝ) • v) := by
      simpa only [one_smul] using tsL
    simpa only [γ, one_smul, Function.comp_def] using!
      tsN.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const v)
  have hηd : Qf (fun t => extChartAt (𝓡 n) (e v) (η t))
      (-mfderiv (𝓡 n) (𝓡 n) e w w) 1 := by
    rw [heq]
    have hs : Qf (fun t : ℝ => (-1 * t + 2) • w) (-w) 1 := by
      simpa using (((hasDerivAt_id (1 : ℝ)).const_mul (-1)).add_const 2).smul_const w
    have tsO : Qr (fun x => extChartAt (𝓡 n) (e w) (e x))
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) e w) ((-(1 : ℝ) * 1 + 2) • w) := by
      norm_num
      exact tsM
    simpa only [η, Function.comp_def, map_neg] using! tsO.comp_hasDerivAt 1 hs
  have hpos : γ 1 = η 1 := by norm_num [γ, η]; exact heq
  have acP := hγ.dNj hη (by norm_num : (1 : ℝ) ∈ Icc 1 2)
    (e v) (by simp [γ]) hpos
    (hγd.deriv.trans (abx.trans hηd.deriv.symm))
  have h := hγ.eok hη (convex_Icc _ _).isPreconnected
    (by norm_num : (1 : ℝ) ∈ Icc 1 2) acP (by norm_num : (2 : ℝ) ∈ Icc 1 2)
  simpa [γ, η] using h
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.cen
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def d4h (g : RiemannianMetric n M) (q : ℝ → M)
    (P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (a : M) (t : ℝ) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
  let Q := L.comp (P t)
  Q.inverse.comp ((eJC (g.c7 (extChartAt (𝓡 n) a).symm)
    (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t)).comp Q)
set_option maxHeartbeats 1000000 in
theorem djQ (D : aO g)
    {q : ℝ → M}
    (P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {a : M} {t : ℝ} (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) (u : Qa ℝ (Fin n)) :
    d4h g q P a t u = (P t).inverse (D.curvature (q t) (P t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) := by
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
  have hv : deriv ((extChartAt (𝓡 n) a) ∘ q) t =
      L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    have hd := mfderiv_comp t (mdifferentiableAt_extChartAt
      (by simpa only [extChartAt_source] using ha)) (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact congrArg (fun f => f 1) hd
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha))
  have hΓ := (aOg hB
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))).differentiableAt
      (by simp)
  dsimp only [d4h, ContinuousLinearMap.comp_apply]
  change ((L.comp (P t)).inverse)
    (eJC (g.c7 (extChartAt (𝓡 n) a).symm)
      (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t) (L (P t u))) = _
  rw [kPQ hΓ, hv]
  have kq := dM0 g D a ha (P t u)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
  change be2 (g.c7 (extChartAt (𝓡 n) a).symm)
    (extChartAt (𝓡 n) a (q t)) (L (P t u)) (L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
      (L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) = L (D.curvature (q t) (P t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) at kq
  rw [kq]
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt ha
  rw [hL.inverse_comp_apply_of_left, hL.inverse_apply_self]
theorem kPR
    {q : ℝ → M}
    {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {a : M} {t : ℝ} (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hPi : (P t).IsInvertible)
    (hP : ∀ u, Qi ℝ ∞ (af5 q a (fun s => P s u)) t) :
    Qi ℝ ∞ (d4h g q P a) t := by
  let L : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)
  let Q : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => (L s).comp (P s)
  have hQ : Qi ℝ ∞ Q t := eJD hP
  have hL : (L t).IsInvertible := isInvertible_mfderiv_extChartAt ha
  have hi := ((hL.comp hPi).contDiffAt_map_inverse (n := ∞)).comp t hQ
  have hqc := crr hq ha
  have hdq : Qi ℝ ∞ (deriv ((extChartAt (𝓡 n) a) ∘ q)) t :=
    (hqc.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hC := (n1R
    ((g.apf a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha)))
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))).comp t
      (hqc.prodMk hdq)
  exact hi.clm_comp (hC.clm_comp hQ)
def coefficient (g : RiemannianMetric n M) (q : ℝ → M)
    (P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (t : ℝ) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  d4h g q P (q t) t
theorem cGb (D : aO g)
    {q : ℝ → M} {I : Set ℝ}
    {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hI : IsOpen I) (hq : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    {t : ℝ} (ht : t ∈ I) (hPi : (P t).IsInvertible)
    (hP : ∀ u, Qi ℝ ∞ (af5 q (q t) (fun s => P s u)) t) :
    Qi ℝ ∞ (coefficient g q P) t := by
  have hqt := fun s hs => hq.contMDiffAt (hI.mem_nhds (show s ∈ I from hs))
  have hs := kPR (g := g) (mem_extChartAt_source _)
    (hqt t ht) hPi hP
  have heq : coefficient g q P =ᶠ[𝓝 t] d4h g q P (q t) := by
    filter_upwards [hI.mem_nhds ht, (hqt t ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds (mem_extChartAt_source _))]
      with s hsI hs
    apply ContinuousLinearMap.ext
    intro u
    exact (djQ D P (mem_extChartAt_source _) (hqt s hsI) u).trans
      (djQ D P hs (hqt s hsI) u).symm
  exact hs.congr_of_eventuallyEq heq
end PoincareMT.cen
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem fGY
    {e : Qa ℝ (Fin n) → M} {v : Qa ℝ (Fin n)}
    (h : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e v)) :
    (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e v
  have hi : Function.Injective A := h
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
theorem gqi
    {e : Qa ℝ (Fin n) → M} {p : M}
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    (he : Qk (𝓡 n) (𝓡 n) e 0) (he0 : e 0 = p)
    (hed : Qr (fun v => extChartAt (𝓡 n) p (e v))
      L.toContinuousLinearMap 0) :
    (mfderiv (𝓡 n) (𝓡 n) e 0).IsInvertible := by
  apply fGY
  intro v w hvw
  apply L.injective
  have hd := mfderiv_comp 0
    (mdifferentiableAt_extChartAt (by rw [he0]; exact mem_chart_source _ _)) he
  rw [mfderiv_eq_fderiv] at hd
  have hd' : L.toContinuousLinearMap =
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0)).comp
        (mfderiv (𝓡 n) (𝓡 n) e 0) := hed.fderiv.symm.trans hd
  have h := congrArg (fun v => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0) v) hvw
  have hv := congrArg (fun A => A v) hd'
  have hw := congrArg (fun A => A w) hd'
  exact hv.trans (h.trans hw.symm)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
private theorem tw6
    {E : Type*} [Qj E] [Qm ℝ E]
    {R : ℝ} {v : E} (hv : v ∈ Metric.ball 0 R) (w : E) :
    ∃ S : Set ℝ, ∃ a : ℝ, IsOpen S ∧ (0 : ℝ) ∈ S ∧ 1 < a ∧
      (∀ s ∈ S, v + s • w ∈ Metric.ball 0 R) ∧
      ∀ s ∈ S, ∀ t ∈ Ioo (-a) a, t • (v + s • w) ∈ Metric.ball 0 R := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  let a := 1 + δ
  let S : Set ℝ := {s | a * ‖v + s • w‖ < R}
  have ha : 1 < a := by dsimp [a]; linarith
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq, zero_smul, add_zero]
    dsimp [a]
    nlinarith
  refine ⟨S, a, hS, h0, ha, ?_, ?_⟩
  · intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) ha.le).trans_lt hs
  · intro s hs t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg _)).trans_lt hs
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem g7q
    (g : RiemannianMetric n M) (D : aO g)
    {R : ℝ} {e : EuclideanSpace ℝ (Fin n) → M}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let γ : ℝ → M := fun τ => e (τ • v)
    let J : (τ : ℝ) → TangentSpace (𝓡 n) (γ τ) :=
      fun τ => mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
        (fun s : ℝ => e (τ • (v + s • w))) 0 1
    ah8.afs g γ
        (ah8.afs g γ J 1) 1 t +
      D.curvature (γ t) (J t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = 0 := by
  obtain ⟨S, a, hS, h0, ha, aev, hdomain⟩ := tw6 hv w
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun z hz => hdomain z.1 hz.1 z.2 hz.2
  have be4 : ∀ s ∈ S,
      g.og (fun t : ℝ => e (t • (v + s • w))) (Ioo (-a) a) := by
    intro s hs τ hτ
    exact ow _ (aev s hs) τ (hdomain s hs τ hτ)
  have ht' : t ∈ Ioo (-a) a := by constructor <;> linarith [ht.1, ht.2]
  have hjac :=
    ah8.eJo g D hS isOpen_Ioo h0 hsmooth be4 ht'
  dsimp only at hjac
  rw [show v + (0 : ℝ) • w = v by simp] at hjac
  exact hjac
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section
namespace PoincareMT.Conjugate.Realization
open RiemannianMetric aOe
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M] [T2Space M]
theorem kUM
    {g : RiemannianMetric n M} {γ : ℝ → M} {V : ℝ → Qa ℝ (Fin n)}
    {β : M} {L R r : ℝ} (hLR : L < R) (hr : 0 < r)
    (ow : g.og γ (Ioo (L - r) (R + r)))
    (hV : ∀ t ∈ Ioo (L - r) (R + r),
      Qi ℝ ∞ (af5 γ (γ t) V) t)
    (hsrc : ∀ t ∈ Ioo (L - r) (R + r), γ t ∈ (extChartAt (𝓡 n) β).source)
    {η₀ η₁ : ℝ → M} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hη₀ : g.og η₀ (Ioo (-δ₀) δ₀))
    (hη₁ : g.og η₁ (Ioo (-δ₁) δ₁))
    (dlu : η₀ 0 = γ L) (dyW : η₁ 0 = γ R)
    (epg : Qf (fun s => extChartAt (𝓡 n) (γ L) (η₀ s)) (V L) 0)
    (fG5 : Qf (fun s => extChartAt (𝓡 n) (γ R) (η₁ s)) (V R) 0) :
    ∃ (u : ℝ × ℝ → Qa ℝ (Fin n)) (ρ ε : ℝ),
      0 < ρ ∧ ρ < r ∧ 0 < ε ∧ Ql ℝ 3 u ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (L - ρ) (R + ρ),
        u p ∈ (extChartAt (𝓡 n) β).target) ∧
      (∀ t ∈ Icc L R, ∀ᶠ s in 𝓝 t, u (0, s) = extChartAt (𝓡 n) β (γ s)) ∧
      (∀ t ∈ Icc L R, ∀ᶠ s in 𝓝 t,
        fderiv ℝ u (0, s) (1, 0) = af5 γ β V s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, L) = extChartAt (𝓡 n) β (η₀ s) ∧
        η₀ s ∈ (extChartAt (𝓡 n) β).source) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, R) = extChartAt (𝓡 n) β (η₁ s) ∧
        η₁ s ∈ (extChartAt (𝓡 n) β).source) := by
  have hL : L ∈ Ioo (L - r) (R + r) := ⟨by linarith, by linarith⟩
  have hR : R ∈ Ioo (L - r) (R + r) := ⟨by linarith, by linarith⟩
  have hy : ContDiffOn ℝ 3 ((extChartAt (𝓡 n) β) ∘ γ) (Ioo (L - r) (R + r)) := by
    intro t ht
    exact ((crr (aVh ow ht) (hsrc t ht)).of_le
      (show (3 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hY : ContDiffOn ℝ 3 (af5 γ β V) (Ioo (L - r) (R + r)) := by
    intro t ht
    exact ((eJJ (aVh ow ht)
      (mem_extChartAt_source _) (hsrc t ht) (hV t ht)).of_le
        (show (3 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  obtain ⟨y, Vy, hy, hVy, jnW, ob3, hey⟩ :=
    kU3 hy (by linarith) hLR.le (by linarith)
  obtain ⟨Y, VY, hY, hVY, jnX, hVYs, heY⟩ :=
    kU3 hY (by linarith) hLR.le (by linarith)
  obtain ⟨c₀, hc₀, he₀, hs₀⟩ := obT hδ₀ hη₀
    (by simpa only [dlu] using hsrc L hL)
  obtain ⟨c₁, hc₁, he₁, hs₁⟩ := obT hδ₁ hη₁
    (by simpa only [dyW] using hsrc R hR)
  have h0₀ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀⟩
  have h0₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
  have ob4 : c₀ 0 = y L := by
    rw [he₀.eq_of_nhds, Function.comp_apply, dlu, hey (jnW ⟨le_rfl, hLR.le⟩)]
    rfl
  have hc₁0 : c₁ 0 = y R := by
    rw [he₁.eq_of_nhds, Function.comp_apply, dyW, hey (jnW ⟨hLR.le, le_rfl⟩)]
    rfl
  have twG : Qf c₀ (Y L) 0 := by
    rw [heY (jnX ⟨le_rfl, hLR.le⟩)]
    exact (obS hη₀ h0₀ dlu epg (hsrc L hL)).congr_of_eventuallyEq he₀
  have twH : Qf c₁ (Y R) 0 := by
    rw [heY (jnX ⟨hLR.le, le_rfl⟩)]
    exact (obS hη₁ h0₁ dyW fG5 (hsrc R hR)).congr_of_eventuallyEq he₁
  let u := dly L R y Y c₀ c₁
  have hu : Ql ℝ 3 u := twp hLR.ne hy hY hc₀ hc₁
  have hu0 (t : ℝ) : u (0, t) = y t := twk ob4 hc₁0 t
  have huV (t : ℝ) : fderiv ℝ u (0, t) (1, 0) = Y t :=
    twn hLR.ne ob4 hc₁0 twG twH
      ((hy.differentiable (by norm_num)).differentiableAt)
      ((hY.differentiable (by norm_num)).differentiableAt)
  obtain ⟨ρ, hρ, czd⟩ := obV (hVy.inter hVY) hLR.le
    (fun t ht => ⟨jnW ht, jnX ht⟩)
  have hρr : ρ < r := by
    have h := ob3 (czd (show L - ρ ∈ Icc (L - ρ) (R + ρ) from
      ⟨le_rfl, by linarith⟩)).1
    linarith [h.1]
  have hmem : ∀ t ∈ Icc (L - ρ) (R + ρ), u (0, t) ∈ (extChartAt (𝓡 n) β).target := by
    intro t ht
    rw [hu0, hey (czd ht).1]
    exact (extChartAt (𝓡 n) β).map_source (hsrc t (ob3 (czd ht).1))
  obtain ⟨ε, hε, ajU⟩ := twq
    isCompact_Icc (isOpen_extChartAt_target β) hu.continuous hmem
  refine ⟨u, ρ, ε, hρ, hρr, hε, hu, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact ajU s hs t (Ioo_subset_Icc_self ht)
  · intro t ht
    filter_upwards [hVy.mem_nhds (jnW ht)] with s hs
    exact (hu0 s).trans (hey hs)
  · intro t ht
    filter_upwards [hVY.mem_nhds (jnX ht)] with s hs
    exact (huV s).trans (heY hs)
  · filter_upwards [he₀, hs₀] with s hs hs'
    exact ⟨(twi hLR.ne s).trans hs, hs'⟩
  · filter_upwards [he₁, hs₁] with s hs hs'
    exact ⟨(twj hLR.ne s).trans hs, hs'⟩
end PoincareMT.Conjugate.Realization
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aRH
open abq ah8
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {P : Type*} [Qj P] [Qm ℝ P]
theorem eKG
    (g : RiemannianMetric n M) (a : M)
    {q : ℝ → M} {S : Set ℝ} {t : ℝ} (hq : g.og q S) (ht : t ∈ S)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    {u : P → Qa ℝ (Fin n)} {c : ℝ → P} {d : P}
    (hu : Qi ℝ 2 u (c t)) (hc : ∀ s, Qf c d s)
    (heq : u ∘ c =ᶠ[𝓝 t] (extChartAt (𝓡 n) a) ∘ q) :
    aco (aaZ
      (g.c7 (extChartAt (𝓡 n) a).symm)) u
      (fun p => fderiv ℝ u p d) d (c t) = 0 := by
  let A := aaZ (g.c7 (extChartAt (𝓡 n) a).symm)
  let Y := fun p => fderiv ℝ u p d
  have hY1 : Qi ℝ 1 Y (c t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hY : DifferentiableAt ℝ Y (c t) := hY1.differentiableAt (by norm_num)
  have hderiv : deriv (u ∘ c) =ᶠ[𝓝 t] Y ∘ c := by
    have ae3 : ∀ᶠ s in 𝓝 t, Qi ℝ 2 u (c s) :=
      (hc t).continuousAt.eventually (hu.eventually (by simp))
    filter_upwards [ae3] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s)).deriv
  have aaL : Y ∘ c =ᶠ[𝓝 t] deriv ((extChartAt (𝓡 n) a) ∘ q) :=
    hderiv.symm.trans heq.deriv
  have azn := hq.aQV ht a ha
  rw [← hhP A (hu.differentiableAt (by norm_num)) hY (hc t),
    e98 A _ heq, b4D A _ aaL]
  change deriv (deriv ((extChartAt (𝓡 n) a) ∘ q)) t +
    A (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t)
      (deriv ((extChartAt (𝓡 n) a) ∘ q) t) = 0
  have hacc : deriv (deriv ((extChartAt (𝓡 n) a) ∘ q)) t =
      -A (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t)
        (deriv ((extChartAt (𝓡 n) a) ∘ q) t) := azn.2.deriv
  rw [hacc]
  exact neg_add_cancel _
end PoincareMT.aRH
end
end
section
noncomputable section
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin (m + 1))) M]
  [Qg (𝓡 (m + 1)) ∞ M]
theorem tvp
    (g : RiemannianMetric (m + 1) M)
    (e : Qa ℝ (Fin (m + 1)) → M)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))))
    {t : ℝ} (ht : 0 < t)
    (P : Qa ℝ (Fin (m + 1)) ≃L[ℝ]
      Qd (𝓡 (m + 1)) (e (t • b 0)))
    (hP : ∀ u v, g.inner (e (t • b 0)) (P u) (P v) = inner ℝ u v)
    (hrad : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0) (b 0) = P (b 0)) :
    |((LinearMap.toMatrix b.toBasis b.toBasis
      (t • (P.symm.toContinuousLinearMap.comp
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0))) :
          Qa ℝ (Fin (m + 1)) →L[ℝ]
            Qa ℝ (Fin (m + 1))).toLinearMap).submatrix
          Fin.succ Fin.succ).det| =
      t ^ m * g.zR e (t • b 0) := by
  let A : Qa ℝ (Fin (m + 1)) →L[ℝ]
      Qa ℝ (Fin (m + 1)) :=
    t • (P.symm.toContinuousLinearMap.comp
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0)))
  have ha : A (b 0) = t • b 0 := by
    change t • P.symm (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0) (b 0)) = _
    rw [hrad, P.symm_apply_apply]
  have hd := congrArg abs (tvm b A t ha)
  rw [abs_mul, abs_of_pos ht, LinearMap.det_toMatrix] at hd
  have kL := g.tvq e (t • b 0) P hP ht.le
  change |A.det| = _ at kL
  change |A.det| = _ at hd
  rw [kL, pow_succ] at hd
  have hdt : t * (t ^ m * g.zR e (t • b 0)) =
      t * |((LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).submatrix
        Fin.succ Fin.succ).det| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hd
  exact (mul_left_cancel₀ ht.ne' hdt).symm
theorem kUX
    (g : RiemannianMetric (m + 1) M)
    (e : Qa ℝ (Fin (m + 1)) → M)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))))
    {t : ℝ} (ht : 0 < t)
    (P : Qa ℝ (Fin (m + 1)) →L[ℝ]
      Qd (𝓡 (m + 1)) (e (t • b 0)))
    (hi : P.IsInvertible)
    (hP : ∀ u v, g.inner (e (t • b 0)) (P u) (P v) = inner ℝ u v)
    (hrad : mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0) (b 0) = P (b 0)) :
    |((LinearMap.toMatrix b.toBasis b.toBasis
      (P.inverse.comp (t • mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0)) :
        Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1))).toLinearMap
        ).submatrix Fin.succ Fin.succ).det| =
      t ^ m * g.zR e (t • b 0) := by
  obtain ⟨Q, hQ⟩ := hi
  have hQa (u) : Q u = P u := congrArg (fun A => A u) hQ
  have heq : (P.inverse.comp (t • mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0)) :
      Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1))) =
      t • Q.symm.toContinuousLinearMap.comp (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0)) := by
    apply ContinuousLinearMap.ext
    intro u
    change P.inverse (t • mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • b 0) u) = _
    rw [map_smul, ← hQ, ContinuousLinearMap.inverse_equiv]
    rfl
  rw [heq]
  apply g.tvp e b ht Q
  · intro u v
    simpa only [hQa] using hP u v
  · simpa only [hQa] using hrad
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem g7B
    (g : RiemannianMetric n M) (q : ℝ → M)
    {V W : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) :
    afs g q V 1 t = afs g q W 1 t := by
  unfold afs
  dsimp only
  apply congrArg
    (fun z => (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q t)).inverse z)
  exact b4D _ _
    (h.mono fun s hs => congrArg
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q s)) hs) 1
theorem tvl
    (g : RiemannianMetric n M) (q : ℝ → M)
    {V W : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) :
    afs g q (afs g q V 1) 1 t =
      afs g q (afs g q W 1) 1 t := by
  apply g.g7B q
  filter_upwards [h.eventually_nhds] with s hs
  exact g.g7B q hs
theorem nPJ
    (g : RiemannianMetric n M) (D : aO g)
    {e : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e U)
    (ow : ∀ v, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t • v ∈ U) :
    let q := fun s : ℝ => e (s • v)
    let J := fun s : ℝ => mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w)
    afs g q (afs g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  let f : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p => p.2 • (v + p.1 • w)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have iJ : f ⁻¹' U ∈ 𝓝 (0, t) :=
    hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [f] using ht))
  obtain ⟨S, I, hS, h0, hI, htI, hsub⟩ := mem_nhds_prod_iff'.mp iJ
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (e ∘ f) (S ×ˢ I) := by
    intro p hp
    exact ((he.contMDiffAt (hU.mem_nhds (hsub hp))).comp p
      hf.contMDiff.contMDiffAt).contMDiffWithinAt
  have hg : ∀ s ∈ S, g.og (fun r => (e ∘ f) (s, r)) I := by
    intro s hs r hr
    apply ow (v + s • w) r
    exact hsub (show (s, r) ∈ S ×ˢ I from ⟨hs, hr⟩)
  have hjac := eJo g D hS hI h0 hu hg htI
  dsimp only [Function.comp_def, f] at hjac
  change (afs g (fun r => e (r • (v + 0 • w)))
    (afs g (fun r => e (r • (v + 0 • w)))
      (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1) 1) 1 t :
        EuclideanSpace ℝ (Fin n)) +
      D.curvature (e (t • (v + 0 • w)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • (v + 0 • w))) t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • (v + 0 • w))) t 1) = 0 at hjac
  erw [zero_smul, add_zero] at hjac
  have aaL :
      (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1)
        =ᶠ[𝓝 t] (fun r => mfderiv (𝓡 n) (𝓡 n) e (r • v) (r • w)) := by
    filter_upwards [hI.mem_nhds htI] with r hr
    have hmem : r • v ∈ U := by
      simpa [f] using hsub (show (0, r) ∈ S ×ˢ I from ⟨h0, hr⟩)
    exact em4 v w r
      ((he.contMDiffAt (hU.mem_nhds hmem)).mdifferentiableAt (by simp))
  erw [g.tvl _ aaL] at hjac
  erw [em4 v w t
    ((he.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))] at hjac
  exact eq_neg_of_add_eq_zero_left hjac
theorem nPH
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} (hU : U ∈ 𝓝 0)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (v : Qa ℝ (Fin n)) :
    g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U} := by
  have w8 : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • v) by fun_prop).continuousAt (x := (0 : ℝ))
    change Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) at h
    simpa only [zero_smul] using h
  have iJ : ∀ᶠ r : ℝ in 𝓝[>] 0, r • v ∈ U := nhdsWithin_le_nhds (w8 hU)
  obtain ⟨r, hr, hrU⟩ := (iJ.and self_mem_nhdsWithin).exists
  have hr0 : r ≠ 0 := ne_of_gt hrU
  have jg := (ow (r • v) hr).comp_mul r⁻¹
  have heq (s : ℝ) : (r⁻¹ * s) • (r • v) = s • v := by
    rw [smul_smul]
    congr 1
    field_simp
  simpa only [Set.preimage_ofPred_eq, heq] using jg
theorem nPI
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (he : Qc (𝓡 n) (𝓡 n) ∞ e U)
    (v w : Qa ℝ (Fin n)) {t : ℝ} (ht : t • v ∈ U)
    {a : M} (ha : e (t • v) ∈ (extChartAt (𝓡 n) a).source) :
    Qi ℝ ∞ (af5 (fun s => e (s • v)) a
      (fun s => mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w))) t := by
  let c := extChartAt (𝓡 n) a
  have het := he.contMDiffAt (hU.mem_nhds ht)
  have hf : Qi ℝ ∞ (c ∘ e) (t • v) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using ha)).comp
        (t • v) het)
  have w8 : ContDiff ℝ ∞ (fun s : ℝ => s • v) := by fun_prop
  have iJ : ∀ᶠ s in 𝓝 t, s • v ∈ U ∧ e (s • v) ∈ c.source :=
    (w8.continuous.continuousAt).preimage_mem_nhds
      (inter_mem (hU.mem_nhds ht) (het.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source a).mem_nhds ha)))
  have hrep : (af5 (fun s => e (s • v)) a
      (fun s => mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w))) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ (c ∘ e) (s • v) (s • w)) := by
    filter_upwards [iJ] with s hs
    have hd := mfderiv_comp (s • v)
      (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hs.2))
      ((he.contMDiffAt (hU.mem_nhds hs.1)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact (congrArg (fun A => A (s • w)) hd).symm
  exact (((hf.fderiv_right (by simp)).comp t w8.contDiffAt).clm_apply
    (by fun_prop)).congr_of_eventuallyEq hrep
theorem emX
    {q : ℝ → M}
    {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {J : (s : ℝ) → Qd (𝓡 n) (q s)} {t : ℝ}
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hPi : (P t).IsInvertible)
    (hP : ∀ u, Qi ℝ ∞ (af5 q (q t) (fun s => P s u)) t)
    (hJ : Qi ℝ ∞ (af5 q (q t) J) t) :
    Qi ℝ ∞ (fun s => (P s).inverse (J s)) t := by
  let L : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q s)
  let Q := fun s => (L s).comp (P s)
  have hQ : Qi ℝ ∞ Q t := eJD hP
  have hL : (L t).IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)
  have hi := ((hL.comp hPi).contDiffAt_map_inverse (n := ∞)).comp t hQ
  have hrep : (fun s => (P s).inverse (J s)) =ᶠ[𝓝 t]
      (fun s => (Q s).inverse (af5 q (q t) J s)) := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds (mem_extChartAt_source _))]
      with s hs
    have hLs : (L s).IsInvertible := isInvertible_mfderiv_extChartAt hs
    change (P s).inverse (J s) = ((L s).comp (P s)).inverse (L s (J s))
    rw [hLs.inverse_comp_apply_of_left, hLs.inverse_apply_self]
  exact (hi.clm_apply hJ).congr_of_eventuallyEq hrep
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ M] [Qg (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem sZu
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qc (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qd (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (m : ℕ) {x : M} (hx : x ∈ U) (v : Fin (4 + m) → Qd (𝓡 n) x) :
    D.aaC D.wX m x v =
      D'.aaC D'.wX m (f x)
        (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i)) := by
  refine D.fFg D' hU hf hinv d7
    D.enb D'.enb
    ?_ m hx v
  intro y hy w
  exact D.bdj D' hU hf d7 hy (w 0) (w 1) (w 2) (w 3)
theorem ckG
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qc (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qd (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (m : ℕ) {x : M} (hx : x ∈ U) :
    D.aah m x = D'.aah m (f x) := by
  obtain ⟨e, he⟩ := hinv x hx
  have he' (v : Qd (𝓡 n) x) : e v = mfderiv (𝓡 n) (𝓡 n) f x v :=
    congrArg (fun L => L v) he
  obtain ⟨A, hA⟩ := (D'.bdw
    D'.enb m).1 (f x)
  apply g.fFh h _ _ x (f x) e.toLinearEquiv _ _ A hA
  · intro u v
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, he',
      ContinuousLinearEquiv.coe_coe] using (d7 x hx u v).symm
  · intro v
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, he',
      ContinuousLinearEquiv.coe_coe] using D.sZu D' hU hf hinv d7 m hx v
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open ah8 aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem kOx
    {E : Type*} [Qj E] [Qm ℝ E]
    {R : ℝ} {v : E} (hv : v ∈ Metric.ball 0 R) (w : E) :
    ∃ S : Set ℝ, ∃ a : ℝ, IsOpen S ∧ (0 : ℝ) ∈ S ∧ 1 < a ∧
      (∀ s ∈ S, v + s • w ∈ Metric.ball 0 R) ∧
      ∀ s ∈ S, ∀ t ∈ Ioo (-a) a, t • (v + s • w) ∈ Metric.ball 0 R := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  let a := 1 + δ
  let S : Set ℝ := {s | a * ‖v + s • w‖ < R}
  have ha : 1 < a := by dsimp [a]; linarith
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq, zero_smul, add_zero]
    dsimp [a]
    nlinarith
  refine ⟨S, a, hS, h0, ha, ?_, ?_⟩
  · intro s hs
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) ha.le).trans_lt hs
  · intro s hs t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg _)).trans_lt hs
theorem nYS
    {e : EuclideanSpace ℝ (Fin n) → M} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e U)
    (v w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t • v ∈ U) :
    let γ : ℝ → M := fun s => e (s • v)
    let J : (s : ℝ) → TangentSpace (𝓡 n) (γ s) :=
      fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (s • (v + r • w))) 0 1
    ContDiffAt ℝ ∞ (af5 γ (γ t) J) t := by
  dsimp only
  let c := extChartAt (𝓡 n) (e (t • v))
  let q := c ∘ e
  let V : ℝ → EuclideanSpace ℝ (Fin n) := fun s => s • fderiv ℝ q (s • v) w
  have het := he.contMDiffAt (hU.mem_nhds ht)
  have hq : ContDiffAt ℝ ∞ q (t • v) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source _ _)).comp (t • v) het)
  have hV : ContDiffAt ℝ ∞ V t := by
    change ContDiffAt ℝ ∞ (fun s : ℝ => s • fderiv ℝ q (s • v) w) t
    apply contDiffAt_id.smul
    have hF : ContDiffAt ℝ ∞ (fun x => fderiv ℝ q x w) (t • v) :=
      (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hF.comp (f := fun s : ℝ => s • v) t (by fun_prop)
  have w8 : Continuous (fun s : ℝ => s • v) := by fun_prop
  have iJ : ∀ᶠ s : ℝ in 𝓝 t,
      s • v ∈ U ∧ e (s • v) ∈ c.source := by
    change (fun s : ℝ => s • v) ⁻¹' (U ∩ e ⁻¹' c.source) ∈ 𝓝 t
    apply w8.continuousAt.preimage_mem_nhds
    exact inter_mem (hU.mem_nhds ht)
      (het.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 n) (e (t • v))).mem_nhds
          (mem_extChartAt_source _)))
  apply hV.congr_of_eventuallyEq
  filter_upwards [iJ] with s hs
  have hes := (he.contMDiffAt (hU.mem_nhds hs.1)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (s • v)
    (mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hs.2)) hes
  rw [mfderiv_eq_fderiv] at hd
  change mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (s • (v + r • w))) 0 1) = _
  rw [em4 v w s hes]
  have hd1 := congrArg (fun L => L (s • w)) hd
  change fderiv ℝ q (s • v) (s • w) =
    mfderiv (𝓡 n) (𝓡 n) c (e (s • v))
      (mfderiv (𝓡 n) (𝓡 n) e (s • v) (s • w)) at hd1
  rw [← hd1]
  exact map_smul _ _ _
set_option maxHeartbeats 1000000 in
theorem hhm
    (g : RiemannianMetric n M) {p : M}
    {e : Qa ℝ (Fin n) → M}
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e 0) (he0 : e 0 = p)
    (hed : Qr (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) :
    ∀ v w, g.c7 e 0 v w = inner ℝ v w := by
  subst p
  intro v w
  have hd := mfderiv_comp 0 (mdifferentiableAt_extChartAt (mem_chart_source _ _))
    (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (fun v => extChartAt (𝓡 n) (e 0) (e v)) 0 = _ at hd
  rw [hed.fderiv] at hd
  have hv : L v = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (e 0)) (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 v) := congrArg (fun A => A v) hd
  have hw : L w = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (e 0)) (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 w) := congrArg (fun A => A w) hd
  have hm := fa5 g (q := fun _ : ℝ => e 0)
    (fun _ => mfderiv (𝓡 n) (𝓡 n) e 0 v)
    (fun _ => mfderiv (𝓡 n) (𝓡 n) e 0 w)
    (t := 0) (mem_extChartAt_source (e 0))
  change g.c7 (extChartAt (𝓡 n) (e 0)).symm
    (extChartAt (𝓡 n) (e 0) (e 0))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (e 0)) (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (e 0)) (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 w)) = g.c7 e 0 v w at hm
  rw [← hv, ← hw] at hm
  exact hm.symm.trans (hL v w)
theorem sYD
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R K : ℝ}
    (he : Qc (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) ≤ K)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    (cQ : (K * ‖v‖ ^ 2) * Real.exp (max 1 (K * ‖v‖ ^ 2)) ≤ 3)
    (w : Qa ℝ (Fin n)) :
    ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
      g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2 := by
  let γ : ℝ → M := fun t => e (t • v)
  let J : (t : ℝ) → Qd (𝓡 n) (γ t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  obtain ⟨S, a, hS, h0, ha, aev, hdomain⟩ :=
    kOx hv w
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsmooth : Qc 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun z hz => hdomain z.1 hz.1 z.2 hz.2
  have be4 : ∀ s ∈ S,
      g.og (fun t : ℝ => e (t • (v + s • w))) (Ioo (-a) a) := by
    intro s hs t ht
    exact ow _ (aev s hs) t (hdomain s hs t ht)
  have hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · intro t ht
      change t • v ∈ Metric.ball 0 R
      simpa only [zero_smul, add_zero] using hdomain 0 h0 t ht
  have hJ : ∀ t ∈ Ioo (-a) a, Qi ℝ ∞ (af5 γ (γ t) J) t := by
    intro t ht
    apply nYS Metric.isOpen_ball he v w
    simpa only [zero_smul, add_zero] using hdomain 0 h0 t ht
  have hjac : ∀ t ∈ Ioo (-a) a,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    intro t ht
    have hj := eJo g D hS isOpen_Ioo h0 hsmooth be4 ht
    dsimp only at hj
    rw [show v + (0 : ℝ) • w = v by simp] at hj
    exact eq_neg_of_add_eq_zero_left hj
  have hJ0 : J 0 = 0 := dMn e v w
  obtain ⟨P, hP0, hPi, hP, hpair, hbound⟩ :=
    fa6.jjG D (by norm_num : (0 : ℝ) < 1)
      isOpen_Ioo hγ hJ hsub hjac hK hc hJ0
  have hh := (hbound 1 ⟨by norm_num, le_rfl⟩).2 (by simpa using cQ)
  have hR : 0 < R := (norm_nonneg v).trans_lt (by simpa using hv)
  have oC := g.kOs
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))) hnorm v w
  have j6 := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change g.cV (γ 0) (afs g γ J 1 0) = ‖w‖ at oC
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at j6
  rw [oC, j6] at hh
  change 1 * ‖w‖ / 2 ≤ g.cV (e ((1 : ℝ) • v))
    (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
    g.cV (e ((1 : ℝ) • v)) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤
      3 * 1 * ‖w‖ / 2 at hh
  rw [one_smul, mul_one, one_mul] at hh
  exact hh
theorem fa7 {R : ℝ} (hR : 0 < R) (K : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧ ∀ s : ℝ, |s| ≤ 2 * ρ →
      (K * s ^ 2) * Real.exp (max 1 (K * s ^ 2)) ≤ 3 := by
  have hf : ContinuousAt (fun s : ℝ => (K * s ^ 2) * Real.exp (max 1 (K * s ^ 2))) 0 := by
    fun_prop
  have iJ := hf.eventually_lt continuousAt_const (by norm_num :
    (K * (0 : ℝ) ^ 2) * Real.exp (max 1 (K * (0 : ℝ) ^ 2)) < 3)
  obtain ⟨δ, hδ, cQ⟩ := Metric.eventually_nhds_iff.mp iJ
  refine ⟨min (R / 4) (δ / 4), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have hh := min_le_left (R / 4) (δ / 4)
    linarith
  · intro s hs
    apply (cQ (y := s) ?_).le
    rw [Real.dist_eq, sub_zero]
    have hh := min_le_right (R / 4) (δ / 4)
    linarith
theorem sYE
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (v : Qa ℝ (Fin n))
    (hbound : ∀ w, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
      g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2) :
    ∀ w, (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 e v w w ∧
      g.c7 e v w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2 := by
  intro w
  have hpos : 0 ≤ g.c7 e v w w := by
    change 0 ≤ g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)
      (mfderiv (𝓡 n) (𝓡 n) e v w)
    by_cases hz : mfderiv (𝓡 n) (𝓡 n) e v w = 0
    · rw [hz]
      simp
    · exact (g.pos _ _ hz).le
  have hs : (g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)) ^ 2 =
      g.c7 e v w w := Real.sq_sqrt hpos
  have hh := hbound w
  have hn := norm_nonneg w
  have ht : 0 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq_nonneg (g.cV (e v)
    (mfderiv (𝓡 n) (𝓡 n) e v w) - ‖w‖ / 2),
    sq_nonneg (g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) + ‖w‖ / 2)]
theorem sYF
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (v : Qa ℝ (Fin n))
    (hbound : ∀ w, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)) :
    (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  let L := mfderiv (𝓡 n) (𝓡 n) e v
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have hh := hbound w
    change ‖w‖ / 2 ≤ g.cV (e v) (L w) at hh
    rw [hw] at hh
    simp only [cV, map_zero, Real.sqrt_zero] at hh
    exact norm_eq_zero.mp (by linarith [norm_nonneg w])
  let : FiniteDimensional ℝ (Qd (𝓡 n) v) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qd (𝓡 n) (e v)) := by
    unfold TangentSpace
    infer_instance
  have hdim : Module.finrank ℝ (Qd (𝓡 n) v) =
      Module.finrank ℝ (Qd (𝓡 n) (e v)) := by
    unfold TangentSpace
    rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let A := LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩
  exact ⟨A.toContinuousLinearEquiv, rfl⟩
theorem sYG
    (g : RiemannianMetric n M) {p : M}
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hdist : g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) :
    e (t • v) ∈ g.ball p R := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hR : 0 < R := (norm_nonneg v).trans_lt hvR
  change g.edist p (e (t • v)) < ENNReal.ofReal R
  apply hdist.trans_lt
  have ht1 : ENNReal.ofReal t ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.2
  calc
    ENNReal.ofReal ‖v‖ * ENNReal.ofReal t ≤ ENNReal.ofReal ‖v‖ * 1 :=
      mul_le_mul_right ht1 _
    _ = ENNReal.ofReal ‖v‖ := mul_one _
    _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hvR
theorem goi
    (g : RiemannianMetric n M) (D : aO g) {p : M}
    {e : Qa ℝ (Fin n) → M} {R K ρ : ℝ}
    (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (K * s ^ 2) * Real.exp (max 1 (K * s ^ 2)) ≤ 3)
    (he : Qc (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (hK : ∀ x ∈ g.ball p R, D.iQ x ≤ K) :
    ∀ v ∈ Metric.closedBall 0 (2 * ρ),
      (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible ∧
      ∀ w, (‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
        g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2) ∧
        ((1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 e v w w ∧
          g.c7 e v w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2) := by
  intro v hv
  have hvn : ‖v‖ ≤ 2 * ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have hvR : v ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hvn.trans_lt hρR
  have hd : ∀ w, ‖w‖ / 2 ≤ g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ∧
      g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) ≤ 3 * ‖w‖ / 2 := by
    apply g.sYD D he hnorm (fun u hu => (ow u hu).1) hvR
    · intro t ht
      exact hK _ (g.sYG hvR ht ((ow v hvR).2 t ht).2)
    · exact fun t ht => ((ow v hvR).2 t ht).1
    · exact cQ ‖v‖ (by simpa only [abs_of_nonneg (norm_nonneg v)] using hvn)
  exact ⟨g.sYF v (fun w => (hd w).1),
    fun w => ⟨hd w, g.sYE v hd w⟩⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.abq
open ah8 aOe
private theorem sY9
    {E : Type*} [Qj E] [Qm ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q : ℝ × ℝ → E} {t K : ℝ}
    (hq : Qi ℝ ∞ q (t, 0))
    (hB : DifferentiableAt ℝ B (q (t, 0)))
    (hinv : (B (q (t, 0))).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 (q (t, 0)), ∀ u v, B y u v = B y v u)
    (ow : Qf (fun r => deriv (fun z => q (z, 0)) r)
      (-ajp B (q (t, 0))
        (deriv (fun z => q (z, 0)) t) (deriv (fun z => q (z, 0)) t)) t)
    (zQ : Qf
      (fun s => B (q (t, s)) (deriv (fun r => q (r, s)) t)
        (deriv (fun r => q (r, s)) t)) (2 * K) 0) :
    Qf
      (fun r => B (q (r, 0)) (deriv (fun z => q (z, 0)) r)
        (fderiv ℝ (fun s => q (r, s)) 0 1)) K t := by
  let : Qj (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qm ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let Z : ℝ → E := fun s => fderiv ℝ q (t, s) (1, 0)
  let J : ℝ → E := fun r => fderiv ℝ (fun s => q (r, s)) 0 1
  have hn : ∀ᶠ p in 𝓝 (t, (0 : ℝ)), DifferentiableAt ℝ q p :=
    ((hq.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by decide)).mono
      fun p hp => hp.differentiableAt one_ne_zero
  have b9l : Z =ᶠ[𝓝 0] (fun s => deriv (fun r => q (r, s)) t) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hn] with s hs
    exact ((hs.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))).deriv).symm
  have fba : Qi ℝ ∞ Z 0 :=
    ((hq.fderiv_right (by simp)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hZ : Qf (fun s => deriv (fun r => q (r, s)) t) (deriv Z 0) 0 :=
    (fba.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq b9l.symm
  have u7 : Qf (fun s => q (t, s)) (J t) 0 := by
    simpa only [J, fderiv_eq_smul_deriv, one_smul, Function.comp_def] using
      ((hq.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasDerivAt
  have htime := ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))))
  have hJ : Qf J (deriv Z 0) t := by
    have hh := Poincare.Analysis.jju hq
      (show ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => q (r, s)) (Z s) t from ?_)
      (1 : ℝ)
    · simpa only [J, fderiv_eq_smul_deriv, one_smul] using hh
    · filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hn] with s hs
      exact hs.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have d7 (u v d : E) :
      fderiv ℝ B (q (t, 0)) d u v =
        B (q (t, 0)) (ajp B (q (t, 0)) d u) v +
          B (q (t, 0)) u (ajp B (q (t, 0)) d v) :=
    djO hB hinv hsymm u v d
  have hBp : Qf (fun s => B (q (t, s)))
      (fderiv ℝ B (q (t, 0)) (J t)) 0 := hB.hasFDerivAt.comp_hasDerivAt 0 u7
  have hE := ((hBp.clm_apply hZ).clm_apply hZ).unique zQ
  simp only [add_apply] at hE
  rw [d7, hsymm.self_of_nhds _ (deriv (fun r => q (r, 0)) t),
    hsymm.self_of_nhds (deriv Z 0) _] at hE
  have nY3 := cqW hB hsymm (J t)
    (deriv (fun r => q (r, 0)) t)
  simp only [cem] at nY3
  rw [nY3] at hE
  have aI4 : Qf (fun r => q (r, 0))
      (deriv (fun r => q (r, 0)) t) t := htime.differentiableAt.hasDerivAt
  have hh := (((hB.hasFDerivAt.comp_hasDerivAt t aI4).clm_apply ow).clm_apply hJ)
  apply hh.congr_deriv
  simp only [add_apply, map_neg, neg_apply, Function.comp_def]
  rw [d7]
  linarith
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem nY4 {q : ℝ → M} {a : M} {t : ℝ}
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) =
        deriv ((extChartAt (𝓡 n) a) ∘ q) t := by
  have hd := mfderiv_comp t
    (mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha))
    (hq.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hd1 := (congrArg (fun L => L 1) hd).symm
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) =
    fderiv ℝ ((extChartAt (𝓡 n) a) ∘ q) t 1 at hd1
  simpa only [fderiv_eq_smul_deriv, one_smul] using hd1
theorem sZa
    (g : RiemannianMetric n M) {u : ℝ × ℝ → M} {A : Set (ℝ × ℝ)}
    (hA : IsOpen A) (hu : Qc 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ u A)
    (ow : g.og (fun r => u (r, 0)) {r | (r, (0 : ℝ)) ∈ A})
    {t K : ℝ} (ht : (t, (0 : ℝ)) ∈ A)
    (zQ : Qf
      (fun s => g.inner (u (t, s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r => u (r, s)) t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r => u (r, s)) t 1)) (2 * K) 0) :
    Qf
      (fun r => g.inner (u (r, 0))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => u (z, 0)) r 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (r, s)) 0 1)) K t := by
  let : Qj (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let a := u (t, 0)
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let q := c ∘ u
  have hut := hu.contMDiffAt (hA.mem_nhds ht)
  have iJ : A ∩ u ⁻¹' c.source ∈ 𝓝 (t, (0 : ℝ)) :=
    inter_mem (hA.mem_nhds ht) (hut.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a)))
  obtain ⟨I, S, hI, htI, hS, h0S, hsub⟩ := mem_nhds_prod_iff'.mp iJ
  have hmem {r s : ℝ} (hr : r ∈ I) (hs : s ∈ S) : u (r, s) ∈ c.source :=
    (hsub ⟨hr, hs⟩).2
  have hus {r s : ℝ} (hr : r ∈ I) (hs : s ∈ S) :
      Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ u (r, s) :=
    hu.contMDiffAt (hA.mem_nhds (hsub ⟨hr, hs⟩).1)
  have hq : Qi ℝ ∞ q (t, 0) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (contMDiffAt_extChartAt' (by
      simpa only [c, extChartAt_source] using hmem htI h0S)).comp _ hut
  have htime {r s : ℝ} (hr : r ∈ I) (hs : s ∈ S) :
      mfderiv (𝓡 n) (𝓡 n) c (u (r, s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => u (z, s)) r 1) =
      deriv (fun z => q (z, s)) r := by
    exact nY4 ((hus hr hs).comp r
      (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const))) (hmem hr hs)
  have u7 {r s : ℝ} (hr : r ∈ I) (hs : s ∈ S) :
      mfderiv (𝓡 n) (𝓡 n) c (u (r, s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => u (r, z)) s 1) =
      deriv (fun z => q (r, z)) s := by
    exact nY4 ((hus hr hs).comp s
      (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id))) (hmem hr hs)
  have hpair {r : ℝ} (hr : r ∈ I) :
      g.inner (u (r, 0))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => u (z, 0)) r 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (r, s)) 0 1) =
      B (q (r, 0)) (deriv (fun z => q (z, 0)) r)
        (fderiv ℝ (fun s => q (r, s)) 0 1) := by
    have hh := fa5 g
      (q := fun z => u (z, 0))
      (fun z => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun z => u (z, 0)) z 1)
      (fun z => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (z, s)) 0 1) (hmem hr h0S)
    dsimp only [af5] at hh
    rw [htime hr h0S, u7 hr h0S] at hh
    simpa only [B, q, c, Function.comp_def, fderiv_eq_smul_deriv, one_smul] using hh.symm
  have hE : Qf
      (fun s => B (q (t, s)) (deriv (fun r => q (r, s)) t)
        (deriv (fun r => q (r, s)) t)) (2 * K) 0 := by
    apply zQ.congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds h0S] with s hs
    have hh := fa5 g (q := fun s => u (t, s))
      (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r => u (r, s)) t 1)
      (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r => u (r, s)) t 1) (hmem htI hs)
    dsimp only [af5] at hh
    rw [htime htI hs] at hh
    exact hh
  have sZb : g.og (fun r => u (r, 0)) I :=
    fun r hr => ow r (hsub ⟨hr, h0S⟩).1
  have sZc := (sZb.c73 hI a
    (fun r hr => hmem hr h0S) t htI).2
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds (c.map_source (hmem htI h0S)))
  have hh := sY9 (B := B) (q := q) hq (hB.differentiableAt (by simp))
    (g.aDh a (c.map_source (hmem htI h0S)))
    (Eventually.of_forall (fun _ v w => g.symm _ _ _)) sZc hE
  apply hh.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds htI] with r hr
  exact hpair hr
theorem eon
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qc (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) t 1) = ‖v‖)
    (v : Qa ℝ (Fin n)) (hv : v ∈ Metric.ball 0 R)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v v w = inner ℝ v w := by
  let u : ℝ × ℝ → M := fun z => e (z.1 • (v + z.2 • w))
  let A : Set (ℝ × ℝ) := {z | z.1 • (v + z.2 • w) ∈ Metric.ball 0 R}
  let F : ℝ → ℝ := fun t => g.inner (u (t, 0))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r => u (r, 0)) t 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (t, s)) 0 1)
  have hA : IsOpen A := Metric.isOpen_ball.preimage (by fun_prop)
  have hu : Qc 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ u A := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun _ hz => hz
  have cqJ : g.og (fun r => u (r, 0)) {r | (r, (0 : ℝ)) ∈ A} := by
    simpa only [u, A, mem_ofPred_eq, zero_smul, add_zero] using ow v hv
  have htime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ A := by
    simp only [A, zero_smul, add_zero, mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, Qf F (inner ℝ v w) t := by
    intro t ht
    apply sZa g hA hu cqJ (htime ht)
    have w8 : Qf (fun s : ℝ => v + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hnorm : Qf (fun s : ℝ => inner ℝ (v + s • w) (v + s • w))
        (2 * inner ℝ v w) 0 := by
      convert! w8.inner ℝ w8 using 1
      simp only [zero_smul, add_zero, real_inner_comm w v]
      ring
    apply hnorm.congr_of_eventuallyEq
    have iJ : ∀ᶠ s : ℝ in 𝓝 0, v + s • w ∈ Metric.ball 0 R :=
      w8.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by simpa using hv))
    filter_upwards [iJ] with s hs
    have hsq := congrArg (fun z : ℝ => z ^ 2) (oM _ hs t ht)
    rw [RiemannianMetric.cV, Real.sq_sqrt] at hsq
    · simpa only [u, real_inner_self_eq_norm_sq] using hsq
    · by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
          (fun r : ℝ => e (r • (v + s • w))) t 1 = 0
      · simp only [hz, map_zero, le_refl]
      · exact (g.pos _ _ hz).le
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      Qf (fun r => F r - r * inner ℝ v w) 0 t := by
    intro t ht
    convert! (hF t ht).sub ((hasDerivAt_id t).mul_const (inner ℝ v w)) using 1
    simp
  have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ : ℝ => (0 : ℝ))
    (fun t ht => (hdiff t ht).hasDerivWithinAt)
    (fun _ _ => le_refl ‖(0 : ℝ)‖) (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hzero : F 0 = 0 := by
    dsimp only [F, u]
    rw [RiemannianMetric.dMn]
    exact map_zero _
  have ao4 : F 1 = inner ℝ v w := by
    simpa only [norm_zero, zero_mul, one_mul, hzero, sub_zero,
      norm_le_zero_iff, sub_eq_zero] using hconst
  have hev := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have abx : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 1 =
      mfderiv (𝓡 n) (𝓡 n) e v v := by
    have w8 : Qf (fun r : ℝ => r • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hd := mfderiv_comp 1 (by simpa using hev) w8.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun L => L 1) hd
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 1 =
      mfderiv (𝓡 n) (𝓡 n) e ((1 : ℝ) • v)
        (fderiv ℝ (fun r : ℝ => r • v) 1 1) at hd1
    rw [fderiv_eq_smul_deriv, one_smul, w8.deriv] at hd1
    erw [one_smul] at hd1
    exact hd1
  change g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
    (mfderiv (𝓡 n) (𝓡 n) e v w) = _
  change g.inner (e ((1 : ℝ) • (v + (0 : ℝ) • w)))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • (v + (0 : ℝ) • w))) 1 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e ((1 : ℝ) • (v + s • w))) 0 1) = _ at ao4
  erw [zero_smul, add_zero] at ao4
  erw [abx, RiemannianMetric.d2X v w hev] at ao4
  erw [one_smul] at ao4
  exact ao4
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
variable {E : Type*} [Qj E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem kOy
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Ql ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hT : Ql ℝ ∞ T)
    (hTv : ∀ x v, T x v = field Γ v x) (x : E) (t : ℝ) :
    fderiv ℝ T (t • x) x = -(Γ (t • x) x).comp (T (t • x)) := by
  ext v
  have heq : (fun y => T y v) = field Γ v := funext fun y => hTv y v
  have hd := ((hT.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const v (t • x))).fderiv
  have hv := congrArg (fun L => L x) hd
  rw [heq] at hv
  have hp := fFc hΓ v x t
  change fderiv ℝ (field Γ v) (t • x) x + Γ (t • x) x (field Γ v (t • x)) = 0 at hp
  simpa only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_apply, zero_add, hTv] using
    hv.symm.trans (eq_neg_of_add_eq_zero_left hp)
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem nY6 (x v : E) (t s : ℝ) :
    fderiv ℝ (fun z : E × ℝ => z.2 • z.1) (x, t) (v, s) = t • v + s • x := by
  rw [fderiv_fun_smul differentiableAt_snd differentiableAt_fst]
  rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
  rfl
theorem nYQ
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Ql ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hT : Ql ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x) (x v w : E) :
    (T x).inverse (awb Γ (field Γ v) x w) =
      ∫ t : ℝ in 0..1, (T (t • x)).inverse
        (aWd Γ (t • x) x (t • w) (field Γ v (t • x))) := by
  let q : E × ℝ → E := fun z => z.2 • z.1
  let V : E × ℝ → E := fun z => field Γ v (q z)
  let S : E × ℝ → E →L[ℝ] E := fun z => T (q z)
  let H : E × ℝ → E := fun z => (S z).inverse (aco Γ q V (w, 0) z)
  have hq : ContDiff ℝ ∞ q := by dsimp [q]; fun_prop
  have hV : Ql ℝ ∞ V := (dNl hΓ v).comp hq
  have hS : Ql ℝ ∞ S := hT.comp hq
  have hInv : Ql ℝ ∞ (fun z => (S z).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hTi (q z)).contDiffAt_map_inverse.comp z hS.contDiffAt
  have hW : Ql ℝ ∞ (aco Γ q V (w, 0)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact dxL hΓ.contDiffAt hq.contDiffAt hV.contDiffAt (w, 0)
  have hH : Ql ℝ ∞ H := hInv.clm_apply hW
  have hpar (t : ℝ) : fderiv ℝ S (x, t) (0, 1) =
      -(Γ (q (x, t)) (fderiv ℝ q (x, t) (0, 1))).comp (S (x, t)) := by
    rw [show S = T ∘ q from rfl,
      fderiv_comp (x, t) ((hT.differentiable (by simp)).differentiableAt)
        ((hq.differentiable (by simp)).differentiableAt)]
    simp only [ContinuousLinearMap.comp_apply, q, nY6,
      smul_zero, one_smul, zero_add]
    exact kOy hΓ hT hTv x t
  let F : ℝ → E := fun t => (T (t • x)).inverse
    (aWd Γ (t • x) x (t • w) (field Γ v (t • x)))
  have hd (t : ℝ) : Qf (fun s => H (x, s)) (F t) t := by
    have hv := sZk hq.contDiffAt hV.contDiffAt
      hΓ.contDiffAt ((hS.differentiable (by simp)).differentiableAt)
      (hTi (q (x, t))) (0, 1) (w, 0) (hpar t)
      (Filter.Eventually.of_forall fun z => sYS hΓ v z.1 z.2)
    have h := (hH.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    apply h.congr_deriv
    simpa only [H, S, q, V, id_eq, nY6, smul_zero,
      one_smul, zero_add, zero_smul, add_zero, F] using hv
  have hF : Continuous F := by
    have aak : Ql ℝ ∞ (fun t : ℝ => H (x, t)) :=
      hH.comp (contDiff_const.prodMk contDiff_id)
    have heq : F = deriv (fun t : ℝ => H (x, t)) := funext fun t => (hd t).deriv.symm
    rw [heq]
    rw [show deriv (fun t : ℝ => H (x, t)) =
      (fun t => fderiv ℝ (fun s : ℝ => H (x, s)) t 1) from rfl]
    exact (aak.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hF.intervalIntegrable (a := 0) (b := 1))
  have ao4 (t : ℝ) : H (x, t) =
      (T (t • x)).inverse (t • awb Γ (field Γ v) (t • x) w) := by
    change (T (t • x)).inverse
      (aco Γ (fun z : E × ℝ => z.2 • z.1)
        (fun z => field Γ v (z.2 • z.1)) (w, 0) (x, t)) = _
    rw [sYT hΓ]
  simpa only [ao4, one_smul, zero_smul, map_zero, sub_zero, F] using hint.symm
theorem sZn
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Ql ℝ ∞ Γ) :
    ∃ T : E → E →L[ℝ] E, Ql ℝ ∞ T ∧
      T 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ x v, T x v = field Γ v x) ∧
      (∀ x, (T x).IsInvertible) ∧
      ∀ x v w, (T x).inverse (awb Γ (field Γ v) x w) =
        ∫ t : ℝ in 0..1, (T (t • x)).inverse
          (aWd Γ (t • x) x (t • w) (field Γ v (t • x))) := by
  obtain ⟨T, hT, hT0, hTv, hTi, _⟩ := jjJ hΓ
  exact ⟨T, hT, hT0, hTv, hTi, nYQ hΓ hT hTi hTv⟩
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def bu7 (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) : ℝ :=
  D.aaC D.wX m x
    (fun i => field (aaZ g.jd) (v i) x)
private theorem fa3 (g : RiemannianMetric n (Qa ℝ (Fin n))) :
    Ql ℝ ∞ (aaZ g.jd) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact aOg (g.afL x)
    (g.akx x)
theorem hg9 (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n)) :
    Ql ℝ ∞ (bu7 D m v) := by
  let hC := D.bdw
    D.cYF m
  have hS : Ql ℝ ∞ (aO.c75 hC
      (0 : Qa ℝ (Fin n))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using
      aO.dx8 hC
        (0 : EuclideanSpace ℝ (Fin n)) (z := x) (by simp)
  have hV : Ql ℝ ∞ (fun x => fun i =>
      field (aaZ g.jd) (v i) x) :=
    contDiff_pi.mpr (fun i => dNl (fa3 g) (v i))
  have he := (aei.eJm
    (E := Qa ℝ (Fin n)) (k := 4 + m)).analyticOnNhd_uncurry_of_multilinear
    (s := Set.univ) |>.contDiff (n := ∞)
  change ContDiff ℝ ∞ (fun x => D.aaC
    D.wX m x
      (fun i => field (aaZ g.jd) (v i) x))
  simpa only [Function.comp_def, aei.fE9,
    aO.cYG,
    aO.dNm] using
    he.comp (hS.prodMk hV)
theorem gof (D : aO g) (x v w : Qa ℝ (Fin n)) :
    g.inner x
        (field (aaZ g.jd) v x)
        (field (aaZ g.jd) w x) =
      g.inner 0 v w := by
  have d7 : g.c7 id = g.jd := by
    funext y
    ext a b
    simp [RiemannianMetric.c7, RiemannianMetric.jd]
    rfl
  have lV (z u a b : Qa ℝ (Fin n)) :
      fderiv ℝ (fun y => g.jd y a b) z u =
        g.jd z (aaZ g.jd z u a) b +
        g.jd z a (aaZ g.jd z u b) := by
    have h := D.nYK (0 : Qa ℝ (Fin n))
      (z := z) (by simp) u a b
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, d7,
      D.gog] using h
  exact nYL (fa3 g) isOpen_univ
    (fun y _ => ((g.afL y).differentiableAt
      (by simp)).differentiableWithinAt)
    (fun z _ => lV z) x (fun _ _ => mem_univ _) v w
theorem jjF (D : aO g)
    (x v : Qa ℝ (Fin n)) :
    g.cV x (field (aaZ g.jd) v x) =
      g.cV 0 v := by
  unfold RiemannianMetric.cV
  rw [gof D]
theorem sYz (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x d : Qa ℝ (Fin n)) :
    fderiv ℝ (bu7 D m v) x d =
      D.aaC D.wX (m + 1) x
        (Fin.cons d (fun i => field (aaZ g.jd) (v i) x)) +
      ∑ i, D.aaC D.wX m x
        (Function.update
          (fun j => field (aaZ g.jd) (v j) x) i
          (awb (aaZ g.jd)
            (field (aaZ g.jd) (v i)) x d)) := by
  have h := D.nYM m
    (q := id) (p := x)
    (V := fun i y => field (aaZ g.jd) (v i) y)
    differentiableAt_id
    (fun i => ((dNl (fa3 g) (v i)).differentiable
      (by simp)).differentiableAt) d
  change fderiv ℝ (fun z =>
      D.aaC D.wX m z
        (fun i => field (aaZ g.jd) (v i) z)) x d = _
  convert h using 1 <;>
    simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply,
      aO.c76, aco, awb]
  congr 1
theorem sYA (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) :
    |bu7 D m v x| ≤
      D.aah m x *
        ∏ i, g.cV x
          (field (aaZ g.jd) (v i) x) := by
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 x
  exact bSa g _ x A hA _
theorem nYN
    (D : aO g) (m : ℕ) {C : ℝ}
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) (hC : D.aah m x ≤ C) :
    |bu7 D m v x| ≤ C * ∏ i, g.cV 0 (v i) := by
  have h := sYA D m v x
  simp_rw [jjF D] at h
  exact h.trans (mul_le_mul_of_nonneg_right hC
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
lemma s0i (g : RiemannianMetric n M)
    {h : RiemannianMetric n (Qa ℝ (Fin n))}
    {e : Qa ℝ (Fin n) → M}
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (he : Qk (𝓡 n) (𝓡 n) e (f x))
    (hf : Qk (𝓡 n) (𝓡 n) f x)
    (d7 : h.jd (f x) = g.c7 e (f x)) :
    h.c7 f x = g.c7 (e ∘ f) x := by
  ext u v
  change h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
    (mfderiv (𝓡 n) (𝓡 n) f x v) =
    g.inner (e (f x)) (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) x u)
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) x v)
  rw [mfderiv_comp x he hf]
  exact congrArg (fun B => B (mfderiv (𝓡 n) (𝓡 n) f x u)
    (mfderiv (𝓡 n) (𝓡 n) f x v)) d7
def ceD.comp
    {h : RiemannianMetric n (Qa ℝ (Fin n))}
    {r C H : ℝ} (F : ceD h 0 r C H)
    (hr : 0 < r) (hC : 0 < C) (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {p : M}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (he : Qc (𝓡 n) (𝓡 n) ∞ e U) (he0 : e 0 = p)
    (d7 : ∀ y ∈ U, h.jd y = g.c7 e y)
    (hmap : MapsTo F.e (Metric.ball 0 (2 * r)) U) :
    ceD g p r C H := by
  have hsmooth := he.comp F.he hmap
  have hzero : (e ∘ F.e) 0 = p := by simp [F.he0, he0]
  have bEK (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (2 * r)) :
      F.h.jd x = g.c7 (e ∘ F.e) x := by
    rw [F.bEK x hx]
    exact g.s0i
      ((he.contMDiffAt (hU.mem_nhds (hmap hx))).mdifferentiableAt (by simp))
      ((F.he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp))
      (d7 _ (hmap hx))
  exact {
    e := e ∘ F.e
    h := F.h
    D' := F.D'
    he := hsmooth
    he0 := hzero
    hlocal := fun x hx => g.jjY (by
      intro v hv
      rw [← bEK x hx]
      exact F.h.pos x v hv)
    bEK := bEK
    aBS := F.aBS
    hderiv := F.hderiv
    aru := F.aru
    c7H := F.c7H
    hdist := fun x hx => g.nZU (by linarith)
      hsmooth hzero hC.le (fun y hy v => by
        rw [← bEK y hy]
        exact (F.aBS y hy v).2) hx }
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
theorem s0a
    (afr : ∀ x w, g.jd x x w = inner ℝ x w)
    (x : Qa ℝ (Fin n)) :
    g.edist 0 x = ENNReal.ofReal ‖x‖ := by
  let E := Qa ℝ (Fin n)
  let e : Qo E E := OpenPartialHomeomorph.refl E
  have he : Qc (𝓡 n) (𝓡 n) ∞ e e.source := by
    simpa [e] using (contMDiff_id (I := 𝓡 n) (n := ∞)).contMDiffOn
  have he' : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    simpa [e] using (contMDiff_id (I := 𝓡 n) (n := ∞)).contMDiffOn
  have hg : ∀ v ∈ e.source, ∀ w : E,
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner 0 v w := by
    intro v hv w
    simpa [e, jd, OpenPartialHomeomorph.refl_apply] using!
      (afr v w).trans (g.kOR afr v w).symm
  have hn : g.cV 0 x = ‖x‖ := by
    change Real.sqrt (g.jd 0 x x) = ‖x‖
    rw [g.kOR afr, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg x)]
  apply le_antisymm
  · simpa [e, hn, OpenPartialHomeomorph.refl_apply] using!
      g.kOU 0 e rfl he hg x (by intro t ht; trivial)
  · have hεbound (ε : ℝ) (hε : 0 < ε) :
        EDist.edist (Real.sqrt ε) (Real.sqrt (g.inner 0 x x + ε)) ≤ g.edist 0 x := by
      let f : E → ℝ := fun y => Real.sqrt (g.inner 0 y y + ε)
      have hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 1 f :=
        (contMDiff_iff_contDiff.mpr
          (g.kOV 0 hε)).of_le (by simp)
      have hbound : ∀ y v, |mvfderiv (𝓡 n) f y v| ≤
          (1 : ℝ≥0) * g.cV y v := by
        intro y v
        simpa [f, e, OpenPartialHomeomorph.refl_apply] using!
          g.kOW 0 e he he' hg hε
            (show y ∈ e.target from Set.mem_univ _) v
      simpa [f] using g.dxK hf
        (by norm_num : (0 : ℝ≥0) < 1) hbound 0 x
    have ht : Tendsto (fun ε : ℝ => EDist.edist (Real.sqrt ε)
        (Real.sqrt (g.inner 0 x x + ε))) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (g.cV 0 x))) := by
      have hc : Continuous (fun ε : ℝ => EDist.edist (Real.sqrt ε)
          (Real.sqrt (g.inner 0 x x + ε))) :=
        Real.continuous_sqrt.edist
          (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
      simpa [edist_dist, Real.dist_eq, cV, abs_of_nonneg, Real.sqrt_nonneg]
        using hc.continuousAt.tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
    rw [← hn]
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε using hεbound ε hε
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped ContDiff NNReal Topology
namespace PoincareMT.atf
variable {n : ℕ}
theorem s4f
    {E F : Type*} [Qj E] [Qm ℝ E]
    [Qj F] [Qm ℝ F] {f : E → F}
    (hf : Differentiable ℝ f) {M L : ℝ≥0}
    (hM : ∀ x, ‖f x‖ ≤ M) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) :
    HolderWith (max (2 * M) L) (1 / 2) f := by
  have hlip : LipschitzWith L f := lipschitzWith_of_nnnorm_fderiv_le hf (fun x => by
    exact_mod_cast hL x)
  exact (Poincare.acI.Interior.n1C hM).of_le_of_le
    hlip.holderWith (by positivity) (by norm_num)
theorem s4y {u : Qa ℝ (Fin n) → ℝ}
    {H α : ℝ≥0} (hu : HolderWith H α (fderiv ℝ u)) :
    HolderWith H α (_root_.gradient u) := by
  have h := (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm.lipschitz.holderWith.comp hu
  have hC : (1 * H ^ ((1 : ℝ≥0) : ℝ)) = H := by simp
  have hα : (1 * α : ℝ≥0) = α := by simp
  rw [hC, hα] at h
  have oR : _root_.gradient u =
      (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm ∘ fderiv ℝ u := by
    funext x
    rfl
  simpa only [oR] using h
def dkK
    (E : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (u : Qa ℝ (Fin n) → ℝ) (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
  (E x (_root_.gradient u x)) i
theorem s4n
    {E : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {u : Qa ℝ (Fin n) → ℝ} (hE : Ql ℝ ∞ E)
    (hu : Ql ℝ ∞ u) (i : Fin n) :
    Ql ℝ ∞ (dkK E u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (hE.clm_apply (jkw hu))
theorem s4o
    (E : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {u : Qa ℝ (Fin n) → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (dkK E u i) := by
  apply (hu.fderiv ℝ).mono
  intro x hx
  by_contra hd
  have hd' : fderiv ℝ u x = 0 := Function.notMem_support.mp hd
  exact hx (by simp [dkK, gradient, hd'])
theorem s4p
    {E : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {u : Qa ℝ (Fin n) → ℝ} {ε L H M : ℝ≥0}
    (hE : HolderWith L (1 / 2) E) (hu : HolderWith H (1 / 2) (fderiv ℝ u))
    (b4C : ∀ x, ‖E x‖ ≤ ε) (cOh : ∀ x, ‖fderiv ℝ u x‖ ≤ M) (i : Fin n) :
    HolderWith (ε * H + L * M) (1 / 2) (dkK E u i) := by
  have oR := s4y hu
  have aqc := Poincare.acI.Interior.s4z hE oR b4C
    (fun x => (kPJ u x).trans_le (cOh x))
  have r8 : LipschitzWith 1 (fun v : Qa ℝ (Fin n) => v i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, PiLp.sub_apply, NNReal.coe_one, one_mul] using
      PiLp.norm_apply_le (x - y) i
  have hcomp := r8.holderWith.comp aqc
  have hC : (1 * (ε * H + L * M) ^ ((1 : ℝ≥0) : ℝ)) = ε * H + L * M := by simp
  have hα : (1 * (1 / 2 : ℝ≥0)) = 1 / 2 := by simp
  rw [hC, hα] at hcomp
  have aqc : dkK E u i =
      (fun v : Qa ℝ (Fin n) => v i) ∘
        (fun x => E x (_root_.gradient u x)) := by
    funext x
    rfl
  simpa only [aqc] using hcomp
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal BigOperators
namespace PoincareMT.atf
theorem s1X {n : ℕ} (hn : 2 ≤ n)
    {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 r, ∀ v : EuclideanSpace ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 r, D.iQ x ≤ K) →
        ∀ z : EuclideanSpace ℝ (Fin n), Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r →
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
          (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          ContDiff ℝ ∞ f → ContDiff ℝ ∞ X →
          (∀ x ∈ Metric.ball 0 r, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) →
          ∀ B s : ℝ, 0 < s → r ^ 2 * (n : ℝ) * K * B ≤ s →
            (∀ x ∈ Metric.ball 0 r, g.cV x (X x) ≤ B) →
            (∀ x ∈ Metric.ball 0 r,
              (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
                (D.connection X x (g.orthonormalBasis x i))) ≤ (s / r) ^ 2) →
            let V := fun x => (show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x
            g.inner z (V z) (V z) + s ^ 2 ≤
              C * r ^ (-(n : ℝ)) *
                ((∫ x in Metric.closedBall z (r / 2), g.inner x (V x) (V x)) +
                  volume.real (Metric.closedBall z (r / 2)) * s ^ 2) := by
  let Λ := (n : ℝ) * K + 2
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  obtain ⟨M, hM, aJx⟩ := kMt hn ha hb
    (by norm_num : (0 : ℝ) ≤ 22) hΛ
  refine ⟨M ^ 2, by nlinarith, fun r hr hr1 g D hell kq z hball f X hf hX ai3
    B s hs jg hXB hXE => ?_⟩
  let V := fun x => (show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x
  let Q := fun x => g.inner x (V x) (V x)
  let w := fun x => Real.sqrt (Q x + s ^ 2)
  have hfs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have hV : ContDiff ℝ ∞ V :=
    (contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)).sub hX
  have hVs := contMDiff_vectorSpace_iff_contDiff.mpr hV
  have hQ : Continuous Q := (aO.hj4 hVs).continuous
  have hQ0 (x) : 0 ≤ Q x := by
    by_cases hx : V x = 0
    · simp [Q, hx]
    · exact (g.pos x _ hx).le
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hw : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp
    (aO.gmh hVs hs2)
  have ar3 (x) : 0 < w x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hQ0 x) hs2)
  have hw2 (x) : w x ^ 2 = Q x + s ^ 2 := Real.sq_sqrt (add_nonneg (hQ0 x) hs2.le)
  have al5 : (n : ℝ) * K + (r ^ 2)⁻¹ + (r ^ 2)⁻¹ ≤ Λ / r ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have n0r : r ^ 2 ≤ 1 := by nlinarith
    apply (le_div_iff₀ hr2).mpr
    dsimp only [Λ]
    rw [add_mul, add_mul, inv_mul_cancel₀ hr2.ne']
    have hnK : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg n) hK
    nlinarith
  have zQ (p : ℝ) (hp : 1 ≤ p) (η : EuclideanSpace ℝ (Fin n) → ℝ)
      (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ Metric.ball 0 r) :
      (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
        (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
        22 * p ^ 2 * ((Λ / r ^ 2) * (∫ x, η x ^ 2 * (w x ^ p) ^ 2 ∂g.e6) +
          ∫ x, (w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)
            ∂g.e6) := by
    have m5 (x) (hx : x ∈ tsupport η) :
        -((n : ℝ) * K + (r ^ 2)⁻¹) * (Q x + s ^ 2) ≤
          D.e4 x (D.gradient f x) (V x) := by
      have h := D.s1Y x (D.gradient f x) (X x) hr hs
        (kq x (hηs hx)) (hXB x (hηs hx)) jg
      change -(((n : ℝ) * K + (r ^ 2)⁻¹) * w x ^ 2) ≤ _ at h
      simpa only [hw2, neg_mul] using h
    have hconn (x) (hx : x ∈ tsupport η) :
        (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
          (D.connection X x (g.orthonormalBasis x i))) ≤ (r ^ 2)⁻¹ * (Q x + s ^ 2) := by
      have h := D.s1Z X x (V x) (hXE x (hηs hx))
      change _ ≤ (r ^ 2)⁻¹ * w x ^ 2 at h
      simpa only [hw2] using h
    have h := D.s1G hf hX hη hηc hs2 hp
      (show 0 ≤ (n : ℝ) * K + (r ^ 2)⁻¹ by positivity)
      (show 0 ≤ (r ^ 2)⁻¹ by positivity)
      (fun x hx => ai3 x (hηs hx)) m5 hconn
    refine h.trans ?_
    change 22 * p ^ 2 * (_ + (((n : ℝ) * K + (r ^ 2)⁻¹) + (r ^ 2)⁻¹) * _) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_comm]
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_right al5
      (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := aJx r hr hr1 g D hell z hball w hw ar3 zQ
  have aek := (sq_le_sq₀ (ar3 z).le
    (mul_nonneg (mul_nonneg (zero_le_one.trans hM) (Real.rpow_nonneg hr.le _))
      ENNReal.toReal_nonneg)).mpr h
  rw [hw2, mul_pow, mul_pow,
    Poincare.Analysis.Sobolev.cYk
      (g9u hw.continuous z (r / 2) 2)] at aek
  have ckh : (r ^ (-(n : ℝ) / 2)) ^ 2 = r ^ (-(n : ℝ)) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  rw [ckh] at aek
  simp_rw [hw2] at aek
  have hQi : IntegrableOn Q (Metric.closedBall z (r / 2)) :=
    hQ.continuousOn.integrableOn_compact (isCompact_closedBall z (r / 2))
  rw [integral_add hQi (integrableOn_const (isCompact_closedBall z (r / 2)).measure_lt_top.ne),
    setIntegral_const, smul_eq_mul] at aek
  exact aek
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal BigOperators
namespace PoincareMT.atf
theorem s3B {n : ℕ} (hn : 2 ≤ n)
    {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 r, ∀ v : EuclideanSpace ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 r, D.iQ x ≤ K) →
        ∀ G : ℝ, 0 ≤ G → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ f →
          (∀ x ∈ Metric.ball 0 r, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) →
          (∀ x ∈ Metric.ball 0 r, g.cV x (D.gradient f x) ≤ G) →
          ∀ z : EuclideanSpace ℝ (Fin n), Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r →
            let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
              fun y v => D.k8 f y (v 0) (v 1)
            let Q := g.aHk H H
            let σ := 1 + Real.sqrt ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * K ^ 2 * G ^ 2)
            let s := σ * r
            Q z + s ^ 2 ≤ C * r ^ (-(n : ℝ)) *
              ((∫ x in Metric.closedBall z (r / 2), Q x) +
                volume.real (Metric.closedBall z (r / 2)) * s ^ 2) := by
  let κ := 2 * (n : ℝ) ^ 2 * K
  let Λ := κ + 1
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  obtain ⟨M, hM, aJx⟩ := kMt hn ha hb
    (by norm_num : (0 : ℝ) ≤ 22) hΛ
  refine ⟨M ^ 2, by nlinarith, fun r hr hr1 g D hell kq G _hG f hf ai3 oR z hball => ?_⟩
  let H : r6 n (EuclideanSpace ℝ (Fin n)) 2 :=
    fun y v => D.k8 f y (v 0) (v 1)
  let Q := g.aHk H H
  let B₀ := (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * K ^ 2 * G ^ 2
  let σ := 1 + Real.sqrt B₀
  let s := σ * r
  let w := fun x => Real.sqrt (Q x + s ^ 2)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hs : 0 < s := mul_pos hσ hr
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have jg : B₀ ≤ (r ^ 2)⁻¹ * s ^ 2 := by
    have jkn : B₀ ≤ σ ^ 2 := by
      have yT := Real.sq_sqrt hB₀
      dsimp only [σ]
      nlinarith only [yT, Real.sqrt_nonneg B₀]
    have hcancel : (r ^ 2)⁻¹ * s ^ 2 = σ ^ 2 := by
      dsimp only [s]
      rw [mul_pow]
      field_simp [hr.ne']
    rw [hcancel]
    exact jkn
  have hfs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have hH : vX H := D.dMK hfs
  have hQ : Continuous Q := (D.eJy hH hH).continuous
  have hQ0 (x) : 0 ≤ Q x := g.hk7 H x
  have hw : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp
    (D.hk5 hH hs2)
  have ar3 (x) : 0 < w x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hQ0 x) hs2)
  have hw2 (x) : w x ^ 2 = Q x + s ^ 2 := Real.sq_sqrt (add_nonneg (hQ0 x) hs2.le)
  have al5 : κ + (r ^ 2)⁻¹ ≤ Λ / r ^ 2 := by
    have n0r : r ^ 2 ≤ 1 := by nlinarith
    apply (le_div_iff₀ hr2).mpr
    dsimp only [Λ]
    rw [add_mul, inv_mul_cancel₀ hr2.ne']
    nlinarith only [mul_le_mul_of_nonneg_left n0r hκ]
  have zQ (p : ℝ) (hp : 1 ≤ p) (η : EuclideanSpace ℝ (Fin n) → ℝ)
      (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ Metric.ball 0 r) :
      (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
        (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
        22 * p ^ 2 * ((Λ / r ^ 2) * (∫ x, η x ^ 2 * (w x ^ p) ^ 2 ∂g.e6) +
          ∫ x, (w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)
            ∂g.e6) := by
    have hA (x) (hx : x ∈ tsupport η) :
        -κ * (Q x + s ^ 2) ≤ g.aHk (D.c8g H) H x :=
      D.s3C hH x (kq x (hηs hx)) hs2.le
    have hB (x) (hx : x ∈ tsupport η) :
        g.aZr (D.b9o f) (D.b9o f) x ≤
          (r ^ 2)⁻¹ * (Q x + s ^ 2) :=
      D.s3D f x
        (show 0 ≤ (r ^ 2)⁻¹ by positivity) (kq x (hηs hx)) (oR x (hηs hx)) jg
    have h := D.s3w hf hη hηc hs2 hp hκ
      (show 0 ≤ (r ^ 2)⁻¹ by positivity) (fun x hx => ai3 x (hηs hx)) hA hB
    refine h.trans ?_
    change 22 * p ^ 2 * (_ + (κ + (r ^ 2)⁻¹) * _) ≤ _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_comm]
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_right al5
      (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := aJx r hr hr1 g D hell z hball w hw ar3 zQ
  have aek := (sq_le_sq₀ (ar3 z).le
    (mul_nonneg (mul_nonneg (zero_le_one.trans hM) (Real.rpow_nonneg hr.le _))
      ENNReal.toReal_nonneg)).mpr h
  rw [hw2, mul_pow (M * r ^ (-(n : ℝ) / 2)) _ 2,
    mul_pow M (r ^ (-(n : ℝ) / 2)) 2,
    Poincare.Analysis.Sobolev.cYk
      (g9u hw.continuous z (r / 2) 2)] at aek
  have ckh : (r ^ (-(n : ℝ) / 2)) ^ 2 = r ^ (-(n : ℝ)) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  rw [ckh] at aek
  simp_rw [hw2] at aek
  have hQi : IntegrableOn Q (Metric.closedBall z (r / 2)) :=
    hQ.continuousOn.integrableOn_compact (isCompact_closedBall z (r / 2))
  rw [integral_add hQi (integrableOn_const (isCompact_closedBall z (r / 2)).measure_lt_top.ne),
    setIntegral_const, smul_eq_mul] at aek
  exact aek
end PoincareMT.atf
end
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
namespace RiemannianMetric
private lemma s0C {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) (u v : Qd (𝓡 n) x) :
    (g.inner x u v) ^ 2 ≤ g.inner x u u * g.inner x v v := by
  let : InnerProductSpace.Core ℝ (Qd (𝓡 n) x) :=
    g.toRiemannianMetric.toCore x
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) u v
  change ‖g.inner x u v‖ * ‖g.inner x v u‖ ≤ g.inner x u u * g.inner x v v at h
  rw [g.symm x v u, ← norm_mul, Real.norm_eq_abs, abs_mul_self] at h
  simpa only [pow_two] using h
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
lemma s0D (x u : Qa ℝ (Fin n))
    (ξ : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    fderiv ℝ (fun y ↦ (g.jd y).inverse ξ) x u =
      -(g.jd x).inverse
        (fderiv ℝ g.jd x u ((g.jd x).inverse ξ)) := by
  have hinv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hG := (g.afL x).differentiableAt (by simp)
  have hI : DifferentiableAt ℝ (fun y ↦ (g.jd y).inverse ξ) x :=
    ((hinv.contDiffAt_map_inverse.comp x
      (g.afL x)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have heq : (fun y ↦ g.jd y ((g.jd y).inverse ξ)) =
      (fun _ ↦ ξ) := funext fun y ↦ (g.akx y).self_apply_inverse ξ
  have hd := congrArg (fun f : Qa ℝ (Fin n) → (Qa ℝ (Fin n) →L[ℝ] ℝ)
    ↦ fderiv ℝ f x u) heq
  rw [(hG.hasFDerivAt.clm_apply hI.hasFDerivAt).fderiv] at hd
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply] at hd
  have h := congrArg (g.jd x).inverse hd
  rw [map_add, hinv.inverse_apply_self, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h
lemma s0E (x u : Qa ℝ (Fin n)) (i j : Fin n) :
    fderiv ℝ (fun y ↦ g.aJA y i j) x u =
      -EuclideanSpace.proj j ((g.jd x).inverse
        (fderiv ℝ g.jd x u
          ((g.jd x).inverse (EuclideanSpace.proj i)))) := by
  have hinv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hI : DifferentiableAt ℝ
      (fun y ↦ (g.jd y).inverse (EuclideanSpace.proj i)) x :=
    ((hinv.contDiffAt_map_inverse.comp x
      (g.afL x)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hI.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ g.aJA y i j) x = _ at h
  rw [h, ContinuousLinearMap.comp_apply, g.s0D, map_neg]
private lemma jj0 (i : Fin n) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ = 1 := by
  have h : EuclideanSpace.proj (𝕜 := ℝ) i =
      innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    ext v
    simp only [PiLp.proj_apply, innerSL_apply_apply, EuclideanSpace.basisFun_inner]
  rw [h, innerSL_apply_norm, (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one]
lemma s0F (x u : Qa ℝ (Fin n)) (i j : Fin n) :
    |fderiv ℝ (fun y ↦ g.aJA y i j) x u| ≤
      ‖(g.jd x).inverse‖ ^ 2 *
        ‖fderiv ℝ g.jd x‖ * ‖u‖ := by
  rw [g.s0E, abs_neg, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ *
        (‖(g.jd x).inverse‖ *
          (‖fderiv ℝ g.jd x‖ * ‖u‖ *
            (‖(g.jd x).inverse‖ * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖))) := by
      apply (EuclideanSpace.proj (𝕜 := ℝ) j).le_opNorm _ |>.trans
      gcongr
      apply (g.jd x).inverse.le_opNorm _ |>.trans
      gcongr
      exact ((fderiv ℝ g.jd x).le_opNorm₂ u _).trans
        (mul_le_mul_of_nonneg_left ((g.jd x).inverse.le_opNorm _)
          (by positivity))
    _ = _ := by rw [jj0, jj0]; ring
lemma s0G (x : Qa ℝ (Fin n)) (i j : Fin n) :
    |g.aJA x i j| ≤ ‖(g.jd x).inverse‖ := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).le_opNorm
    ((g.jd x).inverse (EuclideanSpace.proj i))
  rw [jj0, one_mul] at h
  have hi := (g.jd x).inverse.le_opNorm (EuclideanSpace.proj i)
  rw [jj0, mul_one] at hi
  exact h.trans hi
lemma s0H (x : Qa ℝ (Fin n))
    {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2) :
    ‖g.jd x‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ hb
  intro u v
  have hcs := s0C g x u v
  have hpos : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hprod := mul_le_mul (j4 u) (j4 v) hpos (by positivity)
  have hbound : |g.inner x u v| ≤ b * ‖u‖ * ‖v‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith [hcs.trans hprod]
  exact hbound
end RiemannianMetric
namespace aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private lemma s0I (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    ‖D.aeZ u v x‖ ≤
      (2 * ‖(g.jd x).inverse‖ * ‖fderiv ℝ g.jd x‖) *
        ‖u‖ * ‖v‖ := by
  rw [aeZ, D.bbL]
  calc
    _ ≤ ‖(g.jd x).inverse‖ *
        ‖asL (fderiv ℝ g.jd x) u v‖ :=
      (g.jd x).inverse.le_opNorm _
    _ ≤ ‖(g.jd x).inverse‖ *
        ((3 / 2 : ℝ) * ‖fderiv ℝ g.jd x‖ * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abq.jjU _ u v)
        (norm_nonneg _)
    _ ≤ _ := by
      have h : 0 ≤ ‖(g.jd x).inverse‖ *
          ‖fderiv ℝ g.jd x‖ * ‖u‖ * ‖v‖ := by positivity
      nlinarith
private lemma s0J
    {E : Type*} [Qj E] [Qm ℝ E]
    (A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    |A u v w| ≤ ‖A‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  exact ((A u v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm₂ u v) (norm_nonneg w))
private lemma s0K (a b c d : ℝ) :
    |-a + b + c - d| ≤ |a| + |b| + |c| + |d| := by
  calc
    _ ≤ |-a + b + c| + |d| := abs_sub _ _
    _ ≤ (|-a + b| + |c|) + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ (|a| + |b| + |c|) + |d| := by
      gcongr
      simpa only [abs_neg] using abs_add_le (-a) b
theorem s0L (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    |D.fFl x u v| ≤
      (n : ℝ) ^ 2 *
        (4 * ‖(g.jd x).inverse‖ ^ 2 +
          10 * ‖g.jd x‖ * ‖(g.jd x).inverse‖ ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let I := ‖(g.jd x).inverse‖
  let B := ‖g.jd x‖
  let G := ‖fderiv ℝ g.jd x‖
  let c := 2 * I * G
  have hI : 0 ≤ I := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hG : 0 ≤ G := norm_nonneg _
  have hc : 0 ≤ c := by positivity
  have he (i : Fin n) : ‖e i‖ = 1 := e.norm_eq_one i
  have hconn (a b : Qa ℝ (Fin n)) :
      ‖D.aeZ a b x‖ ≤ c * ‖a‖ * ‖b‖ :=
    D.s0I x a b
  have d7 (a b : Qa ℝ (Fin n)) :
      |g.inner x a b| ≤ B * ‖a‖ * ‖b‖ :=
    (g.jd x).le_opNorm₂ a b
  have hderiv (a b d : Qa ℝ (Fin n)) :
      |fderiv ℝ g.jd x a b d| ≤ G * ‖a‖ * ‖b‖ * ‖d‖ :=
    s0J _ a b d
  let F (i j : Fin n) :=
    -fderiv ℝ g.jd x u (D.aeZ (e i) (e j) x) v +
      fderiv ℝ g.jd x (e i) (D.aeZ u (e j) x) v +
      g.inner x (D.aeZ u (D.aeZ (e i) (e j) x) x) v -
      g.inner x (D.aeZ (e i) (D.aeZ u (e j) x) x) v
  have hF (i j : Fin n) : |F i j| ≤
      (2 * G * c + 2 * B * c ^ 2) * ‖u‖ * ‖v‖ := by
    have h1 : |fderiv ℝ g.jd x u (D.aeZ (e i) (e j) x) v| ≤
        G * ‖u‖ * c * ‖v‖ := by
      apply (hderiv _ _ _).trans
      gcongr
      simpa only [he, mul_one] using hconn (e i) (e j)
    have h2 : |fderiv ℝ g.jd x (e i) (D.aeZ u (e j) x) v| ≤
        G * (c * ‖u‖) * ‖v‖ := by
      apply (hderiv _ _ _).trans
      rw [he, mul_one]
      gcongr
      simpa only [he, mul_one] using hconn u (e j)
    have h3 : |g.inner x (D.aeZ u (D.aeZ (e i) (e j) x) x) v| ≤
        B * (c * ‖u‖ * c) * ‖v‖ := by
      apply (d7 _ _).trans
      gcongr
      apply (hconn _ _).trans
      gcongr
      simpa only [he, mul_one] using hconn (e i) (e j)
    have h4 : |g.inner x (D.aeZ (e i) (D.aeZ u (e j) x) x) v| ≤
        B * (c * (c * ‖u‖)) * ‖v‖ := by
      apply (d7 _ _).trans
      gcongr
      apply (hconn _ _).trans
      rw [he, mul_one]
      gcongr
      simpa only [he, mul_one] using hconn u (e j)
    exact (s0K _ _ _ _).trans (by nlinarith [h1, h2, h3, h4])
  let J (a b : Qa ℝ (Fin n)) (i j : Fin n) :=
    fderiv ℝ (fun y ↦ g.aJA y i j) x a *
      g.inner x (D.aeZ (e i) (e j) x) b
  have hJ (a b : Qa ℝ (Fin n)) (i j : Fin n) :
      |J a b i j| ≤ I ^ 2 * G * ‖a‖ * (B * c * ‖b‖) := by
    dsimp only [J]
    rw [abs_mul]
    apply mul_le_mul (g.s0F x a i j) ?_
      (abs_nonneg _) (by positivity)
    apply (d7 _ _).trans
    gcongr
    simpa only [he, mul_one] using hconn (e i) (e j)
  have jj1 : |∑ i, ∑ j, g.aJA x i j * F i j| ≤
      (n : ℝ) ^ 2 * I * (2 * G * c + 2 * B * c ^ 2) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ∑ i, ∑ j, |g.aJA x i j * F i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, I * ((2 * G * c + 2 * B * c ^ 2) * ‖u‖ * ‖v‖) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (g.s0G x i j) (hF i j)
          (abs_nonneg _) hI
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have kO1 : |∑ i, ∑ j, (J u v i j + J v u i j)| ≤
      (n : ℝ) ^ 2 * (2 * I ^ 2 * G * B * c) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ∑ i, ∑ j, |J u v i j + J v u i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * I ^ 2 * G * B * c) * ‖u‖ * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact (abs_add_le _ _).trans (by nlinarith [hJ u v i j, hJ v u i j])
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change |(∑ i, ∑ j, g.aJA x i j * F i j) -
    (2⁻¹ : ℝ) * (∑ i, ∑ j, (J u v i j + J v u i j))| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have h := add_le_add jj1 (mul_le_mul_of_nonneg_left kO1
    (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  convert h using 1
  dsimp [I, B, G, c]
  ring
theorem sZ4 (D : aO g)
    (x : Qa ℝ (Fin n)) {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (u v : Qa ℝ (Fin n)) :
    |D.fFl x u v| ≤
      (16 * (n : ℝ) ^ 2 * b / a ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖ := by
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  have hI : ‖(g.jd x).inverse‖ ≤ 1 / a :=
    abq.kOL ha jG
  have hB := g.s0H x hb0 j4
  have hc : 4 * (1 / a) ^ 2 + 10 * b * (1 / a) ^ 3 ≤ 16 * b / a ^ 3 := by
    calc
      _ = (4 * a + 10 * b) / a ^ 3 := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hab : a ≤ b := ha1.trans hb
        linarith
  calc
    _ ≤ (n : ℝ) ^ 2 *
        (4 * ‖(g.jd x).inverse‖ ^ 2 +
          10 * ‖g.jd x‖ * ‖(g.jd x).inverse‖ ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖ :=
      D.s0L x u v
    _ ≤ (n : ℝ) ^ 2 * (4 * (1 / a) ^ 2 + 10 * b * (1 / a) ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖ := by gcongr
    _ ≤ (n : ℝ) ^ 2 * (16 * b / a ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by ring
end aO
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem eKq (g : RiemannianMetric n M)
    (p : M) (v : Qa ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    g.cV p (t • v) = t * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
theorem toT
    (g : RiemannianMetric n M) (p : M)
    (e : Qa ℝ (Fin n) → M) {r : ℝ} (hr : 0 < r)
    (hexp : ∀ v : Qa ℝ (Fin n), g.cV p v < r →
      ∃ η : ℝ → M, g.og η (Icc (0 : ℝ) 1) ∧ η 0 = p ∧
        Qf (fun t => extChartAt (𝓡 n) p (η t)) v 0 ∧ η 1 = e v)
    (ahd : ∀ θ : ℝ, 1 < θ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v w : Qa ℝ (Fin n), ‖v‖ < ρ → ‖w‖ < ρ →
        g.edist (e v) (e w) ≤ ENNReal.ofReal (θ * g.cV p (w - v)))
    {α β : ℝ → M}
    (hα : g.og α (Icc (0 : ℝ) 1))
    (hβ : g.og β (Icc (0 : ℝ) 1))
    (hα0 : α 0 = p) (hβ0 : β 0 = p)
    {w₁ w₂ : Qa ℝ (Fin n)}
    (hαv : Qf (fun t => extChartAt (𝓡 n) p (α t)) w₁ 0)
    (hβv : Qf (fun t => extChartAt (𝓡 n) p (β t)) w₂ 0)
    (hA : 0 < g.cV p w₁) (hB : 0 < g.cV p w₂)
    (dlj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * g.cV p w₁))
    (c8I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (β s) (β t) ≤ ENNReal.ofReal (|s - t| * g.cV p w₂))
    (hdist : g.edist (α 1) (β 1) =
      ENNReal.ofReal (g.cV p w₁ + g.cV p w₂)) :
    (g.cV p w₂)⁻¹ • w₂ = -((g.cV p w₁)⁻¹ • w₁) := by
  let A := g.cV p w₁
  let B := g.cV p w₂
  let u₁ : Qa ℝ (Fin n) := A⁻¹ • w₁
  let u₂ : Qa ℝ (Fin n) := B⁻¹ • w₂
  have a6p : g.cV p u₁ = 1 := by
    rw [eKq g p w₁ (inv_nonneg.mpr hA.le)]
    exact inv_mul_cancel₀ hA.ne'
  have a8I : g.cV p u₂ = 1 := by
    rw [eKq g p w₂ (inv_nonneg.mpr hB.le)]
    exact inv_mul_cancel₀ hB.ne'
  apply g.toU p e ahd a6p a8I
    (lt_min hr (lt_min hA hB))
  intro η hη eKr
  have hηr : η < r := eKr.trans_le (min_le_left _ _)
  have hηA : η < A := eKr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηB : η < B := eKr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htA : η / A ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hη hA).le, (div_le_one hA).mpr hηA.le⟩
  have htB : η / B ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hη hB).le, (div_le_one hB).mpr hηB.le⟩
  have jnc : (η / A) • w₁ = η • u₁ := by simp only [u₁, smul_smul, div_eq_mul_inv]
  have jnd : (η / B) • w₂ = η • u₂ := by simp only [u₂, smul_smul, div_eq_mul_inv]
  have hr₁ : g.cV p ((η / A) • w₁) < r := by
    rw [jnc, eKq g p u₁ hη.le, a6p, mul_one]
    exact hηr
  have hr₂ : g.cV p ((η / B) • w₂) < r := by
    rw [jnd, eKq g p u₂ hη.le, a8I, mul_one]
    exact hηr
  have n9o := g.n9p p e hexp hα hα0 hαv htA hr₁
  have n9q := g.n9p p e hexp hβ hβ0 hβv htB hr₂
  rw [jnc] at n9o
  rw [jnd] at n9q
  rw [n9o, n9q]
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have iJ {C : ℝ} (hC : 0 < C) (hηC : η < C) :
      |η / C - 0| * C = η ∧ |0 - η / C| * C = η ∧
      |1 - η / C| * C = C - η ∧ |η / C - 1| * C = C - η := by
    have ht : 0 ≤ η / C := (div_pos hη hC).le
    have ht1 : η / C ≤ 1 := (div_le_one hC).mpr hηC.le
    have hmul : η / C * C = η := div_mul_cancel₀ η hC.ne'
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonpos (sub_nonpos.mpr ht1), hmul]
    constructor
    · simpa [hmul]
    · exact ⟨trivial, by rw [sub_mul, one_mul, hmul], by rw [neg_sub, sub_mul, one_mul, hmul]⟩
  obtain ⟨ha₀, _, ha₁, _⟩ := iJ hA hηA
  obtain ⟨_, hb₀, _, hb₁⟩ := iJ hB hηB
  have hax : EDist.edist (α 1) (α (η / A)) ≤ ENNReal.ofReal (A - η) := by
    have hh := dlj 1 (by simp) (η / A) htA
    simpa only [A, ha₁] using! hh
  have hxc : EDist.edist (α (η / A)) p ≤ ENNReal.ofReal η := by
    have hh := dlj (η / A) htA 0 (by simp)
    rw [hα0] at hh
    simpa only [A, ha₀] using! hh
  have hcy : EDist.edist p (β (η / B)) ≤ ENNReal.ofReal η := by
    have hh := c8I 0 (by simp) (η / B) htB
    rw [hβ0] at hh
    simpa only [B, hb₀] using! hh
  have hyb : EDist.edist (β (η / B)) (β 1) ≤ ENNReal.ofReal (B - η) := by
    have hh := c8I (η / B) htB 1 (by simp)
    simpa only [B, hb₁] using! hh
  have hh := Poincare.b9C.n9r hη.le hηA.le hη.le hηB.le
    hdist hax hxc hcy hyb
  simpa only [two_mul] using! hh
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem fDr
    (g : RiemannianMetric n M) (p : M)
    (e : Qo (Qa ℝ (Fin n)) M)
    (h0 : (0 : Qa ℝ (Fin n)) ∈ e.source) (he0 : e 0 = p)
    (he : Qc (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (afr : ∀ v ∈ e.source, ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w) :
    ∃ r : ℝ, 0 < r ∧ {v | g.cV p v < r} ⊆ e.source ∧
      ∀ v, g.cV p v < r →
        g.edist p (e v) = ENNReal.ofReal (g.cV p v) := by
  obtain ⟨a, ha, fGS⟩ := g.hg8 p
    (e.open_source.mem_nhds h0)
  obtain ⟨b, hb, _, aBT⟩ := g.tou p e h0 he0 he he' afr
  refine ⟨min a (b : ℝ), lt_min ha (by exact_mod_cast hb), ?_, ?_⟩
  · intro v hv
    apply fGS
    change g.cV p v < a
    exact hv.trans_le (min_le_left _ _)
  · intro v hv
    have hsource : v ∈ e.source := fGS (hv.trans_le (min_le_left _ _))
    have ads : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ e.source := by
      intro t ht
      apply fGS
      change g.cV p (t • v) < a
      have hnorm : g.cV p (t • v) = t * g.cV p v := by
        simp only [cV, map_smul, smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
      rw [hnorm]
      calc
        t * g.cV p v ≤ 1 * g.cV p v :=
          mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
        _ < a := by simpa using hv.trans_le (min_le_left _ _)
    have j4 := g.kOU p e he0 he afr v ads
    apply le_antisymm j4
    have cQ : g.edist p (e v) < b := by
      apply j4.trans_lt
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hb)).mpr
        (hv.trans_le (min_le_right _ _))
    have jG := aBT (e v) cQ
    rwa [e.left_inv hsource] at jG
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem n9d
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {W : Set E} (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWs : closure W ⊆ e.source) (hone : ∀ z ∈ W, χ (e z) = 1)
    (B : aOi.apg n univ)
    (hBA : EqOn B.a (as3 g e) W)
    (hBρ : EqOn B.c (g.zR e) W)
    (u v : aeI D Ω)
    (adR : ∀ w : aeI D Ω,
      ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ = ⟪toL2 D Ω v, toL2 D Ω w⟫_ℝ) :
    let F := azX e (fun y => χ y * toL2 D Ω u y)
    let G := azX e (fun y => χ y * toL2 D Ω v y)
    let H := {z : E | 0 < z 0}
    Weak.aLR 2 F H ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W ∩ H →
        (∫ z in W ∩ H, ∑ i, ∑ j, B.a z i j *
          Euclidean.afg 2 j F (W ∩ H) z *
          fderiv ℝ φ z (EuclideanSpace.single i 1)) =
        ∫ z in W ∩ H, (B.c z * G z) * φ z := by
  let F := azX e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := aPG.ayw
  have hWH : IsOpen (W ∩ H) := hW.inter hH
  obtain ⟨hu0, p, hp, hw, _, _, heq⟩ := kTt
    e he hei χ hχ hc hs hflat hW hWc hWs hone u (toL2 D Ω v) adR
  have hu1 := Euclidean.awB.mono_set hWH inter_subset_right hu0.1
  have aOl (j : Fin n) : Euclidean.afg 2 j F (W ∩ H) =ᵐ[volume.restrict (W ∩ H)]
      p j := by
    exact Weak.aaK.ae_eq hWH
      (Euclidean.aMo hu1 j)
      ((hw j).restrict hWH inter_subset_right)
      ((Euclidean.aXW hu1 j).locallyIntegrable (by norm_num))
      (((hp j).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).locallyIntegrable
        (by norm_num))
  refine ⟨hu0, ?_⟩
  intro φ hφ hφc hφs
  calc
    _ = ∫ z in W ∩ H, ∑ i, ∑ j, as3 g e z i j * p j z *
        fderiv ℝ φ z (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWH.measurableSet, eventually_all.mpr aOl] with z hz hpz
      dsimp only [F, H] at hpz
      simp only [hBA hz.1, hpz]
    _ = _ := heq φ hφ hφc hφs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hWH.measurableSet] with z hz
      simp only [hBρ hz.1, b9z e _ (hWs (subset_closure hz.1)),
        hone z hz.1, one_mul]
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
theorem tg4
    (n : ℕ) (hn : 1 ≤ n) {r a b G : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 (r * 2), ‖fderiv ℝ g.jd x‖ ≤ G) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ i : Fin n,
          D.laplacian (fun y : Qa ℝ (Fin n) ↦ y i) x = 0) →
        ∀ B : ℝ, 0 ≤ B → ∀ f : Qa ℝ (Fin n) × ℝ → ℝ,
          ContDiffOn ℝ ∞ f (Metric.ball 0 (r * 2) ×ˢ Ioo 0 2) →
          (∀ x ∈ Metric.ball 0 (r * 2), ∀ t ∈ Ioc (0 : ℝ) 1,
            Qf (fun s ↦ f (x, s)) (D.laplacian (fun y ↦ f (y, t)) x) t) →
          (∀ x ∈ Metric.ball 0 (r * 2), ∀ t ∈ Ioc (0 : ℝ) 1, |f (x, t)| ≤ B) →
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ f (y, 1))) 0‖ ≤ C * B := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C, hC, aWf⟩ :=
    Poincare.acI.n7n n hn
      (lam := 1 / b) (Λ := 1 / a) (H := (G * Real.sqrt (2 * (r * 2))) / a ^ 2)
      hr (by positivity) (one_div_le_one_div_of_le ha hab) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro g D hell hderiv ai3 B hB f hf alz hvalue
  apply aWf g.bCa g.nZp.contDiffOn
    (fun x _ ↦ g.nZq x)
    (fun x hx ↦ g.nZr x ha hb
      (fun v ↦ (hell x hx v).1) (fun v ↦ (hell x hx v).2))
    (fun x hx y hy ↦ g.nZs ha hG
      (fun z hz v ↦ (hell z hz v).1) hderiv hx hy) B hB f hf ?_ hvalue
  intro x hx t ht
  have sO : Qi ℝ ∞ (fun y ↦ f (y, t)) x := by
    have hxt : (x, t) ∈ Metric.ball 0 (r * 2) ×ˢ Ioo (0 : ℝ) 2 :=
      ⟨hx, ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    exact (hf.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hxt)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have h := alz x hx t ht
  rw [D.kKp sO (ai3 x hx)] at h
  simpa only [g.nZt] using h
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric.ceD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem tiP {e : E → M} {x : E}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e x)
    (hinv : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) :
    ∃ j : M → E, Qh (𝓡 n) (𝓡 n) ∞ j (e x) ∧
      j (e x) = x ∧ ∀ᶠ y in 𝓝 (e x), e (j y) = y := by
  let c := extChartAt (𝓡 n) x
  let d := extChartAt (𝓡 n) (e x)
  let q := writtenInExtChartAt (𝓡 n) (𝓡 n) x e
  have hq : Qi ℝ ∞ q (c x) := by
    simpa [q, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp he).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) e x = fderiv ℝ q (c x) := by
    rw [mfderiv, if_pos (he.mdifferentiableAt (by simp))]
    simp [q, c]
  have hbij : Function.Bijective (fderiv ℝ q (c x)) := by
    rw [← hderiv]
    exact hinv.bijective
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ q (c x))
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hdq : Qr q (L : E →L[ℝ] E) (c x) :=
    (hq.differentiableAt (by simp)).hasFDerivAt
  let i := hq.localInverse hdq (by simp)
  have hi : ContDiffAt ℝ ∞ i (q (c x)) := hq.to_localInverse hdq (by simp)
  have hix : i (q (c x)) = c x := hq.localInverse_apply_image hdq (by simp)
  have hqx : q (c x) = d (e x) := by simp [q, c, d, writtenInExtChartAt]
  have hil : ∀ᶠ z in 𝓝 (c x), i (q z) = z :=
    (hq.hasStrictFDerivAt' hdq (by simp)).eventually_left_inverse
  let j : M → E := fun y => c.symm (i (d y))
  have hjx : j (e x) = x := by
    simp only [j, ← hqx, hix]
    exact c.left_inv (mem_extChartAt_source x)
  have hj : Qh (𝓡 n) (𝓡 n) ∞ j (e x) := by
    have hi' : Qh (𝓡 n) (𝓡 n) ∞ i (d (e x)) := by
      rw [← hqx]
      exact hi.contMDiffAt
    have hcs : Qh (𝓡 n) (𝓡 n) ∞ c.symm (i (d (e x))) := by
      rw [← hqx, hix]
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds (mem_extChartAt_target x))
    exact hcs.comp (e x) (hi'.comp (e x) contMDiffAt_extChartAt)
  refine ⟨j, hj, hjx, ?_⟩
  rw [← Poincare.bVy he hinv.bijective]
  change ∀ᶠ z in 𝓝 x, e (j (e z)) = e z
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 n) x).tendsto.eventually hil,
    (isOpen_extChartAt_source (I := 𝓡 n) x).mem_nhds (mem_extChartAt_source x)]
    with z hzi hzc
  have hqz : q (c z) = d (e z) := by
    simp only [q, writtenInExtChartAt, Function.comp_apply]
    rw [c.left_inv hzc]
  change e (c.symm (i (d (e z)))) = e z
  rw [← hqz, hzi, c.left_inv hzc]
theorem tiQ
    {g : RiemannianMetric n M} {O : M} {r C A : ℝ}
    (F : ceD g O r C A) (hr : 0 < r)
    {u : ℝ × M → ℝ} {t : ℝ}
    (hu : Qi ℝ ∞ (fun p : E × ℝ => u (p.2, F.e p.1)) (0, t)) :
    Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, O) := by
  have hzero : (0 : E) ∈ Metric.ball 0 (2 * r) := by simpa using (by linarith : 0 < 2 * r)
  obtain ⟨j, hj, hj0, hright⟩ := tiP
    (F.he.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)) (F.hlocal 0 hzero)
  rw [F.he0] at hj hj0 hright
  have hmap : Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × M => (j p.2, p.1)) (t, O) :=
    (hj.comp (t, O) contMDiffAt_snd).prodMk contMDiffAt_fst
  have hu' : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : E × ℝ => u (p.2, F.e p.1)) (j O, t) := by
    rw [hj0]
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hu.contMDiffAt
  apply (hu'.comp (t, O) hmap).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.tendsto.eventually hright] with p hp
  simp only [Function.comp_apply, hp]
end PoincareMT.RiemannianMetric.ceD
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.q6
theorem nVk (u : Qa ℝ (Fin 2) → ℝ)
    (p : Qa ℝ (Fin 2)) (r : ℝ) :
    (∫ x in Metric.closedBall 0 r, u (p + x)) =
      ∫ x in Metric.closedBall p r, u x := by
  have heq : (fun x => p + x) ⁻¹' Metric.closedBall p r = Metric.closedBall 0 r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, sub_zero]
  have h := (measurePreserving_add_left
    (volume : Measure (Qa ℝ (Fin 2))) p).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft p).measurableEmbedding u (Metric.closedBall p r)
  rw [heq] at h
  exact h
end PoincareMT.q6
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
private theorem sHU
    (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hreg : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.aBx f)) x := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := D.aH7 hf
  have hpair : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  exact ((contDiffAt_inv ℝ hreg).contMDiffAt.comp x hpair).smul_section oR
private theorem sHV
    (D : aO g) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qc (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qd (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {K : Set M} (hK : Qq K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ γ : ℝ → M, γ 0 = x ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (-δ) δ, γ t ∈ U) ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f) (Ioo (-δ) δ) := by
  let P : Set M → Prop := fun A =>
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∃ γ : ℝ → M, γ 0 = x ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (-δ) δ, γ t ∈ U) ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f) (Ioo (-δ) δ)
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro A B hAB ⟨δ, hδ, d3r⟩
    exact ⟨δ, hδ, fun x hx => d3r x (hAB hx)⟩
  · rintro A B ⟨δ, hδ, hA⟩ ⟨ε, hε, hB⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨γ, hzero, hs, hst, ho⟩ := hA x hx
      have hsub : Ioo (-(min δ ε)) (min δ ε) ⊆ Ioo (-δ) δ :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      exact ⟨γ, hzero, hs.mono hsub, fun t ht => hst t (hsub ht), ho.mono hsub⟩
    · obtain ⟨γ, hzero, hs, hst, ho⟩ := hB x hx
      have hsub : Ioo (-(min δ ε)) (min δ ε) ⊆ Ioo (-ε) ε :=
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
      exact ⟨γ, hzero, hs.mono hsub, fun t ht => hst t (hsub ht), ho.mono hsub⟩
  · intro x hx
    obtain ⟨V, δ, Φ, hV, hxV, _, hδ, hs, hi, hd, _⟩ :=
      D.nSh
        hU hf hl hH oR agQ (hKU hx)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), δ, hδ, ?_⟩
    intro y hy
    refine ⟨fun t => Φ (t, y), hi y hy, ?_, (hd y hy).1, (hd y hy).2⟩
    exact hs.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun t ht => ⟨ht, hy⟩)
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
omit [T3Space M] in
private theorem sHW
    {X : (x : M) → TangentSpace (𝓡 n) x}
    {α β : ℝ → M} {A B J : Set ℝ} {c : ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (_hJ : IsOpen J)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ α A)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ β B)
    (hoα : IsMIntegralCurveOn (I := 𝓡 n) α X A)
    (hoβ : IsMIntegralCurveOn (I := 𝓡 n) β X B)
    (hcA : c ∈ A) (hcB : c ∈ B) (he : α c = β c)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) (α c))
    (hleft : ∀ t ∈ J, t ≤ c → t ∈ B)
    (hright : ∀ t ∈ J, c ≤ t → t ∈ A) :
    let γ := fun t => if t ≤ c then β t else α t
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ J ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ X J := by
  let γ := fun t => if t ≤ c then β t else α t
  have hlocal (t : ℝ) (ht : t ∈ J) :
      ∃ θ : ℝ → M, γ =ᶠ[𝓝 t] θ ∧
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ θ t ∧ IsMIntegralCurveAt (I := 𝓡 n) θ X t := by
    rcases lt_trichotomy t c with htc | htc | htc
    · have htB := hleft t ht htc.le
      refine ⟨β, ?_, hβ.contMDiffAt (hB.mem_nhds htB),
        hoβ.isMIntegralCurveAt (hB.mem_nhds htB)⟩
      filter_upwards [Iio_mem_nhds htc] with s hs
      exact if_pos hs.le
    · subst t
      have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless hX
        (hoα.isMIntegralCurveAt (hA.mem_nhds hcA))
        (hoβ.isMIntegralCurveAt (hB.mem_nhds hcB)) he
      refine ⟨α, ?_, hα.contMDiffAt (hA.mem_nhds hcA),
        hoα.isMIntegralCurveAt (hA.mem_nhds hcA)⟩
      filter_upwards [heq] with s hs
      dsimp only [γ]
      split_ifs with hsc
      · exact hs.symm
      · rfl
    · have htA := hright t ht htc.le
      refine ⟨α, ?_, hα.contMDiffAt (hA.mem_nhds htA),
        hoα.isMIntegralCurveAt (hA.mem_nhds htA)⟩
      filter_upwards [Ioi_mem_nhds htc] with s hs
      exact if_neg (not_le.mpr hs)
  constructor
  · intro t ht
    obtain ⟨θ, heq, hs, _⟩ := hlocal t ht
    exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt
  · change IsMIntegralCurveOn (I := 𝓡 n) γ X J
    intro t ht
    obtain ⟨θ, heq, _, ho⟩ := hlocal t ht
    have hd := ho.hasMFDerivAt.congr_of_eventuallyEq heq
    convert! (hd.hasMFDerivWithinAt (s := J)) using 1
    rw [heq.self_of_nhds]
end PoincareMT.aO
theorem PoincareMT.aO.sHX
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qc (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qd (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    (x : M) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (aMU : T / l ≤ R)
    (hcompact : Qq {y | g.edist x y ≤ ENNReal.ofReal R})
    (hball : {y | g.edist x y ≤ ENNReal.ofReal R} ⊆ U) :
    ∃ (ε : ℝ) (γ : ℝ → M), 0 < ε ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-ε) (T + ε)) ∧
      γ T = x ∧
      (∀ t ∈ Ioo (-ε) (T + ε), γ t ∈ U) ∧
      IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f)
        (Ioo (-ε) (T + ε)) ∧
      ∀ t ∈ Icc 0 T, f (γ t) = f x - T + t ∧
        g.edist (γ t) x ≤ ENNReal.ofReal ((T - t) / l) := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have l7 (y : M) (hy : y ∈ U) :
      g.inner y (D.gradient f y) (D.gradient f y) ≠ 0 := by
    intro hz
    have hn : g.cV y (D.gradient f y) = 0 := by
      simp only [RiemannianMetric.cV, hz, Real.sqrt_zero]
    linarith [oR y hy]
  have hX (y : M) (hy : y ∈ U) :
      Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1
        (T% (D.aBx f)) y :=
    (sHU D (hf.contMDiffAt (hU.mem_nhds hy))
      (l7 y hy)).of_le (by simp)
  obtain ⟨τ, hτ, tO⟩ := sHV D hU hf hl hH
    oR agQ hcompact hball
  have apn : g.edist x x ≤ ENNReal.ofReal R := by
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    simpa only [ENNReal.ofReal_zero] using ENNReal.ofReal_le_ofReal hR
  obtain ⟨α₀, hα₀, hs₀, hu₀, ho₀⟩ := tO x apn
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hT hτ.le) hN
  let d := T / N
  let s : ℕ → ℝ := fun i => i * d
  have hd : 0 ≤ d := div_nonneg hT hNp.le
  have hdτ : d < τ := by
    apply (div_lt_iff₀ hNp).mpr
    have he := (div_lt_iff₀ hτ).mp hN
    nlinarith
  have hs0 : s 0 = 0 := by simp only [s, Nat.cast_zero, zero_mul]
  have hsN : s N = T := by dsimp only [s, d]; field_simp
  have agR (i : ℕ) : 0 ≤ s i := mul_nonneg (Nat.cast_nonneg _) hd
  have hsle (i : ℕ) (hi : i ≤ N) : s i ≤ T := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have d3s (i : ℕ) : s (i + 1) = s i + d := by
    dsimp only [s]
    push_cast
    ring
  have d3t : ∀ i, i ≤ N →
      ∃ (ε : ℝ) (α : ℝ → M), 0 < ε ∧ α 0 = x ∧
        Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ α (Ioo (-s i - ε) ε) ∧
        (∀ t ∈ Ioo (-s i - ε) ε, α t ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) α (D.aBx f)
          (Ioo (-s i - ε) ε) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨τ, α₀, hτ, hα₀, by simpa only [hs0, neg_zero, zero_sub] using hs₀,
        by simpa only [hs0, neg_zero, zero_sub] using hu₀,
        by simpa only [hs0, neg_zero, zero_sub] using ho₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨ε, α, hε, hα, hsα, huα, hoα⟩ := ih (Nat.le_of_succ_le hi)
      have hsi : -s i ∈ Ioo (-s i - ε) ε := ⟨by linarith, by linarith [agR i]⟩
      have hdist := D.gmk isOpen_Ioo hsα hoα hl
        (neg_nonpos.mpr (agR i))
        (fun t (ht : t ∈ Icc (-s i) 0) => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun t ht => oR _ (huα t ht))
      rw [hα, zero_sub, neg_neg] at hdist
      have sHY : g.edist x (α (-s i)) ≤ ENNReal.ofReal R := by
        have hsym : g.edist x (α (-s i)) = g.edist (α (-s i)) x :=
          Manifold.riemannianEDist_comm
        rw [hsym]
        exact hdist.trans (ENNReal.ofReal_le_ofReal
          ((div_le_div_of_nonneg_right (hsle i (Nat.le_of_succ_le hi)) hl.le).trans aMU))
      obtain ⟨β, hβ, hsβ, huβ, hoβ⟩ := tO (α (-s i)) sHY
      let η := min ε (τ - d) / 2
      have hη : 0 < η := half_pos (lt_min hε (sub_pos.mpr hdτ))
      have hηε : η ≤ ε := by dsimp only [η]; linarith [min_le_left ε (τ - d)]
      have hdη : d + η < τ := by dsimp only [η]; linarith [min_le_right ε (τ - d)]
      let B := Ioo (-τ - s i) (τ - s i)
      let J := Ioo (-s (i + 1) - η) η
      let β' := fun t => β (t + s i)
      have sH0 : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ β' B := by
        apply hsβ.comp (contMDiff_id.add contMDiff_const).contMDiffOn
        intro t ht
        change -τ < t + s i ∧ t + s i < τ
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have sH1 : IsMIntegralCurveOn (I := 𝓡 n) β'
          (D.aBx f) B := by
        apply (isMIntegralCurveOn_comp_add.mpr hoβ).mono
        intro t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have he : α (-s i) = β' (-s i) := by simp only [β', neg_add_cancel, hβ]
      have hleft (t : ℝ) (ht : t ∈ J) (htc : t ≤ -s i) : t ∈ B := by
        dsimp only [J] at ht
        rw [d3s] at ht
        exact ⟨by linarith [ht.1], by linarith⟩
      have hright (t : ℝ) (ht : t ∈ J) (hct : -s i ≤ t) :
          t ∈ Ioo (-s i - ε) ε := ⟨by linarith, ht.2.trans_le hηε⟩
      obtain ⟨hsγ, hoγ⟩ := sHW isOpen_Ioo isOpen_Ioo isOpen_Ioo
        hsα sH0 hoα sH1 hsi (show -s i ∈ B from ⟨by linarith, by linarith⟩) he (hX _ (huα _ hsi)) hleft hright
      let γ := fun t => if t ≤ -s i then β' t else α t
      refine ⟨η, γ, hη, ?_, hsγ, ?_, hoγ⟩
      · dsimp only [γ]
        split_ifs with hi0
        · have sH2 : s i = 0 := by linarith [agR i]
          simp only [β', zero_add, sH2, hβ, neg_zero, hα]
        · exact hα
      · intro t ht
        dsimp only [γ]
        split_ifs with htc
        · apply huβ
          have htB := hleft t ht htc
          exact ⟨by linarith [htB.1], by linarith [htB.2]⟩
        · exact huα t (hright t ht (not_le.mp htc).le)
  obtain ⟨ε, α, hε, hα, hsα, huα, hoα⟩ := d3t N le_rfl
  rw [hsN] at hsα huα hoα
  let γ := fun t => α (t - T)
  have hsγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-ε) (T + ε)) := by
    apply hsα.comp (contMDiff_id.sub contMDiff_const).contMDiffOn
    intro t ht
    change -T - ε < t - T ∧ t - T < ε
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huγ (t : ℝ) (ht : t ∈ Ioo (-ε) (T + ε)) : γ t ∈ U :=
    huα _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hoγ : IsMIntegralCurveOn (I := 𝓡 n) γ (D.aBx f)
      (Ioo (-ε) (T + ε)) := by
    apply (isMIntegralCurveOn_comp_sub.mpr hoα).mono
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγT : γ T = x := by simp only [γ, sub_self, hα]
  refine ⟨ε, γ, hε, hsγ, hγT, huγ, hoγ, ?_⟩
  intro t ht
  have htI : t ∈ Ioo (-ε) (T + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTI : T ∈ Ioo (-ε) (T + ε) := ⟨by linarith, by linarith⟩
  have oW := D.jgT isOpen_Ioo isPreconnected_Ioo
    (fun s hs => (hf.contMDiffAt (hU.mem_nhds (huγ s hs))).mdifferentiableAt (by simp))
    (fun s hs => l7 _ (huγ s hs)) hoγ hTI htI
  have hdist := D.gmk isOpen_Ioo hsγ hoγ hl ht.2
    (fun s (hs : s ∈ Icc t T) => ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩)
    (fun s hs => oR _ (huγ s hs))
  rw [hγT] at oW hdist
  exact ⟨by linarith, hdist⟩
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace Poincare.Manifold
theorem sIj
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M]
    {Φ : ℝ × M → M} {σ f : M → ℝ} {X : (z : M) → Qd (𝓡 n) z}
    {y : M} {t : ℝ}
    (hΦ : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ (σ y, y))
    (hσ : Qk (𝓡 n) 𝓘(ℝ, ℝ) σ y)
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f (Φ (σ y, y)))
    (amZ : IsMIntegralCurveAt (I := 𝓡 n) (fun s => Φ (s, y)) X (σ y))
    (oW : (fun z => f (Φ (σ z, z))) =ᶠ[𝓝 y] (fun _ => t))
    (mD : mvfderiv (𝓡 n) f (Φ (σ y, y)) (X (Φ (σ y, y))) ≠ 0)
    (v : Qd (𝓡 n) y) :
    mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ z, z)) y v =
      mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y, z)) y v -
        (mvfderiv (𝓡 n) f (Φ (σ y, y))
            (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y, z)) y v) /
          mvfderiv (𝓡 n) f (Φ (σ y, y)) (X (Φ (σ y, y)))) • X (Φ (σ y, y)) := by
  let R : M → M := fun z => Φ (σ z, z)
  let L := mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y, z)) y
  let ell := mvfderiv (𝓡 n) f (R y)
  let a := mvfderiv (𝓡 n) σ y v
  have hpair : Qk (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (fun z => (σ z, z)) y := hσ.prodMk mdifferentiableAt_id
  have hR : Qk (𝓡 n) (𝓡 n) R y := hΦ.comp (f := fun z => (σ z, z)) y hpair
  have hDR : mfderiv (𝓡 n) (𝓡 n) R y v = a • X (R y) + L v := by
    have hcomp := congrArg (fun A => A v)
      (mfderiv_comp (f := fun z => (σ z, z)) y hΦ hpair)
    erw [mfderiv_prodMk hσ mdifferentiableAt_id, mfderiv_id] at hcomp
    change mfderiv (𝓡 n) (𝓡 n) R y v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ (σ y, y)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v, v) at hcomp
    rw [mfderiv_prod_eq_add_apply hΦ, amZ.hasMFDerivAt.mfderiv] at hcomp
    change mfderiv (𝓡 n) (𝓡 n) R y v =
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v) • X (R y) + L v at hcomp
    simpa [a, mvfderiv, NormedSpace.fromTangentSpace] using hcomp
  have hnormal : ell (mfderiv (𝓡 n) (𝓡 n) R y v) = 0 := by
    have hcomp := congrArg (fun A => A v) (mfderiv_comp y hf hR)
    have hconst := oW.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ R) y = _ at hconst
    rw [hconst, mfderiv_const] at hcomp
    change 0 = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (R y) (mfderiv (𝓡 n) (𝓡 n) R y v) at hcomp
    simpa [ell, mvfderiv, NormedSpace.fromTangentSpace] using hcomp.symm
  rw [hDR, map_add, map_smul] at hnormal
  have ha : a = -(ell (L v) / ell (X (R y))) := by
    rw [← neg_div]
    apply (eq_div_iff mD).mpr
    change a * ell (X (R y)) + ell (L v) = 0 at hnormal
    linarith
  change mfderiv (𝓡 n) (𝓡 n) R y v = L v - (ell (L v) / ell (X (R y))) • X (R y)
  rw [hDR, ha, neg_smul, sub_eq_add_neg, add_comm]
end Poincare.Manifold
theorem PoincareMT.aO.nSq
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f h : M → ℝ} {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hh : Qc (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U) {l : ℝ} (hl : 0 < l)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient h y))
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {Φ : ℝ × M → M} {σ : M → ℝ}
    (hΦ : Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo a b ×ˢ V))
    (hzero : ∀ y ∈ V, Φ (0,y) = y)
    (amZ : ∀ y ∈ V, (∀ s ∈ Ioo a b, Φ (s,y) ∈ U) ∧
      IsMIntegralCurveOn (I := 𝓡 n) (fun s => Φ (s,y)) (D.aBx h) (Ioo a b))
    {y : M} (hy : y ∈ V) (hs : σ y ∈ Ioo a b)
    (hσ : Qk (𝓡 n) 𝓘(ℝ, ℝ) σ y)
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f (Φ (σ y,y)))
    {t : ℝ} (oW : (fun z => f (Φ (σ z,z))) =ᶠ[𝓝 y] (fun _ => t))
    {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (e9O : g.cV (Φ (σ y,y)) (D.gradient h (Φ (σ y,y))) ≤ 1)
    (ckq : g.cV (Φ (σ y,y)) (D.gradient f (Φ (σ y,y))) ≤ 1)
    (hpair : g.inner (Φ (σ y,y)) (D.gradient f (Φ (σ y,y))) (D.gradient h (Φ (σ y,y))) ≤ -c)
    (hexp : ∀ w : Qd (𝓡 n) y, mvfderiv (𝓡 n) h y w = 0 →
      g.cV (Φ (σ y,y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y,z)) y w) ≤
        A * g.cV y w) (v : Qd (𝓡 n) y) :
    g.cV (Φ (σ y,y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ z,z)) y v) ≤
      (1 + 1/c) * A * g.cV y v := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (z : M) (v w : Qd (𝓡 n) z) : ⟪v,w⟫_ℝ = g.inner z v w := rfl
  let z := Φ (σ y,y)
  let L := mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y
  have hzy : z ∈ U := (amZ y hy).1 _ hs
  have hyU : y ∈ U := by
    simpa only [hzero y hy] using (amZ y hy).1 0 ⟨ha,hb⟩
  have sIk : mvfderiv (𝓡 n) f z (D.aBx h z) ≠ 0 :=
    (lt_of_le_of_lt (kKA D f h z hl hc
      (oR z hzy) e9O hpair) (by linarith)).ne
  have hΦd := (hΦ.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds
    (show (σ y,y) ∈ Ioo a b ×ˢ V from ⟨hs,hy⟩))).mdifferentiableAt (by simp)
  have oA := Poincare.Manifold.sIj
    hΦd hσ hf ((amZ y hy).2.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs))
    oW sIk v
  have hqpos (q : M) (hq : q ∈ U) :
      0 < g.inner q (D.gradient h q) (D.gradient h q) := by
    rw [← hi, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (hl.trans_le (oR q hq))
  have hX := kKu D hU hh hl oR
  have adx : L (D.aBx h y) = D.aBx h z :=
    Poincare.Manifold.kFB hU hV (hX.of_le (by simp))
      ha hb (hΦ.of_le (by simp)) hzero
      (fun q hq => (amZ q hq).1) (fun q hq => (amZ q hq).2) hy hs
  have hLu : L (D.gradient h y) =
      (g.inner y (D.gradient h y) (D.gradient h y) /
        g.inner z (D.gradient h z) (D.gradient h z)) • D.gradient h z := by
    have aMW : D.gradient h y =
        g.inner y (D.gradient h y) (D.gradient h y) • D.aBx h y := by
      simp [aBx, smul_smul, (hqpos y hyU).ne']
    conv_lhs => rw [aMW]
    rw [map_smul, adx, aBx, smul_smul, div_eq_mul_inv]
  have hL : ∀ w : Qd (𝓡 n) y, ⟪D.gradient h y,w⟫_ℝ=0 → ‖L w‖≤A*‖w‖ := by
    intro w hw
    apply hexp
    rw [← D.aha, ← hi]
    exact hw
  have aAt := Poincare.InnerProductSpace.sIl
    L (D.gradient h y) (D.gradient h z) (D.gradient f z) hLu hc hpair e9O ckq hA hL v
  have gmm : mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ q,q)) y v =
      L v - (g.inner z (D.gradient f z) (L v) /
        g.inner z (D.gradient f z) (D.gradient h z)) • D.gradient h z := by
    change mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ q,q)) y v =
      L v - (mvfderiv (𝓡 n) f z (L v) /
        mvfderiv (𝓡 n) f z (D.aBx h z)) • D.aBx h z at oA
    rw [aBx, map_smul, smul_eq_mul, smul_smul,
      ← D.aha, ← D.aha] at oA
    have jg : (g.inner z (D.gradient f z) (L v) /
        ((g.inner z (D.gradient h z) (D.gradient h z))⁻¹ *
          g.inner z (D.gradient f z) (D.gradient h z))) *
        (g.inner z (D.gradient h z) (D.gradient h z))⁻¹ =
        g.inner z (D.gradient f z) (L v) / g.inner z (D.gradient f z) (D.gradient h z) := by
      have hp : g.inner z (D.gradient f z) (D.gradient h z) ≠ 0 :=
        (lt_of_le_of_lt hpair (by linarith)).ne
      field_simp [(hqpos z hzy).ne', hp]
    simpa only [jg] using oA
  rw [gmm]
  exact aAt
end
end
section
noncomputable section
open Set Filter PoincareMT
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
theorem sIp
    (D : aO g) {f : M → ℝ} (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {K : Set M} (hK : Qq K)
    (hreg : ∀ x ∈ K, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ K, l ≤ g.cV x (D.gradient f x) := by
  have zQ : Continuous (fun x => g.inner x (D.gradient f x) (D.gradient f x)) :=
    continuous_iff_continuousAt.mpr (fun x => sIn D (hf x))
  have hnorm : Continuous (fun x => g.cV x (D.gradient f x)) :=
    Real.continuous_sqrt.comp zQ
  have hpos (x : M) (hx : x ∈ K) : 0 < g.cV x (D.gradient f x) := by
    apply Real.sqrt_pos.mpr
    exact g.pos x _ (fun hz =>
      hreg x hx ((jgW D f x).mp hz))
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨1, zero_lt_one, by simp [hKe]⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKn hnorm.continuousOn
    exact ⟨g.cV x (D.gradient f x), hpos x hx, hmin⟩
theorem jgY
    (D : aO g) {f : M → ℝ} (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {U : Set M} (hU : IsOpen U)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b : ℝ} (sW : Qq {x | x ∈ U ∧ f x ∈ Icc a b})
    {K : Set M} (hK : Qq K) (hKU : K ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    (jG : ∀ x ∈ K, a ≤ f x) (j4 : ∀ x ∈ K, f x + T ≤ b) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) (T + δ), Φ (t, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
          (D.aBx f) (Ioo (-δ) (T + δ))) ∧
      ∀ y ∈ V, ∀ t ∈ Icc 0 T, f (Φ (t, y)) = f y + t := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let B : Set M := {x | x ∈ U ∧ f x ∈ Icc a b}
  obtain ⟨L, hL, hBL, hLU⟩ := exists_compact_between sW hU (show B ⊆ U from fun _ h => h.1)
  obtain ⟨l, hl, oR⟩ := D.sIp
    hf hL (fun x hx => hreg x (hLU hx))
  obtain ⟨H, hH, agQ⟩ := D.g72 hf hL
  have hKB : K ⊆ B := by
    intro x hx
    exact ⟨hKU hx, jG x hx, by linarith [j4 x hx]⟩
  have heq : {x | x ∈ interior L ∧ f x ∈ Icc a b} = B := by
    ext x
    exact ⟨fun hx => ⟨hLU (interior_subset hx.1), hx.2⟩,
      fun hx => ⟨hBL hx, hx.2⟩⟩
  obtain ⟨V, δ, Φ, hV, hKV, hVL, hδ, hΦ, oC, amZ, oW⟩ :=
    D.nSp
      isOpen_interior hf.contMDiffOn hl hH
      (fun y hy => oR y (interior_subset hy))
      (fun y hy v _ => (le_abs_self _).trans (agQ y (interior_subset hy) v))
      (heq.symm ▸ sW) hK (hKB.trans hBL) hT jG j4
  exact ⟨V, δ, Φ, hV, hKV, hVL.trans (interior_subset.trans hLU), hδ, hΦ, oC,
    fun y hy => ⟨fun t ht => hLU (interior_subset ((amZ y hy).1 t ht)), (amZ y hy).2⟩,
    fun y hy t ht => (oW y hy t ht).1⟩
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
theorem PoincareMT.aO.sIa
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qc (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qd (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    (hcomplete : PoincareMT.mC g) (p : M)
    {r R T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (aMU : r + T / l ≤ R)
    (hball : {y | g.edist p y ≤ ENNReal.ofReal R} ⊆ U) (t : ℝ) :
    ∃ (V : Set M) (Q : M → M),
      IsOpen V ∧ {y | g.edist p y ≤ ENNReal.ofReal r ∧ f y ∈ Icc (t - T) t} ⊆ V ∧
      V ⊆ U ∧ Qc (𝓡 n) (𝓡 n) ∞ Q V ∧
      (∀ y ∈ V, Q y ∈ U ∧ f (Q y) = t ∧ (f y = t → Q y = y)) ∧
      ∀ y : M, g.edist p y ≤ ENNReal.ofReal r → f y ∈ Icc (t - T) t →
        g.edist y (Q y) ≤ ENNReal.ofReal ((t - f y) / l) ∧
        ∀ v : Qd (𝓡 n) y,
          g.cV (Q y) (mfderiv (𝓡 n) (𝓡 n) Q y v) ≤
            Real.exp ((H / l ^ 2) * (t - f y)) * g.cV y v := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (z : M) (v w : Qd (𝓡 n) z) : ⟪v,w⟫_ℝ = g.inner z v w := rfl
  have hqpos (y : M) (hy : y ∈ U) :
      0 < g.inner y (D.gradient f y) (D.gradient f y) := by
    rw [← hi, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (hl.trans_le (oR y hy))
  obtain ⟨W, δ, Φ, hWo, hKW, hWU, hδ, hΦ, hzero, amZ, hexp⟩ :=
    D.nSl
      hU hf hl hH oR agQ hcomplete p hr hT aMU hball
  let σ : M → ℝ := fun y => t - f y
  let V : Set M := W ∩ σ ⁻¹' Ioo (-δ) (T + δ)
  let Q : M → M := fun y => Φ (σ y, y)
  have hVo : IsOpen V :=
    (continuousOn_const.sub (hf.continuousOn.mono hWU)).isOpen_inter_preimage hWo isOpen_Ioo
  have hKV : {y | g.edist p y ≤ ENNReal.ofReal r ∧ f y ∈ Icc (t - T) t} ⊆ V := by
    rintro y ⟨hy, hfy⟩
    exact ⟨hKW hy, ⟨by dsimp only [σ]; linarith [hfy.2],
      by dsimp only [σ]; linarith [hfy.1]⟩⟩
  have hσd (y : M) (hy : y ∈ W) : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ y :=
    contMDiffAt_const.sub (hf.contMDiffAt (hU.mem_nhds (hWU hy)))
  have hΦd (y : M) (hy : y ∈ V) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (σ y,y) :=
    hΦ.contMDiffAt ((isOpen_Ioo.prod hWo).mem_nhds ⟨hy.2,hy.1⟩)
  have hQd : Qc (𝓡 n) (𝓡 n) ∞ Q V := by
    intro y hy
    exact ((hΦd y hy).comp (f := fun z => (σ z,z)) y
      ((hσd y hy.1).prodMk contMDiffAt_id)).contMDiffWithinAt
  refine ⟨V, Q, hVo, hKV, (fun _ hy => hWU hy.1), hQd, ?_, ?_⟩
  · intro y hy
    refine ⟨(amZ y hy.1).1 _ hy.2, ?_, ?_⟩
    · have he := D.jgT isOpen_Ioo isPreconnected_Ioo
        (fun s hs => (hf.contMDiffAt (hU.mem_nhds ((amZ y hy.1).1 s hs))).mdifferentiableAt (by simp))
        (fun s hs => (hqpos _ ((amZ y hy.1).1 s hs)).ne')
        (amZ y hy.1).2 (show 0 ∈ Ioo (-δ) (T + δ) from ⟨by linarith,by linarith⟩) hy.2
      simpa [Q, σ, hzero y hy.1] using he
    · intro hyt
      change Φ (t-f y,y) = y
      rw [hyt, sub_self, hzero y hy.1]
  intro y hyr hfy
  have hy : y ∈ V := hKV ⟨hyr,hfy⟩
  have hs : σ y ∈ Icc 0 T := ⟨by dsimp only [σ]; linarith [hfy.2],
    by dsimp only [σ]; linarith [hfy.1]⟩
  constructor
  · have aak : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞
        (fun s => Φ (s,y)) (Ioo (-δ) (T+δ)) := by
      apply hΦ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      exact fun s hs => ⟨hs,hy.1⟩
    have hd := D.gmk isOpen_Ioo aak
      (amZ y hy.1).2 hl hs.1
      (fun s hs' => ⟨by linarith [hs'.1], by linarith [hs'.2,hs.2]⟩)
      (fun s hs' => oR _ ((amZ y hy.1).1 s hs'))
    simpa only [hzero y hy.1,sub_zero] using hd
  intro v
  let L := mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ y,z)) y
  let w := v - (⟪D.gradient f y,v⟫_ℝ / ‖D.gradient f y‖ ^ 2) • D.gradient f y
  have hw : mvfderiv (𝓡 n) f y w = 0 := by
    rw [← D.aha, ← hi]
    exact Poincare.InnerProductSpace.kKs _ _
  have hwn : ‖w‖ ≤ ‖v‖ := Poincare.InnerProductSpace.kKt _ _
  have adx : L (D.aBx f y) = D.aBx f (Q y) :=
    Poincare.Manifold.kFB hU hWo
      ((D.kKu hU hf hl oR).of_le (by simp))
      (by linarith : -δ < 0) (by linarith : 0 < T+δ) (hΦ.of_le (by simp))
      hzero (fun z hz => (amZ z hz).1) (fun z hz => (amZ z hz).2) hy.1 hy.2
  have hpair : Qk (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (fun z => (σ z,z)) y := (hσd y hy.1).mdifferentiableAt (by simp) |>.prodMk mdifferentiableAt_id
  have hchain : mfderiv (𝓡 n) (𝓡 n) Q y v =
      (mvfderiv (𝓡 n) σ y v) • D.aBx f (Q y) + L v := by
    have he := congrArg (fun A => A v) (mfderiv_comp (f := fun z => (σ z,z)) y
      ((hΦd y hy).mdifferentiableAt (by simp)) hpair)
    erw [mfderiv_prodMk ((hσd y hy.1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id] at he
    change mfderiv (𝓡 n) (𝓡 n) Q y v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) Φ (σ y,y)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v,v) at he
    rw [mfderiv_prod_eq_add_apply ((hΦd y hy).mdifferentiableAt (by simp)),
      ((amZ y hy.1).2.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hy.2)).hasMFDerivAt.mfderiv] at he
    change mfderiv (𝓡 n) (𝓡 n) Q y v =
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) σ y v) • D.aBx f (Q y) + L v at he
    simpa [mvfderiv, NormedSpace.fromTangentSpace] using he
  have hσv : mvfderiv (𝓡 n) σ y v = -mvfderiv (𝓡 n) f y v := by
    dsimp only [σ]
    rw [mvfderiv_fun_sub mdifferentiableAt_const
      ((hf.contMDiffAt (hU.mem_nhds (hWU hy.1))).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, zero_sub, neg_apply]
  have hw' : w = v - (mvfderiv (𝓡 n) f y v) • D.aBx f y := by
    dsimp only [w, PoincareMT.aO.aBx]
    rw [← D.aha, ← hi, ← hi, real_inner_self_eq_norm_sq, smul_smul, div_eq_mul_inv]
  have hderiv : mfderiv (𝓡 n) (𝓡 n) Q y v = L w := by
    rw [hchain, hσv, hw', map_sub, map_smul, adx, neg_smul]
    module
  rw [hderiv]
  have hsq := (hexp y hy.1 (σ y) hs).2 w hw
  change g.inner (Q y) (L w) (L w) ≤ g.inner y w w * Real.exp (2*(H/l^2)*σ y) at hsq
  rw [← hi, ← hi, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  have he : (Real.exp ((H/l^2)*σ y))^2 = Real.exp (2*(H/l^2)*σ y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hnonneg : 0 ≤ Real.exp ((H/l^2)*σ y) * ‖w‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hnorm : ‖L w‖ ≤ Real.exp ((H/l^2)*σ y) * ‖w‖ := by
    nlinarith [norm_nonneg (L w)]
  exact hnorm.trans (mul_le_mul_of_nonneg_left hwn (Real.exp_pos _).le)
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace Poincare.Geometry.Riemannian.akh
private theorem sBt {n : ℕ} (x y : ajl n) : dist x y ≤ 2 := by
  have hx : ‖(x : Qa ℝ (Fin (n + 1)))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hy : ‖(y : Qa ℝ (Fin (n + 1)))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using y.property
  simpa only [Subtype.dist_eq, dist_eq_norm, hx, hy, one_add_one_eq_two] using
    norm_sub_le (x : EuclideanSpace ℝ (Fin (n + 1))) y
theorem sBu {n : ℕ} (hn : 1 ≤ n)
    (e : Qp (𝓡 n) (𝓡 n) (ajl n) (ajl n) ∞)
    (hinner : ∀ x : ajl n, ∀ v w : Qd (𝓡 n) x,
      (ady n).inner x v w = (ady n).inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)) :
    Isometry e := by
  apply Isometry.of_dist_eq
  intro x y
  have h := (ady n).cN0 (ady n) e hinner x y
  rw [cGd hn, cGd hn] at h
  have ha : Real.arccos (1 - dist x y ^ 2 / 2) =
      Real.arccos (1 - dist (e x) (e y) ^ 2 / 2) := by
    simpa only [ENNReal.toReal_ofReal (Real.arccos_nonneg _)] using
      congrArg ENNReal.toReal h
  have hb (p q : ajl n) : -1 ≤ 1 - dist p q ^ 2 / 2 ∧
      1 - dist p q ^ 2 / 2 ≤ 1 := by
    have hd := sBt p q
    have hd0 := dist_nonneg (x := p) (y := q)
    constructor <;> nlinarith [sq_nonneg (dist p q)]
  have hc := congrArg Real.cos ha
  rw [Real.cos_arccos (hb x y).1 (hb x y).2,
    Real.cos_arccos (hb (e x) (e y)).1 (hb (e x) (e y)).2] at hc
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := e x) (y := e y)]
end Poincare.Geometry.Riemannian.akh
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace Poincare.Geometry.Riemannian.akh
theorem bVK {n : ℕ} (q : ajl n) :
    (chartAt (Qa ℝ (Fin n)) q).target = univ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  exact stereographic'_target (-q)
theorem cer {n : ℕ} (q : ajl n) :
    Qn (𝓡 n) (𝓡 n) ∞ (chartAt (Qa ℝ (Fin n)) q).symm := by
  have h := contMDiffOn_chart_symm (I := 𝓡 n) (x := q) (n := (∞ : ℕ∞ω))
  rw [bVK q] at h
  exact contMDiffOn_univ.mp h
theorem aLa {n : ℕ} (q : ajl n) :
    chartAt (Qa ℝ (Fin n)) q q = 0 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  change (stereographic' n (-q)) q = 0
  simp only [stereographic', OpenPartialHomeomorph.trans_apply]
  rw [stereographic_neg_apply]
  simp
theorem a9O {n : ℕ} (q : ajl n) :
    (chartAt (Qa ℝ (Fin n)) q).symm 0 = q := by
  rw [← aLa q]
  exact (chartAt (Qa ℝ (Fin n)) q).left_inv (mem_chart_source _ _)
theorem sBY {n : ℕ} (q : ajl n) :
    LipschitzWith 1 (fun x : Qa ℝ (Fin n) =>
      ((chartAt (Qa ℝ (Fin n)) q).symm x : Qa ℝ (Fin (n + 1)))) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let c := chartAt (Qa ℝ (Fin n)) q
  let f : ajl n → Qa ℝ (Fin (n + 1)) := Subtype.val
  have hc := cer q
  have hf : Qn (𝓡 n) (𝓡 (n + 1)) ∞ f := contMDiff_coe_sphere
  have hsmooth : Ql ℝ ∞ (f ∘ c.symm) :=
    contMDiff_iff_contDiff.mp (hf.comp hc)
  apply lipschitzWith_of_nnnorm_fderiv_le (hsmooth.differentiable (by simp))
  intro x
  change ‖fderiv ℝ (f ∘ c.symm) x‖ ≤ (1 : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hder : fderiv ℝ (f ∘ c.symm) x =
      (mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm x)).comp
        (mfderiv (𝓡 n) (𝓡 n) c.symm x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hf (c.symm x) |>.mdifferentiableAt (by simp))
      (hc x |>.mdifferentiableAt (by simp))
  have h := (glA q (x := x) le_rfl v).2
  change (ady n).inner (c.symm x)
    (mfderiv (𝓡 n) (𝓡 n) c.symm x v)
    (mfderiv (𝓡 n) (𝓡 n) c.symm x v) ≤ ‖v‖ ^ 2 at h
  rw [buU, PoincareMT.RiemannianMetric.a8E] at h
  have hsq : ‖fderiv ℝ (f ∘ c.symm) x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hder]
    change (@norm (EuclideanSpace ℝ (Fin (n + 1))) _
      ((mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm x))
        ((mfderiv (𝓡 n) (𝓡 n) c.symm x) v))) ^ 2 ≤ ‖v‖ ^ 2
    simpa only [real_inner_self_eq_norm_sq] using h
  simpa only [one_mul] using
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
theorem nPV {n : ℕ} (q : ajl n)
    (x : Qa ℝ (Fin n)) :
    ‖((chartAt (Qa ℝ (Fin n)) q).symm x : Qa ℝ (Fin (n + 1))) - q‖ ≤ ‖x‖ := by
  have h := (sBY q).dist_le_mul x 0
  simpa only [a9O, dist_eq_norm, sub_zero, NNReal.coe_one, one_mul] using h
theorem sBZ {n : ℕ} (p z : ajl n)
    (h : 0 ≤ ⟪(p : Qa ℝ (Fin (n + 1))), z⟫_ℝ) :
    z ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  change z ∈ (stereographic' n (-p)).source
  rw [stereographic'_source]
  intro heq
  have hz : z = -p := mem_singleton_iff.mp heq
  subst z
  have hp := norm_eq_of_mem_sphere p
  change 0 ≤ ⟪(p : EuclideanSpace ℝ (Fin (n + 1))), -(p : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ at h
  simp only [inner_neg_right, real_inner_self_eq_norm_sq, hp] at h
  norm_num at h
theorem nPW {n : ℕ} (p z : ajl n)
    (h : 0 ≤ ⟪(p : Qa ℝ (Fin (n + 1))), z⟫_ℝ) :
    ‖chartAt (Qa ℝ (Fin n)) p z‖ ≤ 2 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  change ‖(stereographic' n (-p)) z‖ ≤ 2
  let v : Qa ℝ (Fin (n + 1)) := -p
  let U : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] Qa ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere (-p))).repr
  change ‖U (stereoToFun v (z : EuclideanSpace ℝ (Fin (n + 1))))‖ ≤ 2
  rw [U.norm_map, stereoToFun_apply, norm_smul]
  have r8 : ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto (z : Qa ℝ (Fin (n + 1)))‖ ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere z] using
      (ℝ ∙ v)ᗮ.norm_orthogonalProjectionOnto_apply_le (z : EuclideanSpace ℝ (Fin (n + 1)))
  have hden : 1 ≤ 1 - innerSL ℝ v (z : Qa ℝ (Fin (n + 1))) := by
    change 1 ≤ 1 - ⟪-(p : EuclideanSpace ℝ (Fin (n + 1))), z⟫_ℝ
    rw [inner_neg_left]
    linarith
  have hc : ‖2 / (1 - innerSL ℝ v (z : Qa ℝ (Fin (n + 1))))‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  exact (mul_le_mul_of_nonneg_left r8 (norm_nonneg _)).trans
    ((mul_one _).le.trans hc)
theorem jfW {n : ℕ} (p q : ajl n)
    (hpq : ‖(q : Qa ℝ (Fin (n + 1))) - p‖ < 1 / 2) :
    ∀ x ∈ Metric.ball (0 : Qa ℝ (Fin n)) (1 / 2),
      (chartAt (Qa ℝ (Fin n)) q).symm x ∈
          (chartAt (Qa ℝ (Fin n)) p).source ∧
        (chartAt (Qa ℝ (Fin n)) p)
          ((chartAt (Qa ℝ (Fin n)) q).symm x) ∈
            Metric.ball (0 : Qa ℝ (Fin n)) 3 := by
  intro x hx
  have hx' : ‖x‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  let z := (chartAt (Qa ℝ (Fin n)) q).symm x
  have hdist : ‖(z : Qa ℝ (Fin (n + 1))) - p‖ < 1 := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (z : EuclideanSpace ℝ (Fin (n + 1))) q p).trans
      (add_le_add (nPV q x) le_rfl)
    linarith
  have hinner : 0 ≤ ⟪(p : Qa ℝ (Fin (n + 1))), z⟫_ℝ := by
    have h := real_inner_le_norm (p : Qa ℝ (Fin (n + 1))) (p - z)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p,
      norm_sub_rev] at h
    nlinarith
  exact ⟨sBZ p z hinner, by
    rw [Metric.mem_ball, dist_zero_right]
    exact (nPW p z hinner).trans_lt (by norm_num)⟩
theorem jfX {n : ℕ} (p q : ajl n)
    (hpq : ‖(q : Qa ℝ (Fin (n + 1))) - p‖ < 1 / 2) :
    ContDiffOn ℝ ∞
      ((chartAt (Qa ℝ (Fin n)) p) ∘
        (chartAt (Qa ℝ (Fin n)) q).symm)
      (Metric.ball (0 : Qa ℝ (Fin n)) (1 / 2)) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_chart (I := 𝓡 n) (x := p)).comp
    (cer q).contMDiffOn
    (fun x hx => (jfW p q hpq x hx).1)
theorem sB2 {n : ℕ} (p q : ajl n)
    (hpq : ‖(q : EuclideanSpace ℝ (Fin (n + 1))) - p‖ < 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 (1 / 2))
    (v w : EuclideanSpace ℝ (Fin n)) :
    let cp := chartAt (EuclideanSpace ℝ (Fin n)) p
    let cq := chartAt (EuclideanSpace ℝ (Fin n)) q
    let f := cp ∘ cq.symm
    (ady n).c7 cp.symm (f x)
        (fderiv ℝ f x v) (fderiv ℝ f x w) =
      (ady n).c7 cq.symm x v w := by
  let cp := chartAt (EuclideanSpace ℝ (Fin n)) p
  let cq := chartAt (EuclideanSpace ℝ (Fin n)) q
  let f := cp ∘ cq.symm
  change (ady n).c7 cp.symm (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) =
    (ady n).c7 cq.symm x v w
  have hf : DifferentiableAt ℝ f x :=
    ((jfX p q hpq).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have heq : cp.symm ∘ f =ᶠ[𝓝 x] cq.symm := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact cp.left_inv (jfW p q hpq y hy).1
  exact (ady n).c7r
    ((cer p (f x)).mdifferentiableAt (by simp)) hf heq v w
theorem sB3 {n : ℕ}
    (p : ajl n) (q : ℕ → ajl n)
    (hpq : ∀ i, ‖(q i : Qa ℝ (Fin (n + 1))) - p‖ < 1 / 2)
    (j : ℕ) :
    ∃ B : ℝ, ∀ i x, x ∈ Metric.ball (0 : Qa ℝ (Fin n)) (1 / 2) →
      ‖iteratedFDeriv ℝ j
        ((chartAt (Qa ℝ (Fin n)) p) ∘
          (chartAt (Qa ℝ (Fin n)) (q i)).symm) x‖ ≤ B := by
  let A := fun i => (ady n).c7
    (chartAt (Qa ℝ (Fin n)) (q i)).symm
  let B := fun _ : ℕ => (ady n).c7
    (chartAt (Qa ℝ (Fin n)) p).symm
  have hs (z : ajl n) : Ql ℝ ∞
      ((ady n).c7
        (chartAt (Qa ℝ (Fin n)) z).symm) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (ady n).aii (cer z x)
  apply PoincareMT.aF4.jfY
    (d := n) (U := Metric.ball 0 (1 / 2)) (V := Metric.ball 0 3)
    (f := fun i => (chartAt (Qa ℝ (Fin n)) p) ∘
      (chartAt (Qa ℝ (Fin n)) (q i)).symm)
    (A := A) (B := B) Metric.isOpen_ball Metric.isOpen_ball Metric.isBounded_ball
    (fun i => (hs (q i)).contDiffOn) (fun _ => (hs p).contDiffOn)
    (fun i => jfX p (q i) (hpq i))
    (by
      intro i x _ v w
      change (ady n).c7
        (chartAt (Qa ℝ (Fin n)) (q i)).symm x v w =
        (ady n).c7
          (chartAt (Qa ℝ (Fin n)) (q i)).symm x w v
      rw [jfV]
      change _ * ⟪v, w⟫_ℝ = _ * ⟪w, v⟫_ℝ
      rw [real_inner_comm v w])
    (by
      intro i x _ v w
      change (ady n).c7
        (chartAt (Qa ℝ (Fin n)) p).symm x v w =
        (ady n).c7
          (chartAt (Qa ℝ (Fin n)) p).symm x w v
      rw [jfV]
      change _ * ⟪v, w⟫_ℝ = _ * ⟪w, v⟫_ℝ
      rw [real_inner_comm v w])
    (a := 16 / (3 ^ 2 + 4) ^ 2) (by norm_num)
    (fun i x hx v => (glA (q i) (r := 3)
      (by have hh : ‖x‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
          linarith) v).1)
    (fun i x hx v => (glA p (r := 3)
      (show ‖x‖ ≤ 3 from
        (show ‖x‖ < 3 from by simpa only [Metric.mem_ball, dist_zero_right] using hx).le) v).1)
    (fun m => ?_)
    (fun i x hx => (jfW p (q i) (hpq i) x hx).2)
    (fun i x hx v w => sB2 p (q i) (hpq i) hx v w) j
  obtain ⟨C, _, hC⟩ := sBX n m 3
  refine ⟨C, ?_, ?_⟩
  · intro i x hx
    exact hC (q i) x (by
      have hh : ‖x‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      linarith)
  · intro i x hx
    apply hC p x
    exact (show ‖x‖ < 3 from by simpa only [Metric.mem_ball, dist_zero_right] using hx).le
end Poincare.Geometry.Riemannian.akh
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jhW
    {D : aO g} {f : M → ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) :
    Qf (deriv (f ∘ γ)) 0 t := by
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  let c := extChartAt (𝓡 n) p
  let F := f ∘ c.symm
  have hF (x : Qa ℝ (Fin n)) (hx : x ∈ c.target) :
      Qi ℝ ∞ F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf (c.symm x)).comp x
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hx).contMDiffAt
        (extChartAt_target_mem_nhds' hx))
  have fO : ∀ᶠ u in 𝓝 t,
      Qf (f ∘ γ) (fderiv ℝ F (q u) (w u)) u := by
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
  have hcancel := D.gmn p hqt.2.1 (hf _) (w t) (w t)
  rw [hzero] at hcancel
  have hvalue : fderiv ℝ (fderiv ℝ F) (q t) (w t) (w t) -
      fderiv ℝ F (q t)
        (ajp (g.c7 c.symm) (q t) (w t) (w t)) = 0 := by
    simpa only [abq.cem] using hcancel.symm
  have faP : Qf (fun u => fderiv ℝ F (q u) (w u)) 0 t := by
    rw [← hvalue]
    simpa +instances only [Function.comp_def, map_neg, ← sub_eq_add_neg] using aaL
  exact faP.congr_of_eventuallyEq (fO.mono fun _ hu => hu.deriv)
theorem sWb
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (hγ : g.og γ univ) (t : ℝ) :
    deriv (f ∘ γ) t = deriv (f ∘ γ) 0 := by
  exact isOpen_univ.is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
    (fun u _ => (jhW hf hzero hγ
      (mem_univ u)).differentiableAt.differentiableWithinAt)
    (fun u _ => (jhW hf hzero hγ
      (mem_univ u)).deriv) (mem_univ t) (mem_univ 0)
theorem sWc [T3Space M]
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hunit : aJ6 D f)
    (hzero : aIC D f) (hγ : g.og γ univ)
    (oC : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = D.gradient f (γ 0)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = D.gradient f (γ t) := by
  have hγs := gnR hγ
  have hd (u : ℝ) : deriv (f ∘ γ) u =
      mvfderiv (𝓡 n) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) := by
    have heq := congrArg (fun L => L 1) (mfderiv_comp u
      ((hf (γ u)).mdifferentiableAt (by simp)) ((hγs u).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    exact heq
  have hdf0 : deriv (f ∘ γ) 0 = 1 := by
    rw [hd, oC, ← D.aha]
    exact hunit _
  have hpair : g.inner (γ t) (D.gradient f (γ t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 := by
    rw [D.aha, ← hd, sWb hf hzero hγ t, hdf0]
  have oM : g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 := by
    have heq := isOpen_univ.is_const_of_deriv_eq_zero
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
      (fun u _ => (hγ.b8X (mem_univ u)).differentiableAt
        |>.differentiableWithinAt)
      (fun u _ => (hγ.b8X (mem_univ u)).deriv)
      (mem_univ t) (mem_univ 0)
    rw [heq, oC, cV, hunit, Real.sqrt_one]
  have hnorm : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 := Real.sqrt_eq_one.mp oM
  by_contra hne
  have hpos := g.pos (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 - D.gradient f (γ t)) (sub_ne_zero.mpr hne)
  have hsymm := g.symm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) (D.gradient f (γ t))
  simp only [map_sub, sub_apply] at hpos
  rw [hnorm, hsymm, hpair, hunit] at hpos
  norm_num at hpos
end PoincareMT.RiemannianMetric
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
noncomputable def bdu (D : aO g)
    (e₁ e₂ Z : (x : S) → Qd (𝓡 2) x) (x : S) : ℝ :=
  g.inner x (D.aiR Z e₁ x) (e₂ x)
lemma gm3 (D : aO g)
    (X : (x : S) → Qd (𝓡 2) x)
    {e : (x : S) → Qd (𝓡 2) x} {x : S}
    (he : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e) x)
    (hunit : ∀ᶠ y in 𝓝 x, g.inner y (e y) (e y) = 1) :
    g.inner x (e x) (D.aiR X e x) = 0 := by
  have h := D.mvfderiv_inner X (he.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  rw [Poincare.aMc hunit, mvfderiv_const] at h
  simp only [zero_apply] at h
  rw [g.symm x (D.aiR X e x) (e x)] at h
  linarith
private lemma n2v (D : aO g)
    (X Y : (x : S) → Qd (𝓡 2) x)
    {e₁ e₂ : (x : S) → Qd (𝓡 2) x} {x : S}
    (he₁ : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) x)
    (he₂ : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) x)
    (a6p : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₁ y) = 1)
    (a8I : ∀ᶠ y in 𝓝 x, g.inner y (e₂ y) (e₂ y) = 1)
    (horth : g.inner x (e₁ x) (e₂ x) = 0) :
    g.inner x (D.aiR X e₁ x)
      (D.aiR Y e₂ x) = 0 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (Qd (𝓡 2) x) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hne₁ : e₁ x ≠ 0 := by
    intro hzero
    have h := a6p.self_of_nhds
    simp [hzero] at h
  have hne₂ : e₂ x ≠ 0 := by
    intro hzero
    have h := a8I.self_of_nhds
    simp [hzero] at h
  have hspan : D.aiR X e₁ x ∈ ℝ ∙ (e₂ x) :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hne₁ hne₂
      (D.gm3 X he₁ a6p) horth
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspan
  rw [← ha]
  simp only [map_smul, smul_apply, smul_eq_mul,
    D.gm3 Y he₂ a8I, mul_zero]
theorem nUG
    (D : aO g) {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U)
    {e₁ e₂ X Y : (x : S) → Qd (𝓡 2) x}
    (he₁ : Qc (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Qc (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (a6p : ∀ y ∈ U, g.inner y (e₁ y) (e₁ y) = 1)
    (a8I : ∀ y ∈ U, g.inner y (e₂ y) (e₂ y) = 1)
    (horth : ∀ y ∈ U, g.inner y (e₁ y) (e₂ y) = 0)
    (hX : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% X) x)
    (hY : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Y) x) :
    D.jW x (X x) (Y x) (e₂ x) (e₁ x) =
      mvfderiv (𝓡 2) (D.bdu e₁ e₂ Y) x (X x) -
        mvfderiv (𝓡 2) (D.bdu e₁ e₂ X) x (Y x) -
        D.bdu e₁ e₂ (mlieBracket (𝓡 2) X Y) x := by
  have hn7 := he₁.contMDiffAt (hU.mem_nhds hx)
  have jkY := he₂.contMDiffAt (hU.mem_nhds hx)
  have hu₁ : ∀ᶠ y in 𝓝 x, g.inner y (e₁ y) (e₁ y) = 1 := by
    filter_upwards [hU.mem_nhds hx] with y hy using a6p y hy
  have hu₂ : ∀ᶠ y in 𝓝 x, g.inner y (e₂ y) (e₂ y) = 1 := by
    filter_upwards [hU.mem_nhds hx] with y hy using a8I y hy
  have hXY := D.n2v X Y hn7 jkY hu₁ hu₂
    (horth x hx)
  have hYX := D.n2v Y X hn7 jkY hu₁ hu₂
    (horth x hx)
  have h₁ := D.mvfderiv_inner X
    ((D.aPr hY hn7).mdifferentiableAt (by simp))
    (jkY.mdifferentiableAt (by simp))
  have h₂ := D.mvfderiv_inner Y
    ((D.aPr hX hn7).mdifferentiableAt (by simp))
    (jkY.mdifferentiableAt (by simp))
  rw [hYX, add_zero] at h₁
  rw [hXY, add_zero] at h₂
  unfold bdu
  rw [h₁, h₂, jW,
    ← D.jjP hX hY hn7]
  simp only [abO, aiR, map_sub, sub_apply]
  rfl
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem c7i (D : aO g) :
    vX D.v9 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 3, 1] (by decide)
  have h := (D.enb.perm σ).ak7 (g := g)
  convert h using 1
  funext x v
  rfl
theorem atH (D : aO g) :
    Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  intro x
  have h := (D.c7i.ak7 (g := g)).ceh
    (x := x) (X := fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  convert h using 1
  funext y
  unfold RiemannianMetric.ak7 aF
  apply Finset.sum_congr rfl
  intro i _
  rfl
theorem ayr (D : aO g) :
    Continuous D.aF :=
  D.atH.continuous
end PoincareMT.aO
end
section
noncomputable section
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace Poincare.Manifold.dfz
private abbrev E2 := Qa ℝ (Fin 2)
private abbrev E3 := Qa ℝ (Fin 3)
private abbrev S2 := PoincareMT.aZ
def bua (p : S2) : Qo S2 E2 := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  exact stereographic' 2 (-p)
@[simp] theorem afwo (p : S2) :
    (bua p).source = {-p}ᶜ := by
  simp [bua]
@[simp] theorem qCI (p : S2) :
    (bua p).target = univ := by
  simp [bua]
theorem iJ7 (p : S2) :
    bua p ∈ maximalAtlas (𝓡 2) ∞ S2 := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨-p, rfl⟩
@[simp] theorem z3N (p : S2) : bua p p = 0 := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have h (q : S2) : stereographic' 2 q (-q) = 0 := by
    simp [stereographic', stereographic_apply_neg]
  simpa only [bua, neg_neg] using h (-p)
@[simp] theorem afwp (p : S2) : (bua p).symm 0 = p := by
  have hp : p ∈ (bua p).source := by
    simpa using ne_neg_of_mem_unit_sphere ℝ p
  simpa only [z3N] using (bua p).left_inv hp
theorem z3D
    (d : Qp (𝓡 2) (𝓡 2) S2 S2 ∞) (p : S2) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : E2 ≃L[ℝ] E2,
      ∃ K : Set S2, Qq K ∧ K ⊆ {-d p}ᶜ ∧
      ∃ Φ : ℝ → Qp (𝓡 2) (𝓡 2) S2 S2 ∞,
      (∀ q, Φ 0 q = q) ∧
      Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × S2 => Φ z.1 z.2) ∧
      (∀ t q, q ∉ K → Φ t q = q) ∧
      ∀ x ∈ closedBall (0 : E2) r,
        Φ 1 (d ((bua p).symm x)) = (bua (d p)).symm (L x) := by
  let c := bua p
  let b := bua (d p)
  let e := c.symm.trans d.toHomeomorph.toOpenPartialHomeomorph
  have hc := iJ7 p
  have hb := iJ7 (d p)
  have he : Qc (𝓡 2) (𝓡 2) ∞ e e.source := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun x => d (c.symm x)) e.source
    exact d.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
  have hei : Qc (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
    change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun x => c (d.symm x)) e.target
    exact (contMDiffOn_of_mem_maximalAtlas hc).comp
      d.symm.contMDiff.contMDiffOn inter_subset_right
  obtain ⟨r, hr, L, K, hK, hKb, Φ, hΦ0, hΦs, bJO, _, hΦ⟩ :=
    kG.mpn e b.symm he hei
      (contMDiffOn_symm_of_mem_maximalAtlas hb)
      (contMDiffOn_of_mem_maximalAtlas hb)
      (by simp [e, c])
      (by simp [b]) (by simp [e, c, b])
  exact ⟨r, hr, L, K, hK, by simpa [b] using hKb, Φ, hΦ0, hΦs, bJO, hΦ⟩
end Poincare.Manifold.dfz
end
end
section
open scoped Manifold ContDiff
namespace Poincare.Manifold.dfz
open Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "v₀" => (!₂[(1 : ℝ), 0] : E₂)
theorem z15
    (g : Qp (𝓡 2) (𝓡 2)
      (Qa ℝ (Fin 2)) (Qa ℝ (Fin 2)) ∞)
    {K : Set (Qa ℝ (Fin 2))} (hK : Qq K)
    (hfix : ∀ x, x ∉ K → g x = x) :
    ∃ F : ℝ → Qp (𝓡 2) (𝓡 2)
        (Qa ℝ (Fin 2)) (Qa ℝ (Fin 2)) ∞,
      Ql ℝ ∞
        (fun z : ℝ × Qa ℝ (Fin 2) => F z.1 z.2) ∧
      (∀ x, F 0 x = x) ∧ (∀ x, F 1 x = g x) ∧
      ∃ S : Set (Qa ℝ (Fin 2)), Qq S ∧
        ∀ t x, x ∉ S → F t x = x := by
  classical
  have hv : v₀ ≠ 0 := by
    intro h
    have := congrArg (fun x : E₂ => x 0) h
    norm_num at this
  obtain ⟨H, hH, frP, hH0, hH1, R, hR, hKR, auH⟩ :=
    z1H g hK hfix hv
  let A := R + 1
  have hA : 0 < A := by dsimp [A]; linarith
  have o9 (p : ℝ) (x : E₂)
      (hx : x 0 ≤ -A ∨ A ≤ x 0 ∨ x 1 ≤ -A ∨ A ≤ x 1) : H (p, x) = v₀ := by
    apply auH p x
    have h0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    dsimp only [A] at hx
    rcases hx with hx | hx | hx | hx <;>
      linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
  obtain ⟨Φ, hΦ, hiΦ, hdΦ, hcΦ, _⟩ :=
    Poincare.ODE.Flow.z3H hH
      (isCompact_closedBall (0 : E₂) R) (fun p x hx => auH p x
        (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx))
  obtain ⟨D, hD, hDi, dFo⟩ :=
    z1K hH frP o9 hΦ hiΦ hdΦ hcΦ
  have hD0 (x : E₂) : D 0 x = x := by
    rw [dFo]
    have hid := qBX (Diffeomorph.refl (𝓡 2) E₂ ∞)
      (L := -A) (fun _ => rfl) (hiΦ 0)
      (fun y t => by simpa [hH0] using hdΦ 0 y t) x
    exact hid
  have z3I (y : ℝ) : g (!₂[-A, y]) = !₂[-A, y] := by
    apply hfix
    intro hyK
    have hnorm : ‖(!₂[-A, y] : E₂)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hKR hyK
    have jU := PiLp.norm_apply_le (!₂[-A, y] : E₂) (0 : Fin 2)
    simp only [Matrix.cons_val_zero, norm_neg, Real.norm_eq_abs, abs_of_pos hA] at jU
    dsimp only [A] at jU
    linarith
  have hD1 (x : E₂) : D 1 x = g x := by
    rw [dFo]
    exact qBX g z3I (hiΦ 1)
      (fun y t => by simpa only [hH1] using hdΦ 1 y t) x
  have j9k (p : ℝ) (x : E₂)
      (hx : x 0 ≤ -A ∨ x 1 ≤ -A ∨ A ≤ x 1) : D p x = x := by
    rw [dFo]
    apply z1I
      (hH.comp (contDiff_const.prodMk contDiff_id))
      (fun y hy => o9 p y (by rcases hy with hy | hy; exact Or.inl hy; exact Or.inr (Or.inr hy)))
      (hiΦ p) (hdΦ p) hx
  obtain ⟨σ, ρ, κ, hsσ, hsρ, hsκ, mD, a6u, afwn, hκρ, hρκ, aLe, hout⟩ :=
    z1A hH frP (by linarith : -A < A)
      o9 hΦ hiΦ hdΦ hcΦ
  let shift : ℝ × ℝ → ℝ := fun z => 2 * A - σ z
  have z3J : Ql ℝ ∞ shift := contDiff_const.sub hsσ
  have qCK (p y : ℝ) (hy : y ≤ -A ∨ A ≤ y) : shift (p, y) = 0 ∧ ρ (p, y) = y := by
    obtain ⟨hρ, hσ⟩ := hout p y hy
    constructor
    · dsimp only [shift]
      rw [hσ]
      ring
    · exact hρ
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -A) (b := A))).exists_bound_of_continuousOn
    (hsσ.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-A) A))
  let Q := max C (2 * A)
  have b1y (p : ℝ) (hp : p ∈ Set.Icc 0 1) (y : ℝ) : σ (p, y) ≤ Q := by
    by_cases hy : y ∈ Set.Icc (-A) A
    · exact (le_abs_self _).trans ((hC (p, y) ⟨hp, hy⟩).trans (le_max_left _ _))
    · have aoF : y ≤ -A ∨ A ≤ y := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      rw [(hout p y aoF).2]
      dsimp only [Q]
      linarith [le_max_right C (2 * A)]
  have htail (p : ℝ) (hp : p ∈ Set.Icc 0 1) (x : E₂) (hx : Q ≤ x 0) :
      D p x = !₂[x 0 + shift (p, x 1), ρ (p, x 1)] := by
    have acX := Poincare.ODE.Plane.qCL
      (hH.comp (contDiff_const.prodMk contDiff_id)) (hdΦ p (!₂[-A, x 1]))
      (fun y hy => o9 p y (Or.inr (Or.inl hy)))
      (a := σ (p, x 1)) (by rw [mD]; simp)
      (x 0 + A - σ (p, x 1)) (by linarith [b1y p hp (x 1)])
    rw [mD] at acX
    rw [dFo]
    convert acX using 1
    · congr 1
      ring
    · ext i
      fin_cases i <;> simp [shift]
      ring
  have z3K (y : ℝ) : g (!₂[A, y]) = !₂[A, y] := by
    apply hfix
    intro hyK
    have hnorm : ‖(!₂[A, y] : E₂)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hKR hyK
    have jU := PiLp.norm_apply_le (!₂[A, y] : E₂) (0 : Fin 2)
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos hA] at jU
    dsimp only [A] at jU
    linarith
  have j6 (p : ℝ) (hp : ∀ y, D p (!₂[A, y]) = !₂[A, y]) (y : ℝ) :
      shift (p, y) = 0 ∧ ρ (p, y) = y := by
    have hright : Φ p (A - -A) (!₂[-A, y]) = !₂[A, y] := by
      simpa only [dFo, Matrix.cons_val_zero, Matrix.cons_val_one] using hp y
    obtain ⟨t, _, hu⟩ := Poincare.ODE.Plane.qCM
      (hH.comp (contDiff_const.prodMk contDiff_id)) (frP p) (o9 p)
      (hdΦ p (!₂[-A, y]))
    have hσ : σ (p, y) = A - -A :=
      (hu _ (congrArg (fun x : E₂ => x 0) (mD p y))).trans
        (hu _ (congrArg (fun x : E₂ => x 0) hright)).symm
    have hρ : ρ (p, y) = y := by
      have hc := mD p y
      rw [hσ, hright] at hc
      exact (congrArg (fun x : E₂ => x 1) hc).symm
    refine ⟨?_, hρ⟩
    dsimp only [shift]
    rw [hσ]
    ring
  have ceR := j6 0 (fun y => hD0 (!₂[A, y]))
  have c13 := j6 1 (fun y => (hD1 (!₂[A, y])).trans (z3K y))
  obtain ⟨F, hF, hF0, hF1, S, hS, z3L⟩ :=
    z1q D hD
      (fun p _ x hx => j9k p x hx) shift ρ κ z3J hsκ
      (fun p _ y => hκρ p y)
      (fun p _ y => z1E hsρ hsκ hρκ aLe p y)
      (fun p _ y hy => (qCK p y hy).1)
      (fun p _ y hy => (qCK p y hy).2)
      (fun y => (ceR y).1) (fun y => (c13 y).1)
      (fun y => (ceR y).2) (fun y => (c13 y).2) htail
  exact ⟨F, hF, fun x => (hF0 x).trans (hD0 x), fun x => (hF1 x).trans (hD1 x),
    S, hS, z3L⟩
end Poincare.Manifold.dfz
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E A H M : Type*} [Qj E] [Qm Real E]
  [FiniteDimensional Real E] [Qj A] [Qm Real A]
  [Qb H] [Qb M] [Qe H M] [T2Space M]
  {I : ModelWithCorners Real A H}
theorem qpQ
    (e d : Qo E M)
    (he : Qc 𝓘(Real, E) I ∞ e e.source)
    (hei : Qc I 𝓘(Real, E) ∞ e.symm e.target)
    (hd : Qc 𝓘(Real, E) I ∞ d d.source)
    (hdi : Qc I 𝓘(Real, E) ∞ d.symm d.target)
    {r : Real} (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ e.source)
    (hd0 : (0 : E) ∈ d.source) (hcenter : e 0 = d 0) :
    ∃ L : E ≃L[Real] E, MapsTo L (closedBall (0 : E) r) d.source ∧
      ∃ K : Set M, Qq K ∧ K ⊆ e.target ∪ d.target ∧
      ∃ dQ : Real -> Qp I I M M ∞,
      (∀ x, dQ 0 x = x) ∧
      Qn (𝓘(Real, Real).prod I) I ∞ (fun p : Real × M => dQ p.1 p.2) ∧
      (∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ x ∈ closedBall (0 : E) r, dQ 1 (e x) = d (L x) := by
  have he0 : (0 : E) ∈ e.source := hball (mem_closedBall_self hr.le)
  obtain ⟨rho, jD, B, KQ, hKQ, zGy, Q, hQ0, hQs, a16, hBd, hQ⟩ :=
    mpn e d he hei hd hdi he0 hd0 hcenter
  let c := min 1 (rho / r)
  have hc : 0 < c := lt_min zero_lt_one (div_pos jD hr)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcr : c * r ≤ rho := (le_div_iff₀ hr).mp (min_le_right _ _)
  have hcx (x : E) (hx : x ∈ closedBall (0 : E) r) : c • x ∈ closedBall (0 : E) rho := by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hx hc.le).trans hcr
  obtain ⟨KP, hKP, zGz, P, hP0, hPs, ba3, hP⟩ :=
    zGA e he hei hr hc hc1 hball
  let C : E ≃L[Real] E := (LinearEquiv.smulOfNeZero Real E c hc.ne').toContinuousLinearEquiv
  let L := C.trans B
  let dQ : Real -> Qp I I M M ∞ := fun t => (P t).trans (Q t)
  refine ⟨L, (fun x hx => hBd (hcx x hx)), KP ∪ KQ, hKP.union hKQ,
    union_subset_union zGz zGy, dQ, ?_, ?_, ?_, ?_⟩
  · intro x
    change Q 0 (P 0 x) = x
    rw [hP0, hQ0]
  · exact hQs.comp (contMDiff_fst.prodMk hPs)
  · intro t x hx
    change Q t (P t x) = x
    rw [ba3 t x (fun h => hx (Or.inl h)), a16 t x (fun h => hx (Or.inr h))]
  · intro x hx
    change Q 1 (P 1 (e x)) = d (B (c • x))
    have hP1 : P 1 (e x) = e (c • x) := by
      simpa only [one_mul, Real.exp_log hc] using
        hP 1 (show (1 : Real) ∈ Icc 0 1 by simp) x hx
    rw [hP1, hQ _ (hcx x hx)]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zGD
    {v : E3} (hv : ‖v‖ = 1) (c : Real)
    {r R : Real} (hr : 0 < r) (hrR : r < R)
    {U : Set (Real ∙ v)ᗮ} (hU : IsOpen U)
    (f : Real × S1 -> (Real ∙ v)ᗮ)
    (hf : Qn (𝓘(Real, Real).prod (𝓡 1)) 𝓘(Real, (Real ∙ v)ᗮ) ∞ f)
    (hemb : ∀ t ∈ Icc (-r) r, _root_.Manifold.IsSmoothEmbedding
      (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞ (fun p : S1 => f (t, p)))
    (htrace : ∀ t ∈ Icc (-r) r, ∀ p : S1, f (t, p) ∈ U) :
    ∃ K : Set E3, Qq K ∧
      K ⊆ {x | |inner Real v x - c| ≤ R ∧
        (Real ∙ v)ᗮ.orthogonalProjectionOnto x ∈ U} ∧
      ∃ F : Qp (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x, inner Real v (F x) = inner Real v x) ∧
        (∀ x, inner Real v x = c -> F x = x) ∧
        (∀ x ∉ K, F x = x) ∧
        ∀ t ∈ Icc (-r) r, ∀ p : S1,
          F ((c + t) • v + (f (0, p) : E3)) = (c + t) • v + (f (t, p) : E3) := by
  let J : (Real ∙ v)ᗮ ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simp [heq] at hv)).repr
  let g : Real × S1 -> E2 := fun z => J (f z)
  have hg : Qn (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ g :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp hf
  have bDG (t : Real) (ht : t ∈ Icc (-r) r) :
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun p : S1 => g (t, p)) := by
    have hs := (hemb t ht).contMDiff
    apply Poincare.Geometry.Manifold.bj0
      (J.toContinuousLinearEquiv.contDiff.contMDiff.comp hs)
      (J.injective.comp (hemb t ht).isEmbedding.injective)
    intro p
    have hJ : Qn 𝓘(Real, (Real ∙ v)ᗮ) (𝓡 2) ∞ J.toContinuousLinearEquiv :=
      J.toContinuousLinearEquiv.contDiff.contMDiff
    change Function.Injective (mfderiv (𝓡 1) (𝓡 2)
      (J.toContinuousLinearEquiv ∘ (fun q => f (t, q))) p)
    rw [mfderiv_comp p (hJ.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) p)]
    exact (J.toContinuousLinearEquiv.toDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) (f (t, p))).injective.comp
      (((hemb t ht).isImmersion.isImmersionAt p).drR
        (by simp))
  obtain ⟨S, hS, hSU, G, hGt, aoQ, atp, hG⟩ :=
    zGE hr hrR
      (J.toHomeomorph.isOpenMap _ hU) g hg bDG
      (fun t ht p => mem_image_of_mem J (htrace t ht p))
  let A := ((ContinuousLinearEquiv.refl Real Real).prodCongr
    J.symm.toContinuousLinearEquiv).trans (Poincare.Geometry.Euclidean.aDg hv)
  let T : Qp (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toEquiv := Equiv.addRight (c • v)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let D := A.toDiffeomorph.trans T
  have hD (z : Real × E2) : D z = (c + z.1) • v + (J.symm z.2 : E3) := by
    change z.1 • v + (J.symm z.2 : E3) + c • v = _
    rw [add_smul]
    abel
  have ju (z : Real × E2) : inner Real v (D z) = c + z.1 := by
    rw [hD]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J.symm z.2).property]
  have r8 (z : Real × E2) :
      (Real ∙ v)ᗮ.orthogonalProjectionOnto (D z) = J.symm z.2 := by
    rw [hD, map_add, map_smul]
    have hv0 : (Real ∙ v)ᗮ.orthogonalProjectionOnto v = 0 := by
      apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      simpa only [Submodule.orthogonal_orthogonal] using Submodule.mem_span_singleton_self v
    simp [hv0]
  let K := D '' (closedBall (0 : Real) R ×ˢ S)
  let F := (D.symm.trans G).trans D
  refine ⟨K, ((isCompact_closedBall 0 R).prod hS).image D.contMDiff.continuous,
    ?_, F, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [ju, add_sub_cancel_left]
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hz.1
    · rw [r8]
      obtain ⟨y, hy, heq⟩ := hSU hz.2
      change J y = z.2 at heq
      simpa only [← heq, J.symm_apply_apply] using hy
  · intro x
    change inner Real v (D (G (D.symm x))) = inner Real v x
    rw [ju, hGt, ← ju, D.apply_symm_apply]
  · intro x hx
    have hz : (D.symm x).1 = 0 := by
      have h := ju (D.symm x)
      rw [D.apply_symm_apply, hx] at h
      linarith
    change D (G (D.symm x)) = x
    have hp : D.symm x = (0, (D.symm x).2) := Prod.ext hz rfl
    rw [hp, aoQ, ← hp, D.apply_symm_apply]
  · intro x hx
    have hnot : D.symm x ∉ closedBall (0 : Real) R ×ˢ S := by
      intro hin
      exact hx ⟨D.symm x, hin, D.apply_symm_apply x⟩
    change D (G (D.symm x)) = x
    rw [atp _ hnot, D.apply_symm_apply]
  · intro t ht p
    have hDg (s : Real) : D (t, g (s, p)) = (c + t) • v + (f (s, p) : E3) := by
      rw [hD]
      simp [g]
    rw [← hDg 0]
    change D (G (D.symm (D (t, g (0, p))))) = _
    rw [D.symm_apply_apply, hG t ht p, hDg t]
end Poincare.Manifold.kG
end
end
