/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import PoincareCore.Part153
import PoincareCore.Part154
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => IsCompact
local notation:max "Qe" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qe Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem mwa {v : E3} (hv : ‖v‖ = 1) (y : E3) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 =
      ‖y‖ ^ 2 - inner Real v y ^ 2 := by
  have hvv : inner Real v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  change ‖((Hemisphere.Plane v).orthogonalProjectionOnto y : E3)‖ ^ 2 = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton Real hv, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hvv, real_inner_comm y v, real_inner_self_eq_norm_sq]
  ring
private theorem qyE (z t k : Real) (hk : k ≠ 0)
    (hden : t ^ 2 + z ≠ 0) :
    bpl (k ^ 2 * z) (k * t) = k ^ 2 * bpl z t := by
  have harg : 4 * (k * t) ^ 2 / ((k * t) ^ 2 + k ^ 2 * z) =
      4 * t ^ 2 / (t ^ 2 + z) := by
    rw [show (k * t) ^ 2 + k ^ 2 * z = k ^ 2 * (t ^ 2 + z) by ring]
    field_simp
  unfold bpl
  rw [harg]
  ring
private theorem j0C {v : E3} (hv : ‖v‖ = 1) (p : S2) :
    aKu v p ^ 2 *
      bpl (‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2)
        (inner Real v (p : E3)) = 1 := by
  let u := inner Real v (p : E3)
  let z := ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2
  have hz : z = 1 - u ^ 2 := by
    change ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2 =
      1 - inner Real v (p : E3) ^ 2
    rw [mwa hv]
    simp
  have hden : u ^ 2 + z = 1 := by rw [hz]; ring
  have hr : aKu v p = (Real.sqrt (bpl z u))⁻¹ := by
    unfold aKu
    change (Real.sqrt ((1 - Real.smoothTransition (4 * u ^ 2 - 2)) * (1 - u ^ 2) +
      Real.smoothTransition (4 * u ^ 2 - 2) * u ^ 2))⁻¹ = _
    congr 2
    unfold bpl
    rw [hden, div_one, hz]
    ring
  have hp : 0 < bpl z u := by
    have := ciu v p
    rw [hr] at this
    exact Real.sqrt_pos.mp (inv_pos.mp this)
  change aKu v p ^ 2 * bpl z u = 1
  rw [hr, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
theorem zRT {v : E3} (hv : ‖v‖ = 1) (p : S2) :
    bpl
      (‖(Hemisphere.Plane v).orthogonalProjectionOnto
        (aKu v p • (p : E3))‖ ^ 2)
      (inner Real v (aKu v p • (p : E3))) = 1 := by
  rw [map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (ciu v p), mul_pow, inner_smul_right,
    qyE _ _ _ (ciu v p).ne']
  · exact j0C hv p
  · rw [mwa hv]
    simp
theorem qyF
    {v y : E3} (hv : ‖v‖ = 1) (hy : y ≠ 0) :
    y ∈ ah3 v ↔
      0 ≤ inner Real v y ∧
        bpl (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2)
          (inner Real v y) = 1 := by
  constructor
  · intro h
    refine ⟨cUy h, ?_⟩
    obtain ⟨p, hp, rfl⟩ := h
    exact zRT hv p
  · rintro ⟨ht, heq⟩
    let n := ‖y‖
    have hn : 0 < n := norm_pos_iff.mpr hy
    let p : S2 := ⟨n⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn)]
      exact inv_mul_cancel₀ hn.ne'⟩
    have hp : n • (p : E3) = y := by
      change n • (n⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hsource := j0C hv p
    have hnorm : inner Real v (p : E3) ^ 2 +
        ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2 ≠ 0 := by
      rw [mwa hv]
      simp
    rw [← hp, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hn, mul_pow,
      inner_smul_right, qyE _ _ _ hn.ne' hnorm] at heq
    have b5n : bpl
        (‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2)
        (inner Real v (p : E3)) ≠ 0 := by
      intro hd
      rw [hd, mul_zero] at hsource
      norm_num at hsource
    have hr : aKu v p = n := by
      have hsq := mul_right_cancel₀ b5n (hsource.trans heq.symm)
      nlinarith [ciu v p]
    refine ⟨p, ?_, ?_⟩
    · change 0 ≤ inner Real v (n⁻¹ • y)
      rw [inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hn.le) ht
    change aKu v p • (p : E3) = y
    rw [hr]
    exact hp
theorem j79
    {v y : E3} (hv : ‖v‖ = 1)
    (hy : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ < 1) :
    y ∈ ah3 v ↔
      inner Real v y =
        bYq (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2) := by
  have hz : 0 ≤ ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 := sq_nonneg _
  have hz1 : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto y)]
  by_cases hy0 : y = 0
  · subst y
    have hnot : (0 : E3) ∉ ah3 v := by
      rintro ⟨p, hp, heq⟩
      have := congrArg norm heq
      simp [norm_smul, abs_of_pos (ciu v p),
        (ciu v p).ne'] at this
    simp [hnot, mwb (by norm_num : (0 : Real) ≤ 1 / 3)]
  rw [qyF hv hy0]
  constructor
  · rintro ⟨ht, heq⟩
    exact (mwf hz hz1 ht heq).symm
  · intro heq
    rw [heq]
    exact iJo hz hz1
theorem j8o
    {v y : E3} (hv : ‖v‖ = 1)
    (hy : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1) :
    y ∈ ah3 v ↔ inner Real v y ∈ Icc (0 : Real) 1 := by
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  rw [qyF hv hy0, hy, one_pow]
  constructor
  · rintro ⟨ht, heq⟩
    refine ⟨ht, ?_⟩
    by_contra hn
    have ht1 : 1 < inner Real v y := lt_of_not_ge hn
    have ht2 : 1 < inner Real v y ^ 2 := by nlinarith
    have hd : 0 < inner Real v y ^ 2 + 1 := by positivity
    have ha : 0 < 4 * inner Real v y ^ 2 / (inner Real v y ^ 2 + 1) - 2 := by
      apply sub_pos.mpr
      apply (lt_div_iff₀ hd).mpr
      nlinarith
    have hp := mul_pos (Real.smoothTransition.pos_of_pos ha) (sub_pos.mpr ht2)
    unfold bpl at heq
    linarith
  · rintro ⟨ht, ht1⟩
    refine ⟨ht, ?_⟩
    have hd : 0 < inner Real v y ^ 2 + 1 := by positivity
    have ha : 4 * inner Real v y ^ 2 / (inner Real v y ^ 2 + 1) - 2 ≤ 0 := by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ hd).mpr
      nlinarith
    simp [bpl, Real.smoothTransition.zero_of_nonpos ha]
theorem qyD
    {v y : E3} (hv : ‖v‖ = 1) :
    y ∈ ah3 v ↔
      (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1 ∧
        inner Real v y ∈ Icc (0 : Real) 1) ∨
      (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ < 1 ∧
        inner Real v y = bYq
          (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2)) := by
  constructor
  · intro hy
    have hn : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ≤ 1 := by
      obtain ⟨p, hp, rfl⟩ := hy
      exact iIK v hv p
    rcases hn.eq_or_lt with heq | hlt
    · exact Or.inl ⟨heq, (j8o hv heq).mp hy⟩
    · exact Or.inr ⟨hlt, (j79 hv hlt).mp hy⟩
  · rintro (⟨hn, ht⟩ | ⟨hn, ht⟩)
    · exact (j8o hv hn).mpr ht
    · exact (j79 hv hn).mpr ht
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem acwl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T Q D B : Set E} (hT : c8 P2 T Q)
    (c : P2 → E) (positive : Bool)
    (apZ : fF c source) (hci : InjOn c source)
    (hcT : MapsTo c source T)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hB : c8 P2 B ((B ∩ Q) ∪ c '' arm 0))
    (hcover : D ∪ B = T) (hinter : D ∩ B = c '' arm 0)
    (kF : c '' aow positive ⊆ B) :
    let Z := c '' arm (adl positive)
    ∃ D' B' U' V' : Set E,
      c8 P2 D' (Z ∪ U') ∧
      c8 P2 B' (Z ∪ V') ∧
      c8 ℝ U' {c (0, adl positive), c (1, adl positive)} ∧
      c8 ℝ V' {c (0, adl positive), c (1, adl positive)} ∧
      D' ∪ B' = T ∧ D' ∩ B' = Z ∧
      D' ∩ Q = U' ∧ B' ∩ Q = V' ∧
      D ⊆ D' ∧ D' ⊆ D ∪ c '' aow positive ∧ B' ⊆ B ∧
      Disjoint B' (c '' arm 0) ∧ Disjoint Z (c '' arm 0) ∧
      c '' arm 0 ⊆ D' \ B' ∧ D' = D ∪ c '' aow positive ∧
      B' = B \ ((c '' aow positive) \ Z) := by
  let H := c '' aow positive
  let Z := c '' arm (adl positive)
  let C := B \ (H \ Z)
  obtain ⟨hC, hHC, hHi, ksA, hZ⟩ :=
    kic hB c positive apZ hci hcQ kF rfl
  have hV : ∃ V : Set E,
      c8 ℝ V {c (0, adl positive), c (1, adl positive)} ∧
      c8 P2 C (Z ∪ V) ∧ H ∪ C = B ∧ H ∩ C = Z ∧
      C ∩ ((B ∩ Q) ∪ c '' arm 0) = V := by
    cases positive with
    | false => exact aa7a hB c apZ hci hcQ kF rfl
    | true => exact q2Z hB c apZ hci hcQ kF rfl
  obtain ⟨V, hV, hCV, _, _, kS⟩ := hV
  have hCQ : C ∩ Q = V := by
    rw [← kS]
    ext x
    constructor
    · exact fun hx ↦ ⟨hx.1, Or.inl ⟨hx.1.1, hx.2⟩⟩
    · rintro ⟨hxC, ⟨_, hxQ⟩ | cm1⟩
      · exact ⟨hxC, hxQ⟩
      · exact (Set.disjoint_left.mp ksA hxC cm1).elim
  have hVT : V ⊆ Q := hCQ.symm.subset.trans inter_subset_right
  have hCT : C ⊆ T := fun _ hx ↦ hcover.subset (Or.inr hx.1)
  have gR6 : c (0, adl positive) ≠ c (1, adl positive) := by
    intro heq
    have h0 : (0, adl positive) ∈ arm (adl positive) :=
      ⟨by norm_num, rfl⟩
    have h1 : (1, adl positive) ∈ arm (adl positive) :=
      ⟨by norm_num, rfl⟩
    have h := hci (b7L positive h0)
      (b7L positive h1) heq
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have iSf : Z \ {c (0, adl positive), c (1, adl positive)} ⊆ T \ Q := by
    rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    refine ⟨hcT (b7L positive hx), ?_⟩
    intro hxQ
    rcases (hcQ x (b7L positive hx)).mp hxQ with ht | ht
    · exact hnot (Or.inl (congrArg c (Prod.ext ht hx.2)))
    · exact hnot (Or.inr (congrArg c (Prod.ext ht hx.2)))
  have hCV' : c8 P2 C (V ∪ Z) := by simpa only [union_comm] using hCV
  obtain ⟨U, hU, _, _, hnew, oL, agh, _, o9⟩ :=
    hT.dua hCV' hCT hV hVT hZ gR6 iSf
  let N := T \ (C \ Z)
  have hDN : D ⊆ N := by
    intro x hxD
    refine ⟨hcover.subset (Or.inl hxD), ?_⟩
    rintro ⟨hxC, _⟩
    exact Set.disjoint_left.mp ksA hxC (hinter.subset ⟨hxD, hxC.1⟩)
  have aY0 : N ⊆ D ∪ H := by
    intro x hxN
    rcases hcover.superset hxN.1 with hxD | hxB
    · exact Or.inl hxD
    · by_cases hxH : x ∈ H
      · exact Or.inr hxH
      · have hxC : x ∈ C := ⟨hxB, fun hx ↦ hxH hx.1⟩
        have hxZ : x ∈ Z := by_contra fun hn ↦ hxN.2 ⟨hxC, hn⟩
        exact (hxH ((hHi : H ∩ C = Z).superset hxZ).1).elim
  have acwT : Disjoint Z (c '' arm 0) := (eC6 c hci positive).symm
  have hHN : H ⊆ N := by
    intro x hx
    refine ⟨hcover.subset (Or.inr (kF hx)), ?_⟩
    rintro ⟨hxC, hxZ⟩
    exact hxZ (hHi.subset ⟨hx, hxC⟩)
  refine ⟨N, C, U, V, hnew, hCV, hU, hV, ?_, ?_, o9, hCQ,
    hDN, aY0, fun _ hx ↦ hx.1, ksA, acwT, ?_,
    Subset.antisymm aY0 (union_subset hDN hHN), rfl⟩
  · simpa only [union_comm] using oL
  · simpa only [inter_comm] using agh
  · intro x hx
    exact ⟨hDN ((hinter.superset hx).1), fun hxC ↦ Set.disjoint_left.mp ksA hxC hx⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry SignType
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
private theorem rxJ (h : Qc C3 C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0)
    (z : C3) (hz : z ∈ h.target) (hz0 : z.2 = 0) : (h.symm z).2 = 0 := by
  apply (hpair _ (h.map_target hz)).mp
  rwa [h.right_inv hz]
def i17 (h : Qc C3 C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0) :
    Qc P2 P2 where
  toFun z := (h (z, 0)).1
  invFun z := (h.symm (z, 0)).1
  source := (fun z : P2 => (z, (0 : ℝ))) ⁻¹' h.source
  target := (fun z : P2 => (z, (0 : ℝ))) ⁻¹' h.target
  map_source' := by
    intro z hz
    change ((h (z, 0)).1, (0 : ℝ)) ∈ h.target
    have he : ((h (z, 0)).1, (0 : ℝ)) = h (z, 0) :=
      Prod.ext rfl ((hpair _ hz).mpr rfl).symm
    rw [he]
    exact h.map_source hz
  map_target' := by
    intro z hz
    change ((h.symm (z, 0)).1, (0 : ℝ)) ∈ h.source
    have he : ((h.symm (z, 0)).1, (0 : ℝ)) = h.symm (z, 0) :=
      Prod.ext rfl (rxJ h hpair _ hz rfl).symm
    rw [he]
    exact h.map_target hz
  left_inv' := by
    intro z hz
    have he : ((h (z, 0)).1, (0 : ℝ)) = h (z, 0) :=
      Prod.ext rfl ((hpair _ hz).mpr rfl).symm
    change (h.symm ((h (z, 0)).1, 0)).1 = z
    rw [he, h.left_inv hz]
  right_inv' := by
    intro z hz
    have he : ((h.symm (z, 0)).1, (0 : ℝ)) = h.symm (z, 0) :=
      Prod.ext rfl (rxJ h hpair _ hz rfl).symm
    change (h ((h.symm (z, 0)).1, 0)).1 = z
    rw [he, h.right_inv hz]
  open_source := h.open_source.preimage (continuous_id.prodMk continuous_const)
  open_target := h.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    (h.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz => hz)).fst
  continuousOn_invFun :=
    (h.symm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz => hz)).fst
theorem ack8 (h : Qc C3 C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0)
    (z : P2) (hz : (z, (0 : ℝ)) ∈ h.source) :
    h (z, 0) = (i17 h hpair z, 0) :=
  Prod.ext rfl ((hpair _ hz).mpr rfl)
theorem d0z
    (h : Qc C3 C3)
    (hh : h ∈ jz C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0) :
    i17 h hpair ∈ jz P2 := by
  let incl : P2 →ᴬ[ℝ] C3 :=
    (ContinuousAffineMap.id ℝ P2).prod (ContinuousAffineMap.const ℝ P2 0)
  let proj : C3 →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  have hincl := adV incl isOpen_univ
  have r8 := adV proj isOpen_univ
  constructor
  · exact ((r8.comp (hh.1.comp hincl)).mono
      (i17 h hpair).open_source
      (fun z hz => ⟨⟨mem_univ _, hz⟩, mem_univ _⟩))
  · exact ((r8.comp (hh.2.comp hincl)).mono
      (i17 h hpair).open_target
      (fun z hz => ⟨⟨mem_univ _, hz⟩, mem_univ _⟩))
variable {X ι : Type*} [TopologicalSpace X] {S : Set X}
def dKr (A : amA.bBp P2 S ι) (i j : ι) :
    Qc P2 P2 :=
  i17 (A.transition i j) (A.klO i j)
theorem ackD
    (A : amA.bBp P2 S ι) (i j : ι)
    (hPL : A.transition i j ∈ jz C3)
    (x : S) (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    aIV (A.transition i j) hPL
      ⟨(A.coordinate i x, 0), A.cEY i j x hx⟩ =
      aIV (dKr A i j)
        (d0z _ hPL _)
        ⟨A.coordinate i x, A.cEY i j x hx⟩ *
      A.b3c i j x := by
  rw [amA.bBp.b3c, dif_pos hx]
  exact acjS
    (A.transition i j) hPL (A.klO i j)
    (dKr A i j)
    (d0z _ hPL _)
    (fun z _ hz => ack8 _ _ z hz)
    ⟨A.coordinate i x, A.cEY i j x hx⟩
    (A.cEY i j x hx)
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdC
    {W B U E : Set V} {a b : V} {c : ℝ}
    (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a.2 = c) (hb : b.2 = c)
    (hup : ∀ x ∈ W, c ≤ x.2) (mJ : W ∩ {x : V | x.2 = c} = {a, b})
    (hB : c8 V B (segment ℝ a b ∪ W))
    (hU : IsOpen U) (hBU : B ⊆ U) (hE : IsClosed E) (hBE : Disjoint B E)
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ c)
    (eEG : ∀ x ∈ T.space, x.2 = c → x = a ∨ x = b) :
    ∃ (D : Set V) (H : I → V ≃ₜ V) (F Fi : (ℝ × V) → V),
      c8 V D (frontier D) ∧ D ⊆ U ∧
      H 0 = Homeomorph.refl V ∧
      Continuous (fun z : I × V => H z.1 z.2) ∧
      Continuous (fun z : I × V => (H z.1).symm z.2) ∧
      (∀ t : I, ∀ x : V, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x ∈ T.space ∪ E, H t x = x) ∧
      H 1 '' W = segment ℝ a b ∧
      (∀ t : I, ∀ x : V, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : V, Fi ((t : ℝ), x) = (H t).symm x) ∧
      ∀ K : SimplicialComplex ℝ V, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  wlog habx : a.1 < b.1 generalizing a b
  · have hba : b.1 < a.1 := by
      have hne : a.1 ≠ b.1 := fun h => hab (Prod.ext h (ha.trans hb.symm))
      exact lt_of_le_of_ne (le_of_not_gt habx) (Ne.symm hne)
    have hh := this (by simpa only [pair_comm] using hW) hab.symm hb ha
      (by simpa only [pair_comm] using mJ)
      (by simpa only [segment_symm] using hB)
      (fun x hx hz => (eEG x hx hz).symm) hba
    simpa only [segment_symm] using hh
  let A : V ≃ᴬ[ℝ] V := ContinuousAffineEquiv.constVAdd ℝ V (0, -c)
  have hA (x : V) : (A x).2 = x.2 - c := by change -c + x.2 = x.2 - c; ring
  have hAf (x : V) : (A x).1 = x.1 := by change 0 + x.1 = x.1; ring
  have yQ (S : Set V) : A.symm '' (A '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨A x, mem_image_of_mem A hx, A.symm_apply_apply x⟩
  have acW : A '' segment ℝ a b = segment ℝ (A a) (A b) :=
    image_segment ℝ A.toAffineEquiv.toAffineMap a b
  have hWA : c8 ℝ (A '' W) {A a, A b} := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap, image_pair] using
      hW.affine_image A.toContinuousAffineMap A.injective.injOn
  have hBA : c8 V (A '' B) (segment ℝ (A a) (A b) ∪ A '' W) := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap, image_union, acW] using
      hB.affine_image A.toContinuousAffineMap A.injective.injOn
  have hAT : fF A T.space := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      (T.wY A.toContinuousAffineMap).afb hT
  obtain ⟨T', hT', b0B, _⟩ := hAT.inverse (fun x _ => A.symm_apply_apply x)
  have c0g : (A '' W) ∩ {x : V | x.2 = 0} = {A a, A b} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have he : x.2 = c := by change (A x).2 = 0 at hz; rw [hA] at hz; linarith
      simpa only [image_pair] using mem_image_of_mem A (mJ.subset ⟨hx, he⟩)
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem A (hW.1 (by simp)), by simp [hA, ha]⟩
      · exact ⟨mem_image_of_mem A (hW.1 (by simp)), by simp [hA, hb]⟩
  obtain ⟨D₀, H₀, F₀, Fi₀, hD₀, hDU, hzero, hc, hci, nT, hres, yP,
      hFv, b3O, hPL⟩ := ru4
    hWA (by simpa only [hAf] using habx) (by rw [hA, ha, sub_self])
    (by rw [hA, hb, sub_self])
    (by rintro _ ⟨x, hx, rfl⟩; rw [hA]; exact sub_nonneg.mpr (hup x hx)) c0g hBA
    (A.toHomeomorph.isOpenMap _ hU) (image_mono hBU)
    (A.toHomeomorph.isClosedMap _ hE)
    (by rw [disjoint_left]; rintro _ ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
        exact disjoint_left.mp hBE hx (A.injective (hxy.trans hzy.symm) ▸ hz)) T' hT'
    (by rw [b0B]; rintro _ ⟨x, hx, rfl⟩; rw [hA]; exact sub_nonpos.mpr (jG x hx))
    (by rw [b0B]; rintro _ ⟨x, hx, rfl⟩ hz
        have he : x.2 = c := by rw [hA] at hz; linarith
        rcases eEG x hx he with h | h <;> simp [h])
  let D := A.symm '' D₀
  let H (t : I) : V ≃ₜ V := A.toHomeomorph.trans ((H₀ t).trans A.symm.toHomeomorph)
  let j : (ℝ × V) ≃ᴬ[ℝ] (ℝ × V) :=
    (ContinuousAffineEquiv.refl ℝ ℝ).prodCongr A
  let F (z : ℝ × V) := A.symm (F₀ (j z))
  let Fi (z : ℝ × V) := A.symm (Fi₀ (j z))
  have hD : c8 V D (frontier D) := by
    have hh := hD₀.affine_image A.symm.toContinuousAffineMap A.symm.injective.injOn
    change c8 V (A.symm.toHomeomorph '' D₀)
      (A.symm.toHomeomorph '' frontier D₀) at hh
    rw [A.symm.toHomeomorph.image_frontier] at hh
    exact hh
  refine ⟨D, H, F, Fi, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hDU hy
    change A.symm (A z) ∈ U
    simpa using hz
  · apply Homeomorph.ext
    intro x
    change A.symm (H₀ 0 (A x)) = x
    rw [hzero]
    exact A.symm_apply_apply x
  · exact A.symm.continuous.comp (hc.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · exact A.symm.continuous.comp (hci.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · intro t x hx
    change A.symm (H₀ t (A x)) = x
    rw [nT t (A x) (fun hi => hx ?_), A.symm_apply_apply]
    change x ∈ interior (A.symm.toHomeomorph '' D₀)
    rw [← A.symm.toHomeomorph.image_interior]
    exact ⟨A x, hi, A.symm_apply_apply x⟩
  · intro t x hx
    change A.symm (H₀ t (A x)) = x
    rw [hres t (A x) ?_, A.symm_apply_apply]
    rcases hx with hx | hx
    · exact Or.inl (b0B.symm ▸ mem_image_of_mem A hx)
    · exact Or.inr (mem_image_of_mem A hx)
  · have heq : H 1 '' W = A.symm '' (H₀ 1 '' (A '' W)) := by
      simp only [image_image]; rfl
    rw [heq, yP, ← acW, yQ]
  · intro t x
    change A.symm (F₀ ((t : ℝ), A x)) = A.symm (H₀ t (A x))
    rw [hFv]
  · intro t x
    change A.symm (Fi₀ ((t : ℝ), A x)) = A.symm ((H₀ t).symm (A x))
    rw [b3O]
  · intro K hK
    have hAK : fF A K.space := by
      simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap] using
        (K.wY A.toContinuousAffineMap).afb hK
    obtain ⟨K', hK', hKs, _⟩ := hAK.inverse (fun x _ => A.symm_apply_apply x)
    obtain ⟨hF, hFi⟩ := hPL K' hK'
    rw [hKs] at hF hFi
    have cAF : j.symm '' (Icc (0 : ℝ) 1 ×ˢ (A '' K.space)) = Icc (0 : ℝ) 1 ×ˢ K.space := by
      ext p
      constructor
      · rintro ⟨q, ⟨ht, ⟨x, hx, hax⟩⟩, rfl⟩
        refine ⟨ht, ?_⟩
        change A.symm q.2 ∈ K.space
        rw [← hax, A.symm_apply_apply]
        exact hx
      · intro hp
        exact ⟨j p, ⟨hp.1, ⟨p.2, hp.2, rfl⟩⟩, j.symm_apply_apply p⟩
    have hFP := (hF.b72 j).postcomp A.symm.toContinuousAffineMap
    have i1B := (hFi.b72 j).postcomp A.symm.toContinuousAffineMap
    rw [cAF] at hFP i1B
    exact ⟨hFP, i1B⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.abE5
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p : T.disk.vertices) {s : Finset E} (hps : (p : E) ∈ s)
    (hs : s ∈ T.disk.faces) (hcard : s.card = 2) :
    let f : E → ℝ := fun x => ((T.aB3 p).chart x).2
    c8 (ℝ × ℝ) (T.ad3 s ∩ {x | f x ≤ 0})
        ((T.ak6 s ∩ {x | f x ≤ 0}) ∪ (T.ad3 s ∩ D)) ∧
      c8 (ℝ × ℝ) (T.ad3 s ∩ {x | 0 ≤ f x})
        ((T.ad3 s ∩ D) ∪ (T.ak6 s ∩ {x | 0 ≤ f x})) ∧
      ∃ t ∈ T.disk.faces, ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
        s ⊆ t ∧ t.card = 3 ∧ t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
        u.centroid ℝ id ∈ T.ak6 s ∧
        v.centroid ℝ id ∈ T.ak6 s ∧
        f (u.centroid ℝ id) < 0 ∧ 0 < f (v.centroid ℝ id) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let H := (T.aB3 p).chart
  let f : E → ℝ := fun x => (H x).2
  have hball := T.e3Y h3 p hps hs hcard
  obtain ⟨a, z, haz, hW, lW⟩ := T.gbp kZ hs hcard
  have hsource := T.ei2 p hps
  have hzero (x : E) (hx : x ∈ T.ad3 s) : x ∈ D ↔ f x = 0 := by
    rcases (T.aB3 p).model with ⟨_, hd⟩ | ⟨hr, hd⟩
    · exact hd x (hsource hx)
    · constructor
      · exact fun h => ((hd x (hsource hx)).mp h).2
      · exact fun h => (hd x (hsource hx)).mpr ⟨(hr x (hsource hx)).mp hx.2, h⟩
  have aRb : T.ad3 s ∩ {x | f x = 0} = T.ad3 s ∩ D := by
    ext x
    exact and_congr_right (fun hx => (hzero x hx).symm)
  have ajO : T.ak6 s ∩ {x | f x = 0} = {a, z} := by
    calc
      T.ak6 s ∩ {x | f x = 0} = T.ak6 s ∩ D := by
        ext x
        exact and_congr_right (fun hx => (hzero x (hball.1 hx)).symm)
      _ = {a, z} := lW
  obtain ⟨t, ht, hst, htc⟩ := T.gW1 hs
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, hum, hvm, hun, hvp⟩ :=
    T.m3Q h3 kZ p hps hs hcard ht htc hst
  have gbZ : u.centroid ℝ id ∈ T.ak6 s := Or.inl hum
  have gb0 : v.centroid ℝ id ∈ T.ak6 s := Or.inl hvm
  have ahw := hball.eiy f
    (H.continuousOn.mono hsource).snd hW haz aRb ajO
    ⟨u.centroid ℝ id, gbZ, hun⟩ ⟨v.centroid ℝ id, gb0, hvp⟩
  exact ⟨ahw.1, ahw.2, t, ht, u, hu, v, hv, hst, htc, htu, htv,
    huc, hvc, gbZ, gb0, hun, hvp⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
omit [FiniteDimensional ℝ E] in
theorem aqk.e3W
    (T : aqk R D b) (p : T.disk.vertices)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2) (hps : (p : E) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ ((T.aiQ p).link p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have hpK : {(p : E)} ∈ T.ambient.faces := T.ambient.down_closed (T.aQa hs)
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty _)
  have ab8 : N.jZ p = N := (T.dhH p).2.2.1
  change (T.ambient.m6 s).space ⊆ (N.link p).space
  intro x hx
  obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hfN : f ∈ N.faces := T.ambient.a04
    (Finset.singleton_subset_iff.mpr hps) hf
  have aSL : (p : E) ∉ f := by
    intro hpf
    obtain ⟨u, hu, hsu, hup⟩ := hf.2 p hpf
    have he : (⟨u, hu⟩ : T.ambient.faces) = ⟨{(p : E)}, hpK⟩ :=
      T.ambient.aGt (by
        simpa only [Finset.centroid_singleton, id_eq] using hup)
    have bL1 : u = {(p : E)} := congrArg Subtype.val he
    have hle := Finset.card_le_card hsu
    rw [bL1, Finset.card_singleton, hcard] at hle
    omega
  have hfst : f ∈ (N.jZ p).faces := ab8.symm ▸ hfN
  exact (N.link p).convexHull_subset_space ⟨hfN, aSL, hfst.2⟩ hxf
theorem aqk.fwR
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p : T.disk.vertices) (x : E) :
    x ∈ (T.aV1 p ∩ frontier R) ∩ ((T.aiQ p).link p).space ↔
      ∃ s : Finset E, s ∈ T.disk.faces ∧ s ∈ T.boundary.faces ∧
        (p : E) ∈ s ∧ s.card = 2 ∧ s.centroid ℝ id = x := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let K := T.ambient.aaB
  let N := T.aiQ p
  let B := T.disk.m6 {(p : E)}
  let M := T.boundary.aaB
  have hBK : B ≤ K := (T.disk.bbp {(p : E)}).trans
    (T.disk.c44 T.aQa)
  have hLK : N.link p ≤ K := (show N.link p ≤ N from fun _ hs => hs.1).trans
    (T.ambient.bbp {(p : E)})
  have hMK : M ≤ K := T.boundary.c44 T.boundary_le
  constructor
  · intro hx
    have hxB : x ∈ B.space := hx.1.1
    obtain ⟨f, hfB, hfL, hxf⟩ := K.gU6
      B (N.link p) hBK hLK ⟨hxB, hx.2⟩
    have hxM : x ∈ M.space :=
      T.boundary.azA.aaN.symm.subset
        (T.bh4.symm.subset hx.1.2)
    obtain ⟨t, htM, hxt⟩ := SimplicialComplex.mem_space_iff.mp hxM
    let g := f ∩ t
    have hxg : x ∈ convexHull ℝ (g : Set E) := by
      simpa only [g, Finset.coe_inter] using
        K.inter_subset_convexHull (hBK hfB) (hMK htM) ⟨hxf, hxt⟩
    have hgne : g.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxg⟩
    have hgB : g ∈ B.faces := B.down_closed hfB Finset.inter_subset_left hgne
    have hgL : g ∈ (N.link p).faces :=
      (N.link p).down_closed hfL Finset.inter_subset_left hgne
    have hgM : g ∈ M.faces := M.down_closed htM Finset.inter_subset_right hgne
    obtain ⟨a, ha, q7, hchain, hga⟩ :=
      (T.ambient.bD8 g).mp (hBK hgB)
    have z4 (u : Finset E) (hu : u ∈ a) :
        u ∈ T.disk.faces ∧ u ∈ T.boundary.faces ∧ (p : E) ∈ u ∧ u.card = 2 := by
      have hcu : u.centroid ℝ id ∈ g := by
        rw [hga]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hgB.2 _ hcu
      have he : (⟨v, T.aQa hv⟩ : T.ambient.faces) = ⟨u, q7 u hu⟩ :=
        T.ambient.aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      have huD : u ∈ T.disk.faces := bW7 ▸ hv
      have hpu : (p : E) ∈ u := bW7 ▸ hpv (Finset.mem_singleton_self _)
      have huF : u ∈ T.boundary.faces :=
        (T.ambient.kkQ T.boundary_le
          ⟨u, q7 u hu⟩).mp (M.ala hgM hcu)
      have hne : u ≠ {(p : E)} := by
        intro hueq
        apply hgL.2.1
        simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
      have afz7 : 0 < u.card := Finset.card_pos.mpr (T.disk.nonempty_of_mem_faces huD)
      have afz8 : u.card ≠ 1 := by
        intro hc
        apply hne
        exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpu)
          (by simpa only [Finset.card_singleton] using hc.le)).symm
      have afz9 : u.card ≠ 3 :=
        fun hc => T.ei5 kZ huD hc huF
      have hle := T.cE2 huD
      exact ⟨huD, huF, hpu, by omega⟩
    obtain ⟨s, hs⟩ := ha
    have bMN := z4 s hs
    have am4 : (g : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hga ▸ hy)
      have riy := z4 u hu
      have hus : u = s := by
        rcases hchain u hu s hs with h | h
        · exact Finset.eq_of_subset_of_card_le h (by rw [riy.2.2.2, bMN.2.2.2])
        · exact (Finset.eq_of_subset_of_card_le h
            (by rw [riy.2.2.2, bMN.2.2.2])).symm
      change y = s.centroid ℝ id
      exact huy.symm.trans (congrArg (fun z : Finset E => z.centroid ℝ id) hus)
    have hxs : x = s.centroid ℝ id := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono am4 hxg
    exact ⟨s, bMN.1, bMN.2.1, bMN.2.2.1, bMN.2.2.2, hxs.symm⟩
  · rintro ⟨s, hsD, hsF, hps, hcard, rfl⟩
    have hstrict : {(p : E)} ≠ s := by
      intro heq
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, hcard] at hc
      omega
    have hcsB : s.centroid ℝ id ∈ B.space := by
      have h := T.disk.gWx p.property hsD
        (Finset.singleton_subset_iff.mpr hps) hstrict
      have hle : (B.link (({(p : E)} : Finset E).centroid ℝ id)).space ⊆ B.space :=
        SimplicialComplex.zV
          (show B.link (({(p : E)} : Finset E).centroid ℝ id) ≤ B from fun _ hf => hf.1)
      exact hle h
    have hcsF : s.centroid ℝ id ∈ frontier R := T.bh4.subset
      (T.boundary.convexHull_subset_space hsF
        (s.centroid_mem_convexHull (T.boundary.nonempty_of_mem_faces hsF)))
    have hcsN : s.centroid ℝ id ∈ (T.ambient.m6 s).space :=
      (T.ambient.m6 s).vertices_subset_space
        (T.ambient.blJ (T.aQa hsD))
    exact ⟨⟨hcsB, hcsF⟩, T.e3W p hsD hcard hps hcsN⟩
end PoincareMT.aY.afP
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.f7j
    {B U S T d q : Set X}
    (hB : c8 ((ℝ × ℝ) × ℝ) B S)
    (hU : c8 ((ℝ × ℝ) × ℝ) U T)
    (hd : c8 (ℝ × ℝ) d q)
    (hdS : d ⊆ S) (hdT : d ⊆ T)
    (bYQ : (S \ d).Nonempty) (bpp : (T \ d).Nonempty)
    (hBU : B ∩ U = d) :
    c8 ((ℝ × ℝ) × ℝ) (B ∪ U)
      ((S \ (d \ q)) ∪ (T \ (d \ q))) := by
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hb := hB.cc1 hdim hd hdS bYQ
  have hc := hU.cc1 hdim hd hdT bpp
  have hunion {s : Set X} (hds : d ⊆ s) : (s \ (d \ q)) ∪ d = s := by
    ext x
    have hx := @hds x
    change ((x ∈ s ∧ ¬ (x ∈ d ∧ x ∉ q)) ∨ x ∈ d) ↔ x ∈ s
    tauto
  have hinter {s : Set X} (hds : d ⊆ s) : (s \ (d \ q)) ∩ d = q := by
    ext x
    have hx := @hds x
    have hxq := @hd.1 x
    change ((x ∈ s ∧ ¬ (x ∈ d ∧ x ∉ q)) ∧ x ∈ d) ↔ x ∈ q
    tauto
  have hB' : c8 ((ℝ × ℝ) × ℝ) B ((S \ (d \ q)) ∪ d) := by
    rwa [hunion hdS]
  have hU' : c8 ((ℝ × ℝ) × ℝ) U ((T \ (d \ q)) ∪ d) := by
    rwa [hunion hdT]
  exact hB'.gbU hU' hb hc hd (hinter hdS) (hinter hdT) hBU
end Set
end
section
open Set Metric Geometry unitInterval
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))
theorem abNO
    {E : Type*} [Qa E] [Qb ℝ E]
    {T : Set E} (tau : (J ×ˢ Q) ≃ₜ T) (kB : tau.f8)
    (rho : C(J × Q, Q))
    (aec : ∀ u : Q, rho (⟨-1, by norm_num⟩, u) = u)
    (aeB : ∀ u : Q, rho (⟨1, by norm_num⟩, u) = u) :
    ∃ (m : ℤ) (f : ℝ → E) (ell : C(J, ℝ)),
      fF f J ∧ InjOn f J ∧
      (∀ s : J, f s = tau ⟨((s : ℝ),
        (av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8) : V2)),
          s.property, (av8 _).property⟩) ∧
      f (-1) = tau ⟨(-1, (av8 (0 : C8) : V2)),
        by norm_num, (av8 _).property⟩ ∧
      f 1 = tau ⟨(1, (av8 (0 : C8) : V2)),
        by norm_num, (av8 _).property⟩ ∧
      ell ⟨-1, by norm_num⟩ = 0 ∧ ell ⟨1, by norm_num⟩ = 0 ∧
      ∀ s : J,
        rho (s, av8 ((-4 * (m : ℝ) * ((s : ℝ) + 1) : ℝ) : C8)) =
          av8 ((ell s : ℝ) : C8) := by
  let scale : C(I, J) :=
    ⟨fun t => ⟨2 * (t : ℝ) - 1, by
      have ht := t.property
      constructor <;> linarith [ht.1, ht.2]⟩,
      by fun_prop⟩
  let cZs : C(J, I) :=
    ⟨fun s => ⟨((s : ℝ) + 1) / 2, by
      have hs := s.property
      constructor <;> linarith [hs.1, hs.2]⟩,
      by fun_prop⟩
  have hs0 : scale 0 = ⟨-1, by norm_num⟩ := by apply Subtype.ext; norm_num [scale]
  have hs1 : scale 1 = ⟨1, by norm_num⟩ := by apply Subtype.ext; norm_num [scale]
  have hu0 : cZs ⟨-1, by norm_num⟩ = 0 := by
    apply Subtype.ext; norm_num [cZs]
  have hu1 : cZs ⟨1, by norm_num⟩ = 1 := by
    apply Subtype.ext; norm_num [cZs]
  have hsu (s : J) : scale (cZs s) = s := by
    apply Subtype.ext
    change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ)
    ring
  let m7f : C(I × C8, C8) :=
    ⟨fun p => av8.symm (rho (scale p.1, av8 p.2)),
      av8.symm.continuous.comp (rho.continuous.comp
        ((scale.continuous.comp continuous_fst).prodMk
          (av8.continuous.comp continuous_snd)))⟩
  have hr0 (u : C8) : m7f (0, u) = u := by
    change av8.symm (rho (scale 0, av8 u)) = u
    rw [hs0, aec, av8.symm_apply_apply]
  have hr1 (u : C8) : m7f (1, u) = u := by
    change av8.symm (rho (scale 1, av8 u)) = u
    rw [hs1, aeB, av8.symm_apply_apply]
  obtain ⟨theta, m, lX, aWv, a4a, _, _⟩ :=
    abRY (by norm_num : 0 < 4 * (2 : ℝ))
      m7f hr0 hr1
  let alpha : ℝ →ᴬ[ℝ] ℝ := (-4 * (m : ℝ)) •
    (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1)
  have ha (s : ℝ) : alpha s = -4 * (m : ℝ) * (s + 1) := rfl
  have ha0 : alpha (-1) = 0 := by rw [ha]; ring
  have ha1 : alpha 1 = -(4 * (2 : ℝ)) * (m : ℝ) := by rw [ha]; ring
  have gmb : ((alpha 1 : ℝ) : C8) = 0 := by
    rw [ha1]
    apply (AddCircle.coe_eq_zero_iff (4 * (2 : ℝ))).mpr
    refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul, Int.cast_neg]
    ring
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKJ, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hid : fF (id : ℝ → ℝ) J :=
    ⟨K, hK, hKJ, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have aal : fF alpha J :=
    ⟨K, hK, hKJ, K.wY alpha⟩
  let b : ℝ → ℝ × V2 := fun s => (s, av8 ((alpha s : ℝ) : C8))
  have hb : fF b J :=
    hid.prod_mk (iYQ aal)
  have hbmem (s : J) : b s ∈ J ×ˢ Q :=
    ⟨s.property, (av8 _).property⟩
  obtain ⟨F, hF, aos⟩ := kB
  let f : ℝ → E := F ∘ b
  have aeh (s : J) : f s = (tau ⟨b s, hbmem s⟩ : E) :=
    (aos ⟨b s, hbmem s⟩).symm
  let ell : C(J, ℝ) :=
    theta.comp (cZs.prodMk
      ⟨fun s => alpha (s : ℝ), alpha.continuous.comp continuous_subtype_val⟩)
  refine ⟨m, f, ell, hF.comp hb (fun s hs => hbmem ⟨s, hs⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    have guD : tau ⟨b s, hbmem ⟨s, hs⟩⟩ = tau ⟨b t, hbmem ⟨t, ht⟩⟩ := by
      apply Subtype.ext
      exact (aeh ⟨s, hs⟩).symm.trans (hst.trans (aeh ⟨t, ht⟩))
    have gLH := congrArg Subtype.val (tau.injective guD)
    exact congrArg Prod.fst gLH
  · intro s
    exact aeh s
  · rw [aeh ⟨-1, by norm_num⟩]
    change (tau ⟨(-1, (av8 ((alpha (-1) : ℝ) : C8) : V2)), _⟩ : E) = _
    simp only [ha0, AddCircle.coe_zero]
  · rw [aeh ⟨1, by norm_num⟩]
    change (tau ⟨(1, (av8 ((alpha 1 : ℝ) : C8) : V2)), _⟩ : E) = _
    simp only [gmb]
  · change theta (cZs ⟨-1, by norm_num⟩, alpha (-1)) = 0
    rw [hu0, ha0, aWv]
  · change theta (cZs ⟨1, by norm_num⟩, alpha 1) = 0
    rw [hu1, ha1, a4a]
    ring
  · intro s
    have heq := congrArg av8 (lX (cZs s, alpha s))
    change av8 ((ell s : ℝ) : C8) =
      av8 (av8.symm (rho (scale (cZs s), av8 _))) at heq
    rw [av8.apply_symm_apply, hsu] at heq
    exact heq.symm
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abEa
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    ∃ W : aIv E,
      W.carrier = K.space ∧ W.height = A ∧
      Function.support W.aDx ⊆ A '' K.vertices ∧
      (A '' K.vertices).Finite ∧
      (∀ x ∈ W.carrier, A x ∉ A '' K.vertices →
        x ∈ closure (W.carrier ∩ {y | A y < A x}) ∧
          x ∈ closure (W.carrier ∩ {y | A x < A y})) ∧
      ∀ c : ℝ, W.aDx c ≠ 0 →
        ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) (q : E),
          0 < m ∧ q ∈ K.vertices ∧ A q = c ∧
          (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
          K.space ∩ {x | A x = c} = ⋃ i, (P i).boundary ℝ ∧
          Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) ∧
          (¬ Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) ∧
          aJW (fun i => (P i).boundary ℝ) = W.aDx c ∧
          q ∈ closure ((K.space ∩ {x | A x = c}) \ {q}) ∧
          ∀ ε : ℝ, 0 < ε →
            ∃ β : ℝ, β ∈ Ioo 0 ε ∧ ∃ γ : ℝ, γ ∈ Ioo 0 ε ∧
              Nonempty (gbO K.space (A - AffineMap.const ℝ E c) q β) ∧
              Nonempty (gbO K.space (-(A - AffineMap.const ℝ E c)) q γ) := by
  classical
  obtain ⟨m, n, P, r, hP, hr, iX6, hcover, hpair, _, hsupp, hfinite⟩ :=
    K.abEb A hK hA hpure k9
  let W : aIv E := {
    carrier := K.space
    height := A
    aDx := fun c => aJW (fun i => (P c i).boundary ℝ)
    presentation := fun c =>
      ⟨m c, n c, P c, r c, hP c, hr c, hcover c, hpair c, rfl⟩
    finite_support := hfinite }
  obtain ⟨bi8, ajv⟩ := K.abEc hK A
  refine ⟨W, rfl, rfl, hsupp, bi8, ajv, ?_⟩
  intro c hc
  have ajQ : ¬ Pairwise (fun i j =>
      Disjoint ((P c i).boundary ℝ) ((P c j).boundary ℝ)) := by
    intro hdisj
    exact hc ((gbP _).mpr hdisj)
  have nZ := ajQ
  change ¬ ∀ i j, i ≠ j → Disjoint ((P c i).boundary ℝ) ((P c j).boundary ℝ) at nZ
  push Not at nZ
  obtain ⟨i, j, hij, abEd⟩ := nZ
  obtain ⟨q, hqi, hqj⟩ := not_disjoint_iff.mp abEd
  have hqr : q ∈ r c := hpair c hij ⟨hqi, hqj⟩
  obtain ⟨hqK, hqc⟩ := iX6 c hqr
  have hrq : r c = {q} := (hr c).eq_singleton_of_mem hqr
  have gWQ : q ∈ ⋃ k, (P c k).boundary ℝ := mem_iUnion.mpr ⟨i, hqi⟩
  have kL : K.space ∩ {x | A x = c} = ⋃ k, (P c k).boundary ℝ := by
    rw [hcover c, hrq, union_eq_self_of_subset_left (singleton_subset_iff.mpr gWQ)]
  have iX7 : Pairwise (fun i j =>
      (P c i).boundary ℝ ∩ (P c j).boundary ℝ ⊆ {q}) := hrq ▸ hpair c
  have hacc : q ∈ closure ((K.space ∩ {x | A x = c}) \ {q}) :=
    Polygon.rhB (n c) (P c) (hP c) q iX7
      ajQ (fun k x hx => kL.symm.subset (mem_iUnion.mpr ⟨k, hx⟩))
  refine ⟨m c, n c, P c, q, lt_of_le_of_lt (Nat.zero_le i.val) i.isLt,
    hqK, hqc, hP c, kL, iX7, ajQ, rfl, hacc, ?_⟩
  intro ε hε
  have abEe : q ∈ closure ((K.space ∩ {x | A x = A q}) \ {q}) := by
    rwa [hqc]
  have h := K.abEf hK hpure A hA hqK abEe hε
  rwa [hqc] at h
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.afP
theorem iZa (x : ℝ × ℝ) :
    wZ.depth (7 / 2) (x + ((7 / 4 : ℝ), (7 / 4 : ℝ))) =
      7 / 4 - ‖x‖ := by
  change min (min (x.1 + 7 / 4) (x.2 + 7 / 4))
    (min (7 / 2 - (x.1 + 7 / 4)) (7 / 2 - (x.2 + 7 / 4))) = _
  rw [show (7 / 2 : ℝ) - (x.1 + 7 / 4) = 7 / 4 - x.1 by ring,
    show (7 / 2 : ℝ) - (x.2 + 7 / 4) = 7 / 4 - x.2 by ring,
    show x.1 + (7 / 4 : ℝ) = 7 / 4 - -x.1 by ring,
    show x.2 + (7 / 4 : ℝ) = 7 / 4 - -x.2 by ring]
  rw [show min (min ((7 / 4 : ℝ) - -x.1) (7 / 4 - -x.2))
      (min (7 / 4 - x.1) (7 / 4 - x.2)) =
      min (min (7 / 4 - x.1) (7 / 4 - -x.1))
        (min (7 / 4 - x.2) (7 / 4 - -x.2)) by ac_rfl]
  simp only [min_sub_sub_left, ← abs_eq_max_neg, Prod.norm_def, Real.norm_eq_abs]
theorem abGw {v : ℝ × ℝ}
    (hv : ‖v‖ ∈ Icc (3 / 2 : ℝ) 2) :
    ∃ P : Qc (ℝ × ℝ) (ℝ × ℝ),
      v ∈ P.target ∧ P ∈ jz (ℝ × ℝ) ∧
        ∀ w ∈ P.source, ‖P w‖ = 7 / 4 - w.2 := by
  let : Fact (0 < 4 * (7 / 2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨e, heS, heval, cdb⟩ := wZ.iSx
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 4 * (1 / 2 : ℝ) < 7 / 2)
  have m58 : wZ.depth (7 / 2)
      (v + ((7 / 4 : ℝ), (7 / 4 : ℝ))) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [iZa]
    constructor <;> linarith [hv.1, hv.2]
  change v + ((7 / 4 : ℝ), (7 / 4 : ℝ)) ∈
    wZ.depth (7 / 2) ⁻¹' Ioo (-(1 / 2 : ℝ)) (1 / 2) at m58
  rw [← wZ.m59
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 4 * (1 / 2 : ℝ) < 7 / 2)] at m58
  obtain ⟨⟨z, t⟩, hzt⟩ := m58
  change wZ.aen (7 / 2) (by norm_num) (z, (t : ℝ)) =
    v + ((7 / 4 : ℝ), (7 / 4 : ℝ)) at hzt
  obtain ⟨b, hb⟩ := AddCircle.m6a (4 * (7 / 2 : ℝ)) z
  let a : ℝ := if b then 0 else (4 * (7 / 2)) / 2
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * (7 / 2 : ℝ)) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  let τ : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-((7 / 4 : ℝ), (7 / 4 : ℝ)))
  let P := (Q.trans e).transHomeomorph τ.toHomeomorph
  have m6b : (z, (t : ℝ)) ∈ Q.target := ⟨hb, mem_univ _⟩
  have hezt : (z, (t : ℝ)) ∈ e.source := by
    rw [heS]
    exact ⟨mem_univ _, t.property⟩
  have hsource : Q.symm (z, (t : ℝ)) ∈ (Q.trans e).source := by
    refine ⟨Q.map_target m6b, ?_⟩
    change Q (Q.symm (z, (t : ℝ))) ∈ e.source
    rw [Q.right_inv m6b]
    exact hezt
  have lla : P (Q.symm (z, (t : ℝ))) = v := by
    change τ (e (Q (Q.symm (z, (t : ℝ))))) = v
    rw [Q.right_inv m6b, heval, hzt]
    change -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
      (v + ((7 / 4 : ℝ), (7 / 4 : ℝ))) = v
    abel
  have hvP : v ∈ P.target := by
    rw [← lla]
    exact P.map_source hsource
  have bpB : P ∈ jz (ℝ × ℝ) := by
    apply (amL P).mpr
    have h := (adV τ.toContinuousAffineMap isOpen_univ).comp
      (cdb a).1
    change k7 (fun x => τ (e (Q x))) (Q.trans e).source
    simpa only [preimage_univ, inter_univ, Function.comp_def,
      ContinuousAffineEquiv.coe_toContinuousAffineMap,
      OpenPartialHomeomorph.trans_apply] using h
  refine ⟨P, hvP, bpB, ?_⟩
  intro w hw
  have hwe : Q w ∈ e.source := hw.2
  have hwt : w.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [heS] at hwe
    exact hwe.2
  have habs : 4 * |w.2| < (7 / 2 : ℝ) := by
    have h := abs_lt.mpr hwt
    linarith
  have ahb := wZ.bpu
    (by norm_num : (0 : ℝ) < 7 / 2) habs (Q w).1
  have hcenter : P w + ((7 / 4 : ℝ), (7 / 4 : ℝ)) =
      wZ.aen (7 / 2) (by norm_num) ((Q w).1, w.2) := by
    change τ (e (Q w)) + ((7 / 4 : ℝ), (7 / 4 : ℝ)) = _
    rw [heval]
    change -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
      wZ.aen (7 / 2) (by norm_num) (Q w) +
      ((7 / 4 : ℝ), (7 / 4 : ℝ)) = _
    change -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
      wZ.aen (7 / 2) (by norm_num) ((Q w).1, w.2) +
      ((7 / 4 : ℝ), (7 / 4 : ℝ)) = _
    abel
  have h := iZa (P w)
  rw [hcenter, ahb] at h
  linarith
end PoincareMT.aY.afP
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY.afP
local notation "V" => ((ℝ × ℝ) × ℝ)
private theorem m6m {E : Type*}
    [Qa E] [Qb ℝ E] {C S : Set E}
    (hC : Qd C) (hcv : Convex ℝ C) (h0 : (0 : E) ∈ interior C)
    (hS0 : (0 : E) ∈ S)
    (jg : ∀ (t : ℝ), 0 < t → ∀ x : E, t • x ∈ S ↔ x ∈ S)
    (hne : (frontier C ∩ S).Nonempty) :
    convexJoin ℝ {0} (frontier C ∩ S) = C ∩ S := by
  have hsub : convexJoin ℝ {(0 : E)} (frontier C ∩ S) ⊆ C :=
    convexJoin_subset (singleton_subset_iff.mpr (interior_subset h0))
      (inter_subset_left.trans hC.isClosed.frontier_subset) hcv
  ext x
  constructor
  · intro hx
    refine ⟨hsub hx, ?_⟩
    obtain ⟨y, hy, t, ht, rfl⟩ := (aTU _ x).mp hx
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_smul] using hS0
    · exact (jg t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) y).mpr hy.2
  · intro hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (aTU _ x).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨y, hy, t, ht, hxy⟩ := hC.fxN hcv h0 hx.1 hx0
      exact (aTU _ x).mpr
        ⟨y, ⟨hy, (jg t ht.1 y).mp (hxy ▸ hx.2)⟩, t, ⟨ht.1.le, ht.2⟩, hxy⟩
theorem abFV {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C S w : Set E} (hC : Qd C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (h0 : (0 : E) ∈ interior C)
    (A : E →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ interior C, A x < 0)
    (hpos : ∃ x ∈ interior C, 0 < A x)
    {a b : E} (hab : a ≠ b)
    (ha : a ∈ frontier C) (hb : b ∈ frontier C)
    (ha0 : A a = 0) (hb0 : A b = 0)
    (hw : c8 ℝ w {a, b})
    (kZ : w \ {a, b} ⊆
      (frontier C ∩ {x | 0 ≤ A x}) \ (frontier C ∩ {x | A x = 0}))
    (adi : S ∩ C = convexJoin ℝ {0} w) :
    ∃ H : Qc E V,
      H.source = interior C ∧ H.target = interior (box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, 0 ≤ A x ↔ 0 ≤ (H x).1.1) ∧
      ∀ x ∈ H.source, x ∈ S ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
  let p := frontier C ∩ {x | 0 ≤ A x}
  let n := frontier C ∩ {x | A x ≤ 0}
  let q := frontier C ∩ {x | A x = 0}
  have bsr : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) + 1 := by
    simpa [Module.finrank_prod] using hdim
  have hp : c8 (ℝ × ℝ) p q :=
    K.ciR hK hC hcv hKC A.toAffineMap
      hneg ⟨0, h0, A.map_zero⟩ bsr
  have hn : c8 (ℝ × ℝ) n q := by
    have hn' : ∃ x ∈ interior C, (-A) x < 0 := by
      obtain ⟨x, hx, hxA⟩ := hpos
      exact ⟨x, hx, neg_neg_of_pos hxA⟩
    simpa only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, neg_nonneg,
      neg_eq_zero] using K.ciR
        hK hC hcv hKC (-A).toAffineMap hn' ⟨0, h0, (-A).map_zero⟩ bsr
  have hpn : p ∪ n = frontier C := by
    ext x
    change ((x ∈ frontier C ∧ 0 ≤ A x) ∨ (x ∈ frontier C ∧ A x ≤ 0)) ↔ _
    exact ⟨fun hx => hx.elim And.left And.left,
      fun hx => (le_total 0 (A x)).elim (fun h => Or.inl ⟨hx, h⟩)
        (fun h => Or.inr ⟨hx, h⟩)⟩
  have hpi : p ∩ n = q := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.ge⟩, hx.1, hx.2.le⟩⟩
  have agg := ei1 (by norm_num : (0 : ℝ) < 1)
  have e4A : Convex ℝ (box 1) := by
    rw [bUT]
    exact convex_closedBall (0 : V) 1
  have hb0' := fxO (by norm_num : (0 : ℝ) < 1)
  have abNT := agg
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := abNT
  let L : V →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P := frontier (box 1) ∩ {x : V | 0 ≤ x.1.1}
  let N := frontier (box 1) ∩ {x : V | x.1.1 ≤ 0}
  let Q := frontier (box 1) ∩ {x : V | x.1.1 = 0}
  let W := frontier (box 1) ∩ {x : V | 0 ≤ x.1.1 ∧ x.2 = 0}
  let c : V := ((0, -1), 0)
  let d : V := ((0, 1), 0)
  have hcd : c ≠ d := by
    intro h
    have hh := congrArg (fun x : V => x.1.2) h
    norm_num [c, d] at hh
  have hc : c ∈ frontier (box 1) := by
    rw [bUT, frontier_closedBall _ one_ne_zero]
    norm_num [c, mem_sphere_zero_iff_norm, Prod.norm_def]
  have hd : d ∈ frontier (box 1) := by
    rw [bUT, frontier_closedBall _ one_ne_zero]
    norm_num [d, mem_sphere_zero_iff_norm, Prod.norm_def]
  have hbn : ∃ x ∈ interior (box 1), L x < 0 := by
    refine ⟨((-1 / 2, 0), 0), ?_, by norm_num [L]⟩
    rw [bUT, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num [mem_ball_zero_iff, Prod.norm_def]
  have hbp : ∃ x ∈ interior (box 1), (-L) x < 0 := by
    refine ⟨((1 / 2, 0), 0), ?_, by norm_num [L]⟩
    rw [bUT, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num [mem_ball_zero_iff, Prod.norm_def]
  have hP : c8 (ℝ × ℝ) P Q :=
    J.ciR hJ agg.isCompact e4A hJs
      L.toAffineMap hbn ⟨0, hb0', L.map_zero⟩ (by simp [Module.finrank_prod])
  have hN : c8 (ℝ × ℝ) N Q := by
    simpa [N, Q, L] using J.ciR
        hJ agg.isCompact e4A hJs (-L).toAffineMap hbp
        ⟨0, hb0', (-L).map_zero⟩ (by simp [Module.finrank_prod])
  have hPN : P ∪ N = frontier (box 1) := by
    ext x
    change ((x ∈ frontier (box 1) ∧ 0 ≤ x.1.1) ∨
      (x ∈ frontier (box 1) ∧ x.1.1 ≤ 0)) ↔ _
    exact ⟨fun hx => hx.elim And.left And.left,
      fun hx => (le_total 0 x.1.1).elim (fun h => Or.inl ⟨hx, h⟩)
        (fun h => Or.inr ⟨hx, h⟩)⟩
  have hPI : P ∩ N = Q := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.ge⟩, hx.1, hx.2.le⟩⟩
  have hW : c8 ℝ W {c, d} := by
    have hh := (J.klp hJ agg.isCompact
      e4A hJs hb0' (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1) hc hd).2.1 false
    simpa [W, c, d, and_comm] using hh
  have mJ := e4A.klq hb0'
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) hc hd
  have bwM : W \ {c, d} ⊆ P \ Q := by
    intro x hx
    refine ⟨⟨hx.1.1, hx.1.2.1⟩, ?_⟩
    intro hxQ
    exact hx.2 (mJ ▸ ⟨hx.1.1, hxQ.2, hx.1.2.2⟩)
  obtain ⟨H, hHs, hHt, apQ, iY8, hH0, hcap, afn⟩ :=
    abMA (by simpa [Module.finrank_prod] using hdim)
      hC agg.isCompact hcv e4A h0 hb0' hp hn hP hN hpn hpi hPN hPI hw hW
      hab hcd ⟨ha, ha0⟩ ⟨hb, hb0⟩ ⟨hc, rfl⟩ ⟨hd, rfl⟩ kZ bwM
  have abNU : convexJoin ℝ {(0 : E)} p = C ∩ {x | 0 ≤ A x} := by
    apply m6m hC hcv h0 (by simp)
    · intro t ht x
      change 0 ≤ A (t • x) ↔ 0 ≤ A x
      rw [map_smul, smul_eq_mul, mul_nonneg_iff_of_pos_left ht]
    · exact ⟨a, ha, by change 0 ≤ A a; rw [ha0]⟩
  have abNV : convexJoin ℝ {(0 : V)} P = box 1 ∩ {x : V | 0 ≤ x.1.1} := by
    apply m6m agg.isCompact e4A hb0' (by norm_num)
    · intro t ht x
      change 0 ≤ t * x.1.1 ↔ 0 ≤ x.1.1
      exact mul_nonneg_iff_of_pos_left ht
    · exact ⟨c, hc, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  have abNW : convexJoin ℝ {(0 : V)} W =
      box 1 ∩ {x : V | 0 ≤ x.1.1 ∧ x.2 = 0} := by
    apply m6m agg.isCompact e4A hb0' (by norm_num)
    · intro t ht x
      change (0 ≤ t * x.1.1 ∧ t * x.2 = 0) ↔ (0 ≤ x.1.1 ∧ x.2 = 0)
      simp only [mul_nonneg_iff_of_pos_left ht, mul_eq_zero, ht.ne', false_or]
    · exact ⟨c, hc, by change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) = 0; exact ⟨le_rfl, rfl⟩⟩
  refine ⟨H, hHs, hHt, apQ, iY8, hH0, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    have hyD : H x ∈ box 1 := interior_subset (hHt ▸ H.map_source hx)
    simpa only [abNU, abNV, mem_inter_iff, mem_ofPred_eq,
      hxC, hyD, true_and] using hcap x hx
  · intro x hx
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    have hyD : H x ∈ box 1 := interior_subset (hHt ▸ H.map_source hx)
    simpa only [← adi, abNW, mem_inter_iff, mem_ofPred_eq,
      hxC, hyD, and_true, true_and] using afn x hx
end PoincareMT.aY.afP
end
section
open Set Geometry alF
namespace PoincareMT.aY.a57
local notation "P" => ((ℝ × ℝ) × ℝ)
def bUX (a b : ℝ) : Set P := base 1 ×ˢ Icc a b
def rE (a b : ℝ) : Set P := bgk 1 ×ˢ Icc a b
def aA7 (a : ℝ) : Set P := base 1 ×ˢ {a}
def bzh (a : ℝ) : Set P := bgk 1 ×ˢ {a}
def dhJ (a b : ℝ) : Set P := rE a b ∪ aA7 a
def dZY (a b : ℝ) : Set P := rE a b ∪ aA7 b
theorem dIA {a b : ℝ} (hab : a < b) :
    c8 P (bUX a b) ((rE a b ∪ aA7 a) ∪ aA7 b) := by
  have h := (b22 (by norm_num : (0 : ℝ) < 1)).prod
    (aa2 hab)
  have heq : (bgk 1 ×ˢ Icc a b) ∪ (base 1 ×ˢ {a, b}) =
      (rE a b ∪ aA7 a) ∪ aA7 b := by
    ext x
    simp only [rE, aA7, mem_prod, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [heq] at h
theorem e13 (a : ℝ) :
    c8 (ℝ × ℝ) (aA7 a) (bzh a) :=
  (b22 (by norm_num : (0 : ℝ) < 1)).prod_singleton a
theorem m4U {a b : ℝ} (hab : a < b) :
    c8 (ℝ × ℝ) (dhJ a b) (bzh b) := by
  have hdS : aA7 b ⊆ (rE a b ∪ aA7 a) ∪ aA7 b :=
    subset_union_right
  have hout : (((rE a b ∪ aA7 a) ∪ aA7 b) \ aA7 b).Nonempty := by
    refine ⟨((0, 0), a), Or.inl (Or.inr ?_), ?_⟩
    · norm_num [aA7, base]
    · intro hx
      have hx' : a = b := hx.2
      exact hab.ne hx'
  have h := (dIA hab).cc1
    (by simp [Module.finrank_prod]) (e13 b) hdS hout
  have heq : ((rE a b ∪ aA7 a) ∪ aA7 b) \ (aA7 b \ bzh b) =
      dhJ a b := by
    ext x
    change ((((x.1 ∈ bgk 1 ∧ x.2 ∈ Icc a b) ∨
      (x.1 ∈ base 1 ∧ x.2 = a)) ∨ (x.1 ∈ base 1 ∧ x.2 = b)) ∧
      ¬ ((x.1 ∈ base 1 ∧ x.2 = b) ∧ ¬ (x.1 ∈ bgk 1 ∧ x.2 = b))) ↔
      (x.1 ∈ bgk 1 ∧ x.2 ∈ Icc a b) ∨ (x.1 ∈ base 1 ∧ x.2 = a)
    constructor
    · rintro ⟨(hx | hx) | hx, hnot⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · have hq : x.1 ∈ bgk 1 := by
          by_contra hn
          exact hnot ⟨hx, fun h => hn h.1⟩
        refine Or.inl ⟨hq, ?_⟩
        rw [hx.2]
        exact ⟨hab.le, le_rfl⟩
    · rintro (hx | hx)
      · exact ⟨Or.inl (Or.inl hx), fun h => h.2 ⟨hx.1, h.1.2⟩⟩
      · refine ⟨Or.inl (Or.inr hx), ?_⟩
        intro h
        exact hab.ne (hx.2.symm.trans h.1.2)
  rwa [heq] at h
theorem m4V {a b : ℝ} (hab : a < b) :
    c8 (ℝ × ℝ) (dZY a b) (bzh a) := by
  have hdS : aA7 a ⊆ (rE a b ∪ aA7 a) ∪ aA7 b :=
    (subset_union_right : aA7 a ⊆ rE a b ∪ aA7 a).trans subset_union_left
  have hout : (((rE a b ∪ aA7 a) ∪ aA7 b) \ aA7 a).Nonempty := by
    refine ⟨((0, 0), b), Or.inr ?_, ?_⟩
    · norm_num [aA7, base]
    · intro hx
      have hx' : b = a := hx.2
      exact hab.ne hx'.symm
  have h := (dIA hab).cc1
    (by simp [Module.finrank_prod]) (e13 a) hdS hout
  have heq : ((rE a b ∪ aA7 a) ∪ aA7 b) \ (aA7 a \ bzh a) =
      dZY a b := by
    ext x
    change ((((x.1 ∈ bgk 1 ∧ x.2 ∈ Icc a b) ∨
      (x.1 ∈ base 1 ∧ x.2 = a)) ∨ (x.1 ∈ base 1 ∧ x.2 = b)) ∧
      ¬ ((x.1 ∈ base 1 ∧ x.2 = a) ∧ ¬ (x.1 ∈ bgk 1 ∧ x.2 = a))) ↔
      (x.1 ∈ bgk 1 ∧ x.2 ∈ Icc a b) ∨ (x.1 ∈ base 1 ∧ x.2 = b)
    constructor
    · rintro ⟨(hx | hx) | hx, hnot⟩
      · exact Or.inl hx
      · have hq : x.1 ∈ bgk 1 := by
          by_contra hn
          exact hnot ⟨hx, fun h => hn h.1⟩
        refine Or.inl ⟨hq, ?_⟩
        rw [hx.2]
        exact ⟨le_rfl, hab.le⟩
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨Or.inl (Or.inl hx), fun h => h.2 ⟨hx.1, h.1.2⟩⟩
      · refine ⟨Or.inr hx, ?_⟩
        intro h
        exact hab.ne (h.1.2.symm.trans hx.2)
  rwa [heq] at h
private theorem knL {E V : Type*}
    [Qa E] [Qb ℝ E]
    [Qa V] [Qb ℝ V]
    {s b : Set E} (h : c8 V s b) :
    fF (id : E → E) s := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := h
  exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ E)⟩
theorem rjH {a b : ℝ} (hab : a < b) :
    fF (id : P → P) (rE a b) := by
  have hbase := b22 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨K, hK, oD, _⟩ := knL hbase
  let J := K.aVZ (base 1)
  have hJ : J.faces.Finite := K.a8i (base 1) hK
  have a1w : J.space = bgk 1 :=
    (K.a8j hbase.isCompact.isClosed
      ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      (hbase.dIt rfl).nonempty oD).trans
      (hbase.aGR rfl)
  have hq : fF (id : (ℝ × ℝ) → (ℝ × ℝ)) (bgk 1) :=
    ⟨J, hJ, a1w, J.wY (ContinuousAffineMap.id ℝ (ℝ × ℝ))⟩
  exact (hq.prodMap (knL (aa2 hab))).congr
    (fun _ _ => rfl)
end PoincareMT.aY.a57
end
section
open Set Geometry
namespace Set
variable {V X Y : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa X] [Qb ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qb ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.abLV
    {s b d c : Set X} {C S G q : Set Y}
    (hs : c8 V s (b ∪ d)) (hC : c8 V C S)
    (hdim : Module.finrank ℝ V = 3) (hb : c8 (ℝ × ℝ) b c)
    (hG : c8 (ℝ × ℝ) G q) (hGS : G ⊆ S) (hout : (S \ G).Nonempty)
    (hinter : b ∩ d = c) (e : d ≃ₜ G) (he : e.f8)
    (hmem : ∀ x : d, (x : X) ∈ c ↔ (e x : Y) ∈ q) :
    ∃ F : X → Y, fF F s ∧ InjOn F s ∧ MapsTo F s C ∧
      (∀ x : d, F x = e x) ∧ ∀ x ∈ s, F x ∈ S ↔ x ∈ d := by
  let B := S \ (G \ q)
  have hB : c8 (ℝ × ℝ) B q :=
    hC.cc1 hdim hG hGS hout
  have hBC : B ⊆ C := sdiff_subset.trans hC.1
  have hGC : G ⊆ C := hGS.trans hC.1
  have hBG : B ∩ G = q := by
    ext x
    change ((x ∈ S ∧ ¬ (x ∈ G ∧ x ∉ q)) ∧ x ∈ G) ↔ x ∈ q
    constructor
    · rintro ⟨⟨_, hn⟩, hxG⟩
      exact by_contra fun hnq => hn ⟨hxG, hnq⟩
    · intro hxq
      exact ⟨⟨hGS (hG.1 hxq), fun h => h.2 hxq⟩, hG.1 hxq⟩
  have hcover : B ∪ G = S := by
    apply Subset.antisymm (union_subset sdiff_subset hGS)
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inr hxG
    · exact Or.inl ⟨hx, fun h => hxG h.1⟩
  have m5J := hG
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJG, _⟩, _⟩, _⟩ := m5J
  obtain ⟨p, hp, hpi, hpm, bM6, hpb⟩ :=
    hC.abLL hdim J hJ (hJG.subset.trans hGS)
  have hpG : EqOn p id G := fun x hx => bM6 (hJG.symm ▸ hx)
  have himage (A : Set Y) (hAG : A ⊆ G) : p '' A = A := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      simpa only [hpG (hAG hx), id_eq] using hx
    · intro x hx
      exact ⟨x, hx, hpG (hAG hx)⟩
  have rkI : p '' G = G := himage G Subset.rfl
  have rkJ : p '' q = q := himage q hG.1
  have mGI : c8 V (p '' C) ((p '' B) ∪ G) := by
    have h := hC.image hp hpi
    have fq : p '' S = (p '' B) ∪ G := by
      rw [← hcover, image_union, rkI]
    rwa [fq] at h
  have iXG : c8 (ℝ × ℝ) (p '' B) q := by
    simpa only [rkJ] using hB.aqT hp hBC hpi
  have abLW : (p '' B) ∩ G = q := by
    calc
      (p '' B) ∩ G = (p '' B) ∩ (p '' G) := by rw [rkI]
      _ = p '' (B ∩ G) := (hpi.image_inter hBC hGC).symm
      _ = q := by rw [hBG, rkJ]
  obtain ⟨H, hH, hHe, _, hHd⟩ :=
    hs.c42 mGI hb iXG hinter abLW e he hmem
  have cVx := hH
  obtain ⟨F, hF, hHF⟩ := cVx
  have awv : InjOn F s := by
    intro x hx y hy hxy
    have aYL : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective aYL)
  have bhU (x : X) (hx : x ∈ s) : F x ∈ p '' C := by
    rw [← hHF ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have kS (y : Y) (hy : y ∈ p '' C) : y ∈ S ↔ y ∈ G := by
    obtain ⟨x, hx, rfl⟩ := hy
    constructor
    · intro hpS
      have hxG : x ∈ G := hJG ▸ (hpb x hx).mp hpS
      simpa only [hpG hxG, id_eq] using hxG
    · exact fun h => hGS h
  refine ⟨F, hF, awv, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, hy, heq⟩ := bhU x hx
    exact heq ▸ hpm hy
  · intro x
    have hv := congrArg (fun y : p '' C => (y : Y)) (hHe x)
    rw [hHF] at hv
    exact hv
  · intro x hx
    have hd := hHd ⟨x, hx⟩
    rw [hHF] at hd
    exact (kS _ (bhU x hx)).trans hd.symm
end Set
end
section
open Set Geometry
namespace Geometry.aIv
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem abRL
    (W : aIv E) {D : Set F}
    {e : W.carrier ≃ₜ frontier D} (he : e.f8)
    (hD : Qd D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {C : Set ℝ} (hC : C.Finite)
    (ajv : ∀ x ∈ W.carrier, W.height x ∉ C →
      x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
        x ∈ closure (W.carrier ∩ {y | W.height x < W.height y}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, η ∈ Ioo 0 ε ∧
      (∀ c ∈ Ioo (-η) η, c ≠ 0 → c ∉ C ∪ Function.support W.aDx) ∧
      (∀ c ∈ Ioo (0 : ℝ) η,
        asa (W.carrier ∩ {x | W.height x = c})) ∧
      (∀ c ∈ Ioo (0 : ℝ) η,
        asa (W.carrier ∩ {x | (-W.height) x = c})) ∧
      ∀ x ∈ W.carrier, W.height x ∈ Ioo (-η) η → W.height x ≠ 0 →
        x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
          x ∈ closure (W.carrier ∩ {y | W.height x < W.height y}) := by
  obtain ⟨bi8, l7⟩ :=
    W.abD9 he hD hcv hne hdim hC ajv
  obtain ⟨η, hη, o8⟩ := bi8.eit
    (fun c : ℝ => |c|) hε
  have kO (c : ℝ) (hc : c ∈ Ioo (-η) η) (hc0 : c ≠ 0) :
      c ∉ C ∪ Function.support W.aDx := by
    intro hcE
    exact lt_asymm (o8 c hcE (abs_pos.mpr hc0)) (abs_lt.mpr hc)
  refine ⟨η, hη, kO, ?_, ?_, ?_⟩
  · intro c hc
    exact l7 c (kO c
      ⟨(neg_lt_zero.mpr hη.1).trans hc.1, hc.2⟩ hc.1.ne')
  · intro c hc
    have h := l7 (-c) (kO (-c)
      ⟨by linarith [hc.2], by linarith [hc.1, hη.1]⟩
      (neg_ne_zero.mpr hc.1.ne'))
    have adi : W.carrier ∩ {x | (-W.height) x = c} =
        W.carrier ∩ {x | W.height x = -c} := by
      ext x
      change (x ∈ W.carrier ∧ -W.height x = c) ↔
        (x ∈ W.carrier ∧ W.height x = -c)
      constructor <;> rintro ⟨hx, hxA⟩ <;> exact ⟨hx, by linarith⟩
    rw [adi]
    exact h
  · intro x hx hxA hx0
    exact ajv x hx (fun hc => kO _ hxA hx0 (Or.inl hc))
theorem abRm
    (W : aIv E) {D : Set F}
    {e : W.carrier ≃ₜ frontier D} (he : e.f8)
    (hD : Qd D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {C : Set ℝ} (hC : C.Finite)
    (ajv : ∀ x ∈ W.carrier, W.height x ∉ C →
      x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
        x ∈ closure (W.carrier ∩ {y | W.height x < W.height y}))
    {q : E} {β γ : ℝ}
    (M : aml W.carrier W.height q β)
    (bby : aml W.carrier (-W.height) q γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, η ∈ Ioo 0 ε ∧
      ∃ N : aml W.carrier W.height q η,
      ∃ iZl : aml W.carrier (-W.height) q η,
        N.upper = (fun x => min (M.upper x) η) ∧
        N.collar = M.collar ∩ {x | W.height x ∈ Icc 0 η} ∧
        N.residual = (M.residual ∩ {x | W.height x ∈ Icc 0 η}) ∪
          (W.carrier ∩ {x | W.height x = η}) ∧
        iZl.upper = (fun x => min (bby.upper x) η) ∧
        iZl.collar = bby.collar ∩ {x | (-W.height) x ∈ Icc 0 η} ∧
        iZl.residual = (bby.residual ∩ {x | (-W.height) x ∈ Icc 0 η}) ∪
          (W.carrier ∩ {x | (-W.height) x = η}) ∧
        (∀ c ∈ Ioo (-η) η, c ≠ 0 → c ∉ C ∪ Function.support W.aDx) ∧
        (∀ c ∈ Ioo (0 : ℝ) η,
          asa (W.carrier ∩ {x | W.height x = c})) ∧
        (∀ c ∈ Ioo (0 : ℝ) η,
          asa (W.carrier ∩ {x | (-W.height) x = c})) ∧
        ∀ x ∈ W.carrier, W.height x ∈ Ioo (-η) η → W.height x ≠ 0 →
          x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
            x ∈ closure (W.carrier ∩ {y | W.height x < W.height y}) := by
  have hbound : 0 < min ε (min β γ) :=
    lt_min hε (lt_min M.anr bby.anr)
  obtain ⟨η, hη, kO, l7, eEj, hlocal⟩ :=
    W.abRL he hD hcv hne hdim hC ajv hbound
  have hηε : η ∈ Ioo 0 ε := ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  have hηβ : η ≤ β :=
    hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηγ : η ≤ γ :=
    hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, hNu, hNc, hNr⟩ := M.iZm hη.1 hηβ
  obtain ⟨iZl, hNnu, hNnc, hNnr⟩ := bby.iZm hη.1 hηγ
  exact ⟨η, hηε, N, iZl, hNu, hNc, hNr, hNnu, hNnc, hNnr,
    kO, l7, eEj, hlocal⟩
end Geometry.aIv
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abSg {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (aiW : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : Qd D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    ∃ W : Set E, IsOpen W ∧ IsConnected W ∧ frontier W = b ∪ c ∧
      closure W ⊆ interior D ∧
      c8 ((ℝ × ℝ) × ℝ) (closure W) (b ∪ c) ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ W ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  have oq : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have eVS : interior (closure U) = U := by
    rw [hUB.aYn oq, ← hUf,
      closure_sdiff_frontier, hU.interior_eq]
  have eVN : interior (closure V) = V := by
    rw [hVB.aYn oq, ← hVf,
      closure_sdiff_frontier, hV.interior_eq]
  have hUc : IsConnected U := eVS ▸ hUB.dIt oq
  have hVc : IsConnected V := eVN ▸ hVB.dIt oq
  have hUb : Bornology.IsBounded U := hUB.isCompact.isBounded.subset subset_closure
  have hVb : Bornology.IsBounded V := hVB.isCompact.isBounded.subset subset_closure
  rcases abSx hb hc hbc hbd hcd A v hv aiW
    hU hV hUb hVb hUc hVc hUf hVf with hinter | hUV | hVU
  · obtain ⟨hWc, hWf, hWB, hWE⟩ := rmS
      hdim hb hc hd hbd hcd hU hV hUD hVD hUf hVf hinter hUB hVB hUE hVE
      K hK hD hcv hne hKD
    refine ⟨interior (closure U ∪ closure V), isOpen_interior, hWc, hWf,
      ?_, hWB, hWE⟩
    exact (closure_minimal interior_subset (isClosed_closure.union isClosed_closure)).trans
      (union_subset hUD hVD)
  · obtain ⟨hW, hWc, hWf, hWB, hWE⟩ := rmV
      hdim hb hc hd hbc hbd hcd hU hV hUV hVD hUf hVf hUB hVB hUE hVE
    exact ⟨V \ closure U, hW, hWc, hWf, (closure_mono sdiff_subset).trans hVD, hWB, hWE⟩
  · obtain ⟨hW, hWc, hWf, hWB, hWE⟩ := rmV
      hdim hc hb hd ((inter_comm _ _).trans hbc) hcd hbd hV hU hVU hUD
      hVf hUf hVB hUB hVE hUE
    rw [union_comm c b] at hWf hWB hWE
    exact ⟨U \ closure V, hW, hWc, hWf, (closure_mono sdiff_subset).trans hUD, hWB, hWE⟩
end Set
end
section
open Set
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem f8.abOO
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qd C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    {p : E} (hp : p ∈ s) (A : E →ᵃ[ℝ] ℝ) (hpA : A p = 0)
    (hmin : ∀ x ∈ s, 0 ≤ A x) (hzero : s ∩ {x | A x = 0} = {p})
    {U : Set E} (hU : IsOpen U) (kok : Convex ℝ U) (hpU : p ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) ε, ∃ d : Set E,
      c8 (ℝ × ℝ) d (s ∩ {x | A x = β}) ∧
      (∀ x ∈ d, A x = β) ∧ d ∩ s = s ∩ {x | A x = β} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
        (d ∪ (s ∩ {x | A x ≤ β})) ∧
      convexJoin ℝ {p} d ∩ s = s ∩ {x | A x ≤ β} ∧
      convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc 0 β} ∧
      d ⊆ U ∧ convexJoin ℝ {p} d ⊆ U := by
  have hs : Qd s := by
    obtain ⟨f, hf, _⟩ := he
    exact hf.isCompact
  obtain ⟨η, hη, hηU⟩ := hs.kol hU
    A.continuous_of_finiteDimensional.continuousOn
    (hzero.subset.trans (singleton_subset_iff.mpr hpU))
  obtain ⟨β, hβ, d, hd, aiW, cnE, hball, kS, ju, _⟩ :=
    he.abOP hC hcv hne ci4 ciK hp A hpA hmin hzero
      (lt_min hη hε)
  have efb : s ∩ {x | A x = β} ⊆ U := by
    intro x hx
    apply hηU x hx.1
    rw [hx.2, abs_of_pos hβ.1]
    exact (hβ.2.trans_le (min_le_left _ _)).le
  obtain ⟨n, P, hPi, hPe, hPb⟩ := hd.bIv
  let B := A - AffineMap.const ℝ E β
  have m6v : d ⊆ {x | B x = 0} := by
    intro x hx
    change A x - β = 0
    rw [aiW x hx, sub_self]
  have fxU : A.linear ≠ 0 := by
    intro hz
    have efh : A (P 0) = β := (hPb.subset (P.aWK 0)).2
    have h := A.linearMap_vsub (P 0) p
    change A.linear (P 0 - p) = A (P 0) - A p at h
    rw [hz, LinearMap.zero_apply, efh, hpA, sub_zero] at h
    exact hβ.1.ne h
  have gcq : B.linear ≠ 0 := by simpa [B] using fxU
  have hdP : c8 (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPb]
  have hdU : d ⊆ U := hdP.iYq P hPe hPi B
    gcq ciK m6v kok (by
      rintro x ⟨i, rfl⟩
      exact efb (hPb.subset (P.aWK i)))
  exact ⟨β, ⟨hβ.1, hβ.2.trans_le (min_le_right _ _)⟩, d, hd, aiW,
    cnE, hball, kS, ju, hdU,
    convexJoin_subset (singleton_subset_iff.mpr hpU) hdU kok⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem abOY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hconn : IsPreconnected K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {C : Set F} {e : K.space ≃ₜ frontier C} (he : e.f8)
    (hC : Qd C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    (gbd : ∀ p ∈ K.vertices,
      ((K.link p).lJ.pZ.induce
        {v : (K.link p).vertices | A (v : E) < A p}).Preconnected ∧
        ((K.link p).lJ.pZ.induce
          {v : (K.link p).vertices | A p < A (v : E)}).Preconnected)
    {p q : E} (hp : p ∈ K.vertices) (hq : q ∈ K.vertices)
    {c : ℝ} (hpc : A p < c) (hcq : c < A q) :
    ∃ n : ℕ, ∃ P : Polygon E (n + 3),
      Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = K.space ∩ {x | A x = c} := by
  have bdH := K.rlT hK
    (K.kiP hK hconn) A hA gbd
  have ao6 := K.abO0 A c
    (bdH c).1 (bdH c).2
  have ajv : ∀ x ∈ K.space, A x = c →
      x ∈ closure (K.space ∩ {y | A y < c}) ∧
        x ∈ closure (K.space ∩ {y | c < A y}) := by
    intro x hx hxc
    have h := K.rlU hK A hA bdH
      hx hp hq (hpc.trans_eq hxc.symm) (hxc.trans_lt hcq)
    simpa only [hxc] using h
  by_cases agu : ∃ v ∈ K.vertices, A v = c
  · obtain ⟨v, hv, hvc⟩ := agu
    let B := A - AffineMap.const ℝ E c
    have hBv : B v = 0 := sub_eq_zero.mpr hvc
    have hzero : ∀ w ∈ K.vertices, B w = 0 → w = v := by
      intro w hw hwB
      exact hA hw hv ((sub_eq_zero.mp hwB).trans hvc.symm)
    obtain ⟨m, n, P, hP, hcover, _⟩ :=
      K.rhM B hK hv hBv hzero hpure k9
    have asK : K.space ∩ {x | A x = c} = {v} ∪ ⋃ i, (P i).boundary ℝ := by
      simpa only [B, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, sub_eq_zero]
        using hcover
    obtain ⟨hn, hpos⟩ := ajv v (K.vertices_subset_space hv) hvc
    have abO1 := K.rlW hK hv A (abz v hv)
      (by simpa only [hvc] using hpos) (by simpa only [hvc] using hn)
    have abO2 : v ∈ closure ((K.space ∩ {x | A x = c}) \ {v}) := by
      simpa only [hvc] using abO1
    obtain ⟨z, hz, hzv⟩ := closure_nonempty_iff.mp (nonempty_of_mem abO2)
    have hzP := (asK.subset hz).resolve_left hzv
    obtain ⟨i, _⟩ := mem_iUnion.mp hzP
    have hPs : (P i).boundary ℝ ⊆ K.space ∩ {x | A x = c} :=
      (subset_iUnion (fun j => (P j).boundary ℝ) i).trans
        (subset_union_right.trans asK.symm.subset)
    exact ⟨n i, P i, (hP i).1, (hP i).2,
      (he.rlX hC hcv hne hdim A c
        ao6.1 ao6.2 ajv (P i) (hP i).2 (hP i).1 hPs).symm⟩
  · have hreg : ∀ v ∈ K.vertices, A v ≠ c := fun v hv h => agu ⟨v, hv, h⟩
    have hpres := K.abE2 hK hpure k9 A hreg
    obtain ⟨x, hx, hxc⟩ := hconn.intermediate_value
      (K.vertices_subset_space hp) (K.vertices_subset_space hq)
      A.continuous_of_finiteDimensional.continuousOn ⟨hpc.le, hcq.le⟩
    exact he.abO3 hC hcv hne hdim A c
      ao6.1 ao6.2 ajv hpres ⟨x, hx, hxc⟩
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qF8 :
    Qd {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have heq : Subtype.val '' {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)} =
      Metric.closedBall (0 : cZ) (3 / 2) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖z.val‖ ≤ (3 / 2 : ℝ) at hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    · intro hx
      have hnorm : ‖x‖ ≤ (3 / 2 : ℝ) := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      exact ⟨⟨x, by change dist x 0 < 2; rw [dist_zero_right]; linarith⟩, hnorm, rfl⟩
  rw [heq]
  exact isCompact_closedBall _ _
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem gQh (i : Fin (F.event T hT).w6) (x : auW)
    (hx : 1 < ‖x.val‖) :
    azT F T hT P ((P i).aL8 x) =
      bue F T hT P (.inr i) x := by
  let y := (P i).aL8 x
  let z : a9x F T hT (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have hz := dHC F T hT P y z
  rw [show a8g F T hT P (.inl y) z = y from
    eBg F T hT P y] at hz
  apply hz.trans
  apply (kau (a8g F T hT P)
    (i := .inl y) (j := .inr i)
    (by rw [eZR]; exact Set.mem_univ _)
    (by change x ∈ (P i).aL8.source; rwa [(P i).eZN])).mpr
  exact eBg F T hT P y
theorem aafu :
    Qd ((Subtype.val : azS F T hT →
      (F.slice (F.event T hT).kQ).carrier) ⁻¹' f5l F T hT P) := by
  apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (aafv F T hT P)
  intro x hx
  exact ⟨⟨x, aafw F T hT P hx⟩, rfl⟩
theorem qJa (y : azS F T hT) :
    azT F T hT P y ∈
      azT F T hT P '' (Subtype.val ⁻¹' f5l F T hT P) ∪
        ⋃ i, bue F T hT P (.inr i) ''
          {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)} := by
  by_cases hy : y.val ∈ f5l F T hT P
  · exact Or.inl ⟨y, hy, rfl⟩
  obtain ⟨i, z, s, hs, hmap⟩ := aafx F T hT P y.property hy
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs.1, by linarith [hs.2]⟩
  have hnorm : ‖a02 (z, s)‖ = 1 + s := by
    simp [a02, norm_smul, abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
  let x : auW := ⟨a02 (z, s), by
    change dist (a02 (z, s)) 0 < 2
    rw [dist_zero_right, hnorm]
    linarith [hs.2]⟩
  have hx : 1 < ‖x.val‖ := by dsimp [x]; rw [hnorm]; linarith [hs.1]
  have aph : (P i).aL8 x = y := by
    apply Subtype.ext
    rw [(P i).gPM hx]
    change (P i).collar (bud (a02 (z, s))) = y.val
    rw [gPL hz]
    exact hmap
  apply Or.inr
  refine Set.mem_iUnion.mpr ⟨i, x, ?_, ?_⟩
  · change ‖a02 (z, s)‖ ≤ 3 / 2
    rw [hnorm]
    linarith [hs.2]
  · rw [← gQh F T hT P i x hx, aph]
theorem aafy :
    azT F T hT P '' (Subtype.val ⁻¹' f5l F T hT P) ∪
        (⋃ i, bue F T hT P (.inr i) ''
          {x : auW | ‖x.val‖ ≤ (3 / 2 : ℝ)}) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      cases j with
      | inl y =>
          have h := qJa F T hT P
            (a8g F T hT P (.inl y) x)
          rw [dHC] at h
          exact h
      | inr i =>
          by_cases hx : ‖x.val‖ ≤ (3 / 2 : ℝ)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
          · have hpos : 1 < ‖x.val‖ := by linarith [lt_of_not_ge hx]
            have h := qJa F T hT P ((P i).aL8 x)
            rw [gQh F T hT P i x hpos] at h
            exact h
theorem qJb : CompactSpace (bDO F T hT P) := by
  apply isCompact_univ_iff.mp
  rw [← aafy F T hT P]
  exact ((aafu F T hT P).image
    (f5b F T hT P).continuous).union
      (isCompact_iUnion fun i => qF8.image
        (gQg F T hT P (.inr i)).continuous)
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
  (S : Set (Fin (F.event T hT).w6))
noncomputable def a5Z (j : cLl F T hT P S)
    (x : blE F T hT P S j) : by9 F T hT P S :=
  (dXa F T hT P S).include j x
theorem f4Z (j : cLl F T hT P S) :
    IsOpenEmbedding (a5Z F T hT P S j) :=
  (dXa F T hT P S).buM j
theorem eA9 (x : aEE F T hT P S) :
    a9w F T hT P S (.inl x)
      ⟨chartAt cZ x x,
        (chartAt cZ x).map_source (mem_chart_source _ x)⟩ = x :=
  (chartAt cZ x).left_inv (mem_chart_source _ x)
theorem z91 :
    (⋃ x : aEE F T hT P S,
      Set.range (a9w F T hT P S (.inl x))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨x, ?_⟩
  exact ⟨⟨chartAt cZ x x,
    (chartAt cZ x).map_source (mem_chart_source _ x)⟩,
      eA9 F T hT P S x⟩
theorem mAn :
    ∃ f : aEE F T hT P S → by9 F T hT P S,
      IsOpenEmbedding f ∧ ∀ x z,
        f (a9w F T hT P S (.inl x) z) =
          a5Z F T hT P S (.inl x) z := by
  let q : ∀ x : aEE F T hT P S,
      blE F T hT P S (.inl x) → aEE F T hT P S :=
    fun x => a9w F T hT P S (.inl x)
  let f := fun x : aEE F T hT P S => a5Z F T hT P S (.inl x)
  obtain ⟨G, hG, hGq⟩ := Poincare.Gluing.gJ3
    (q := q) (f40 F T hT P S)
    (f := f) (fun x => f4Z F T hT P S (.inl x))
    (fun x y a b => kau (a9w F T hT P S)
      (i := .inl x) (j := .inl y) (x := a) (y := b)
      (by rw [eZF]; exact Set.mem_univ _)
      (by rw [eZF]; exact Set.mem_univ _))
  let H : aEE F T hT P S ≃ₜ (⋃ x, Set.range (q x)) :=
    (Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (z91 F T hT P S).symm)
  refine ⟨G ∘ H, hG.comp H.isOpenEmbedding, ?_⟩
  intro x z
  have hH : H (q x z) = ⟨q x z, Set.mem_iUnion.mpr ⟨x, Set.mem_range_self z⟩⟩ :=
    Subtype.ext rfl
  rw [Function.comp_apply, hH]
  exact hGq x z
noncomputable def aNk :
    aEE F T hT P S → by9 F T hT P S :=
  Classical.choose (mAn F T hT P S)
theorem dHr : IsOpenEmbedding (aNk F T hT P S) :=
  (Classical.choose_spec (mAn F T hT P S)).1
theorem cLk (x : aEE F T hT P S)
    (z : blE F T hT P S (.inl x)) :
    aNk F T hT P S (a9w F T hT P S (.inl x) z) =
      a5Z F T hT P S (.inl x) z :=
  (Classical.choose_spec (mAn F T hT P S)).2 x z
theorem gPQ (a : S × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    aNk F T hT P S (aL9 F T hT P S a x) =
      a5Z F T hT P S (.inr a) x := by
  let y := aL9 F T hT P S a x
  let z : blE F T hT P S (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have hz := cLk F T hT P S y z
  rw [show a9w F T hT P S (.inl y) z = y from
    eA9 F T hT P S y] at hz
  apply hz.trans
  apply (kau (a9w F T hT P S)
    (i := .inl y) (j := .inr a)
    (by rw [eZF]; exact Set.mem_univ _)
    (by change x ∈ (aL9 F T hT P S a).source
        rwa [eA8])).mpr
  exact eA9 F T hT P S y
end PoincareMT.M38
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
private theorem adQh {α : Type*} {β : α → Type*}
    {R : (Σ a, β a) → (Σ a, β a) → Prop}
    (aap : ∀ a, ∀ v w : β a, v ≠ w → R ⟨a, v⟩ ⟨a, w⟩)
    (ig6 : ∀ a b, a ≠ b → ∀ v : β a, ∀ w : β b,
      R ⟨a, v⟩ ⟨b, w⟩) :
    ∀ i j, i ≠ j → R i j := by
  rintro ⟨a, v⟩ ⟨b, w⟩ hne
  by_cases h : a = b
  · subst b
    exact aap a v w (fun he => hne (congrArg (Sigma.mk a) he))
  · exact ig6 a b h v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qe ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qe ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
private def r4U :
    (Σ a : D.aGD chart cut S,
      Fin (B a.1 a.2).faces.interface.count × Bool) →
    (Σ a : D.aGD chart cut S,
      Fin (B a.1 a.2).faces.interface.count × Bool) → Prop :=
  Sigma.uncurry fun a v => Sigma.uncurry fun b w =>
    aqX
      ((B a.1 a.2).faces.adI v)
      ((B b.1 b.2).faces.adI w)
      ((B a.1 a.2).faces.aa5 v)
      ((B b.1 b.2).faces.aa5 w)
theorem adJ6
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3))
    (g2o : ∀ p (i j : Fin (S p).count), i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          ((S p).piece i).strip ((K p).atz i) (t, z) =
            ((S p).piece j).strip ((K p).atz j) (s, w) → t = 1 ∧ s = 0)
    (kzJ : ∀ i j : D.aGD chart cut S,
      D.elg chart cut S i j → Disjoint
        (((S i.1).piece i.2).strip ((K i.1).atz i.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
        (((S j.1).piece j.2).strip ((K j.1).atz j.2) '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)))
    (adQi : ∀ p i, (B p i).faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ p.1.1))
    (hzero : ∀ p i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
      (((S p).piece i).strip ((K p).atz i) (t, z) ∈
        acU D.centers D.radius ↔ z = 0))
    (i j : Σ a : D.aGD chart cut S,
      Fin (B a.1 a.2).faces.interface.count × Bool) (hne : i ≠ j) :
    r4U D chart cut S K B i j := by
  refine adQh
    (β := fun a : D.aGD chart cut S =>
      Fin (B a.1 a.2).faces.interface.count × Bool)
    (R := r4U D chart cut S K B) ?_ ?_ i j hne
  · intro a v w hvw
    exact (B a.1 a.2).faces.adPw v w hvw
  · intro a b hab v w
    by_cases wD : a.1.1.1 = b.1.1.1
    · exact D.adPy chart cut S K B
        g2o kzJ a b hab wD v w
    · exact D.adPP chart cut S K B
        j8 adQi hzero a b wD v w
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
variable
  (P : ∀ p : D.vertices, aeO D.radius (p : M))
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
  (hlocal : ∀ p q, q ∈ (P p).carrier →
    (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
  (cut : D.ajr → Bool → ℝ)
  (j8 : ∀ e terminal, cut e terminal ∈ Ioo (0 : ℝ) (1 / 3))
  (hmatch : ∀ e terminal, ∃ d : Bool × Bool,
    (P (D.afi e terminal)).bKy d (caps (D.afi e terminal)).scale =
      D.ahk e terminal '' Icc 0 (cut e terminal))
include hlocal in
omit [T2Space M] in
theorem adPX (p : D.vertices) (s : Bool × Bool) :
    ((caps p).face s).carrier ∩ acU D.centers D.radius ⊆
      frontier ((caps p).face s).carrier := by
  rintro q ⟨hq, hK⟩
  rcases (caps p).c1g_sector_sides s hq with hs | hs | hs
  · exact False.elim (disjoint_left.mp ((P p).kzW s) hs
      ((hlocal p q ((caps p).d1r s hq)).mp hK))
  · apply ((caps p).face s).aPE 2
    rwa [(caps p).c8t]
  · apply ((caps p).face s).aPE 1
    rwa [(caps p).dkX]
include hdisjoint hlocal j8 hmatch in
theorem r4P
    (p : D.vertices) (s : Bool × Bool) (e : D.ajr) {q : M}
    (hq : q ∈ ((caps p).face s).carrier ∩ D.ele cut e) :
    ∃ terminal : Bool, D.afi e terminal = p ∧
      q = D.ahk e terminal (cut e terminal) := by
  obtain ⟨t, ht, rfl⟩ := hq.2
  have biM : t ∈ Icc (0 : ℝ) 1 := by
    have hp := D.i8L j8 e
    exact ⟨hp.1.le.trans ht.1, ht.2.trans hp.2.2.le⟩
  obtain ⟨terminal, hp, u, hu, heq⟩ := D.nx8
    P caps hdisjoint hlocal cut j8 hmatch p e (mem_iUnion.mpr ⟨s, hq.1⟩) ⟨t, biM, rfl⟩
  refine ⟨terminal, hp, ?_⟩
  cases terminal
  · have gS6 : u ∈ Icc (0 : ℝ) 1 :=
      ⟨hu.1, hu.2.trans ((j8 e false).2.le.trans (by norm_num))⟩
    have hut : u = t := D.bzX e.1 e.2 gS6 biM heq
    have civ : t = cut e false := le_antisymm (hut ▸ hu.2) ht.1
    exact congrArg (D.edge e.1 e.2).map civ
  · have gS6 : 1 - u ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hu.1, hu.2, (j8 e true).2]
    have hut : 1 - u = t := D.bzX e.1 e.2 gS6 biM heq
    have civ : t = 1 - cut e true := by linarith [hu.2, ht.2]
    exact congrArg (D.edge e.1 e.2).map civ
include hdisjoint hlocal j8 hmatch in
theorem adPY (p : D.vertices) (s : Bool × Bool) (e : D.ajr) :
    (((caps p).face s).carrier ∩ D.ele cut e).Subsingleton := by
  intro q hq z hz
  obtain ⟨t, htp, hq⟩ := D.r4P P caps hdisjoint hlocal cut j8 hmatch
    p s e hq
  obtain ⟨u, hup, hz⟩ := D.r4P P caps hdisjoint hlocal cut j8 hmatch
    p s e hz
  have htu := D.r4Q e (htp.trans hup.symm)
  subst u
  exact hq.trans hz.symm
variable
  (region : D.vertices → Bool × Bool → D.regions)
  (hclosed : ∀ p s, (P p).a3F s ⊆ closure (connectedComponentIn
    (acU D.centers D.radius)ᶜ (region p s)))
  {e : D.ajr} {R : D.regions}
  {C : Qc (Qe ℝ (Fin 2)) M} {a b : ℝ}
  (G : D.aE6 e R C a b)
  {ua wa ub wb δ ra rb : ℝ}
  {Q : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  (B : G.azF Q δ ra rb)
include hdisjoint hlocal j8 hmatch hclosed in
theorem adJZ
    (hab : a < b) (hI : Icc a b ⊆ Icc (cut e false) (1 - cut e true))
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
      (G.strip Q (t, z) ∈ acU D.centers D.radius ↔ z = 0))
    (wD : B.faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R))
    (p : D.vertices) (s : Bool × Bool) (hne : region p s ≠ R)
    (j : Fin B.faces.interface.count × Bool) :
    aqX ((caps p).coordinates s) (B.faces.adI j)
      (afS (caps p).iO) (B.faces.aa5 j) := by
  have n8 : (B.faces.face j).carrier ⊆ B.faces.carrier :=
    subset_iUnion (fun v => (B.faces.face v).carrier) j
  have htrace := D.r3O hne
    (fun q hq => D.d4r (region p s)
      ⟨hclosed p s ((caps p).c1g_sector s hq.1), hq.2⟩)
    (fun q hq => D.d4r R ⟨wD (n8 hq.1), hq.2⟩)
  have hK : ((caps p).face s).carrier ∩ (B.faces.face j).carrier ⊆
      acU D.centers D.radius := fun _ hq => (htrace ▸ hq).1.2
  have hbase : B.faces.akz = (D.edge e.1 e.2).map '' Icc a b := by
    simpa only [ajc.akz, d4B,
      m8.apply_symm_apply] using G.nxW
  have hsub : ((caps p).face s).carrier ∩ (B.faces.face j).carrier ⊆
      ((caps p).face s).carrier ∩ D.ele cut e := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    have cYQ : q ∈ (D.edge e.1 e.2).map '' Icc a b := by
      rw [← B.kzK hab hzero]
      exact ⟨n8 hq.2, hK hq⟩
    exact image_mono hI cYQ
  have hs : (((caps p).face s).carrier ∩ (B.faces.face j).carrier).Subsingleton :=
    fun _ hq _ hz => D.adPY P caps hdisjoint hlocal cut j8 hmatch
      p s e (hsub hq) (hsub hz)
  by_cases hn : (((caps p).face s).carrier ∩ (B.faces.face j).carrier).Nonempty
  · obtain ⟨q, hq⟩ := hn
    apply aqX.point q
    · rw [← (caps p).c0p]
      exact D.adPX P caps hlocal p s ⟨hq.1, hK hq⟩
    · rw [← B.faces.c0p]
      have cZY : q ∈ B.faces.akz := by
        rw [hbase, ← B.kzK hab hzero]
        exact ⟨n8 hq.2, hK hq⟩
      have cW := B.faces.b9t (Or.inl (Or.inl (Or.inl cZY)))
      exact ⟨subset_closure hq.2, fun h => cW.2 (interior_mono n8 h)⟩
    · rw [← (caps p).aCZ, ← B.faces.aLP]
      exact fun _ hz => hs hz hq
  · apply aqX.disjoint
    rw [← (caps p).aCZ, ← B.faces.aLP]
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
end PoincareMT.Topology.Surface.afO
end
section
open Set Classical
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
structure awe where
  decomposition : afO (M := M)
  chart : decomposition.regions → decomposition.centers
  patches : ∀ p : decomposition.vertices,
    aeO decomposition.radius (p : M)
  region : decomposition.vertices → Bool × Bool → decomposition.regions
  caps : ∀ p, aeO.aqm (patches p)
    (fun s => (chart (region p s) : M))
  cut : decomposition.ajr → Bool → ℝ
  graphs : ∀ p : decomposition.aoB,
    decomposition.aGE p.1.2 p.1.1
      (chartAt Plane (chart p.1.1 : M)).symm (cut p.1.2 false) (1 - cut p.1.2 true)
  aRS : ∀ p : decomposition.aoB,
    decomposition.aNz patches region (fun R => (chart R : M)) caps
      p.1.2 p.1.1 ((graphs p).piece (graphs p).asn) false (cut p.1.2 false)
  aRT : ∀ p : decomposition.aoB,
    decomposition.aNz patches region (fun R => (chart R : M)) caps
      p.1.2 p.1.1 ((graphs p).piece (graphs p).asR) true (cut p.1.2 true)
  chains : ∀ p, (graphs p).aPD (aRS p).direction (aRT p).direction
  width : ℝ
  length : ℝ
  anr : 0 < width
  length_pos : 0 < length
  bands : ∀ p i, ((graphs p).piece i).azF
    ((chains p).atz i) width length length
  ce1 : decomposition.regions → vE
  hoG : ∀ R, ∃ (b : AffineBasis (Fin 3) ℝ Plane)
    (lines : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop),
    ce1 R = ((vE.single b b.ind).ac7 lines).amV P ∧
      (ce1 R).tobzA.support ⊆ interior (convexHull ℝ (range b))
  refined : decomposition.r4D chart cut graphs chains bands caps region ce1
  refinement : i8H
    (decomposition.dyt chart cut graphs chains bands refined.mesh caps)
    (decomposition.fAk chart cut graphs chains bands refined.mesh caps)
  bxG : ∀ R : decomposition.regions, closure (connectedComponentIn
    (acU decomposition.centers decomposition.radius)ᶜ R) ⊆
      (chartAt Plane (chart R : M)).source
  r17 : ∀ p q, p ≠ q → Disjoint (patches p).carrier (patches q).carrier
  fbr : ∀ p s, ((caps p).face s).carrier ⊆ closure (connectedComponentIn
    (acU decomposition.centers decomposition.radius)ᶜ (region p s))
  ceZ : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3)
  d4m : length ≤ 1
  length_lt_one : length < 1
  n2Q : ∀ p (i j : Fin (graphs p).count), i.succ = j.castSucc →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < width → |w| < width →
        ((graphs p).piece i).strip ((chains p).atz i) (t, z) =
          ((graphs p).piece j).strip ((chains p).atz j) (s, w) → t = 1 ∧ s = 0
  r18 : ∀ i j : decomposition.aGD chart cut graphs,
    decomposition.elg chart cut graphs i j → Disjoint
      (((graphs i.1).piece i.2).strip ((chains i.1).atz i.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Ioo (-width) width))
      (((graphs j.1).piece j.2).strip ((chains j.1).atz j.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Ioo (-width) width))
  rE_regions : ∀ p i, (bands p i).faces.carrier ⊆ closure (connectedComponentIn
    (acU decomposition.centers decomposition.radius)ᶜ p.1.1)
  rE_boundary : ∀ p i, (bands p i).faces.carrier ∩
    acU decomposition.centers decomposition.radius =
      (decomposition.edge p.1.2.1 p.1.2.2).map ''
        Icc ((graphs p).cut i.castSucc) ((graphs p).cut i.succ)
  rE_adjacent : ∀ p (i j : Fin (graphs p).count), i.succ = j.castSucc →
    (bands p i).faces.carrier ∩ (bands p j).faces.carrier =
      (chartAt Plane (chart p.1.1 : M)).symm '' segment ℝ
        (chartAt Plane (chart p.1.1 : M)
          ((decomposition.edge p.1.2.1 p.1.2.2).map ((graphs p).cut i.succ)))
        (chartAt Plane (chart p.1.1 : M)
          ((decomposition.edge p.1.2.1 p.1.2.2).map ((graphs p).cut i.succ)) +
            length • (chains p).direction i.succ)
  rE_caps : ∀ p i, (bands p i).faces.carrier ∩
    decomposition.aYG caps region p.1.1 =
      (if i = (graphs p).asn then (aRS p).be8 length else ∅) ∪
        (if i = (graphs p).asR then (aRT p).be8 length else ∅)
  adKa : ∀ R, (ce1 R).tobzA.support =
    closure ((chartAt Plane (chart R : M)) ''
      (connectedComponentIn (acU decomposition.centers decomposition.radius)ᶜ R \
        decomposition.aZu chart cut graphs chains bands caps region R))
  r19 : ∀ R, (chartAt Plane (chart R : M)).symm '' (ce1 R).tobzA.support =
    closure (connectedComponentIn (acU decomposition.centers decomposition.radius)ᶜ R \
      decomposition.aZu chart cut graphs chains bands caps region R)
  r2a : ∀ R, ((chartAt Plane (chart R : M)).symm '' (ce1 R).tobzA.support) ∩
    decomposition.aZu chart cut graphs chains bands caps region R ⊆
      frontier (decomposition.aZu chart cut graphs chains bands caps region R)
namespace awe
variable (T : awe (M := M))
omit [T2Space M] in
theorem jlE (p q : T.decomposition.vertices) (hpq : p ≠ q)
    (i j : Bool × Bool) : Disjoint ((T.caps p).face i).carrier ((T.caps q).face j).carrier :=
  (T.r17 p q hpq).mono ((T.caps p).d1r i)
    ((T.caps q).d1r j)
omit [T2Space M] in
theorem gpm
    (i j : T.decomposition.aGD T.chart T.cut T.graphs)
    (hij : T.decomposition.elg T.chart T.cut T.graphs i j) :
    Disjoint (T.bands i.1 i.2).faces.carrier (T.bands j.1 j.2).faces.carrier :=
  (T.r18 i j hij).mono (T.bands i.1 i.2).kAm
    (T.bands j.1 j.2).kAm
omit [T2Space M] in
theorem n3g (R : T.decomposition.regions) :
    (chartAt Plane (T.chart R : M)).symm '' (T.refined.mesh R).tobzA.support =
      closure (connectedComponentIn
        (acU T.decomposition.centers T.decomposition.radius)ᶜ R \
          T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands T.caps T.region R) := by
  rw [T.refined.support R]
  exact T.r19 R
omit [T2Space M] in
theorem s8T (R : T.decomposition.regions) :
    ((chartAt Plane (T.chart R : M)).symm '' (T.refined.mesh R).tobzA.support) ∩
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands T.caps T.region R ⊆
        frontier (T.decomposition.aZu
          T.chart T.cut T.graphs T.chains T.bands T.caps T.region R) := by
  rw [T.refined.support R]
  exact T.r2a R
abbrev Parent := T.decomposition.e65 T.chart T.cut T.graphs T.chains T.bands T.refined.mesh
noncomputable abbrev a7z :=
  T.decomposition.dyt T.chart T.cut T.graphs T.chains T.bands T.refined.mesh T.caps
noncomputable abbrev nw2 :=
  T.decomposition.fAk T.chart T.cut T.graphs T.chains T.bands T.refined.mesh T.caps
omit [T2Space M] in
theorem n3M (i : T.Parent) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (T.a7z i) (T.a7z i).source :=
  T.decomposition.r13 T.chart T.cut T.graphs T.chains T.bands
    T.refined.mesh T.caps i
omit [T2Space M] in
theorem n3N (i : T.Parent) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (T.a7z i).symm (T.a7z i).target :=
  T.decomposition.r14 T.chart T.cut T.graphs T.chains T.bands
    T.refined.mesh T.caps i
omit [T2Space M] in
theorem dyl (i : T.Parent) :
    convexHull ℝ (range (T.nw2 i)) ⊆ (T.a7z i).source :=
  T.decomposition.r15 T.chart T.cut T.graphs T.chains T.bands
    T.refined.mesh T.caps T.refined.source i
end awe
end PoincareMT.Topology.Surface
end
