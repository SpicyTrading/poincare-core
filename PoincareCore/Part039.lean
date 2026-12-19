/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor
import PoincareCore.Part033
import PoincareCore.Part034
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private theorem mts
    {f : S2 -> E3} (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    {c : E2 -> S2} (hc : ContMDiff (𝓡 2) (𝓡 2) ∞ c) (x u : E2) :
    fderiv Real (f ∘ c) x u =
      mfderiv (𝓡 2) (𝓡 3) f (c x) (mfderiv (𝓡 2) (𝓡 2) c x u) := by
  have h := mfderiv_comp x ((hf (c x)).mdifferentiableAt (by simp))
    ((hc x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun A : E2 →L[Real] E3 => A u) h
theorem zIe
    {f : S2 -> E3} (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (N : S2 -> S2) (hN : ContMDiff (𝓡 2) (𝓡 2) ∞ N)
    (hspan : ∀ (p : S2) (w : E3),
      (∀ u, inner Real w (mfderiv (𝓡 2) (𝓡 3) f p u) = 0) ↔
        ∃ c : Real, w = c • (N p : E3))
    (p : S2) (hreg : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) N p)) :
    ∃ (e : Qb E2 S2) (σ : Fin 2 -> Real),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, inner Real (N p : E3) (f (e x)) =
        inner Real (N p : E3) (f p) + ∑ i : Fin 2, σ i * x i ^ 2 := by
  let b := stereographic' 2 (-p)
  have hb : b ∈ maximalAtlas (𝓡 2) ∞ S2 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨-p, rfl⟩
  have hb0 : b p = 0 := by
    have h (q : S2) : stereographic' 2 q (-q) = 0 := by
      simp [stereographic', stereographic_apply_neg]
    simpa only [b, neg_neg] using h (-p)
  have hp : p ∈ b.source := by simp [b, ne_neg_of_mem_unit_sphere Real p]
  have hc0 : b.symm 0 = p := by simpa only [hb0] using b.left_inv hp
  have hc : ContMDiff (𝓡 2) (𝓡 2) ∞ b.symm := by
    rw [← contMDiffOn_univ]
    simpa only [b, stereographic'_target] using contMDiffOn_symm_of_mem_maximalAtlas hb
  let d : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ := {
    toPartialEquiv := b.symm.toPartialEquiv
    open_source := b.open_target
    open_target := b.open_source
    contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hb
    contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hb }
  have zIf (x : E2) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b.symm x :=
    ⟨d, by simp [d, b], fun _ _ => rfl⟩
  have j28 (x : E2) : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) b.symm x) :=
    ((zIf x).mfderivToContinuousLinearEquiv (by simp)).bijective
  let g : E2 -> E3 := f ∘ b.symm
  let n : E2 -> E3 := fun x => (N (b.symm x) : E3)
  have hg : ContDiff Real ∞ g := (hf.comp hc).contDiff
  have hNa : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q => (N q : E3)) :=
    contMDiff_coe_sphere.comp hN
  have hn : ContDiff Real ∞ n := (hNa.comp hc).contDiff
  have hn0 : n 0 = (N p : E3) := by simp only [n, hc0]
  have hunit (x : E2) : ‖n x‖ = 1 := norm_eq_of_mem_sphere (N (b.symm x))
  have horth (x u : E2) : inner Real (n x) (fderiv Real g x u) = 0 := by
    rw [mts hf hc]
    exact (hspan (b.symm x) (N (b.symm x))).mpr ⟨1, by simp⟩ _
  have hspan0 (w : E3) (hw : ∀ u, inner Real w (fderiv Real g 0 u) = 0) :
      ∃ c : Real, w = c • n 0 := by
    rw [hn0]
    apply (hspan p w).mp
    intro v
    obtain ⟨u, hu⟩ := (j28 0).surjective v
    have h := hw u
    rw [mts hf hc, hu, hc0] at h
    exact h
  have fOV (u : TangentSpace (𝓡 2) p) :
      mfderiv (𝓡 2) (𝓡 3) (fun q => (N q : E3)) p u =
        mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 -> E3) (N p)
          (mfderiv (𝓡 2) (𝓡 2) N p u) := by
    have h := mfderiv_comp p ((contMDiff_coe_sphere (n := 2) (N p)).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)) ((hN p).mdifferentiableAt (by simp))
    exact congrArg (fun A : TangentSpace (𝓡 2) p →L[Real] E3 => A u) h
  have hinj : Function.Injective (fderiv Real n 0) := by
    intro u v huv
    apply (j28 0).injective
    apply hreg.injective
    have hcoe : Function.Injective
        (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 -> E3) (N p)) := by
      convert! injective_mvfderiv_subtypeVal_sphere (N p)
    apply hcoe
    have hd (u : E2) : fderiv Real n 0 u =
        mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 -> E3) (N p)
          (mfderiv (𝓡 2) (𝓡 2) N p (mfderiv (𝓡 2) (𝓡 2) b.symm 0 u)) := by
      have h := mts hNa hc 0 u
      rw [hc0, fOV] at h
      exact h
    simpa only [hd] using huv
  let h : E2 -> Real := fun x => inner Real (n 0) (g x)
  have hh : ContDiff Real ∞ h := contDiff_const.inner Real hg
  have zIg : fderiv Real h 0 = 0 := by
    ext u
    have he := ((innerSL Real (n 0)).hasFDerivAt.comp 0
      (hg.differentiable (by simp) 0).hasFDerivAt).fderiv
    exact (congrArg (fun A : E2 →L[Real] Real => A u) he).trans (horth 0 u)
  have c98 := zIh hg hn hunit horth 0 hspan0 hinj
  have hH : Function.Bijective (fderiv Real (fderiv Real h) 0) := by
    refine ⟨c98, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp c98⟩
    exact (InnerProductSpace.toDual Real E2).toLinearEquiv.finrank_eq
  obtain ⟨a, σ, hσ, ha0, hazero, ha, hai, zF⟩ :=
    Poincare.Analysis.Calculus.Morse.zIi hh zIg hH
  let e := a.trans b.symm
  refine ⟨e, σ, hσ, ⟨ha0, by simp [b]⟩, ?_, ?_, ?_, ?_⟩
  · change b.symm (a 0) = p
    rw [hazero, hc0]
  · exact hc.comp_contMDiffOn (ha.contMDiffOn.mono inter_subset_left)
  · exact hai.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hb |>.mono inter_subset_left)
      (fun _ hx => hx.2)
  · intro x hx
    change inner Real (N p : E3) (f (b.symm (a x))) = _
    simpa only [h, g, Function.comp_apply, hn0, hc0] using zF x hx.1
theorem zIj
    (f : sphere (0 : Qa Real (Fin 3)) 1 ->
      Qa Real (Fin 3))
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ v : sphere (0 : Qa Real (Fin 3)) 1,
      {p : sphere (0 : Qa Real (Fin 3)) 1 |
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0}.Finite ∧
      ∀ p : sphere (0 : Qa Real (Fin 3)) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (v : Qa Real (Fin 3)) (f q)) p = 0 ->
        ∃ (e : Qb (Qa Real (Fin 2))
            (sphere (0 : Qa Real (Fin 3)) 1)) (σ : Fin 2 -> Real),
          (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          ∀ x ∈ e.source, inner Real (v : Qa Real (Fin 3)) (f (e x)) =
            inner Real (v : Qa Real (Fin 3)) (f p) +
              ∑ i : Fin 2, σ i * x i ^ 2 := by
  obtain ⟨N, hN, hnormal⟩ := zIb f hf
  have hne : (univ : Set S2).Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).mpr
      (by norm_num : (0 : Real) ≤ 1)
    exact ⟨⟨v, hv⟩, mem_univ _⟩
  obtain ⟨v, _, hv, hnv⟩ := zIk hN isOpen_univ hne
  refine ⟨v, ((qtN hN hv).union
    (qtN hN hnv)).subset ?_, ?_⟩
  · intro p hp
    exact (qtO hf.contMDiff N hnormal v p).mp hp
  · intro p hp
    have hcases := (qtO hf.contMDiff N hnormal v p).mp hp
    have hreg : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) N p) :=
      hcases.elim (hv p) (hnv p)
    obtain ⟨e, σ, hσ, he0, as4, he, hei, zF⟩ :=
      zIe hf.contMDiff N hN hnormal p hreg
    rcases hcases with hpos | hneg
    · exact ⟨e, σ, hσ, he0, as4, he, hei, by simpa only [hpos] using zF⟩
    · refine ⟨e, fun i => -σ i, ?_, he0, as4, he, hei, ?_⟩
      · intro i
        rcases hσ i with hi | hi <;> simp [hi]
      · intro x hx
        have h := zF x hx
        rw [hneg] at h
        change inner Real (-(v : E3)) (f (e x)) =
          inner Real (-(v : E3)) (f p) + ∑ i : Fin 2, σ i * x i ^ 2 at h
        simp only [inner_neg_left] at h
        rw [show (∑ i : Fin 2, -σ i * x i ^ 2) = -(∑ i : Fin 2, σ i * x i ^ 2) by
          simp only [neg_mul, Finset.sum_neg_distrib]]
        linarith
end Poincare.Manifold.kG
end
end
section
open Set
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
def dNU (lo hi : ℝ → ℝ) (a b : ℝ) :
    Set (Qa ℝ (Fin 2)) :=
  m8 ⁻¹'
    {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
structure bCf
    (F : Qb (Qa ℝ (Fin 2)) M)
    (lo hi : ℝ → ℝ) {a b : ℝ} (hab : a < b) where
  lower : auq M
  upper : auq M
  gap : ∀ t ∈ Icc a b, lo t < hi t
  a2C : dNU lo hi a b ⊆ F.source
  fAm : lower.map = fun z => F (m8.symm
    (a5k lo hi (m8 z)))
  kz0 : upper.map = lower.map
  nxh : lower.source = convexHull ℝ (range (bdz hab zero_lt_one))
  nxk : upper.source = convexHull ℝ (range (bmf hab zero_lt_one))
  mrn : InjOn lower.map lower.source
  mrp : InjOn upper.map upper.source
  cover : lower.carrier ∪ upper.carrier = F '' dNU lo hi a b
  nxm : lower.carrier ∩ upper.carrier = (lower.boundary 1).map '' Icc (0 : ℝ) 1
  kz1 : lower.boundary 1 = upper.boundary 1
  fFS : ∀ t : ℝ, (lower.boundary 2).map t =
    F (m8.symm (a + t * (b - a), lo (a + t * (b - a))))
  kzY : ∀ t : ℝ, (upper.boundary 0).map t =
    F (m8.symm (a + t * (b - a), hi (a + t * (b - a))))
  right_edge : ∀ t : ℝ, (lower.boundary 0).map t =
    F (m8.symm (b, lo b + t * (hi b - lo b)))
  left_edge : ∀ t : ℝ, (upper.boundary 2).map t =
    F (m8.symm (a, lo a + t * (hi a - lo a)))
theorem adL4
    (F : Qb (Qa ℝ (Fin 2)) M)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {lo hi : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hlo : ContDiffOn ℝ ∞ lo U) (hhi : ContDiffOn ℝ ∞ hi U)
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ U)
    (o8 : ∀ t ∈ Icc a b, lo t < hi t)
    (sW : dNU lo hi a b ⊆ F.source)
    (p : M) (lC : F.target ⊆ (chartAt (Qa ℝ (Fin 2)) p).source) :
    Nonempty (bCf F lo hi hab) := by
  let V := U ∩ interior {t | lo t < hi t}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hIV : Icc a b ⊆ V := by
    intro t ht
    refine ⟨hI ht, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((hlo t (hI ht)).continuousWithinAt.continuousAt (hU.mem_nhds (hI ht))).eventually_lt
      ((hhi t (hI ht)).continuousWithinAt.continuousAt (hU.mem_nhds (hI ht))) (o8 t ht)
  obtain ⟨f, g, hf, hg, hfs, hgs, hfi, hgi, hcover, hinter, hdiag, jG, j4,
      hright, hleft⟩ := adMi F hF auc hV
    (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
    (fun t ht => show t ∈ {t | lo t < hi t} from interior_subset ht.2) hab hIV sW p lC
  exact ⟨⟨f, g, o8, sW, hf, hg, hfs, hgs, hfi, hgi, hcover, hinter, hdiag,
    jG, j4, hright, hleft⟩⟩
namespace bCf
variable {F : Qb (Qa ℝ (Fin 2)) M}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
def face : Bool → auq M
  | false => B.lower
  | true => B.upper
omit [T2Space M] in
theorem c1g (i : Bool) : (B.face i).carrier ⊆ F '' dNU lo hi a b := by
  rw [← B.cover]
  cases i
  · exact subset_union_left
  · exact subset_union_right
omit [T2Space M] in
theorem c8D {z : M} {i : Bool} (hz : z ∈ (B.face i).carrier) :
    (m8 (F.symm z)).1 ∈ Icc a b ∧
      lo (m8 (F.symm z)).1 ≤ (m8 (F.symm z)).2 ∧
      (m8 (F.symm z)).2 ≤ hi (m8 (F.symm z)).1 := by
  obtain ⟨w, hw, rfl⟩ := B.c1g i hz
  rw [F.left_inv (B.a2C hw)]
  exact hw
include B in
omit [T2Space M] in
private theorem r3a {w : Qa ℝ (Fin 2)}
    (hw : w 0 ∈ Icc a b ∧ w 1 ∈ Icc (0 : ℝ) 1) :
    m8.symm (a5k lo hi (m8 w)) ∈
      dNU lo hi a b := by
  change m8
      (m8.symm (a5k lo hi (m8 w))) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
  rw [m8.apply_symm_apply, ← i8p B.gap]
  exact ⟨m8 w, hw, rfl⟩
omit [T2Space M] in
theorem fGr {z : M} (hz : z ∈ B.lower.carrier)
    (hx : (m8 (F.symm z)).1 = a) :
    z = F (m8.symm (a, lo a)) := by
  rw [B.lower.bOw] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [B.nxh] at hw
  have afm : w 0 ∈ Icc a b ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
    change w ∈ {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1}
    rw [← dNS hab zero_lt_one]
    exact Or.inl hw
  rw [B.fAm] at hx ⊢
  rw [F.left_inv (B.a2C (B.r3a afm)),
    m8.apply_symm_apply] at hx
  change w 0 = a at hx
  have hh := (fGm hab zero_lt_one w).mp hw
  simp only [sub_zero, sub_self, div_one, hx, zero_div] at hh
  have hy : w 1 = 0 := le_antisymm hh.2.1 hh.1
  apply congrArg F
  apply congrArg m8.symm
  change (w 0, lo (w 0) + w 1 * (hi (w 0) - lo (w 0))) = (a, lo a)
  simp [hx, hy]
omit [T2Space M] in
theorem fbN {z : M} (hz : z ∈ B.upper.carrier)
    (hx : (m8 (F.symm z)).1 = b) :
    z = F (m8.symm (b, hi b)) := by
  rw [B.upper.bOw] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [B.nxk] at hw
  have afm : w 0 ∈ Icc a b ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
    change w ∈ {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1}
    rw [← dNS hab zero_lt_one]
    exact Or.inr hw
  rw [B.kz0, B.fAm] at hx ⊢
  rw [F.left_inv (B.a2C (B.r3a afm)),
    m8.apply_symm_apply] at hx
  change w 0 = b at hx
  have hh := (gpO hab zero_lt_one w).mp hw
  simp only [sub_zero, div_one, hx, div_self (sub_ne_zero.mpr hab.ne')] at hh
  have hy : w 1 = 1 := le_antisymm hh.2.2 hh.2.1
  apply congrArg F
  apply congrArg m8.symm
  change (w 0, lo (w 0) + w 1 * (hi (w 0) - lo (w 0))) = (b, hi b)
  simp [hx, hy]
omit [T2Space M] in
theorem adMj {z : M} (hz : z ∈ F '' dNU lo hi a b)
    (hx : (m8 (F.symm z)).1 = b) :
    z ∈ (B.lower.boundary 0).map '' Icc (0 : ℝ) 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [F.left_inv (B.a2C hw)] at hx
  have hy : (m8 w).2 ∈ Icc (lo b) (hi b) := by
    simpa only [mem_Icc, ← hx] using hw.2
  have o8 : 0 < hi b - lo b := sub_pos.mpr (B.gap b (right_mem_Icc.mpr hab.le))
  let t := ((m8 w).2 - lo b) / (hi b - lo b)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) o8.le,
      (div_le_one o8).mpr (sub_le_sub_right hy.2 _)⟩
  refine ⟨t, ht, ?_⟩
  rw [B.right_edge]
  apply congrArg F
  have he : (b, lo b + t * (hi b - lo b)) = m8 w := by
    apply Prod.ext hx.symm
    dsimp [t]
    rw [div_mul_cancel₀ _ o8.ne']
    ring
  rw [he, m8.symm_apply_apply]
omit [T2Space M] in
private theorem adMk {e e' : aVx M} (h : e.map = e'.map) : e = e' := by
  cases e
  cases e'
  cases h
  rfl
omit [T2Space M] in
theorem r26 {hi' : ℝ → ℝ} {c d : ℝ} {hcd : c < d}
    (C : bCf F lo hi' hcd) (hjoin : b = c) (ju : hi b = hi' c) :
    B.lower.boundary 0 = C.upper.boundary 2 := by
  apply adMk
  funext t
  rw [B.right_edge, C.left_edge, ju, hjoin]
theorem adL7 {hi' : ℝ → ℝ} {c d : ℝ} {hcd : c < d}
    (C : bCf F lo hi' hcd) (hjoin : b = c) (ju : hi b = hi' c) :
    B.lower.carrier ∩ C.upper.carrier = (B.lower.boundary 0).map '' Icc (0 : ℝ) 1 := by
  apply Subset.antisymm
  · intro z hz
    have hB := B.c8D (i := false) hz.1
    have hC := C.c8D (i := true) hz.2
    apply B.adMj (B.c1g false hz.1)
    exact le_antisymm hB.1.2 (hjoin.symm ▸ hC.1.1)
  · intro z hz
    constructor
    · exact B.lower.aoL.frontier_subset (B.lower.aPE 0 hz)
    · rw [B.r26 C hjoin ju] at hz
      exact C.upper.aoL.frontier_subset (C.upper.aPE 2 hz)
omit [T2Space M] in
theorem adL9 {hi' : ℝ → ℝ} {c d : ℝ} {hcd : c < d}
    (C : bCf F lo hi' hcd) (hsep : b < c) (i j : Bool) :
    Disjoint (B.face i).carrier (C.face j).carrier := by
  apply disjoint_left.mpr
  intro z hzB hzC
  have hB := B.c8D hzB
  have hC := C.c8D hzC
  exact (not_lt_of_ge (hC.1.1.trans hB.1.2)) hsep
end bCf
namespace r3b
end r3b
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private theorem r3q (a b : Plane) (t : ℝ) :
    adz a b t = AffineMap.lineMap a b t := by
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem g2z (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  exact r3q a b t
private theorem nxz (b : AffineBasis (Fin 3) ℝ Plane)
    (i : Fin 3) : affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆
      convexHull ℝ (range b) := by
  rw [affineSegment_eq_segment]
  exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
private theorem adMT (b : AffineBasis (Fin 3) ℝ Plane)
    {z : Plane} (hz : z ∈ convexHull ℝ (range b)) (i : Fin 3) : 0 ≤ b.coord i z := by
  have h : ∀ j, 0 ≤ b.coord j z := by
    simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hz
  exact h i
private theorem adMU (b : AffineBasis (Fin 3) ℝ Plane)
    (i : Fin 3) :
    convexHull ℝ (range b) ∩ {z | b.coord i z = 0} =
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  rw [fLW (range b) (b.coord i)
    (by rintro z ⟨j, rfl⟩; rw [b.coord_apply]; split_ifs <;> norm_num)]
  rw [affineSegment_eq_segment, ← convexHull_pair]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩
    have hji : j ≠ i := by intro h; subst j; simp at hj
    fin_cases i <;> fin_cases j <;> simp_all [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  · rintro (rfl | rfl)
    · refine ⟨mem_range_self _, ?_⟩
      fin_cases i <;> simp [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
    · refine ⟨mem_range_self _, ?_⟩
      fin_cases i <;> simp [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
private theorem adMV
    (b c : AffineBasis (Fin 3) ℝ Plane)
    (hc : convexHull ℝ (range c) ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    (∃ k : Fin 3,
      convexHull ℝ (range c) ∩ affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) =
        affineSegment ℝ (c (k.succAbove 0)) (c (k.succAbove 1))) ∨
    ∃ j : Fin 3,
      convexHull ℝ (range c) ∩ affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆
        {c j} := by
  classical
  let U : Finset (Fin 3) := Finset.univ.filter fun j => b.coord i (c j) = 0
  have hnonneg (z : Plane) (hz : z ∈ range c) : 0 ≤ b.coord i z :=
    adMT b (hc (subset_convexHull ℝ _ hz)) i
  have hinter : convexHull ℝ (range c) ∩
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) =
      convexHull ℝ (c '' (U : Set (Fin 3))) := by
    rw [← adMU]
    have dO0 : convexHull ℝ (range c) ∩
        (convexHull ℝ (range b) ∩ {z | b.coord i z = 0}) =
        convexHull ℝ (range c) ∩ {z | b.coord i z = 0} := by
      ext z
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc h.1, h.2⟩⟩
    rw [dO0, fLW (range c) (b.coord i) hnonneg]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_range, mem_ofPred_eq, mem_image, Finset.mem_coe,
      U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hj⟩
  have adMW : U ≠ Finset.univ := by
    intro hall
    have hzero (j : Fin 3) : b.coord i (c j) = 0 := by
      have hj : j ∈ U := hall ▸ Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    have gvc : b.coord i (b i) = 0 := by
      rw [← c.affineCombination_coord_eq_self (b i),
        Finset.univ.map_affineCombination c (fun j => c.coord j (b i))
          (c.sum_coord_apply_eq_one (b i)) (b.coord i),
        Finset.univ.affineCombination_eq_linear_combination _ _ (c.sum_coord_apply_eq_one (b i))]
      simp only [Function.comp_apply, hzero, smul_zero, Finset.sum_const_zero]
    simp at gvc
  have hcard : U.card < 3 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ U, adMW⟩)
    simpa using hlt
  have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rw [hinter]
  rcases hcases with hzero | hone | htwo
  · right
    exact ⟨0, by simp [Finset.card_eq_zero.mp hzero]⟩
  · right
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
    exact ⟨j, by simp [hj]⟩
  · left
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show U.card < (Finset.univ : Finset (Fin 3)).card by simpa using hcard)
    have hU : U = Finset.univ.erase k := Finset.eq_of_subset_of_card_le
      (fun j hj => Finset.mem_erase.mpr ⟨by intro heq; subst j; exact hk hj, Finset.mem_univ j⟩)
      (by simp [htwo])
    have hpair : (Finset.univ.erase k : Finset (Fin 3)) = {k.succAbove 0, k.succAbove 1} := by
      fin_cases k <;> decide
    exact ⟨k, by simp only [hU, hpair, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, affineSegment_eq_segment, convexHull_pair]⟩
private theorem adMX (a b c d : ℝ)
    (hc : c ∉ Ioo a b) (hd : d ∉ Ioo a b) :
    Icc a b ⊆ Icc c d ∨ (Icc a b ∩ Icc c d ⊆ {a}) ∨
      (Icc a b ∩ Icc c d ⊆ {b}) := by
  by_cases hca : c ≤ a
  · by_cases hbd : b ≤ d
    · exact Or.inl (fun _ hx => ⟨hca.trans hx.1, hx.2.trans hbd⟩)
    · have hda : d ≤ a := le_of_not_gt (fun had => hd ⟨had, lt_of_not_ge hbd⟩)
      right
      left
      intro x hx
      exact mem_singleton_iff.mpr (le_antisymm (hx.2.2.trans hda) hx.1.1)
  · have hbc : b ≤ c := le_of_not_gt (fun hcb => hc ⟨lt_of_not_ge hca, hcb⟩)
    right
    right
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1.2 (hbc.trans hx.2.1))
private theorem nxA {a c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    uIcc a c ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => ⟨(le_min ha.1 hc.1).trans hx.1, hx.2.trans (max_le ha.2 hc.2)⟩
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
  {F : Qb Plane M} {b : AffineBasis (Fin 3) ℝ Plane} {S : Finset M}
namespace dm0
variable (D : dm0 F b S)
include D in
omit [T2Space M] in
theorem kz6 : convexHull ℝ (range b) ⊆ F.source := by
  rw [← D.support, ← dNN]
  intro z hz
  obtain ⟨t, ht⟩ := mem_iUnion.mp hz
  exact D.ayI t ht
omit [T2Space M] in
theorem r3r (t : D.mesh.Triangle) (i : Fin 3) :
    (∃ k : Fin 3,
      (D.face t).carrier ∩ (F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) =
        ((D.face t).boundary k).map '' Icc (0 : ℝ) 1) ∨
    ∃ j : Fin 3,
      (D.face t).carrier ∩ (F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) ⊆
        {F (acE D.mesh t j)} := by
  have hc : convexHull ℝ (range (acE D.mesh t)) ⊆ convexHull ℝ (range b) := by
    rw [← D.support]
    exact aMZ D.mesh t
  rw [D.aCZ, ← F.injOn.image_inter (D.ayI t)
    ((nxz b i).trans D.kz6)]
  rcases adMV b (acE D.mesh t) hc i with
    ⟨k, hk⟩ | ⟨j, hj⟩
  · left
    refine ⟨k, ?_⟩
    rw [hk, D.amf, image_comp, g2z]
  · right
    refine ⟨j, ?_⟩
    rintro q ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.mp (hj hz)]
    exact mem_singleton _
include D in
omit [T2Space M] in
theorem r3s (i : Fin 3) :
    InjOn (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hsrc (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) v ∈ F.source := by
    apply D.kz6
    apply nxz b i
    rw [← g2z]
    exact mem_image_of_mem _ hv
  have heq := F.injOn (hsrc s hs) (hsrc t ht) hst
  simp only [r3q] at heq
  apply AffineMap.lineMap_injective ℝ ?_ heq
  intro h
  have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective (b.ind.injective h)
  norm_num at h01
omit [T2Space M] in
theorem nxB (t : D.mesh.Triangle) (k i : Fin 3)
    (hsub : ((D.face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) :
    ∃ a c : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc (0 : ℝ) 1 ∧ a ≠ c ∧
      (∀ v : ℝ, ((D.face t).boundary k).map v =
        F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) (a + v * (c - a)))) ∧
      ((D.face t).boundary k).map 0 ∈ S ∧ ((D.face t).boundary k).map 1 ∈ S := by
  let B := acE D.mesh t
  have hzero : ((D.face t).boundary k).map 0 = F (B (k.succAbove 0)) := by
    simp [D.amf, adz, B]
  have hone : ((D.face t).boundary k).map 1 = F (B (k.succAbove 1)) := by
    simp [D.amf, adz, B]
  have r3t := hsub ⟨0, by simp, rfl⟩
  have r3u := hsub ⟨1, by simp, rfl⟩
  rw [hzero, ← g2z, image_image] at r3t
  rw [hone, ← g2z, image_image] at r3u
  obtain ⟨a, ha, hfa⟩ := r3t
  obtain ⟨c, hc, hfc⟩ := r3u
  have hsrc (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) v ∈ F.source := by
    apply D.kz6
    apply nxz b i
    rw [← g2z]
    exact mem_image_of_mem _ hv
  have hea := F.injOn (hsrc a ha)
    (D.ayI t (subset_convexHull ℝ _ (mem_range_self (k.succAbove 0)))) hfa
  have hec := F.injOn (hsrc c hc)
    (D.ayI t (subset_convexHull ℝ _ (mem_range_self (k.succAbove 1)))) hfc
  have cW : affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆
      frontier (convexHull ℝ (range b)) := by
    rw [dyu]
    intro q hq
    exact mem_iUnion.mpr ⟨i, hq⟩
  obtain ⟨_, _, _, _, _, _, _, cpc, cLV⟩ :=
    D.r3m t k (hsub.trans (image_mono cW))
  refine ⟨a, c, ha, hc, ?_, ?_, cpc, cLV⟩
  · intro hac
    have heq : B (k.succAbove 0) = B (k.succAbove 1) := hea.symm.trans (hac ▸ hec)
    have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective (B.ind.injective heq)
    norm_num at h01
  · intro v
    rw [D.amf]
    change F (adz (B (k.succAbove 0)) (B (k.succAbove 1)) v) = _
    rw [← hea, ← hec]
    congr 1
    simp only [adz]
    module
theorem r3v (t : D.mesh.Triangle) (i : Fin 3)
    (a c : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (kz7 : F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) a) ∈ S)
    (r3w : F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) c) ∈ S) :
    (∃ k : Fin 3,
      (D.face t).carrier ∩
        ((F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a c) =
        ((D.face t).boundary k).map '' Icc (0 : ℝ) 1) ∨
    ∃ j : Fin 3,
      (D.face t).carrier ∩
        ((F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a c) ⊆
        {F (acE D.mesh t j)} := by
  let e : ℝ → M := F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))
  change (∃ k : Fin 3, (D.face t).carrier ∩ (e '' uIcc a c) =
      ((D.face t).boundary k).map '' Icc (0 : ℝ) 1) ∨
    ∃ j : Fin 3, (D.face t).carrier ∩ (e '' uIcc a c) ⊆
      {F (acE D.mesh t j)}
  have bkd : F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) =
      e '' Icc (0 : ℝ) 1 := by
    rw [← g2z, image_image]
    rfl
  have cQ : e '' uIcc a c ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
    rw [bkd]
    exact image_mono (nxA ha hc)
  rcases D.r3r t i with ⟨k, hk⟩ | ⟨j, hj⟩
  · have adMY : ((D.face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆
        F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
      rw [← hk]
      exact inter_subset_right
    obtain ⟨s, u, hs, hu, hsu, u7, _, _⟩ :=
      D.nxB t k i adMY
    have hfun : ((D.face t).boundary k).map = e ∘ (AffineMap.lineMap s u) := by
      funext v
      rw [u7]
      simp only [e, Function.comp_apply, AffineMap.lineMap_apply_ring']
      congr 2
      ring
    have u6 : ((D.face t).boundary k).map '' Icc (0 : ℝ) 1 = e '' uIcc s u := by
      rw [hfun, image_comp, ← segment_eq_image_lineMap, segment_eq_uIcc]
    have hopen : ((D.face t).boundary k).map '' Ioo (0 : ℝ) 1 =
        e '' Ioo (min s u) (max s u) := by
      rw [hfun, image_comp, ← openSegment_eq_image_lineMap, openSegment_eq_Ioo' hsu]
    have abY (v : ℝ) (hvS : e v ∈ S) : v ∉ Ioo (min s u) (max s u) := by
      intro hv
      have hd := D.nxy t k
      rw [disjoint_left] at hd
      apply hd ?_ hvS
      rw [hopen]
      exact mem_image_of_mem e hv
    have adMZ : min a c ∉ Ioo (min s u) (max s u) := by
      by_cases hac : a ≤ c
      · simpa only [min_eq_left hac] using abY a kz7
      · simpa only [min_eq_right (le_of_not_ge hac)] using abY c r3w
    have fhW : max a c ∉ Ioo (min s u) (max s u) := by
      by_cases hac : a ≤ c
      · simpa only [max_eq_right hac] using abY c r3w
      · simpa only [max_eq_left (le_of_not_ge hac)] using abY a kz7
    have hinter : (D.face t).carrier ∩ (e '' uIcc a c) =
        e '' (uIcc s u ∩ uIcc a c) := by
      calc
        _ = ((D.face t).carrier ∩
            (F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))) ∩
            (e '' uIcc a c) := by
          ext q
          exact ⟨fun h => ⟨⟨h.1, cQ h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
        _ = e '' (uIcc s u ∩ uIcc a c) := by
          rw [hk, u6, ← (D.r3s i).image_inter
            (nxA hs hu) (nxA ha hc)]
    have hstart : e s = F (acE D.mesh t (k.succAbove 0)) := by
      have heq : ((D.face t).boundary k).map 0 = e s := by simpa [e] using u7 0
      rw [← heq]
      simp [D.amf, adz]
    have j6 : e u = F (acE D.mesh t (k.succAbove 1)) := by
      have heq : ((D.face t).boundary k).map 1 = e u := by simpa [e] using u7 1
      rw [← heq]
      simp [D.amf, adz]
    have hpoint (v : ℝ) (hv : v = s ∨ v = u)
        (r3x : uIcc s u ∩ uIcc a c ⊆ {v}) :
        ∃ j : Fin 3, (D.face t).carrier ∩ (e '' uIcc a c) ⊆
          {F (acE D.mesh t j)} := by
      rcases hv with rfl | rfl
      · refine ⟨k.succAbove 0, ?_⟩
        rw [hinter]
        rintro q ⟨w, hw, rfl⟩
        rw [mem_singleton_iff.mp (r3x hw), hstart]
        exact mem_singleton _
      · refine ⟨k.succAbove 1, ?_⟩
        rw [hinter]
        rintro q ⟨w, hw, rfl⟩
        rw [mem_singleton_iff.mp (r3x hw), j6]
        exact mem_singleton _
    rcases adMX (min s u) (max s u) (min a c) (max a c)
      adMZ fhW with oL | hleft | hright
    · left
      refine ⟨k, ?_⟩
      change uIcc s u ⊆ uIcc a c at oL
      rw [hinter, u6, inter_eq_left.mpr oL]
    · exact Or.inr (hpoint (min s u) (by by_cases h : s ≤ u <;> simp [min_def, h]) hleft)
    · exact Or.inr (hpoint (max s u) (by by_cases h : s ≤ u <;> simp [max_def, h]) hright)
  · right
    exact ⟨j, fun q hq => hj ⟨hq.1, cQ hq.2⟩⟩
end dm0
end PoincareMT.Topology.Surface
end
