/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors.
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved. -/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.DiscreteSubset
import PoincareCore.Part024
import PoincareCore.Part022
import PoincareCore.Part025
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContDiffOn
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => AffineBasis
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => HasDerivAt
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => HasFDerivAt
local notation:max "Qj" => IsPathConnected
local notation:max "Qk" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zJR
    {g : S2 → E3}
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : H '' range g = shear '' sphere (0 : E3) 1) :
    ∃ B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B '' sphere (0 : E3) 1 = range g := by
  refine ⟨shear.trans H.symm, ?_⟩
  rw [Diffeomorph.coe_trans, image_comp]
  rw [← hH]
  exact H.toEquiv.symm_image_image (range g)
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev S2 := Metric.sphere (0 : Qa Real (Fin 3)) 1
theorem zIt
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (hC : {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}.Finite)
    (hinj : InjOn h {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}) :
    ∃ A : Set Real, A.Finite ∧
      (∀ a ∈ A, ∀ p, h p = a -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) ∧
      (∀ a ∈ A, Finite (ConnectedComponents (h ⁻¹' {a} : Set S2))) ∧
      ∀ p q, mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 ->
        mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 ->
        h q ∈ connectedComponentIn Aᶜ (h p) -> p = q := by
  let C : Set S2 := {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}
  obtain ⟨A, hA, hdisj, ahw⟩ :=
    Poincare.Analysis.Calculus.Morse.zIu (hC.image h)
  have l7 (a : Real) (ha : a ∈ A) (p : S2) (hp : h p = a) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0 := by
    intro hzero
    exact Set.disjoint_left.mp hdisj ha ⟨p, hzero, hp⟩
  refine ⟨A, hA, l7, ?_, ?_⟩
  · intro a ha
    exact Poincare.Geometry.Manifold.ahV.kFo
      (n := 1) hh a ((isClosed_singleton.preimage hh.continuous).isCompact) (l7 a ha)
  · intro p q hp hq aap
    exact hinj hp hq (Poincare.Analysis.Calculus.Morse.zIv
      ahw ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ aap)
end Poincare.Manifold.kG
end
end
section
open Set SignType
namespace amA
variable {X : Type*} [Qe X] {S C : Set X}
theorem abrt [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [ConnectedSpace S] (hS : IsClosed S) (hC : IsOpen C)
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    ∃ a : X → SignType, ContinuousOn a Sᶜ ∧ ∃ u : SignType, u ≠ 0 ∧
      (∀ z : S × Ioo (-1 : ℝ) 1, 0 < (z.2 : ℝ) → a (H z) = u) ∧
      (∀ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) < 0 → a (H z) = -u) := by
  classical
  let s0 : S := Classical.choice inferInstance
  let : Nonempty X := ⟨s0.val⟩
  let : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨a0, a1, ha0, ha1, lV⟩ := abq9 hS hC H hbase
  have ha1H : Continuous (fun z : S × Ioo (-1 : ℝ) 1 => a1 (H z)) :=
    ha1.comp_continuous (continuous_subtype_val.comp H.continuous) (fun z => (H z).property)
  let u : SignTypeˣ := a1 (H (aT1 s0))
  have hconst (z : S × Ioo (-1 : ℝ) 1) : a1 (H z) = u :=
    (inferInstance : PreconnectedSpace (S × Ioo (-1 : ℝ) 1)).constant ha1H
  refine ⟨fun x => (a0 x : SignType), Units.continuous_val.comp_continuousOn ha0,
    (u : SignType), u.ne_zero, ?_, ?_⟩
  · intro z hz
    have heq := lV z (ne_of_gt hz)
    rw [hconst z, sign_pos hz, one_mul] at heq
    exact heq.symm
  · intro z hz
    have heq := lV z (ne_of_lt hz)
    rw [hconst z, sign_neg hz, neg_one_mul] at heq
    simpa only [neg_neg] using congrArg Neg.neg heq.symm
theorem rcU [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [ConnectedSpace S]
    (hS : IsClosed S) (hC : IsOpen C) (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (zp zn : S × Ioo (-1 : ℝ) 1) (hp : 0 < (zp.2 : ℝ)) (hm : (zn.2 : ℝ) < 0) :
    (H zn : X) ∉ connectedComponentIn Sᶜ (H zp : X) := by
  obtain ⟨a, ha, u, hu, hpos, hneg⟩ := abrt hS hC H hbase
  intro hmem
  have heq : a (H zp) = a (H zn) :=
    isPreconnected_connectedComponentIn.constant
      (ha.mono (connectedComponentIn_subset Sᶜ (H zp : X)))
      (mem_connectedComponentIn (e3J H hbase zp (ne_of_gt hp)).1)
      hmem
  rw [hpos zp hp, hneg zn hm] at heq
  exact hu (SignType.self_eq_neg_iff.mp heq)
end amA
end
section
open Set
namespace amA
variable {B X : Type*} [MetricSpace B] [LocallyCompactSpace B] [Qe X]
theorem abrd
    (c1 c2 : Qc (B × Ico (0 : ℝ) 1) X) (i : B → X)
    {K : Set B} (hK : IsCompact K)
    (hK1 : ∀ b ∈ K, aeM b ∈ c1.source)
    (hK2 : ∀ b ∈ K, aeM b ∈ c2.source)
    (dxR : ∀ b, aeM b ∈ c1.source → c1 (aeM b) = i b)
    (fEv : ∀ b, aeM b ∈ c2.source → c2 (aeM b) = i b) :
    ∃ d : Qc (B × Ico (0 : ℝ) 1) X,
      d.source = c2.source ∧ d.target = c2.target ∧
      (∀ b, aeM b ∈ d.source → d (aeM b) = i b) ∧
      ∃ V, IsOpen V ∧ aeM '' K ⊆ V ∧
        V ⊆ c1.source ∩ d.source ∧ EqOn c1 d V := by
  let e := c2.trans c1.symm
  let W := aeM ⁻¹' c1.source ∩ aeM ⁻¹' c2.source
  have csB : Continuous (aeM : B → B × Ico (0 : ℝ) 1) :=
    continuous_id.prodMk continuous_const
  have hW : IsOpen W := (c1.open_source.preimage csB).inter
    (c2.open_source.preimage csB)
  have hKW : K ⊆ W := fun b hb => ⟨hK1 b hb, hK2 b hb⟩
  have hsource (b : B) (hb : b ∈ W) : aeM b ∈ e.source := by
    refine ⟨hb.2, ?_⟩
    change c2 (aeM b) ∈ c1.target
    rw [fEv b hb.2, ← dxR b hb.1]
    exact c1.map_source hb.1
  have nT (b : B) (hb : b ∈ W) : e (aeM b) = aeM b := by
    change c1.symm (c2 (aeM b)) = aeM b
    rw [fEv b hb.2, ← dxR b hb.1]
    exact c1.left_inv hb.1
  obtain ⟨N, _, _, iVR, H, _, bWF, hpres, V, hV, hKV, hVN, hagree⟩ :=
    abre e hW hK hKW hsource nT
  have hNE : N ⊆ e.source := iVR.trans inter_subset_left
  have hN2 : N ⊆ c2.source := fun _ hz => (hNE hz).1
  let d := H.transOpenPartialHomeomorph c2
  have hdS : d.source = c2.source := hpres c2.source hN2
  have hHE {z : B × Ico (0 : ℝ) 1} (hz : z ∈ V) : H z ∈ e.source := by
    have hzE : z ∈ e.source := hNE (hVN hz)
    have hp := hpres e.source hNE
    change z ∈ H ⁻¹' e.source
    rw [hp]
    exact hzE
  have hV1 : V ⊆ c1.source := by
    intro z hz
    have hz1 : e (H z) ∈ c1.source := (e.map_source (hHE hz)).1
    rwa [hagree z hz] at hz1
  refine ⟨d, hdS, rfl, ?_, V, hV, hKV, ?_, ?_⟩
  · intro b hb
    change c2 (H (aeM b)) = i b
    rw [bWF b]
    exact fEv b (hdS ▸ hb)
  · intro z hz
    exact ⟨hV1 hz, hdS.symm ▸ hN2 (hVN hz)⟩
  · intro z hz
    change c1 z = c2 (H z)
    calc
      c1 z = c1 (e (H z)) := congrArg c1 (hagree z hz).symm
      _ = c2 (H z) := c1.right_inv (hHE hz).2
end amA
end
section
open Set NormedSpace
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
noncomputable def bzt (w : a0f n theta) (i : Fin (n + 3)) : ℂ :=
  Circle.exp (a9H w i)
theorem abTB (w : a0f n theta) (i : Fin (n + 3)) :
    ‖bzt w i‖ = 1 := Circle.norm_coe _
theorem rm1 (w : a0f n theta) :
    Function.Injective (bzt w) := by
  intro i j hij
  apply abTC w
  apply AddCircle.homeomorphCircle'.injective
  exact Subtype.ext hij
theorem abTD :
    Continuous (bzt : a0f n theta → Fin (n + 3) → ℂ) := by
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (Circle.exp.continuous.comp
    ((abTE i).comp continuous_subtype_val))
theorem m7w (w : a0f n theta) (i : Fin (n + 3)) :
    (Circle.exp (a9H w i + w.val i) : ℂ) = bzt w (i + 1) :=
  congrArg (fun z : AddCircle (2 * Real.pi) => (AddCircle.homeomorphCircle' z : ℂ))
    (rm2 w i)
theorem m7x (w : a0f n theta) (i : Fin (n + 3)) :
    LinearIndependent ℝ
      ((↑) : ↥({bzt w i, bzt w (i + 1)} : Set ℂ) → ℂ) := by
  have h := Complex.abTF
    (a := a9H w i) (b := a9H w i + w.val i)
    (by linarith [(w.property.1 i).1]) (by simpa using (w.property.1 i).2)
  rw [m7w] at h
  exact h
def cE6 (w : a0f n theta) (i : Fin (n + 3)) : Set ℂ :=
  segment ℝ (bzt w i) (bzt w (i + 1))
theorem m7y (w : a0f n theta) (i : Fin (n + 3)) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (cE6 w i) := by
  simpa only [convexHull_pair, cE6] using
    (m7x w i).iZr
theorem m7z (w : a0f n theta) (i : Fin (n + 3)) :
    NormedSpace.normalize '' cE6 w i =
      (fun z : AddCircle (2 * Real.pi) => (AddCircle.homeomorphCircle' z : ℂ)) ''
        gcC w i := by
  calc
    NormedSpace.normalize '' cE6 w i =
        (fun phi => (Circle.exp phi : ℂ)) '' Icc (a9H w i) (a9H w i + w.val i) := by
      unfold cE6
      rw [← m7w]
      exact Complex.koM
        (by linarith [(w.property.1 i).1]) (by simpa using (w.property.1 i).2)
    _ = _ := by rw [gcC, image_image]; rfl
private theorem rm3 (w : a0f n theta) (i : Fin (n + 3))
    {z : AddCircle (2 * Real.pi)}
    (hz : z ∈ ({dZ8 w i, dZ8 w (i + 1)} :
      Set (AddCircle (2 * Real.pi)))) :
    (AddCircle.homeomorphCircle' z : ℂ) ∈
      ({bzt w i, bzt w (i + 1)} : Set ℂ) := by
  rcases hz with rfl | hz
  · exact mem_insert _ _
  · rw [mem_singleton_iff] at hz
    subst z
    exact mem_insert_of_mem _ (mem_singleton _)
private theorem rm4 (w : a0f n theta) (i : Fin (n + 3))
    {z : ℂ} (hz : z ∈ ({bzt w i, bzt w (i + 1)} : Set ℂ)) :
    z ∈ cE6 w i := by
  rw [cE6, ← convexHull_pair]
  exact subset_convexHull ℝ _ hz
theorem rm5 (w : a0f n theta)
    {i j : Fin (n + 3)} (hij : i ≠ j) {x y : ℂ}
    (hx : x ∈ cE6 w i) (hy : y ∈ cE6 w j)
    (hxy : NormedSpace.normalize x = NormedSpace.normalize y) :
    x = y ∧ x ∈ ({bzt w i, bzt w (i + 1)} : Set ℂ) ∩
      {bzt w j, bzt w (j + 1)} := by
  obtain ⟨z, hz, hzx⟩ := (m7z w i).subset ⟨x, hx, rfl⟩
  obtain ⟨z', hz', hzy⟩ := (m7z w j).subset ⟨y, hy, rfl⟩
  have hzz : z = z' := AddCircle.homeomorphCircle'.injective
    (Subtype.ext (hzx.trans (hxy.trans hzy.symm)))
  subst z'
  have rP := (abTG w hij).subset ⟨hz, hz'⟩
  have rm6 := rm3 w i rP.1
  have rm7 := rm3 w j rP.2
  have hunit : NormedSpace.normalize (AddCircle.homeomorphCircle' z : ℂ) =
      (AddCircle.homeomorphCircle' z : ℂ) :=
    normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)
  have hxe : x = (AddCircle.homeomorphCircle' z : ℂ) :=
    m7y w i hx (rm4 w i rm6)
      (hzx.symm.trans hunit.symm)
  have hye : y = (AddCircle.homeomorphCircle' z : ℂ) :=
    m7y w j hy (rm4 w j rm7)
      (hzy.symm.trans hunit.symm)
  exact ⟨hxe.trans hye.symm, hxe ▸ ⟨rm6, rm7⟩⟩
theorem abTH (w : a0f n theta) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (⋃ i, cE6 w i) := by
  intro x hx y hy hxy
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
  by_cases hij : i = j
  · subst j
    exact m7y w i hxi hyj hxy
  · exact (rm5 w hij hxi hyj hxy).1
theorem rm8 (w : a0f n theta) (i j : Fin (n + 3)) :
    cE6 w i ∩ cE6 w j ⊆
      convexHull ℝ ({bzt w i, bzt w (i + 1)} ∩
        {bzt w j, bzt w (j + 1)}) := by
  by_cases hij : i = j
  · subst j
    rw [inter_self, inter_self, convexHull_pair]
    exact Subset.rfl
  · intro x hx
    exact subset_convexHull ℝ _ (rm5 w hij hx.1 hx.2 rfl).2
theorem abTI (w : a0f n theta) :
    NormedSpace.normalize '' (⋃ i, cE6 w i) = Metric.sphere (0 : ℂ) 1 := by
  rw [image_iUnion]
  simp_rw [m7z]
  rw [← image_iUnion, abTJ]
  apply Subset.antisymm
  · rintro _ ⟨z, _, rfl⟩
    simpa only [Metric.mem_sphere, dist_zero_right] using Circle.norm_coe
      (AddCircle.homeomorphCircle' z)
  · intro z hz
    let u : Circle := ⟨z, hz⟩
    exact ⟨AddCircle.homeomorphCircle'.symm u, mem_univ _,
      congrArg Subtype.val (AddCircle.homeomorphCircle'.apply_symm_apply u)⟩
end PoincareMT.aY.Smoothing
end
section
noncomputable section
open scoped Manifold ContDiff Topology
open Set
universe u
namespace Poincare.Topology
def b2S
    {N : Nat} {X : Type u} [Qe X] [CompactSpace X] [Nonempty X]
    (e : C(X, Qa Real (Fin N))) : Qa Real (Fin N) → X :=
  fun z => Classical.choose (isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((continuous_const : Continuous (fun _ : X => z)).dist e.continuous).continuousOn)
theorem gPc
    {N : Nat} {X : Type u} [Qe X] [CompactSpace X] [Nonempty X]
    (e : C(X, Qa Real (Fin N)))
    (z : Qa Real (Fin N)) (q : X) :
    dist z (e (b2S e z)) ≤ dist z (e q) :=
  (Classical.choose_spec (isCompact_univ.exists_isMinOn Set.univ_nonempty
    ((continuous_const : Continuous (fun _ : X => z)).dist e.continuous).continuousOn)).2
      (Set.mem_univ q)
variable {N : Nat} {M : Type u} [Qe M]
  [Qk (Qa Real (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
theorem zYT
    [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p)) :
    ∃ r : Real, 0 < r ∧
      ContinuousOn (b2S e)
        {z | Metric.infDist z (Set.range e) < r} ∧
      (∀ (p : M) (v : Qa Real (Fin N)),
        v ∈ (aP3 e p)ᗮ → ‖v‖ < r →
          b2S e (e p + v) = p) := by
  classical
  obtain ⟨C, hC, ahd⟩ := zYX e hs he hi
  let r : Real := 1 / (4 * C)
  have hr : 0 < r := by dsimp [r]; positivity
  have hunique (p : M) (v : Qa Real (Fin N))
      (hv : v ∈ (aP3 e p)ᗮ) (hnv : ‖v‖ < r)
      (q : M) (hq : dist (e p + v) (e q) ≤ dist (e p + v) (e p)) : q = p := by
    apply he.injective
    by_contra hne
    have hw : 0 < ‖e q - e p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcoef : 0 < 1 - 2 * C * ‖v‖ := by
      have cQ : ‖v‖ * (4 * C) < 1 :=
        (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hnv
      nlinarith only [cQ]
    have heq : e p + v - e q = v - (e q - e p) := by abel
    have hq' : ‖v - (e q - e p)‖ ≤ ‖v‖ := by
      simpa only [dist_eq_norm, heq, add_sub_cancel_left] using hq
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hq'
    have hip : inner Real v (e q - e p) ≤ C * ‖v‖ * ‖e q - e p‖ ^ 2 :=
      (le_abs_self _).trans (ahd p q v hv)
    have hstrict := mul_pos hcoef (sq_pos_of_pos hw)
    nlinarith only [hsq, norm_sub_sq_real v (e q - e p), hip, hstrict]
  have hnormal (p : M) (v : Qa Real (Fin N))
      (hv : v ∈ (aP3 e p)ᗮ) (hnv : ‖v‖ < r) :
      b2S e (e p + v) = p :=
    hunique p v hv hnv _ (gPc e (e p + v) p)
  have iJ (z : Qa Real (Fin N))
      (hz : Metric.infDist z (Set.range e) < r) :
      ∀ q : M, dist z (e q) ≤ dist z (e (b2S e z)) →
        q = b2S e z := by
    obtain ⟨y, ⟨q0, rfl⟩, hy⟩ :=
      (Metric.infDist_lt_iff (Set.range_nonempty e)).mp hz
    have hn : ‖z - e (b2S e z)‖ < r := by
      simpa only [dist_eq_norm] using
        lt_of_le_of_lt (gPc e z q0) hy
    have hv : z - e (b2S e z) ∈
        (aP3 e (b2S e z))ᗮ :=
      qAX e hs z _ (gPc e z)
    intro q hq
    apply hunique (b2S e z) _ hv hn q
    simpa only [add_sub_cancel] using hq
  refine ⟨r, hr, ?_, hnormal⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_def]
  intro U hU
  obtain ⟨V, hVU, hVo, hVz⟩ := mem_nhds_iff.mp hU
  let a : Real := dist z (e (b2S e z))
  have o8 (q : M) (hq : q ∈ Vᶜ) : a < dist z (e q) := by
    by_contra hn
    have heq := iJ z hz q (le_of_not_gt hn)
    exact hq (heq ▸ hVz)
  obtain ⟨b, hab, hb⟩ := (isClosed_compl_iff.mpr hVo).isCompact.exists_forall_le'
    ((continuous_const : Continuous (fun _ : M => z)).dist e.continuous).continuousOn o8
  let eta : Real := (b - a) / 3
  have jh : 0 < eta := by dsimp [eta]; linarith only [hab]
  apply Metric.mem_nhds_iff.mpr
  refine ⟨eta, jh, ?_⟩
  intro z' hz'
  apply hVU
  by_contra hout
  have hdist : dist z' z < eta := Metric.mem_ball.mp hz'
  have jG := hb (b2S e z') hout
  have hmin := gPc e z' (b2S e z)
  have fO := dist_triangle z z' (e (b2S e z'))
  have kJ := dist_triangle z' z (e (b2S e z))
  rw [dist_comm z z'] at fO
  change dist z' (e (b2S e z')) ≤
    dist z' (e (b2S e z)) at hmin
  change dist z' (e (b2S e z)) ≤ dist z' z + a at kJ
  dsimp [eta] at hdist
  linarith only [jG, hmin, fO, kJ, hdist, hab]
end Poincare.Topology
end
end
section
noncomputable section
open Set
open scoped BigOperators
universe u v
namespace Poincare.Topology
theorem qBl
    {V : Type u} [Fintype V] {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (c : dWR A s → V → Real)
    (hc : ∀ i, c i ∈ eft A s ∧ bQA (c i) = i.val)
    (z : V → Real) (hz : z ∈ eft A s) :
    ∃ t : Finset (dWR A s), t.Nonempty ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
      (∀ i ∈ t, i.val ⊆ bQA z) ∧
      z ∈ convexHull Real (c '' (t : Set (dWR A s))) := by
  classical
  have H : ∀ q : Finset V, ∀ z : V → Real,
      z ∈ eft A s → bQA z = q →
      ∃ t : Finset (dWR A s), t.Nonempty ∧
        (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
        (∀ i ∈ t, i.val ⊆ bQA z) ∧
        z ∈ convexHull Real (c '' (t : Set (dWR A s))) := by
    apply Finset.strongInduction
    intro q ih z hz hq
    let i : dWR A s := ⟨q, z, hz, hq⟩
    by_cases hzi : z = c i
    · refine ⟨{i}, Finset.singleton_nonempty i, ?_, ?_, ?_⟩
      · intro j hj k hk
        obtain rfl := Finset.mem_singleton.mp hj
        obtain rfl := Finset.mem_singleton.mp hk
        exact Or.inl le_rfl
      · intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        change q ⊆ bQA z
        exact hq.symm.subset
      · rw [hzi]
        exact subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_singleton_self i))
    · obtain ⟨a, y, ha, ha1, hy, hsub, hdecomp⟩ :=
        qBm A s z (c i) hz (hc i).1
          (hq.trans (hc i).2.symm) hzi
      have hyq : bQA y ⊂ q := by simpa only [hq] using hsub
      obtain ⟨t, ht, hchain, cQ, gPe⟩ :=
        ih (bQA y) hyq y hy rfl
      refine ⟨insert i t, Finset.insert_nonempty i t, ?_, ?_, ?_⟩
      · intro j hj k hk
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl le_rfl
          · exact Or.inr (show k.val ⊆ q from (cQ k hk).trans hyq.subset)
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl (show j.val ⊆ q from (cQ j hj).trans hyq.subset)
          · exact hchain j hj k hk
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · change q ⊆ bQA z
          exact hq.symm.subset
        · exact (cQ j hj).trans hsub.subset
      · have hc_mem : c i ∈ convexHull Real
            (c '' (↑(insert i t) : Set (dWR A s))) :=
          subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_insert_self i t))
        have hy_mem : y ∈ convexHull Real
            (c '' (↑(insert i t) : Set (dWR A s))) := by
          apply convexHull_mono _ gPe
          exact Set.image_mono (fun j hj => Finset.mem_insert_of_mem hj)
        rw [hdecomp]
        exact (convex_convexHull Real _) hc_mem hy_mem ha (sub_nonneg.mpr ha1.le) (by ring)
  exact H (bQA z) z hz rfl
end Poincare.Topology
end
end
section
noncomputable section
open Set Metric
open scoped NNReal Topology
universe u v w
namespace Poincare.Topology
def bt8
    {E : Type u} [Qg E] [InnerProductSpace Real E]
    (T : Submodule Real E) [T.HasOrthogonalProjection]
    [Tᗮ.HasOrthogonalProjection] (p : E) : E →ᵃ[Real] Tᗮ :=
  Tᗮ.orthogonalProjectionOnto.toLinearMap.toAffineMap.comp
    ((AffineEquiv.vaddConst Real p).symm.toAffineMap)
theorem qBa
    {E : Type u} [Qg E] [InnerProductSpace Real E]
    [FiniteDimensional Real E]
    {M : Type v} [Qe M]
    {T : Submodule Real E} [T.HasOrthogonalProjection]
    (e : C(M, E)) (he : Function.Injective e) (p : M)
    (g : Qc T M) (rho R a : Real) (epsilon : NNReal)
    (hgs : g.source = ball (0 : T) (2 * rho)) (hg0 : g 0 = p)
    (bQy : ∀ v ∈ g.source,
      T.orthogonalProjectionOnto (e (g v) - e p) = v)
    (ccH : LipschitzOnWith epsilon
      (fun v : T => e (g v) - e p - (v : E)) g.source)
    (bSN : ∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)
    (ha : 0 < a) (bz9 : R < rho)
    (A : E →ᵃ[Real] Tᗮ) (s : Finset E)
    (aH8 : A = bt8 T (e p))
    (hcard : s.card = Module.finrank Real Tᗮ + 1)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (x0 : E) (hx0 : x0 ∈ convexHull Real (s : Set E)) (ciy : A x0 = 0)
    (hsize : ∀ x ∈ convexHull Real (s : Set E), ‖x - e p‖ ≤ R)
    (cQ : (epsilon : Real) * R ≤ a)
    (ate : (epsilon : Real) *
      (diam (s : Set E) / a) < 1) :
    ∃ q : M, e q ∈ convexHull Real (s : Set E) ∧
      ‖e q - x0‖ ≤ (diam (s : Set E) / a) * ((epsilon : Real) * R) ∧
      ∀ q' : M, e q' ∈ convexHull Real (s : Set E) →
        bt8 T (e p) (e q') =
          Tᗮ.orthogonalProjectionOnto
            (e (g (T.orthogonalProjectionOnto (e q' - e p))) - e p -
              (T.orthogonalProjectionOnto (e q' - e p) : E)) → q' = q := by
  have hR : 0 ≤ R := (norm_nonneg (x0 - e p)).trans (hsize x0 hx0)
  have jD : 0 < rho := lt_of_le_of_lt hR bz9
  let A0 := bt8 T (e p)
  let Q := T.orthogonalProjectionOnto
  let f : T → Tᗮ := fun v => Tᗮ.orthogonalProjectionOnto
    (e (g v) - e p - (v : E))
  have hQ : ‖(Q : E →L[Real] T)‖ ≤ 1 :=
    T.orthogonalProjectionOnto_norm_le
  have hf0 : f 0 = 0 := by
    simp only [f, hg0, sub_self]
    exact Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (by simp)
  have hfl : LipschitzOnWith epsilon f (ball (0 : T) (2 * rho)) := by
    rw [← hgs]
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro v hv w hw
    have h := ccH.dist_le_mul v hv w hw
    change dist (f v) (f w) ≤ (epsilon : Real) * dist v w
    dsimp only [f]
    calc
      dist (Tᗮ.orthogonalProjectionOnto
          (e (g v) - e p - (v : E)))
          (Tᗮ.orthogonalProjectionOnto
          (e (g w) - e p - (w : E))) ≤
          dist (e (g v) - e p - (v : E))
            (e (g w) - e p - (w : E)) := by
        rw [dist_eq_norm, ← map_sub]
        simpa only [dist_eq_norm] using Tᗮ.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ (epsilon : Real) * dist v w := h
  have hA0 : A0 = bt8 T (e p) := rfl
  have hzero : A0 x0 = 0 := by simpa only [A0, aH8] using ciy
  have lfy : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A0 x‖ := by
    intro t ht htc x hx
    simpa only [A0, aH8] using o8 t ht htc x hx
  have hr2 : R < 2 * rho := bz9.trans (by linarith)
  have adi := zZw A0 s a ha hcard lfy x0 hx0 hzero
    (e p) Q hQ f epsilon (2 * rho) R hsize hr2 hf0 hfl cQ ate
  obtain ⟨x, hx, hxeq, gLF, huniq⟩ := adi
  let v : T := Q (x - e p)
  have gnP : v ∈ g.source := by
    rw [hgs]
    apply mem_ball_zero_iff.mpr
    have hq : ‖Q (x - e p)‖ ≤ ‖x - e p‖ := by
      calc
        ‖Q (x - e p)‖ ≤ ‖Q‖ * ‖x - e p‖ := Q.le_opNorm _
        _ ≤ ‖x - e p‖ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
    exact hq.trans_lt ((hsize x hx).trans_lt hr2)
  let q : M := g v
  have cfz : q ∈ g.target := g.map_source gnP
  have hxe : e q = x := by
    have ht : T.starProjection (x - e p) =
        T.starProjection (e (g v) - e p) := by
      have h := congrArg Subtype.val (bQy v gnP)
      exact h.symm
    have hn : Tᗮ.starProjection (x - e p) =
        Tᗮ.starProjection (e (g v) - e p) := by
      have h : A0 x = f v := by simpa only [A0, aH8] using hxeq
      change Tᗮ.orthogonalProjectionOnto (x - e p) =
        Tᗮ.orthogonalProjectionOnto
          (e (g v) - e p - (v : E)) at h
      have hz : Tᗮ.orthogonalProjectionOnto (v : E) = 0 :=
        Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (T.le_orthogonal_orthogonal v.property)
      rw [map_sub _ (e (g v) - e p) (v : E), hz, sub_zero] at h
      exact congrArg Subtype.val h
    have hspl (z : E) :
        T.starProjection z + Tᗮ.starProjection z = z :=
      T.starProjection_add_starProjection_orthogonal z
    have hdiff : x - e p = e (g v) - e p := by
      rw [← hspl (x - e p), ← hspl (e (g v) - e p), ht, hn]
    exact (sub_left_injective hdiff).symm
  refine ⟨q, hxe ▸ hx, hxe ▸ gLF, ?_⟩
  intro q' hq' heq'
  have hqt : q' ∈ g.target := bSN q' (by
    simpa only [dist_eq_norm] using (hsize (e q') hq').trans_lt bz9)
  let w : T := g.symm q'
  have zZR : w ∈ g.source := g.map_target hqt
  have c35 : T.orthogonalProjectionOnto (e q' - e p) = w := by
    rw [← g.right_inv hqt]
    exact bQy w zZR
  have hEq : A (e q') = f (Q (e q' - e p)) := by
    rw [aH8]
    change Tᗮ.orthogonalProjectionOnto (e q' - e p) =
      Tᗮ.orthogonalProjectionOnto
        (e (g (Q (e q' - e p))) - e p - (Q (e q' - e p) : E))
    have hw : Q (e q' - e p) = w := by
      change T.orthogonalProjectionOnto (e q' - e p) = w
      exact c35
    rw [hw, g.right_inv hqt]
    have ara : Tᗮ.orthogonalProjectionOnto (w : E) = 0 :=
      Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (T.le_orthogonal_orthogonal w.property)
    have hleft := Tᗮ.orthogonalProjectionOnto.map_sub (e q') (e p)
    calc
      _ = Tᗮ.orthogonalProjectionOnto (e q') -
          Tᗮ.orthogonalProjectionOnto (e p) := hleft
      _ = Tᗮ.orthogonalProjectionOnto (e q' - e p - (w : E)) := by
        rw [map_sub, ara, sub_zero]
        exact hleft.symm
  have aap : e q' = x := huniq (e q') hq' (by
    simpa only [A0, Q, f, aH8] using heq')
  exact he (aap.trans hxe.symm)
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Filter Topology
open scoped Topology NNReal ENNReal lp
noncomputable section
namespace Poincare.GromovHausdorff
theorem adH0
    (X : ℕ → axe.{0})
    [∀ k, CompleteSpace (X k).carrier]
    (azd : ∀ δ S, 0 < δ → ∃ N : ℕ, ∀ k n,
      n ∈ b0p (X k).base δ S → n ≤ N) :
    ∃ φ : ℕ → ℕ, ∃ Y : ℕ → cdS.{0},
      StrictMono φ ∧
      ∀ i, ∃ S : beS
          (fun n =>
            (cdS.toaIy
              (bok X azd (φ n) i)).toaxe)
          (cdS.toaIy
            (Y i)).toaxe,
        Tendsto
          (fun n => @Metric.hausdorffDist (S.ambient n).carrier inferInstance
            (Set.range (S.left n)) (Set.range (S.right n)))
          atTop (𝓝 0) ∧
      cOf
          (fun n =>
            cdS.toaIy
              (bok X azd (φ n) i))
          (cdS.toaIy (Y i)) := by
  obtain ⟨p, φ₀, hφ₀, hgh⟩ :=
    adHS X azd
  let A : ℕ → ℕ → aIy.{0} :=
    fun i n =>
      cdS.toaIy
        (bok X azd (φ₀ n) i)
  letI : ∀ i n, CompactSpace (A i n).carrier := by
    intro i n
    change CompactSpace
      (bok X azd (φ₀ n) i).carrier
    infer_instance
  have hbounded : ∀ i, i8y (A i) := by
    intro i
    refine ⟨2 * (i : ℝ), ?_⟩
    intro n x y
    calc
      dist
          (x : (bok X azd (φ₀ n) i).carrier)
          (y : (bok X azd (φ₀ n) i).carrier) ≤
          Metric.diam (Set.univ : Set
            (bok X azd (φ₀ n) i).carrier) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
          (Set.mem_univ _) (Set.mem_univ _)
      _ ≤ 2 * (i : ℝ) :=
        r1f
          (X (φ₀ n)) (i : ℝ) (Nat.cast_nonneg i)
          (nwE X azd (φ₀ n))
  have hghA : ∀ i, Tendsto
      (fun n => _root_.GromovHausdorff.toGHSpace (A i n).carrier)
      atTop (𝓝 (p i)) := by
    intro i
    change Tendsto
      (fun n => _root_.GromovHausdorff.toGHSpace
        (bok X azd (φ₀ n) i).carrier)
      atTop (𝓝 (p i))
    exact hgh i
  obtain ⟨ψ, Y, hψ, _hcarrier, hreal⟩ :=
    adH5 A hbounded p hghA
  refine ⟨fun n => φ₀ (ψ n), Y, hφ₀.comp hψ, ?_⟩
  intro i
  obtain ⟨S, hS, nwH⟩ := hreal i
  refine ⟨S, ?_, ?_⟩
  · simpa [A, Function.comp_def] using hS
  · simpa [A, Function.comp_def] using nwH
end Poincare.GromovHausdorff
end
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.GromovHausdorff
universe u
namespace aQW
def d1o (S : aQW.{u}) (n k : ℕ) :
    (S.stage n).carrier → (S.stage (n + k)).carrier :=
  match k with
  | 0 => id
  | k + 1 => S.transition (n + k) ∘ d1o S n k
theorem adJd
    (S : aQW.{u}) (n k : ℕ) :
    Isometry (S.d1o n k) := by
  induction k with
  | zero => exact isometry_id
  | succ k ih =>
      exact (S.dv2 (n + k)).comp ih
theorem adJc
    (S : aQW.{u}) (n k : ℕ) :
    S.d1o n k (S.stage n).base = (S.stage (n + k)).base := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change S.transition (n + k) (S.d1o n k (S.stage n).base) =
        (S.stage (n + k + 1)).base
      rw [ih, S.g2k]
theorem adJg
    (S : aQW.{u}) (n k : ℕ) :
    S.bjX (n + k) ∘ S.d1o n k =
      S.bjX n := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      change S.bjX (n + k + 1) ∘
          (S.transition (n + k) ∘ S.d1o n k) =
        S.bjX n
      rw [← Function.comp_assoc, S.r1M, ih]
end aQW
end Poincare.GromovHausdorff
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace Poincare.GromovHausdorff
private theorem r1G
    {W : Type*} [MetricSpace W]
    (ow : ∀ x y : W, ∃ γ : ℝ → W, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y)
    (p a : W) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (ha : dist p a < r + ε) :
    ∃ z : W, dist p z < r ∧ dist a z < 3 * ε := by
  by_cases har : dist p a < r
  · exact ⟨a, har, by rw [dist_self]; positivity⟩
  have hd : 0 < dist p a := hr.trans_le (le_of_not_gt har)
  let s := max (r - ε) (r / 2)
  have hs : 0 < s := (half_pos hr).trans_le (le_max_right _ _)
  have hsr : s < r := max_lt (by linarith) (by linarith)
  have hsd : s / dist p a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.le hd.le, (div_le_one hd).mpr (hsr.le.trans (le_of_not_gt har))⟩
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := ow p a
  refine ⟨γ (s / dist p a), ?_, ?_⟩
  · have h := hγ 0 (by simp) (s / dist p a) hsd
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hsd.1, div_mul_cancel₀ _ hd.ne'] at h
    exact h.trans_lt hsr
  · have h := hγ 1 (by simp) (s / dist p a) hsd
    rw [hγ1, abs_of_nonneg (sub_nonneg.mpr hsd.2), sub_mul, one_mul,
      div_mul_cancel₀ _ hd.ne'] at h
    rw [h]
    have hrs : r - ε ≤ s := le_max_left _ _
    linarith
private theorem adI5
    {A B : aIy.{0}}
    [TopologicalSpace.SeparableSpace A.carrier]
    [TopologicalSpace.SeparableSpace B.carrier]
    {W : Type} [MetricSpace W]
    (f : A.carrier → W) (g : B.carrier → W)
    (hf : Isometry f) (hg : Isometry g)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hbase : dist (f A.base) (g B.base) ≤ ε)
    (hfg : ∀ x, ∃ y, dist (f x) (g y) ≤ η)
    (hgf : ∀ y, ∃ x, dist (f x) (g y) ≤ η) :
    cOg A B ≤ η + ε := by
  let U : Set W := range f ∪ range g
  let : TopologicalSpace.SeparableSpace U :=
    ((TopologicalSpace.isSeparable_range hf.continuous).union
      (TopologicalSpace.isSeparable_range hg.continuous)).separableSpace
  let f' : A.carrier → U := fun x => ⟨f x, Or.inl (mem_range_self x)⟩
  let g' : B.carrier → U := fun y => ⟨g y, Or.inr (mem_range_self y)⟩
  have hf' : Isometry f' := Isometry.of_dist_eq fun x y => hf.dist_eq x y
  have hg' : Isometry g' := Isometry.of_dist_eq fun x y => hg.dist_eq x y
  let R := adIY f' g' hf' hg'
  refine (nwD R).trans ?_
  change Metric.hausdorffDist (range R.left) (range R.right) ≤ η + ε
  apply Metric.hausdorffDist_le_of_mem_dist (add_nonneg hη hε)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hfg x
    refine ⟨R.right y, mem_range_self y, ?_⟩
    have hb := r1E
      (kuratowskiEmbedding U (f' x))
      (kuratowskiEmbedding U (f' A.base))
      (kuratowskiEmbedding U (g' y))
      (kuratowskiEmbedding U (g' B.base))
    simp only [(kuratowskiEmbedding.isometry U).dist_eq] at hb
    exact hb.trans (add_le_add hy hbase)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hgf y
    refine ⟨R.left x, mem_range_self x, ?_⟩
    rw [dist_comm]
    have hb := r1E
      (kuratowskiEmbedding U (f' x))
      (kuratowskiEmbedding U (f' A.base))
      (kuratowskiEmbedding U (g' y))
      (kuratowskiEmbedding U (g' B.base))
    simp only [(kuratowskiEmbedding.isometry U).dist_eq] at hb
    exact hb.trans (add_le_add hx hbase)
def axe.bsk (X : axe.{0}) (p : X.carrier) :
    axe.{0} := { X with base := p }
theorem r1F
    {X Y : axe.{0}}
    [ProperSpace X.carrier] [ProperSpace Y.carrier]
    (emK : ∀ x y : X.carrier, ∃ γ : ℝ → X.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Q : bpS (asB X s hs) (asB Y t ht))
    (a : (asB X s hs).carrier) (b : (asB Y t ht).carrier)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hQ : bnZ Q < ε)
    (hab : dist (Q.left a) (Q.right b) < ε)
    (ha : dist X.base a.val + r < s)
    (hb : dist Y.base b.val + r < t) :
    cOg (asB (X.bsk a.val) r hr)
      (asB (Y.bsk b.val) r hr) ≤ 8 * ε := by
  let A := asB (X.bsk a.val) r hr
  let B := asB (Y.bsk b.val) r hr
  let e : A.carrier → (asB X s hs).carrier := fun x =>
    ⟨x.val, Metric.mem_ball'.mpr (by
      have hx : dist a.val x.val < r := Metric.mem_ball'.mp x.property
      have htr := dist_triangle X.base a.val x.val
      linarith)⟩
  let f : B.carrier → (asB Y t ht).carrier := fun y =>
    ⟨y.val, Metric.mem_ball'.mpr (by
      have hy : dist b.val y.val < r := Metric.mem_ball'.mp y.property
      have htr := dist_triangle Y.base b.val y.val
      linarith)⟩
  let : TopologicalSpace.SeparableSpace A.carrier :=
    (inferInstance : TopologicalSpace.SeparableSpace (Metric.ball a.val r))
  let : TopologicalSpace.SeparableSpace B.carrier :=
    (inferInstance : TopologicalSpace.SeparableSpace (Metric.ball b.val r))
  have he : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
  have iJ : cOg A B ≤ 7 * ε + ε := by
    apply adI5 (Q.left ∘ e) (Q.right ∘ f)
      (Q.bgE.comp he) (Q.beU.comp hf)
      (by positivity) hε.le hab.le
    · intro x
      obtain ⟨w, hw⟩ := ght Q hQ (e x)
      have hbw : dist b.val w.val < r + 2 * ε := by
        have h1 := dist_triangle (Q.right b) (Q.left a) (Q.right w)
        have h2 := dist_triangle (Q.left a) (Q.left (e x)) (Q.right w)
        rw [dist_comm (Q.right b) (Q.left a)] at h1
        rw [Q.beU.dist_eq] at h1
        rw [Q.bgE.dist_eq] at h2
        have hx : dist a.val x.val < r := Metric.mem_ball'.mp x.property
        change dist b.val w.val ≤ _ at h1
        change dist (Q.left a) (Q.right w) ≤ dist a.val x.val + _ at h2
        linarith
      obtain ⟨z, hz, hwz⟩ := r1G
        cj7 b.val w.val hr (by positivity : 0 < 2 * ε) hbw
      let zB : B.carrier := ⟨z, Metric.mem_ball'.mpr hz⟩
      refine ⟨zB, ?_⟩
      have hwf : dist (Q.right w) (Q.right (f zB)) < 6 * ε := by
        rw [Q.beU.dist_eq]
        change dist w.val z < 6 * ε
        linarith
      have htr := dist_triangle (Q.left (e x)) (Q.right w) (Q.right (f zB))
      change dist (Q.left (e x)) (Q.right (f zB)) ≤ 7 * ε
      linarith
    · intro y
      obtain ⟨w, hw⟩ := e87 Q hQ (f y)
      have haw : dist a.val w.val < r + 2 * ε := by
        have h1 := dist_triangle (Q.left a) (Q.right b) (Q.left w)
        have h2 := dist_triangle (Q.right b) (Q.right (f y)) (Q.left w)
        rw [Q.bgE.dist_eq] at h1
        rw [Q.beU.dist_eq, dist_comm (Q.right (f y)) (Q.left w)] at h2
        have hy : dist b.val y.val < r := Metric.mem_ball'.mp y.property
        change dist a.val w.val ≤ _ at h1
        change dist (Q.right b) (Q.left w) ≤ dist b.val y.val + _ at h2
        linarith
      obtain ⟨z, hz, hwz⟩ := r1G
        emK a.val w.val hr (by positivity : 0 < 2 * ε) haw
      let zA : A.carrier := ⟨z, Metric.mem_ball'.mpr hz⟩
      refine ⟨zA, ?_⟩
      have hwe : dist (Q.left (e zA)) (Q.left w) < 6 * ε := by
        rw [Q.bgE.dist_eq]
        change dist z w.val < 6 * ε
        rw [dist_comm]
        linarith
      have htr := dist_triangle (Q.left (e zA)) (Q.left w) (Q.right (f y))
      change dist (Q.left (e zA)) (Q.right (f y)) ≤ 7 * ε
      linarith
  linarith
theorem stu
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    [∀ j, ProperSpace (X j).carrier] [ProperSpace Y.carrier]
    (emK : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (hconv : aVe X Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f : ∀ j, Y.carrier → (X (φ j)).carrier,
        (∀ y z : Y.carrier,
          Tendsto (fun j => dist (f j y) (f j z)) atTop (𝓝 (dist y z))) ∧
        (∀ y : Y.carrier,
          Tendsto (fun j => dist (X (φ j)).base (f j y))
            atTop (𝓝 (dist Y.base y))) ∧
        (∀ y : Y.carrier,
          aVe
            (fun j => (X (φ j)).bsk (f j y)) (Y.bsk y)) ∧
        ∀ {ι : Type} [Finite ι] (y : ι → Y.carrier) (r : ι → ℝ)
          {R : ℝ}, 1 < R →
          Metric.closedBall Y.base R ⊆ ⋃ i, Metric.ball (y i) (r i) →
          ∀ q : ∀ j, ι → (X (φ j)).carrier,
            (∀ i, Tendsto (fun j => dist (f j (y i)) (q j i)) atTop (𝓝 0)) →
            ∀ η : ℝ, 0 < η →
              ∀ᶠ j in atTop, Metric.ball (X (φ j)).base 1 ⊆
                ⋃ i, Metric.ball (q j i) (r i + η) := by
  classical
  let R : ℕ → ℝ := fun j => (j : ℝ) + 2
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  let ε : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨φ, hφ, s, hjs, hs, Q, hQ'⟩ :=
    nNm hconv
  have hQ (j : ℕ) : bnZ (Q j) < ε j := by
    simpa only [ε, one_div] using hQ' j
  have akM (j : ℕ) (y : (asB Y (R j) (hR j)).carrier) :
      ∃ x : (asB (X (φ j)) (s j) (hs j)).carrier,
        dist ((Q j).left x) ((Q j).right y) < ε j :=
    e87 (Q j) (hQ j) y
  choose a ha using akM
  let f : ∀ j, Y.carrier → (X (φ j)).carrier := fun j y =>
    if hy : dist Y.base y < R j then (a j ⟨y, Metric.mem_ball'.mpr hy⟩).val
    else (X (φ j)).base
  have dRf : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have lU (y : Y.carrier) : ∀ᶠ j in atTop, dist Y.base y < R j :=
    dRf.eventually (eventually_gt_atTop _)
  have gkI (y : Y.carrier) :
      Tendsto (fun j => dist (X (φ j)).base (f j y)) atTop
        (𝓝 (dist Y.base y)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [lU y, hε0.eventually_lt_const hη] with j hj hεj
    dsimp [f]
    rw [dif_pos hj, Real.dist_eq]
    exact (d2F
      (Q j) (a j ⟨y, Metric.mem_ball'.mpr hj⟩) ⟨y, Metric.mem_ball'.mpr hj⟩
      (ha j ⟨y, Metric.mem_ball'.mpr hj⟩)).trans hεj
  refine ⟨φ, hφ, f, ?_, gkI, ?_, ?_⟩
  · intro y z
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [lU y, lU z,
      hε0.eventually_lt_const (show 0 < η / 2 by positivity)] with j hy hz hεj
    let yj : (asB Y (R j) (hR j)).carrier := ⟨y, Metric.mem_ball'.mpr hy⟩
    let zj : (asB Y (R j) (hR j)).carrier := ⟨z, Metric.mem_ball'.mpr hz⟩
    have h := dist_dist_dist_le ((Q j).left (a j yj)) ((Q j).left (a j zj))
      ((Q j).right yj) ((Q j).right zj)
    rw [(Q j).bgE.dist_eq, (Q j).beU.dist_eq] at h
    have hay := ha j yj
    have haz := ha j zj
    dsimp [f]
    rw [dif_pos hy, dif_pos hz]
    change dist (dist (a j yj).val (a j zj).val) (dist yj.val zj.val) < η
    change dist (dist (a j yj).val (a j zj).val) (dist yj.val zj.val) ≤ _ at h
    linarith
  · intro y r hr
    refine ⟨fun _ => 0, tendsto_const_nhds, fun _ => by simpa using hr, ?_⟩
    simp only [add_zero]
    constructor
    · refine ⟨2 * r, ?_⟩
      intro j x z
      change dist x.val z.val ≤ 2 * r
      have hx : dist x.val (f j y) < r := Metric.mem_ball.mp x.property
      have hz : dist (f j y) z.val < r := Metric.mem_ball'.mp z.property
      have ht := dist_triangle x.val (f j y) z.val
      linarith
    · apply tendsto_order.mpr
      constructor
      · intro η hη
        exact Eventually.of_forall fun j => hη.trans_le (g2i _ _)
      · intro η hη
        have hnat : ∀ᶠ j : ℕ in atTop, dist Y.base y + r + 1 < (j : ℝ) :=
          tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
        filter_upwards [hnat,
          (gkI y).eventually_lt_const (show dist Y.base y < dist Y.base y + 1 by linarith),
          hε0.eventually_lt_const (show 0 < η / 8 by positivity)] with j hj hfj hεj
        have hy : dist Y.base y < R j := by dsimp [R]; linarith
        let yj : (asB Y (R j) (hR j)).carrier := ⟨y, Metric.mem_ball'.mpr hy⟩
        have aeh : f j y = (a j yj).val := dif_pos hy
        have nwQ : dist (X (φ j)).base (a j yj).val + r < s j := by
          rw [aeh] at hfj
          have hsj := hjs j
          linarith
        have nwR : dist Y.base yj.val + r < R j := by
          dsimp [yj, R]
          linarith
        have hbound := r1F
          (emK (φ j)) cj7 (hs j) (hR j) (Q j) (a j yj) yj
          hr (hε j) (hQ j) (ha j yj) nwQ nwR
        change cOg (asB ((X (φ j)).bsk (f j y)) r hr)
          (asB (Y.bsk y) r hr) < η
        rw [aeh]
        exact hbound.trans_lt (by linarith)
  · intro ι _ y r R₀ hR₀ hcover q hq η hη
    let ζ : ℝ := min (η / 4) ((R₀ - 1) / 2)
    have hζ : 0 < ζ := lt_min (by positivity) (by linarith)
    have hζR : 1 + ζ ≤ R₀ := by
      have h := min_le_right (η / 4) ((R₀ - 1) / 2)
      dsimp [ζ]
      linarith
    have hζη : 3 * ζ < η := by
      have h := min_le_left (η / 4) ((R₀ - 1) / 2)
      dsimp [ζ]
      linarith
    have hiy : ∀ᶠ j in atTop, ∀ i, dist Y.base (y i) < R j :=
      eventually_all.mpr fun i => lU (y i)
    have eIH : ∀ᶠ j in atTop, ∀ i, dist (f j (y i)) (q j i) < ζ :=
      eventually_all.mpr fun i => (hq i).eventually_lt_const hζ
    filter_upwards [hiy, eIH, hε0.eventually_lt_const hζ] with j hyj hqj hεj
    let yj : ι → (asB Y (R j) (hR j)).carrier :=
      fun i => ⟨y i, Metric.mem_ball'.mpr (hyj i)⟩
    have aeh (i : ι) : f j (y i) = (a j (yj i)).val := dif_pos (hyj i)
    have hsone : 1 ≤ s j := by
      have hj := hjs j
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have hc := adI2
      (hs j) (hR j) (Q j) hsone hζR yj r (fun i => a j (yj i)) (q j)
      (fun i => (ha j (yj i)).trans hεj)
      (fun i => by rw [← aeh i]; exact hqj i)
      ((hQ j).trans hεj) hcover
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
    have hxi := Metric.mem_ball.mp hi
    linarith
end Poincare.GromovHausdorff
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
private theorem r0c
    {lo : ℝ → ℝ} {c d : ℝ} (hlo : DifferentiableAt ℝ lo c)
    {K : ℝ × ℝ → ℝ × ℝ} (hK : Qh ℝ 1 K 0)
    (mJ : ∀ s : ℝ, K (s, 0) = (c + s * d, lo (c + s * d)))
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (mo : 0 < d * ℓ (1, deriv lo c))
    (hzero : ∀ᶠ z in 𝓝 (0 : ℝ), ℓ (K (0, z) - (c, lo c)) = 0)
    {C W : Set (ℝ × ℝ)} (hW : IsOpen W) (hcW : (c, lo c) ∈ W)
    (hsep : ∀ q ∈ C ∩ W, ℓ (q - (c, lo c)) ≤ 0) :
    ∃ δ > 0, ∀ s z : ℝ, |s| < δ → |z| < δ → 0 < s → K (s, z) ∉ C := by
  let f : ℝ × ℝ → ℝ := fun q => ℓ (K q - (c, lo c))
  have hf : Qh ℝ 1 f 0 :=
    ℓ.contDiff.contDiffAt.comp 0 (hK.sub contDiffAt_const)
  have harg : Qf (fun s : ℝ => c + s * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hloc : HasDerivAt lo (deriv lo c) (c + 0 * d) := by simpa using hlo.hasDerivAt
  have r7 := (harg.prodMk (hloc.comp 0 harg)).sub_const (c, lo c)
  have hlin := ℓ.hasFDerivAt.comp_hasDerivAt 0 r7
  have hval : ℓ (d, deriv lo c * d) = d * ℓ (1, deriv lo c) := by
    have he : (d, deriv lo c * d) = d • ((1 : ℝ), deriv lo c) := by
      ext <;> simp [smul_eq_mul, mul_comm]
    rw [he, map_smul]
    rfl
  have lth : Qf (fun s : ℝ => f (s, 0)) (d * ℓ (1, deriv lo c)) 0 := by
    have heq : (fun s : ℝ => f (s, 0)) =
        (fun s => ℓ ((c + s * d, lo (c + s * d)) - (c, lo c))) := by
      funext s
      dsimp [f]
      rw [mJ]
      rfl
    rw [heq]
    simpa only [Function.comp_def, hval] using hlin
  have abf : Qf (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hdf : Qi f (fderiv ℝ f 0) ((0 : ℝ), (0 : ℝ)) :=
    hf.differentiableAt_one.hasFDerivAt
  have nvT : Qf (fun s : ℝ => f (s, 0)) (fderiv ℝ f 0 (1, 0)) 0 :=
    hdf.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) 0 abf
  have hpos : 0 < fderiv ℝ f 0 (1, 0) := by
    rw [← lth.unique nvT]
    exact mo
  have hz : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with q hq hq0
    simpa only [f, ← hq0, Prod.eta] using hq
  obtain ⟨ρ, hρ, hsign⟩ := Poincare.Analysis.jyd hf hpos hz
  have hK0 : K 0 = (c, lo c) := by
    change K ((0 : ℝ), (0 : ℝ)) = _
    simpa only [zero_mul, add_zero] using mJ 0
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hK.continuousAt.preimage_mem_nhds (hW.mem_nhds (hK0.symm ▸ hcW)))
  refine ⟨min ρ η, lt_min hρ hη, fun s z hs hz agR hmem => ?_⟩
  have hsρ := hs.trans_le (min_le_left _ _)
  have hzρ := hz.trans_le (min_le_left _ _)
  have hlocal : K (s, z) ∈ W := hball (show (s, z) ∈ Metric.ball (0 : ℝ × ℝ) η by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using
      And.intro (hs.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _)))
  exact (not_lt_of_ge (hsep _ ⟨hmem, hlocal⟩)) ((hsign s z hsρ hzρ).1.mpr agR)
namespace aF9
variable {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
  (P : aF9 lo a b ua wa ub wb)
private theorem kzm
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, 0) ∈ (P.coordinates hX hlo).source := by
  rw [coordinates, g18]
  refine ⟨⟨by linarith [P.radius_pos], P.radius_pos⟩, ?_⟩
  rw [P.A_zero, P.cGR]
  apply hI
  constructor <;> nlinarith [ht.1, ht.2]
private theorem adE1
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (j8 : ℓ (ua, wa) = 0)
    (azZ : 0 < ℓ (1, deriv lo a))
    {C W : Set (ℝ × ℝ)} (hW : IsOpen W) (haW : (a, lo a) ∈ W)
    (hsep : ∀ q ∈ C ∩ W, ℓ (q - (a, lo a)) ≤ 0) :
    ∃ δ > 0, ∀ t z : ℝ, |t| < δ → |z| < δ → 0 < t →
      P.coordinates hX hlo (t, z) ∉ C := by
  have h0 := P.kzm hX hlo hab hI (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hK : Qh ℝ 1 (P.coordinates hX hlo) 0 :=
    (((P.eoL hX hlo) 0 h0).contDiffAt
      ((P.coordinates hX hlo).open_source.mem_nhds h0)).of_le (by simp)
  have mJ (s : ℝ) : P.coordinates hX hlo (s, 0) = (a + s * (b - a), lo (a + s * (b - a))) := by
    rw [P.a33, i8k P.A_zero P.cGR]
  have hzero : ∀ᶠ z in 𝓝 (0 : ℝ), ℓ (P.coordinates hX hlo (0, z) - (a, lo a)) = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.radius) P.radius from
      ⟨by linarith [P.radius_pos], P.radius_pos⟩)] with z hz
    rw [P.a33, fGp, P.nvU hz]
    have he : (a + P.left.parameter.symm z * ua, lo a + P.left.parameter.symm z * wa) -
        (a, lo a) = P.left.parameter.symm z • (ua, wa) := by
      ext <;> simp [smul_eq_mul]
    rw [he, map_smul, j8, smul_zero]
  exact r0c
    (((hlo a (hI (left_mem_Icc.mpr hab.le))).contDiffAt
      (hX.mem_nhds (hI (left_mem_Icc.mpr hab.le)))).differentiableAt (by simp))
    hK mJ ℓ (mul_pos (sub_pos.mpr hab) azZ) hzero hW haW hsep
private theorem adE2
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (j8 : ℓ (ub, wb) = 0)
    (azZ : ℓ (1, deriv lo b) < 0)
    {C W : Set (ℝ × ℝ)} (hW : IsOpen W) (hbW : (b, lo b) ∈ W)
    (hsep : ∀ q ∈ C ∩ W, ℓ (q - (b, lo b)) ≤ 0) :
    ∃ δ > 0, ∀ t z : ℝ, |1 - t| < δ → |z| < δ → t < 1 →
      P.coordinates hX hlo (t, z) ∉ C := by
  have h1 := P.kzm hX hlo hab hI (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  let K : ℝ × ℝ → ℝ × ℝ := fun q => P.coordinates hX hlo (1 - q.1, q.2)
  have hK : Qh ℝ 1 K 0 := by
    have h := (((P.eoL hX hlo) (1, 0) h1).contDiffAt
      ((P.coordinates hX hlo).open_source.mem_nhds h1)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have hg : Qh ℝ 1 (fun q : ℝ × ℝ => (1 - q.1, q.2)) (0 : ℝ × ℝ) :=
      (contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd
    have hp : Qh ℝ 1 (P.coordinates hX hlo)
        ((fun q : ℝ × ℝ => (1 - q.1, q.2)) 0) := by
      simpa only [Prod.fst_zero, Prod.snd_zero, sub_zero] using h
    exact hp.comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2)) 0 hg
  have mJ (s : ℝ) : K (s, 0) = (b + s * (a - b), lo (b + s * (a - b))) := by
    dsimp [K]
    rw [P.a33, i8k P.A_zero P.cGR]
    have he : a + (1 - s) * (b - a) = b + s * (a - b) := by ring
    rw [he]
  have hzero : ∀ᶠ z in 𝓝 (0 : ℝ), ℓ (K (0, z) - (b, lo b)) = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.radius) P.radius from
      ⟨by linarith [P.radius_pos], P.radius_pos⟩)] with z hz
    dsimp [K]
    rw [sub_zero, P.a33, fbv, P.nvV hz]
    have he : (b + P.right.parameter.symm z * ub, lo b + P.right.parameter.symm z * wb) -
        (b, lo b) = P.right.parameter.symm z • (ub, wb) := by
      ext <;> simp [smul_eq_mul]
    rw [he, map_smul, j8, smul_zero]
  obtain ⟨δ, hδ, hlocal⟩ := r0c
    (((hlo b (hI (right_mem_Icc.mpr hab.le))).contDiffAt
      (hX.mem_nhds (hI (right_mem_Icc.mpr hab.le)))).differentiableAt (by simp))
    hK mJ ℓ (mul_pos_of_neg_of_neg (sub_neg.mpr hab) azZ) hzero hW hbW hsep
  refine ⟨δ, hδ, fun t z ht hz ht1 => ?_⟩
  simpa only [K, sub_sub_cancel] using hlocal (1 - t) z ht hz (sub_pos.mpr ht1)
private theorem r0d {u v : ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (mJ : ∀ t ∈ Icc u v, (t, (0 : ℝ)) ∈ W) :
    ∃ δ > 0, ∀ t ∈ Icc u v, ∀ z : ℝ, |z| < δ → (t, z) ∈ W := by
  have hsub : Icc u v ×ˢ {(0 : ℝ)} ⊆ W := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz0 : z = 0 := hz
    subst z
    exact mJ t ht
  obtain ⟨U, V, _, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (h0V (mem_singleton (0 : ℝ))))
  refine ⟨δ, hδ, fun t ht z hz => hUV ⟨hIU ht, hball ?_⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz
theorem oEC
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X)
    {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (kO : ∀ x ∈ Ioo a b, (x, lo x) ∉ C)
    (ℓa ℓb : (ℝ × ℝ) →L[ℝ] ℝ)
    (dAD : ℓa (ua, wa) = 0) (bkA : ℓb (ub, wb) = 0)
    (d6T : 0 < ℓa (1, deriv lo a)) (d6U : ℓb (1, deriv lo b) < 0)
    {Wa Wb : Set (ℝ × ℝ)} (hWa : IsOpen Wa) (hWb : IsOpen Wb)
    (haW : (a, lo a) ∈ Wa) (hbW : (b, lo b) ∈ Wb)
    (eNx : ∀ q ∈ C ∩ Wa, ℓa (q - (a, lo a)) ≤ 0)
    (cQJ : ∀ q ∈ C ∩ Wb, ℓb (q - (b, lo b)) ≤ 0) :
    ∃ δ > 0, δ ≤ P.radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < δ → (t, z) ∈ (P.coordinates hX hlo).source) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ → P.coordinates hX hlo (t, z) ∉ C) ∧
      (∀ z : ℝ, |z| < δ →
        P.coordinates hX hlo (0, z) =
          (a + P.left.parameter.symm z * ua, lo a + P.left.parameter.symm z * wa) ∧
        P.coordinates hX hlo (1, z) =
          (b + P.right.parameter.symm z * ub, lo b + P.right.parameter.symm z * wb)) := by
  obtain ⟨α, hα, hleft⟩ :=
    P.adE1 hX hlo hab hI ℓa dAD d6T hWa haW eNx
  obtain ⟨β, hβ, hright⟩ :=
    P.adE2 hX hlo hab hI ℓb bkA d6U hWb hbW cQJ
  let η := min α β
  have hη : 0 < η := lt_min hα hβ
  let H := P.coordinates hX hlo
  obtain ⟨δs, hδs, hsource⟩ := r0d H.open_source
    (fun t ht => P.kzm hX hlo hab hI ht)
  let W : Set (ℝ × ℝ) := H.source ∩ H ⁻¹' Cᶜ
  have hW : IsOpen W := H.continuousOn.isOpen_inter_preimage H.open_source hC.isOpen_compl
  have hmid : ∀ t ∈ Icc η (1 - η), (t, (0 : ℝ)) ∈ W := by
    intro t ht
    have ht0 : 0 < t := hη.trans_le ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    refine ⟨P.kzm hX hlo hab hI ⟨ht0.le, ht1.le⟩, ?_⟩
    change P.coordinates hX hlo (t, 0) ∉ C
    rw [P.a33, i8k P.A_zero P.cGR]
    apply kO
    constructor <;> nlinarith
  obtain ⟨δm, hδm, agG⟩ := r0d hW hmid
  let δ := min P.radius (min δs (min α (min β δm)))
  have hδ : 0 < δ := lt_min P.radius_pos (lt_min hδs (lt_min hα (lt_min hβ hδm)))
  have hδP : δ ≤ P.radius := min_le_left _ _
  have kzk : δ ≤ δs := (min_le_right _ _).trans (min_le_left _ _)
  have hδα : δ ≤ α :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδβ : δ ≤ β :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδm' : δ ≤ δm :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ, hδ, hδP, fun t ht z hz => hsource t ht z (hz.trans_le kzk), ?_, ?_⟩
  · intro t ht z hz
    by_cases hta : t < η
    · exact hleft t z (by rw [abs_of_pos ht.1]; exact hta.trans_le (min_le_left _ _))
        (hz.trans_le hδα) ht.1
    by_cases htb : 1 - t < η
    · exact hright t z (by rw [abs_of_pos (sub_pos.mpr ht.2)]; exact htb.trans_le (min_le_right _ _))
        (hz.trans_le hδβ) ht.2
    · exact (agG t ⟨le_of_not_gt hta, by linarith⟩ z (hz.trans_le hδm')).2
  · intro z hz
    have hzP : z ∈ Ioo (-P.radius) P.radius := abs_lt.mp (hz.trans_le hδP)
    constructor
    · rw [P.a33, fGp, P.nvU hzP]
    · rw [P.a33, fbv, P.nvV hzP]
end aF9
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves.c8B
variable {E : Type*} [Qg E] [NormedSpace ℝ E]
  {lo : ℝ → ℝ} {a u w : ℝ} (C : c8B lo a u w)
theorem ffx {r : ℝ} (hr : r ∈ C.parameter.source) :
    Icc (0 : ℝ) r ⊆ C.parameter.source := by
  obtain ⟨l, hl, s, _, hs⟩ := C.nvR
  rw [hs] at hr ⊢
  intro t ht
  exact ⟨hl.trans_le ht.1, ht.2.trans_lt hr.2⟩
theorem nvS {r : ℝ} (hr : 0 ≤ r) (hrs : r ∈ C.parameter.source) :
    C.parameter '' Icc (0 : ℝ) r = Icc (0 : ℝ) (C.parameter r) := by
  have hI := C.ffx hrs
  simpa only [C.dQF] using
    (C.parameter.continuousOn.mono hI).image_Icc_of_monotoneOn hr
      (C.strictMono.monotoneOn.mono hI)
theorem kzj (p d : E) {r : ℝ} (hr : 0 ≤ r)
    (hrs : r ∈ C.parameter.source) :
    (fun z => p + C.parameter.symm z • d) '' Icc (0 : ℝ) (C.parameter r) =
      segment ℝ p (p + r • d) := by
  rw [← C.nvS hr hrs, image_image]
  calc
    _ = (fun t : ℝ => p + t • d) '' Icc (0 : ℝ) r := by
      apply image_congr
      intro t ht
      rw [C.parameter.left_inv (C.ffx hrs ht)]
    _ = (AffineMap.lineMap p (p + d)) '' segment ℝ (0 : ℝ) r := by
      rw [segment_eq_Icc hr]
      congr 1
      funext t
      simp [AffineMap.lineMap_apply, add_comm]
    _ = _ := by
      rw [image_segment]
      simp [AffineMap.lineMap_apply, add_comm]
end Poincare.Topology.Plane.Curves.c8B
namespace Poincare.Topology.Plane.Curves.aF9
variable {E : Type*} [Qg E] [NormedSpace ℝ E]
  {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
  (P : aF9 lo a b ua wa ub wb)
noncomputable def aIh (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) :
    Qc (ℝ × ℝ) E :=
  (P.coordinates hX hlo).trans L.toHomeomorph.toOpenPartialHomeomorph
theorem eNA (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) (q : ℝ × ℝ) :
    P.aIh L hX hlo q = L (P.coordinates hX hlo q) := rfl
theorem gvv (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) :
    Qb ℝ ∞ (P.aIh L hX hlo) (P.aIh L hX hlo).source :=
  L.contDiff.comp_contDiffOn ((P.eoL hX hlo).mono (fun _ hq => hq.1))
theorem dAE (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) (t : ℝ) :
    P.aIh L hX hlo (t, 0) = L (a + t * (b - a), lo (a + t * (b - a))) := by
  rw [P.eNA, P.a33, i8k P.A_zero P.cGR]
theorem d6L (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, 0) ∈ (P.aIh L hX hlo).source := by
  refine ⟨?_, mem_univ _⟩
  change (t, 0) ∈ (P.coordinates hX hlo).source
  rw [coordinates, g18]
  refine ⟨⟨by linarith [P.radius_pos], P.radius_pos⟩, ?_⟩
  rw [P.A_zero, P.cGR]
  apply hI
  constructor <;> nlinarith [ht.1, ht.2]
theorem lgY (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (hab : a < b) (hI : Icc a b ⊆ X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (P.aIh L hX hlo) (t, 0) (1, 0) =
      (b - a) • L (1, deriv lo (a + t * (b - a))) := by
  let H := P.aIh L hX hlo
  have hsource := P.d6L L hX hlo hab hI ht
  have hdiff := (((P.gvv L hX hlo) _ hsource).contDiffAt
    (H.open_source.mem_nhds hsource)).differentiableAt (by simp)
  have harg : Qf (fun s : ℝ => a + s * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have hx : a + t * (b - a) ∈ X := by
    apply hI
    constructor <;> nlinarith [ht.1, ht.2]
  have hlo' := (((hlo _ hx).contDiffAt (hX.mem_nhds hx)).differentiableAt
    (by simp)).hasDerivAt
  have r7 := L.hasFDerivAt.comp_hasDerivAt t (harg.prodMk (hlo'.comp t harg))
  have htrace : Qf (fun s : ℝ => H (s, 0))
      (L (b - a, deriv lo (a + t * (b - a)) * (b - a))) t := by
    have heq : (fun s : ℝ => H (s, 0)) =
        fun s => L (a + s * (b - a), lo (a + s * (b - a))) :=
      funext (P.dAE L hX hlo)
    rw [heq]
    exact r7
  have abf : Qf (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  have nvT : Qf (fun s : ℝ => H (s, 0)) (fderiv ℝ H (t, 0) (1, 0)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) t abf
  rw [← htrace.unique nvT]
  have he : (b - a, deriv lo (a + t * (b - a)) * (b - a)) =
      (b - a) • ((1 : ℝ), deriv lo (a + t * (b - a))) := by
    ext <;> simp [smul_eq_mul, mul_comm]
  rw [he, map_smul]
theorem fLm (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    {z : ℝ} (hz : z ∈ Ioo (-P.radius) P.radius) :
    P.aIh L hX hlo (0, z) = L (a, lo a) +
      P.left.parameter.symm z • L (ua, wa) := by
  rw [P.eNA, P.a33, fGp, P.nvU hz]
  have he : (a + P.left.parameter.symm z * ua, lo a + P.left.parameter.symm z * wa) =
      (a, lo a) + P.left.parameter.symm z • (ua, wa) := by ext <;> simp [smul_eq_mul]
  rw [he, map_add, map_smul]
theorem gvu (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    {z : ℝ} (hz : z ∈ Ioo (-P.radius) P.radius) :
    P.aIh L hX hlo (1, z) = L (b, lo b) +
      P.right.parameter.symm z • L (ub, wb) := by
  rw [P.eNA, P.a33, fbv, P.nvV hz]
  have he : (b + P.right.parameter.symm z * ub, lo b + P.right.parameter.symm z * wb) =
      (b, lo b) + P.right.parameter.symm z • (ub, wb) := by ext <;> simp [smul_eq_mul]
  rw [he, map_add, map_smul]
theorem adEn (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    {r : ℝ} (hr : 0 ≤ r) (hrs : r ∈ P.left.parameter.source)
    (ju : P.left.parameter r < P.radius) :
    (fun z => P.aIh L hX hlo (0, z)) '' Icc (0 : ℝ) (P.left.parameter r) =
      segment ℝ (L (a, lo a)) (L (a, lo a) + r • L (ua, wa)) := by
  rw [← P.left.kzj _ _ hr hrs]
  apply image_congr
  intro z hz
  exact P.fLm L hX hlo
    ⟨by linarith [P.radius_pos, hz.1], hz.2.trans_lt ju⟩
theorem adEo (L : (ℝ × ℝ) ≃L[ℝ] E)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    {r : ℝ} (hr : 0 ≤ r) (hrs : r ∈ P.right.parameter.source)
    (ju : P.right.parameter r < P.radius) :
    (fun z => P.aIh L hX hlo (1, z)) '' Icc (0 : ℝ) (P.right.parameter r) =
      segment ℝ (L (b, lo b)) (L (b, lo b) + r • L (ub, wb)) := by
  rw [← P.right.kzj _ _ hr hrs]
  apply image_congr
  intro z hz
  exact P.gvu L hX hlo
    ⟨by linarith [P.radius_pos, hz.1], hz.2.trans_lt ju⟩
end Poincare.Topology.Plane.Curves.aF9
namespace Poincare.Topology.Plane.Curves
variable {E : Type*} [Qg E] [NormedSpace ℝ E]
theorem lb0
    {lo₁ lo₂ : ℝ → ℝ} {a₁ b₁ ua₁ wa₁ ub₁ wb₁ a₂ b₂ ua₂ wa₂ ub₂ wb₂ : ℝ}
    (P : aF9 lo₁ a₁ b₁ ua₁ wa₁ ub₁ wb₁)
    (Q : aF9 lo₂ a₂ b₂ ua₂ wa₂ ub₂ wb₂)
    (L₁ L₂ : (ℝ × ℝ) ≃L[ℝ] E)
    {X₁ X₂ : Set ℝ} (hX₁ : IsOpen X₁) (diA : Qb ℝ ∞ lo₁ X₁)
    (hX₂ : IsOpen X₂) (dK6 : Qb ℝ ∞ lo₂ X₂)
    (hab₁ : a₁ < b₁) (hI₁ : Icc a₁ b₁ ⊆ X₁) (hab₂ : a₂ < b₂) (hI₂ : Icc a₂ b₂ ⊆ X₂)
    (agh : L₁ (b₁, lo₁ b₁) = L₂ (a₂, lo₂ a₂))
    (j8 : L₁ (ub₁, wb₁) = L₂ (ua₂, wa₂))
    (hbase : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      L₁ (x, lo₁ x) = L₂ (y, lo₂ y) → x = b₁ ∧ y = a₂)
    (ℓ : E →L[ℝ] ℝ) (eDK : ℓ (L₁ (ub₁, wb₁)) = 0)
    (nv0 : 0 < ℓ (L₁ (1, deriv lo₁ b₁)))
    (nv1 : 0 < ℓ (L₂ (1, deriv lo₂ a₂))) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (t, z) ∈ (P.aIh L₁ hX₁ diA).source ∧
        (s, w) ∈ (Q.aIh L₂ hX₂ dK6).source ∧
        (P.aIh L₁ hX₁ diA (t, z) = Q.aIh L₂ hX₂ dK6 (s, w) →
          t = 1 ∧ s = 0) := by
  let F := P.aIh L₁ hX₁ diA
  let G := Q.aIh L₂ hX₂ dK6
  have esi : F (1, 0) = L₁ (b₁, lo₁ b₁) := by
    rw [P.dAE]
    simp
  have eFm : G (0, 0) = L₂ (a₂, lo₂ a₂) := by
    rw [Q.dAE]
    simp
  apply adEp F G
    ((P.gvv L₁ hX₁ diA).of_le (by simp))
    ((Q.gvv L₂ hX₂ dK6).of_le (by simp))
    (fun _ ht => P.d6L L₁ hX₁ diA hab₁ hI₁ ht)
    (fun _ ht => Q.d6L L₂ hX₂ dK6 hab₂ hI₂ ht)
    (esi.trans (agh.trans eFm.symm)) ?_ ℓ ?_ ?_ ?_ ?_
  · intro t ht s hs heq
    have hx : a₁ + t * (b₁ - a₁) ∈ Icc a₁ b₁ := by constructor <;> nlinarith [ht.1, ht.2]
    have hy : a₂ + s * (b₂ - a₂) ∈ Icc a₂ b₂ := by constructor <;> nlinarith [hs.1, hs.2]
    rw [P.dAE, Q.dAE] at heq
    have habs := hbase _ hx _ hy heq
    constructor <;> nlinarith [habs.1, habs.2]
  · rw [P.lgY L₁ hX₁ diA hab₁ hI₁ (by simp)]
    simpa using mul_pos (sub_pos.mpr hab₁) nv0
  · rw [Q.lgY L₂ hX₂ dK6 hab₂ hI₂ (by simp)]
    simpa using mul_pos (sub_pos.mpr hab₂) nv1
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.radius) P.radius from
      ⟨by linarith [P.radius_pos], P.radius_pos⟩)] with z hz
    rw [P.gvu L₁ hX₁ diA hz, esi]
    simp [eDK]
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-Q.radius) Q.radius from
      ⟨by linarith [Q.radius_pos], Q.radius_pos⟩)] with z hz
    rw [Q.fLm L₂ hX₂ dK6 hz, eFm]
    simp [← j8, eDK]
omit [Qg E] [NormedSpace ℝ E] in
private theorem i8n (F : ℝ × ℝ → E) (h : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F '' ({q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
      {q | q.1 = t}) = (fun z => F (t, z)) '' Icc (0 : ℝ) (h t) := by
  ext p
  constructor
  · rintro ⟨⟨s, z⟩, ⟨⟨hs, hz⟩, hst⟩, rfl⟩
    dsimp at hst hz
    subst s
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨⟨ht, hz⟩, rfl⟩, rfl⟩
theorem uHo
    {lo₁ lo₂ : ℝ → ℝ} {a₁ b₁ ua₁ wa₁ ub₁ wb₁ a₂ b₂ ua₂ wa₂ ub₂ wb₂ : ℝ}
    (P : aF9 lo₁ a₁ b₁ ua₁ wa₁ ub₁ wb₁)
    (Q : aF9 lo₂ a₂ b₂ ua₂ wa₂ ub₂ wb₂)
    (L₁ L₂ : (ℝ × ℝ) ≃L[ℝ] E)
    {X₁ X₂ : Set ℝ} (hX₁ : IsOpen X₁) (diA : Qb ℝ ∞ lo₁ X₁)
    (hX₂ : IsOpen X₂) (dK6 : Qb ℝ ∞ lo₂ X₂)
    (hab₁ : a₁ < b₁) (hI₁ : Icc a₁ b₁ ⊆ X₁) (hab₂ : a₂ < b₂) (hI₂ : Icc a₂ b₂ ⊆ X₂)
    (agh : L₁ (b₁, lo₁ b₁) = L₂ (a₂, lo₂ a₂))
    (j8 : L₁ (ub₁, wb₁) = L₂ (ua₂, wa₂))
    (hbase : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      L₁ (x, lo₁ x) = L₂ (y, lo₂ y) → x = b₁ ∧ y = a₂)
    (ℓ : E →L[ℝ] ℝ) (eDK : ℓ (L₁ (ub₁, wb₁)) = 0)
    (nv0 : 0 < ℓ (L₁ (1, deriv lo₁ b₁)))
    (nv1 : 0 < ℓ (L₂ (1, deriv lo₂ a₂))) :
    ∃ δ > 0, δ ≤ P.radius ∧ δ ≤ Q.radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          (t, z) ∈ (P.aIh L₁ hX₁ diA).source ∧
          (s, w) ∈ (Q.aIh L₂ hX₂ dK6).source ∧
          (P.aIh L₁ hX₁ diA (t, z) = Q.aIh L₂ hX₂ dK6 (s, w) →
            t = 1 ∧ s = 0)) ∧
      ∀ h k : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t < δ) →
        (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t ∧ k t < δ) →
        ∀ r : ℝ, 0 ≤ r → r ∈ P.right.parameter.source → r ∈ Q.left.parameter.source →
          h 1 = P.right.parameter r → k 0 = Q.left.parameter r →
          (P.aIh L₁ hX₁ diA) ''
              {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
            (Q.aIh L₂ hX₂ dK6) ''
              {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ k q.1} =
            segment ℝ (L₁ (b₁, lo₁ b₁)) (L₁ (b₁, lo₁ b₁) + r • L₁ (ub₁, wb₁)) := by
  obtain ⟨ε, hε, hsep⟩ := lb0 P Q L₁ L₂ hX₁ diA hX₂ dK6
    hab₁ hI₁ hab₂ hI₂ agh j8 hbase ℓ eDK nv0 nv1
  let δ := min ε (min P.radius Q.radius)
  have hδ : 0 < δ := lt_min hε (lt_min P.radius_pos Q.radius_pos)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδP : δ ≤ P.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hδQ : δ ≤ Q.radius := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδP, hδQ, ?_, ?_⟩
  · intro t ht s hs z w hz hw
    exact hsep t ht s hs z w (hz.trans_le hδε) (hw.trans_le hδε)
  · intro h k hh hk r hr hrP hrQ dQo jxo
    apply jwU
    · intro q hq v hv heq
      have a9a : |q.2| < ε := by
        rw [abs_of_nonneg hq.2.1]
        exact (hq.2.2.trans_lt (hh q.1 hq.1).2).trans_le hδε
      have iIV : |v.2| < ε := by
        rw [abs_of_nonneg hv.2.1]
        exact (hv.2.2.trans_lt (hk v.1 hv.1).2).trans_le hδε
      exact (hsep q.1 hq.1 v.1 hv.1 q.2 v.2 a9a iIV).2.2 heq
    · rw [i8n _ h (by simp), dQo]
      exact P.adEo L₁ hX₁ diA hr hrP
        (dQo ▸ ((hh 1 (by simp)).2.trans_le hδP))
    · rw [i8n _ k (by simp), jxo]
      rw [Q.adEn L₂ hX₂ dK6 hr hrQ
        (jxo ▸ ((hk 0 (by simp)).2.trans_le hδQ))]
      rw [agh, j8]
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
noncomputable def eoW (A B : ℝ → ℝ) (x z : ℝ) : ℝ :=
  (x - A z) / (B z - A z)
noncomputable def dyA (A B : ℝ → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  ((1 - deriv A q.2.1 * q.2.2) * (B q.2.1 - A q.2.1) -
    (q.1 - A q.2.1) * ((deriv B q.2.1 - deriv A q.2.1) * q.2.2)) /
      (B q.2.1 - A q.2.1) ^ 2
private theorem adEM
    {A B : ℝ → ℝ} {Z : Set ℝ} (hZ : IsOpen Z)
    (hA : Qb ℝ ∞ A Z) (hB : Qb ℝ ∞ B Z)
    (o8 : ∀ z ∈ Z, A z < B z) :
    ContinuousOn (dyA A B) {q | q.2.1 ∈ Z} := by
  have hz : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.1) {q | q.2.1 ∈ Z} := by fun_prop
  have hd : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.2) {q | q.2.1 ∈ Z} := by fun_prop
  have hAc := hA.continuousOn.comp hz (fun _ hq => hq)
  have hBc := hB.continuousOn.comp hz (fun _ hq => hq)
  have hAd := (hA.continuousOn_deriv_of_isOpen hZ (by simp)).comp hz (fun _ hq => hq)
  have hBd := (hB.continuousOn_deriv_of_isOpen hZ (by simp)).comp hz (fun _ hq => hq)
  exact (((continuousOn_const.sub (hAd.mul hd)).mul (hBc.sub hAc)).sub
    ((continuousOn_fst.sub hAc).mul ((hBd.sub hAd).mul hd))).div
      ((hBc.sub hAc).pow 2) (fun q hq => pow_ne_zero _ (sub_pos.mpr (o8 _ hq)).ne')
theorem aF9.adEN
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb) (hab : a < b) (l r : ℝ) :
    ∃ η > 0, ∀ x ∈ Icc l r, ∀ z d : ℝ, |z| < η → |d| < η →
      z ∈ Ioo (-P.radius) P.radius ∧
        0 < dyA P.A P.B (x, (z, d)) := by
  let Z := Ioo (-P.radius) P.radius
  let W : Set (ℝ × (ℝ × ℝ)) :=
    {q | q.2.1 ∈ Z} ∩ {q | 0 < dyA P.A P.B q}
  have hW : IsOpen W :=
    (adEM isOpen_Ioo P.dNT P.dk6 P.separated).isOpen_inter_preimage
      (isOpen_Ioo.preimage (by fun_prop)) isOpen_Ioi
  have mJ : Icc l r ×ˢ {(0 : ℝ × ℝ)} ⊆ W := by
    rintro ⟨x, z, d⟩ ⟨_, hzd⟩
    have hzero : (z, d) = (0 : ℝ × ℝ) := hzd
    have hz : z = 0 := congrArg Prod.fst hzero
    have hd : d = 0 := congrArg Prod.snd hzero
    subst z
    subst d
    refine ⟨⟨by linarith [P.radius_pos], P.radius_pos⟩, ?_⟩
    change 0 < dyA P.A P.B (x, (0, 0))
    simp only [dyA, mul_zero, sub_zero, one_mul,
      P.A_zero, P.cGR]
    exact div_pos (sub_pos.mpr hab) (sq_pos_of_pos (sub_pos.mpr hab))
  obtain ⟨U, V, _, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW mJ
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (h0V (mem_singleton (0 : ℝ × ℝ))))
  refine ⟨η, hη, ?_⟩
  intro x hx z d hz hd
  apply hUV (a := (x, (z, d)))
  refine ⟨hIU hx, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt hz hd
theorem adEO
    {A B z : ℝ → ℝ} {x dz : ℝ}
    (hA : DifferentiableAt ℝ A (z x)) (hB : DifferentiableAt ℝ B (z x))
    (hz : Qf z dz x) (o8 : A (z x) < B (z x)) :
    Qf (fun t => eoW A B t (z t))
      (dyA A B (x, (z x, dz))) x := by
  have hAc := hA.hasDerivAt.comp x hz
  have hBc := hB.hasDerivAt.comp x hz
  convert! ((hasDerivAt_id x).sub hAc).div (hBc.sub hAc)
    (sub_pos.mpr o8).ne' using 1
  dsimp [dyA]
  ring
noncomputable def ek6 (c d ηa ηb x : ℝ) : ℝ :=
  ηa + ((ηb - ηa) / (d - c)) * (x - c)
private theorem adEP {c d ηa ηb x : ℝ} (hcd : c < d)
    (hx : x ∈ Icc c d) :
    min ηa ηb ≤ ek6 c d ηa ηb x ∧
      ek6 c d ηa ηb x ≤ max ηa ηb := by
  have he : ek6 c d ηa ηb x =
      AffineMap.lineMap ηa ηb ((x - c) / (d - c)) := by
    simp only [ek6, AffineMap.lineMap_apply, vsub_eq_sub,
      smul_eq_mul, vadd_eq_add]
    ring
  rw [he]
  apply (convex_Icc (min ηa ηb) (max ηa ηb)).lineMap_mem
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hcd).le,
    (div_le_one (sub_pos.mpr hcd)).mpr (sub_le_sub_right hx.2 _)⟩
theorem adEQ
    {lo : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    {c d ηa ηb ν ρ : ℝ} (hcd : c < d) (hI : Icc c d ⊆ X)
    (hν : 0 < ν) (hρ : 0 < ρ) (ha : ηa ∈ Ioo (0 : ℝ) ν) (hb : ηb ∈ Ioo (0 : ℝ) ν)
    (hslope : |(ηb - ηa) / (d - c)| < ρ / 2) :
    ∃ (n : ℕ) (cut : Fin (n + 1) → ℝ) (piece : Fin n → ℝ →ᵃ[ℝ] ℝ),
      0 < n ∧ StrictMono cut ∧ cut 0 = c ∧ cut (Fin.last n) = d ∧
      (∀ i, piece i (cut i.castSucc) = lo (cut i.castSucc) +
          ek6 c d ηa ηb (cut i.castSucc) ∧
        piece i (cut i.succ) = lo (cut i.succ) + ek6 c d ηa ηb (cut i.succ)) ∧
      (∀ i x, x ∈ Icc (cut i.castSucc) (cut i.succ) →
        0 < piece i x - lo x ∧ piece i x - lo x < 2 * ν ∧
          |(piece i).linear 1 - deriv lo x| < ρ) := by
  let g (x : ℝ) := lo x + ek6 c d ηa ηb x
  have bix : ContDiff ℝ ∞ (ek6 c d ηa ηb) := by
    change ContDiff ℝ ∞ (fun x : ℝ => ηa + ((ηb - ηa) / (d - c)) * (x - c))
    fun_prop
  have hg : Qb ℝ ∞ g X := hlo.add bix.contDiffOn
  let ε := min (min ηa ηb / 2) (min (ν / 2) (ρ / 2))
  have hε : 0 < ε := lt_min (div_pos (lt_min ha.1 hb.1) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have hεη : ε ≤ min ηa ηb / 2 := min_le_left _ _
  have hεν : ε ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, cut, piece, hn, j8, fO, hlast, rP, _, lZ⟩ :=
    adEH hX (hg.of_le (by simp)) hcd hI hε
  refine ⟨n, cut, piece, hn, j8, fO, hlast, rP, ?_⟩
  intro i x hx
  have hxI : x ∈ Icc c d := by
    constructor
    · rw [← fO]
      exact (j8.monotone (Fin.zero_le i.castSucc)).trans hx.1
    · rw [← hlast]
      exact hx.2.trans (j8.monotone (Fin.le_last i.succ))
  have he := adEP (ηa := ηa) (ηb := ηb) hcd hxI
  have zL := (lZ i x hx).1
  rw [abs_lt] at zL
  have hmin : 0 < min ηa ηb := lt_min ha.1 hb.1
  have hmax : max ηa ηb < ν := max_lt ha.2 hb.2
  have hderiv : deriv g x = deriv lo x + (ηb - ηa) / (d - c) := by
    have cOb : Qf lo (deriv lo x) x :=
      ((hlo x (hI hxI)).contDiffAt (hX.mem_nhds (hI hxI))).differentiableAt
        (by simp) |>.hasDerivAt
    have adER : Qf (ek6 c d ηa ηb)
        ((ηb - ηa) / (d - c)) x := by
      convert! (((hasDerivAt_id x).sub_const c).const_mul
        ((ηb - ηa) / (d - c))).const_add ηa using 1
      simp
    exact (cOb.add adER).deriv
  refine ⟨?_, ?_, ?_⟩
  · dsimp [g] at zL
    linarith [he.1, zL.1]
  · dsimp [g] at zL
    linarith [he.2, zL.2]
  · have heq : (piece i).linear 1 - deriv lo x =
        ((piece i).linear 1 - deriv g x) + (ηb - ηa) / (d - c) := by rw [hderiv]; ring
    rw [heq]
    exact (abs_add_le _ _).trans_lt (by linarith [(lZ i x hx).2])
private theorem rZ4 {X : Set ℝ} (hX : IsOpen X)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ X) :
    ∃ l r : ℝ, l < a ∧ b < r ∧ Icc l r ⊆ X := by
  obtain ⟨l, l', hl, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (left_mem_Icc.mpr hab)))
  obtain ⟨r', r, hr, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (right_mem_Icc.mpr hab)))
  refine ⟨(l + a) / 2, (b + r) / 2, by linarith [hl.1], by linarith [hr.2], ?_⟩
  intro x hx
  by_cases hxa : x < a
  · exact hleft ⟨by linarith [hx.1, hl.1], hxa.trans hl.2⟩
  by_cases hbx : b < x
  · exact hright ⟨hr.1.trans hbx, by linarith [hx.2, hr.2]⟩
  exact hI ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
structure fbJ {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb) (X : Set ℝ) (ra rb : ℝ) where
  count : ℕ
  count_pos : 0 < count
  cut : Fin (count + 1) → ℝ
  height : Fin (count + 1) → ℝ
  piece : Fin count → ℝ →ᵃ[ℝ] ℝ
  aof : StrictMono cut
  aJ7 : cut 0 = a + ra * ua
  aId : cut (Fin.last count) = b + rb * ub
  dyB : height 0 = P.left.parameter ra
  cGM : height (Fin.last count) = P.right.parameter rb
  ce3 : ra ∈ P.left.parameter.source
  ce2 : rb ∈ P.right.parameter.source
  ce8 : ∀ i,
    piece i (cut i.castSucc) = lo (cut i.castSucc) + height i.castSucc ∧
    piece i (cut i.succ) = lo (cut i.succ) + height i.succ
  jmn : ∀ i : Fin count, Icc (cut i.castSucc) (cut i.succ) ⊆ X
  ghe : ℝ
  adES : 0 < ghe
  rZ5 : ghe < P.radius
  rZ6 : ∀ z ∈ Icc (0 : ℝ) ghe, Icc (P.A z) (P.B z) ⊆ X
  rZ7 : ∀ i x, x ∈ Icc (cut i.castSucc) (cut i.succ) →
    piece i x - lo x < ghe
  cxD : ∀ i x, x ∈ Icc (cut i.castSucc) (cut i.succ) →
    0 < piece i x - lo x ∧ piece i x - lo x < P.radius
  jmk : ∀ i x, x ∈ Icc (cut i.castSucc) (cut i.succ) →
    0 < dyA P.A P.B
      (x, (piece i x - lo x, (piece i).linear 1 - deriv lo x))
theorem oE4
    {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
    (P : aF9 lo a b ua wa ub wb) (hab : a < b)
    {X : Set ℝ} (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) (hI : Icc a b ⊆ X) :
    ∃ ε > 0, ∀ ra ∈ Ioo (0 : ℝ) ε, ∀ rb ∈ Ioo (0 : ℝ) ε,
      Nonempty (fbJ P X ra rb) := by
  obtain ⟨l, r, hla, hbr, hJ⟩ := rZ4 hX hab.le hI
  obtain ⟨ρ, hρ, bgT⟩ := P.adEN hab l r
  have hAc : ContinuousAt P.A 0 := P.left.fGo.continuousOn.continuousAt
    (P.left.parameter.open_target.mem_nhds P.left.g2b)
  have hBc : ContinuousAt P.B 0 := P.right.fGo.continuousOn.continuousAt
    (P.right.parameter.open_target.mem_nhds P.right.g2b)
  have hAn : ∀ᶠ z in 𝓝 (0 : ℝ), P.A z ∈ Ioo l (a + (b - a) / 4) := by
    apply hAc.preimage_mem_nhds
    rw [P.A_zero]
    exact isOpen_Ioo.mem_nhds ⟨hla, by linarith⟩
  have hBn : ∀ᶠ z in 𝓝 (0 : ℝ), P.B z ∈ Ioo (b - (b - a) / 4) r := by
    apply hBc.preimage_mem_nhds
    rw [P.cGR]
    exact isOpen_Ioo.mem_nhds ⟨by linarith, hbr⟩
  obtain ⟨σ, hσ, arx⟩ := Metric.mem_nhds_iff.mp (hAn.and hBn)
  let ν := min (σ / 4) (min (ρ / 4) (ρ * (b - a) / 16))
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνσ : ν ≤ σ / 4 := min_le_left _ _
  have hνρ : ν ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have afEl : ν ≤ ρ * (b - a) / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨εa, hεa, hleft⟩ := P.left.eNE hν
  obtain ⟨εb, hεb, hright⟩ := P.right.eNE hν
  refine ⟨min εa εb, lt_min hεa hεb, ?_⟩
  intro ra hra rb hrb
  have ha := hleft ra ⟨hra.1, hra.2.trans_le (min_le_left _ _)⟩
  have hb := hright rb ⟨hrb.1, hrb.2.trans_le (min_le_right _ _)⟩
  let ηa := P.left.parameter ra
  let ηb := P.right.parameter rb
  have hηa : 0 < ηa ∧ ηa < ν := ha.2
  have hηb : 0 < ηb ∧ ηb < ν := hb.2
  let c := a + ra * ua
  let d := b + rb * ub
  have hca : P.A ηa = c := P.left.c8C ha.1
  have hdb : P.B ηb = d := P.right.c8C hb.1
  have cQ {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) ν) : z ∈ Metric.ball (0 : ℝ) σ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hz.1]
    linarith [hz.2]
  have eFA : c ∈ Ioo l (a + (b - a) / 4) := by
    rw [← hca]
    exact (arx (cQ ha.2)).1
  have rZ8 : d ∈ Ioo (b - (b - a) / 4) r := by
    rw [← hdb]
    exact (arx (cQ hb.2)).2
  have oT : (b - a) / 2 < d - c := by linarith [eFA.2, rZ8.1]
  have hcd : c < d := by linarith
  have nv6 : Icc c d ⊆ Icc l r := fun _ hx =>
    ⟨eFA.1.le.trans hx.1, hx.2.trans rZ8.2.le⟩
  have hslope : |(ηb - ηa) / (d - c)| < ρ / 2 := by
    rw [abs_div, abs_of_pos (sub_pos.mpr hcd), div_lt_iff₀ (sub_pos.mpr hcd)]
    have habs : |ηb - ηa| < ν := by rw [abs_lt]; exact ⟨by linarith [hηa.2, hηb.1],
      by linarith [hηb.2, hηa.1]⟩
    nlinarith
  obtain ⟨n, cut, piece, hn, j8, fO, hlast, rP, hbound⟩ :=
    adEQ hX hlo hcd (nv6.trans hJ) hν hρ ha.2 hb.2 hslope
  have hcell (i : Fin n) : Icc (cut i.castSucc) (cut i.succ) ⊆ Icc c d := by
    intro x hx
    constructor
    · rw [← fO]
      exact (j8.monotone (Fin.zero_le i.castSucc)).trans hx.1
    · rw [← hlast]
      exact hx.2.trans (j8.monotone (Fin.le_last i.succ))
  have adX (i : Fin n) (x : ℝ) (hx : x ∈ Icc (cut i.castSucc) (cut i.succ)) :=
    bgT x (nv6 (hcell i hx)) (piece i x - lo x) ((piece i).linear 1 - deriv lo x)
      (by rw [abs_of_pos (hbound i x hx).1]; linarith [(hbound i x hx).2.1])
      (hbound i x hx).2.2
  have hcap : 2 * ν < P.radius := by
    have h := bgT l (left_mem_Icc.mpr (by linarith : l ≤ r)) (2 * ν) 0
      (by rw [abs_of_pos (by positivity : 0 < 2 * ν)]; linarith) (by simpa using hρ)
    exact h.1.2
  have adET (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (2 * ν)) : Icc (P.A z) (P.B z) ⊆ X := by
    have hzb : z ∈ Metric.ball (0 : ℝ) σ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz.1]
      linarith [hz.2]
    have hpos := arx hzb
    exact fun x hx => hJ ⟨hpos.1.1.le.trans hx.1, hx.2.trans hpos.2.2.le⟩
  refine ⟨{
    count := n
    count_pos := hn
    cut := cut
    height := fun i => ek6 c d ηa ηb (cut i)
    piece := piece
    aof := j8
    aJ7 := fO
    aId := hlast
    dyB := ?_
    cGM := ?_
    ce3 := ha.1
    ce2 := hb.1
    ce8 := rP
    jmn := fun i => ((hcell i).trans nv6).trans hJ
    ghe := 2 * ν
    adES := by positivity
    rZ5 := hcap
    rZ6 := adET
    rZ7 := fun i x hx => (hbound i x hx).2.1
    cxD := fun i x hx => ⟨(hbound i x hx).1, (adX i x hx).1.2⟩
    jmk := fun i x hx => (adX i x hx).2 }⟩
  · simp [fO, ek6, ηa]
  · rw [hlast]
    change ηa + ((ηb - ηa) / (d - c)) * (d - c) = ηb
    rw [div_mul_cancel₀ _ (sub_pos.mpr hcd).ne']
    ring
namespace fbJ
variable {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
  {P : aF9 lo a b ua wa ub wb} {X : Set ℝ} {ra rb : ℝ}
  (Q : fbJ P X ra rb)
noncomputable def bxb (j : Fin (Q.count + 1)) : ℝ :=
  eoW P.A P.B (Q.cut j) (Q.height j)
noncomputable def projection (i : Fin Q.count) (x : ℝ) : ℝ :=
  eoW P.A P.B x (Q.piece i x - lo x)
theorem d4D (i : Fin Q.count) :
    Q.projection i (Q.cut i.castSucc) = Q.bxb i.castSucc ∧
      Q.projection i (Q.cut i.succ) = Q.bxb i.succ := by
  simp [projection, bxb, (Q.ce8 i).1, (Q.ce8 i).2]
theorem cGQ (j : Fin (Q.count + 1)) :
    0 < Q.height j ∧ Q.height j < P.radius := by
  refine Fin.cases ?_ (fun i => ?_) j
  · let i : Fin Q.count := ⟨0, Q.count_pos⟩
    have h := Q.cxD i (Q.cut i.castSucc)
      (left_mem_Icc.mpr (Q.aof (Fin.castSucc_lt_succ (i := i))).le)
    rw [(Q.ce8 i).1, add_sub_cancel_left] at h
    exact h
  · have h := Q.cxD i (Q.cut i.succ)
      (right_mem_Icc.mpr (Q.aof (Fin.castSucc_lt_succ (i := i))).le)
    rwa [(Q.ce8 i).2, add_sub_cancel_left] at h
theorem hv7 : (Q.cut 0, lo (Q.cut 0) + Q.height 0) =
    (a + ra * ua, lo a + ra * wa) := by
  rw [Q.aJ7, Q.dyB, P.left.map_eq]
  simp [cPs]
theorem n6E :
    (Q.cut (Fin.last Q.count), lo (Q.cut (Fin.last Q.count)) + Q.height (Fin.last Q.count)) =
      (b + rb * ub, lo b + rb * wb) := by
  rw [Q.aId, Q.cGM, P.right.map_eq]
  simp [cPs]
theorem rZ9 : Q.bxb 0 = 0 := by
  have h := P.left.c8C Q.ce3
  change P.A (P.left.parameter ra) = a + ra * ua at h
  simp only [bxb, Q.aJ7, Q.dyB, eoW, h,
    sub_self, zero_div]
theorem r0a : Q.bxb (Fin.last Q.count) = 1 := by
  have h := P.right.c8C Q.ce2
  change P.B (P.right.parameter rb) = b + rb * ub at h
  have hz : Q.height (Fin.last Q.count) ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [(Q.cGQ (Fin.last Q.count)).1, P.radius_pos],
      (Q.cGQ (Fin.last Q.count)).2⟩
  have hg := (sub_pos.mpr (P.separated _ hz)).ne'
  rw [Q.cGM] at hg
  simp only [bxb, Q.aId, Q.cGM, eoW, ← h, div_self hg]
private theorem nv7 (i : Fin Q.count) : ContDiff ℝ ∞ (Q.piece i) := by
  rw [(Q.piece i).decomp]
  exact (Q.piece i).linear.toContinuousLinearMap.contDiff.add contDiff_const
def i8o (i : Fin Q.count) : Set ℝ :=
  X ∩ {x | Q.piece i x - lo x ∈ Ioo (-P.radius) P.radius}
theorem kRM (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) (i : Fin Q.count) :
    IsOpen (Q.i8o i) :=
  (((Q.nv7 i).continuous.continuousOn).sub hlo.continuousOn).isOpen_inter_preimage
    hX isOpen_Ioo
theorem gpS (i : Fin Q.count) :
    Icc (Q.cut i.castSucc) (Q.cut i.succ) ⊆ Q.i8o i := by
  intro x hx
  have hb := Q.cxD i x hx
  exact ⟨Q.jmn i hx, by linarith [hb.1, P.radius_pos], hb.2⟩
theorem c8A (hlo : Qb ℝ ∞ lo X) (i : Fin Q.count) :
    Qb ℝ ∞ (Q.projection i) (Q.i8o i) := by
  have hz : Qb ℝ ∞ (fun x => Q.piece i x - lo x) (Q.i8o i) :=
    (Q.nv7 i).contDiffOn.sub (hlo.mono (fun _ hx => hx.1))
  have hAc := P.dNT.comp hz (fun _ hx => hx.2)
  have hBc := P.dk6.comp hz (fun _ hx => hx.2)
  exact (contDiffOn_id.sub hAc).div (hBc.sub hAc)
    (fun x hx => (sub_pos.mpr (P.separated _ hx.2)).ne')
theorem jmm (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (i : Fin Q.count) {x : ℝ} (hx : x ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ)) :
    0 < deriv (Q.projection i) x := by
  have hdom := Q.gpS i hx
  have cOb : Qf lo (deriv lo x) x :=
    ((hlo x hdom.1).contDiffAt (hX.mem_nhds hdom.1)).differentiableAt (by simp) |>.hasDerivAt
  have hAz := (P.dNT _ hdom.2).contDiffAt (isOpen_Ioo.mem_nhds hdom.2)
  have hBz := (P.dk6 _ hdom.2).contDiffAt (isOpen_Ioo.mem_nhds hdom.2)
  have hd := adEO (z := fun t => Q.piece i t - lo t) (x := x)
    (hAz.differentiableAt (by simp)) (hBz.differentiableAt (by simp))
    ((Q.piece i).hasDerivAt.sub cOb) (P.separated _ hdom.2)
  rw [show deriv (Q.projection i) x = dyA P.A P.B
      (x, (Q.piece i x - lo x, (Q.piece i).linear 1 - deriv lo x)) from hd.deriv]
  exact Q.jmk i x hx
theorem adEU (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (i : Fin Q.count) :
    StrictMonoOn (Q.projection i) (Icc (Q.cut i.castSucc) (Q.cut i.succ)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((Q.c8A hlo i).continuousOn.mono (Q.gpS i))
    (fun _ hx => Q.jmm hX hlo i (interior_subset hx))
theorem g2c (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) :
    StrictMono Q.bxb := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [← (Q.d4D i).1, ← (Q.d4D i).2]
  have hlt := Q.aof (Fin.castSucc_lt_succ (i := i))
  exact Q.adEU hX hlo i
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
theorem adEV (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (i : Fin Q.count) : Icc (Q.bxb i.castSucc) (Q.bxb i.succ) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  constructor
  · rw [← Q.rZ9]
    exact ((Q.g2c hX hlo).monotone (Fin.zero_le i.castSucc)).trans ht.1
  · rw [← Q.r0a]
    exact ht.2.trans ((Q.g2c hX hlo).monotone (Fin.le_last i.succ))
private theorem adEW {g : ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hg : Qb ℝ ∞ g V) {c d : ℝ} (hcd : c ≤ d)
    (hI : Icc c d ⊆ V) (hpos : ∀ x ∈ Icc c d, 0 < deriv g x) :
    ∃ G : Qc ℝ ℝ,
      Icc c d ⊆ G.source ∧ G.source ⊆ V ∧ (∀ x, G x = g x) ∧
      Qb ℝ ∞ G G.source ∧ Qb ℝ ∞ G.symm G.target ∧
      g '' Icc c d = Icc (g c) (g d) := by
  have hP : IsOpen (V ∩ {x | 0 < deriv g x}) :=
    (hg.continuousOn_deriv_of_isOpen hV (by simp)).isOpen_inter_preimage hV isOpen_Ioi
  obtain ⟨l, r, hl, hr, hclosed⟩ := rZ4 hP hcd
    (fun x hx => ⟨hI hx, hpos x hx⟩)
  have hWV : Ioo l r ⊆ V := fun x hx => (hclosed ⟨hx.1.le, hx.2.le⟩).1
  have bx1 : ∀ x ∈ Ioo l r, 0 < deriv g x :=
    fun x hx => (hclosed ⟨hx.1.le, hx.2.le⟩).2
  have hIW : Icc c d ⊆ Ioo l r := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hmono : StrictMonoOn g (Ioo l r) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hg.continuousOn.mono hWV)
      (fun x hx => bx1 x (interior_subset hx))
  have e6S : IsOpenMap ((Ioo l r).domRestrict g) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    have hat := (hg x (hWV x.property)).contDiffAt (hV.mem_nhds (hWV x.property))
    have hd := (hat.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
      (bx1 x x.property).ne'
    change 𝓝 (g x) ≤ Filter.map (g ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, isOpen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hd.map_nhds_eq_of_equiv]
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hmono.injOn.toPartialEquiv g (Ioo l r)) (hg.continuousOn.mono hWV) e6S isOpen_Ioo
  refine ⟨G, hIW, hWV, fun _ => rfl, hg.mono hWV, ?_, ?_⟩
  · intro y hy
    have hs : G.symm y ∈ Ioo l r := G.map_target hy
    have hat := (hg _ (hWV hs)).contDiffAt (hV.mem_nhds (hWV hs))
    have hd := (hat.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv (bx1 _ hs).ne'
    exact (G.contDiffAt_symm hy hd.hasFDerivAt hat).contDiffWithinAt
  · exact (hg.continuousOn.mono hI).image_Icc_of_monotoneOn hcd
      (hmono.monotoneOn.mono hIW)
structure gpP (i : Fin Q.count) where
  parameter : Qc ℝ ℝ
  eoX : Icc (Q.cut i.castSucc) (Q.cut i.succ) ⊆ parameter.source
  ayI : parameter.source ⊆ Q.i8o i
  map_eq : ∀ x, parameter x = Q.projection i x
  smooth : Qb ℝ ∞ parameter parameter.source
  ce9 : Qb ℝ ∞ parameter.symm parameter.target
  nv8 : Q.projection i '' Icc (Q.cut i.castSucc) (Q.cut i.succ) =
    Icc (Q.bxb i.castSucc) (Q.bxb i.succ)
theorem adEX (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (i : Fin Q.count) : Nonempty (Q.gpP i) := by
  obtain ⟨G, hsource, hsub, heq, hsmooth, hinv, himage⟩ :=
    adEW (Q.kRM hX hlo i) (Q.c8A hlo i)
      (Q.aof (Fin.castSucc_lt_succ (i := i))).le
      (Q.gpS i) (fun x hx => Q.jmm hX hlo i hx)
  refine ⟨⟨G, hsource, hsub, heq, hsmooth, hinv, ?_⟩⟩
  simpa only [(Q.d4D i).1, (Q.d4D i).2] using himage
noncomputable def aKJ (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X)
    (i : Fin Q.count) : Q.gpP i := Classical.choice (Q.adEX hX hlo i)
namespace gpP
variable {Q} {i : Fin Q.count} (C : Q.gpP i)
noncomputable def aur (t : ℝ) : ℝ :=
  Q.piece i (C.parameter.symm t) - lo (C.parameter.symm t)
theorem cPe (hlo : Qb ℝ ∞ lo X) :
    Qb ℝ ∞ C.aur C.parameter.target := by
  have hz : Qb ℝ ∞ (fun x => Q.piece i x - lo x) C.parameter.source :=
    (Q.nv7 i).contDiffOn.sub (hlo.mono (fun _ hx => (C.ayI hx).1))
  exact hz.comp C.ce9 (fun _ ht => C.parameter.map_target ht)
theorem dk4 {t : ℝ}
    (ht : t ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ)) :
    t ∈ C.parameter.target := by
  rw [← C.nv8] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  rw [← C.map_eq]
  exact C.parameter.map_source (C.eoX hx)
theorem gpR {t : ℝ}
    (ht : t ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ)) :
    C.parameter.symm t ∈ Icc (Q.cut i.castSucc) (Q.cut i.succ) := by
  rw [← C.nv8] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  rw [← C.map_eq, C.parameter.left_inv (C.eoX hx)]
  exact hx
theorem c8z {t : ℝ}
    (ht : t ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ)) :
    0 < C.aur t ∧ C.aur t < P.radius :=
  Q.cxD i _ (C.gpR ht)
theorem adEY {t : ℝ}
    (ht : t ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ)) :
    C.aur t < Q.ghe := Q.rZ7 i _ (C.gpR ht)
theorem fbL (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) :
    {q : ℝ × ℝ | q.1 ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ) ∧
      0 ≤ q.2 ∧ q.2 ≤ C.aur q.1} ⊆ (P.coordinates hX hlo).source := by
  intro q hq
  have ht := Q.adEV hX hlo i hq.1
  have hz : q.2 ∈ Icc (0 : ℝ) Q.ghe :=
    ⟨hq.2.1, hq.2.2.trans (C.adEY hq.1).le⟩
  have jPf : q.2 ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [hz.1, P.radius_pos], hz.2.trans_lt Q.rZ5⟩
  change q ∈ (dvY isOpen_Ioo P.dNT P.dk6 P.separated hX hlo).source
  rw [g18]
  refine ⟨jPf, Q.rZ6 q.2 hz ?_⟩
  have hg := P.separated q.2 jPf
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_pos.mpr hg).le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hg).le]
theorem a1s :
    C.aur (Q.bxb i.castSucc) = Q.height i.castSucc ∧
      C.aur (Q.bxb i.succ) = Q.height i.succ := by
  have hle := (Q.aof (Fin.castSucc_lt_succ (i := i))).le
  have hleft := C.parameter.left_inv (C.eoX (left_mem_Icc.mpr hle))
  have hright := C.parameter.left_inv (C.eoX (right_mem_Icc.mpr hle))
  rw [C.map_eq, (Q.d4D i).1] at hleft
  rw [C.map_eq, (Q.d4D i).2] at hright
  simp [aur, hleft, hright, (Q.ce8 i).1, (Q.ce8 i).2]
theorem hu8 {t : ℝ}
    (ht : t ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ)) :
    b4Z P.A P.B lo (t, C.aur t) =
      (C.parameter.symm t, Q.piece i (C.parameter.symm t)) := by
  have hcell := C.gpR ht
  have hz : C.aur t ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [(C.c8z ht).1, P.radius_pos], (C.c8z ht).2⟩
  have o8 := (sub_pos.mpr (P.separated _ hz)).ne'
  have u7 := C.parameter.right_inv (C.dk4 ht)
  rw [C.map_eq] at u7
  change eoW P.A P.B (C.parameter.symm t) (C.aur t) = t at u7
  have hx : P.A (C.aur t) + t * (P.B (C.aur t) - P.A (C.aur t)) =
      C.parameter.symm t := by
    have hm := congrArg (fun r => r * (P.B (C.aur t) - P.A (C.aur t))) u7
    dsimp [eoW] at hm
    rw [div_mul_cancel₀ _ o8] at hm
    linarith
  simp only [b4Z, hx]
  dsimp [aur]
  simp
theorem adEZ :
    (fun t => b4Z P.A P.B lo (t, C.aur t)) ''
        Icc (Q.bxb i.castSucc) (Q.bxb i.succ) =
      segment ℝ (Q.cut i.castSucc, lo (Q.cut i.castSucc) + Q.height i.castSucc)
        (Q.cut i.succ, lo (Q.cut i.succ) + Q.height i.succ) := by
  let J := Icc (Q.cut i.castSucc) (Q.cut i.succ)
  have himage : (fun t => b4Z P.A P.B lo (t, C.aur t)) ''
      Icc (Q.bxb i.castSucc) (Q.bxb i.succ) =
      (fun x => (x, Q.piece i x)) '' J := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨C.parameter.symm t, C.gpR ht, (C.hu8 ht).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have ht : C.parameter x ∈ Icc (Q.bxb i.castSucc) (Q.bxb i.succ) := by
        rw [C.map_eq, ← C.nv8]
        exact mem_image_of_mem _ hx
      refine ⟨C.parameter x, ht, ?_⟩
      change b4Z P.A P.B lo (C.parameter x, C.aur (C.parameter x)) =
        (x, Q.piece i x)
      rw [C.hu8 ht, C.parameter.left_inv (C.eoX hx)]
  rw [himage]
  have acW := image_segment ℝ ((AffineMap.id ℝ ℝ).prod (Q.piece i))
    (Q.cut i.castSucc) (Q.cut i.succ)
  rw [segment_eq_Icc (Q.aof (Fin.castSucc_lt_succ (i := i))).le] at acW
  simpa only [AffineMap.prod_apply, AffineMap.id_apply,
    (Q.ce8 i).1, (Q.ce8 i).2] using acW
theorem kzl
    (hX : IsOpen X) (hlo : Qb ℝ ∞ lo X) :
    (fun t => P.coordinates hX hlo (t, C.aur t)) ''
        Icc (Q.bxb i.castSucc) (Q.bxb i.succ) =
      segment ℝ (Q.cut i.castSucc, lo (Q.cut i.castSucc) + Q.height i.castSucc)
        (Q.cut i.succ, lo (Q.cut i.succ) + Q.height i.succ) := by
  simpa only [P.a33] using C.adEZ
end gpP
end fbJ
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare.Topology.Plane.Curves.aF9
variable {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
  (P : aF9 lo a b ua wa ub wb)
  {r : ℝ} (hr : 0 < r) (hrP : r ≤ P.radius)
def ecT : aF9 lo a b ua wa ub wb where
  left := P.left
  right := P.right
  radius := r
  radius_pos := hr
  ffe := fun _ hz => P.ffe
    ⟨by linarith [hz.1], hz.2.trans_le hrP⟩
  separated := fun _ hz => P.separated _
    ⟨by linarith [hz.1], hz.2.trans_le hrP⟩
@[simp] theorem afEh : (P.ecT hr hrP).left = P.left := rfl
@[simp] theorem afEi : (P.ecT hr hrP).right = P.right := rfl
@[simp] theorem afEj : (P.ecT hr hrP).radius = r := rfl
theorem rZ3
    {X Y : Set ℝ} (hX : IsOpen X) (nv3 : Qb ℝ ∞ lo X)
    (hY : IsOpen Y) (nv4 : Qb ℝ ∞ lo Y) (q : ℝ × ℝ) :
    (P.ecT hr hrP).coordinates hX nv3 q = P.coordinates hY nv4 q := by
  rw [a33, a33]
  rfl
theorem adEE
    {X Y : Set ℝ} (hX : IsOpen X) (nv3 : Qb ℝ ∞ lo X)
    (hY : IsOpen Y) (nv4 : Qb ℝ ∞ lo Y) (hXY : X ⊆ Y) :
    ((P.ecT hr hrP).coordinates hX nv3).source ⊆
      (P.coordinates hY nv4).source := by
  intro q hq
  rw [coordinates, g18] at hq ⊢
  exact ⟨⟨(neg_le_neg hrP).trans_lt hq.1.1, hq.1.2.trans_le hrP⟩, hXY hq.2⟩
end Poincare.Topology.Plane.Curves.aF9
end
section
open Set Classical
namespace Poincare.Topology.Plane.anf
namespace vE
variable (T : vE)
def azs (t : Finset T.Vertex) : Set Plane :=
  convexHull ℝ (T.position '' (t : Set T.Vertex))
theorem n5W (t : T.Triangle) :
    (interior (T.azs t.1)).Nonempty := by
  apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [affineSpan_convexHull]
  have hrange : range (fun v : t.1 => T.position v) = T.position '' (t.1 : Set T.Vertex) := by
    ext x
    simp
  rw [← hrange]
  apply (T.bRu t.1 t.2).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [Fintype.card_coe, T.bkc t.1 t.2]
  simp [Plane]
theorem hr8 (t : T.Triangle) :
    closure (interior (T.azs t.1)) = T.azs t.1 := by
  change closure (interior (convexHull ℝ (T.position '' (t.1 : Set T.Vertex)))) =
    convexHull ℝ (T.position '' (t.1 : Set T.Vertex))
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    (T.n5W t)]
  exact (t.1.finite_toSet.image T.position).isClosed_convexHull ℝ |>.closure_eq
theorem aFJ.adE9 {l : Plane →ᵃ[ℝ] ℝ}
    (hmono : T.aFJ l) (hsurj : Function.Surjective l) (t : T.Triangle) :
    Disjoint (interior (T.azs t.1)) {z | l z = 0} := by
  apply disjoint_left.mpr
  intro z hz hz0
  rcases hmono t.1 t.2 with hpos | hneg
  · have hsub : T.azs t.1 ⊆ l ⁻¹' Ici (0 : ℝ) := by
      apply convexHull_min
      · rintro _ ⟨v, hv, rfl⟩
        exact hpos v hv
      · exact (convex_Ici (0 : ℝ)).affine_preimage l
    have hzi := interior_mono hsub hz
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hsurj).preimage_interior_eq_interior_preimage
      l.continuous_of_finiteDimensional,
      interior_Ici] at hzi
    exact (ne_of_gt hzi) hz0
  · have hsub : T.azs t.1 ⊆ l ⁻¹' Iic (0 : ℝ) := by
      apply convexHull_min
      · rintro _ ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact (convex_Iic (0 : ℝ)).affine_preimage l
    have hzi := interior_mono hsub hz
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hsurj).preimage_interior_eq_interior_preimage
      l.continuous_of_finiteDimensional,
      interior_Iic] at hzi
    exact (ne_of_lt hzi) hz0
theorem adFa {U : Set Plane} (hU : IsOpen U)
    (hUT : closure U ⊆ T.tobzA.support)
    (cW : ∀ t : T.Triangle, Disjoint (interior (T.azs t.1)) (frontier U)) :
    ∃ S : vE, S.tobzA.support = closure U ∧
      S = T.amV (fun t => interior (T.azs t) ⊆ U) := by
  classical
  let P (t : Finset T.Vertex) : Prop := interior (T.azs t) ⊆ U
  let S := T.amV P
  have kH (t : T.Triangle) (nZ : (interior (T.azs t.1) ∩ U).Nonempty) :
      P t.1 := by
    apply ((convex_convexHull ℝ _).interior.isPreconnected).subset_of_closure_inter_subset hU nZ
    rintro z ⟨dDN, adFb⟩
    by_contra hzU
    apply disjoint_left.mp (cW t) adFb
    rw [frontier, hU.interior_eq]
    exact ⟨dDN, hzU⟩
  have hSU : S.tobzA.support ⊆ closure U := by
    rw [vE.toPlaneComplex_support]
    rintro z hz
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    obtain ⟨htT, htP⟩ := (T.bOy P).mp ht
    have hsub := closure_mono htP
    rw [T.hr8 ⟨t, htT⟩] at hsub
    exact hsub hzt
  have hUS : U ⊆ S.tobzA.support := by
    intro z hz
    have hzt := hUT (subset_closure hz)
    rw [vE.toPlaneComplex_support] at hzt
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzt
    have bxJ : z ∈ closure (interior (T.azs t)) := by
      rw [T.hr8 ⟨t, ht⟩]
      exact hzt
    have nZ : (interior (T.azs t) ∩ U).Nonempty := by
      obtain ⟨w, hwU, hwt⟩ := Set.Nonempty.of_closure
        ⟨z, hU.inter_closure ⟨hz, bxJ⟩⟩
      exact ⟨w, hwt, hwU⟩
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t, (T.bOy P).mpr
      ⟨ht, kH ⟨t, ht⟩ nZ⟩, hzt⟩
  exact ⟨S, subset_antisymm hSU
    (closure_minimal hUS S.tobzA.fbC.isClosed), rfl⟩
end vE
theorem adFc
    {U : Set Plane} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hsurj : ∀ l ∈ lines, Function.Surjective l)
    (afW : frontier U ⊆ ⋃ l ∈ lines, {p : Plane | l p = 0}) :
    ∃ T : vE, T.tobzA.support = closure U ∧
      ∃ (b : Qd (Fin 3) ℝ Plane)
        (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop),
        T = ((vE.single b b.ind).ac7 lines).amV P ∧
        T.tobzA.support ⊆ interior (convexHull ℝ (range b)) := by
  obtain ⟨b, hb⟩ := adFd
    (hbounded.closure.thickening (δ := 1))
  have dmK : closure U ⊆ interior (convexHull ℝ (range b)) :=
    (Metric.self_subset_thickening (by norm_num : (0 : ℝ) < 1) (closure U)).trans
      (Metric.isOpen_thickening.subset_interior_iff.mpr hb)
  let T := (vE.single b b.ind).ac7 lines
  have hUT : closure U ⊆ T.tobzA.support := by
    rw [vE.bxH, vE.bH4]
    exact dmK.trans interior_subset
  have cW : ∀ t : T.Triangle,
      Disjoint (interior (T.azs t.1)) (frontier U) := by
    intro t
    apply disjoint_left.mpr
    intro z hz avH
    obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp (afW avH)
    have hmono : T.aFJ l :=
      (vE.single b b.ind).dNG lines hl
    exact disjoint_left.mp
      (vE.aFJ.adE9 T hmono (hsurj l hl) t) hz hzl
  obtain ⟨S, hs, hS⟩ :=
    T.adFa hU hUT cW
  exact ⟨S, hs, b, _, hS, hs ▸ dmK⟩
end Poincare.Topology.Plane.anf
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.anf
open Set
namespace vE
theorem adFo (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (v : (M.aQn f).Vertex) :
    (M.aQn f).position v ∈ range M.position ∨
      f ((M.aQn f).position v) = 0 := by
  classical
  have hv := v.2
  change v.1 ∈ M.ghh f at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hv
    exact Or.inl ⟨w, hw⟩
  · obtain ⟨⟨u, w⟩, huw, hv⟩ := Finset.mem_image.mp hv
    right
    change f v.1 = 0
    rw [← hv]
    exact M.g2d f u w (Finset.mem_filter.mp huw).2
theorem adFp (M : vE)
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (B S : Set Plane)
    (hM : range M.position ∩ B ⊆ S)
    (aRR : ∀ f ∈ lines, B ∩ {p | f p = 0} ⊆ S) :
    range (M.ac7 lines).position ∩ B ⊆ S := by
  induction lines generalizing M with
  | nil => exact hM
  | cons f fs ih =>
      apply ih (M.aQn f)
      · rintro p ⟨⟨v, rfl⟩, hp⟩
        rcases M.adFo f v with hv | hv
        · exact hM ⟨hv, hp⟩
        · exact aRR f (by simp) ⟨hp, hv⟩
      · exact fun g hg => aRR g (by simp [hg])
end vE
private theorem g2e (b : Qd (Fin 3) ℝ Plane)
    {p : Plane} (hp : p ∈ convexHull ℝ (range b)) (i : Fin 3) :
    0 ≤ b.coord i p := by
  have h : ∀ j, 0 ≤ b.coord j p := by
    simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hp
  exact h i
private theorem r0m
    (b : Qd (Fin 3) ℝ Plane) {p : Plane}
    (hp : p ∈ frontier (convexHull ℝ (range b))) :
    ∃ i : Fin 3, b.coord i p = 0 := by
  have hclosed := ((finite_range b).isCompact_convexHull ℝ).isClosed
  have hnonneg := g2e b (hclosed.frontier_subset hp)
  by_contra! h
  have hint : p ∈ interior (convexHull ℝ (range b)) := by
    rw [b.interior_convexHull]
    exact fun i => lt_of_le_of_ne (hnonneg i) (h i).symm
  exact hp.2 hint
private theorem r0n (b : Qd (Fin 3) ℝ Plane) (i : Fin 3) :
    range (b.reindex (Equiv.swap 0 i)) = range b := by
  change range (b ∘ (Equiv.swap 0 i).symm) = range b
  exact (Equiv.swap 0 i).symm.surjective.range_comp b
private theorem g2f (b : Qd (Fin 3) ℝ Plane) {x y : Plane}
    (h0 : b.coord 0 x = b.coord 0 y) (h1 : b.coord 1 x = b.coord 1 y)
    (h2 : b.coord 2 x = b.coord 2 y) : x = y := by
  apply b.ext_elem
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem adFq
    (b : Qd (Fin 3) ℝ Plane) {p : Plane}
    (hp : p ∈ convexHull ℝ (range b)) (hp0 : b.coord 0 p = 0)
    (hpv : p ∉ range b) :
    ∃ f g : Plane →ᵃ[ℝ] ℝ,
      (∀ y ∈ convexHull ℝ (range b), 0 ≤ g y) ∧ g p = 0 ∧ f p = 0 ∧
      (∀ y, g y = 0 → f y = 0 → y = p) ∧
      frontier (convexHull ℝ (range b)) ∩ {y | f y = 0} ⊆ {p} ∪ range b := by
  have hsum (y : Plane) : b.coord 0 y + b.coord 1 y + b.coord 2 y = 1 := by
    have h := b.sum_coord_apply_eq_one y
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change b.coord 0 y + (b.coord 1 y + b.coord 2 y) = 1 at h
    linarith
  have hp1 : 0 < b.coord 1 p := by
    by_contra! h
    have hp1 := le_antisymm h (g2e b hp 1)
    have a5m : p = b 2 := by
      apply g2f b
      · simpa using hp0
      · simpa using hp1
      · simpa using (show b.coord 2 p = 1 by linarith [hsum p])
    exact hpv ⟨2, a5m.symm⟩
  have hp2 : 0 < b.coord 2 p := by
    by_contra! h
    have hp2 := le_antisymm h (g2e b hp 2)
    have a5m : p = b 1 := by
      apply g2f b
      · simpa using hp0
      · simpa using (show b.coord 1 p = 1 by linarith [hsum p])
      · simpa using hp2
    exact hpv ⟨1, a5m.symm⟩
  let f : Plane →ᵃ[ℝ] ℝ := b.coord 2 p • b.coord 1 - b.coord 1 p • b.coord 2
  have hf (y : Plane) : f y = b.coord 2 p * b.coord 1 y -
      b.coord 1 p * b.coord 2 y := rfl
  have hunique : ∀ y, b.coord 0 y = 0 → f y = 0 → y = p := by
    intro y hy0 hyf
    rw [hf] at hyf
    have hy1 : b.coord 1 y = b.coord 1 p := by nlinarith [hsum p, hsum y]
    apply g2f b
    · exact hy0.trans hp0.symm
    · exact hy1
    · linarith [hsum p, hsum y]
  refine ⟨f, b.coord 0, fun y hy => g2e b hy 0,
    hp0, ?_, hunique, ?_⟩
  · rw [hf]
    ring
  · rintro y ⟨hy, hyf⟩
    change f y = 0 at hyf
    obtain ⟨i, hi⟩ := r0m b hy
    fin_cases i
    · exact Or.inl (hunique y hi hyf)
    · right
      change b.coord 1 y = 0 at hi
      have hy2 : b.coord 2 y = 0 := by
        rw [hf, hi, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hyf
        exact hyf.resolve_left (ne_of_gt hp1)
      refine ⟨0, ?_⟩
      apply g2f b
      · simpa using (show 1 = b.coord 0 y by linarith [hsum y])
      · simpa using hi.symm
      · simpa using hy2.symm
    · right
      change b.coord 2 y = 0 at hi
      have hy1 : b.coord 1 y = 0 := by
        rw [hf, hi, mul_zero, sub_zero, mul_eq_zero] at hyf
        exact hyf.resolve_left (ne_of_gt hp2)
      refine ⟨0, ?_⟩
      apply g2f b
      · simpa using (show 1 = b.coord 0 y by linarith [hsum y])
      · simpa using hy1.symm
      · simpa using hi.symm
private theorem adFr
    (b : Qd (Fin 3) ℝ Plane) {p : Plane}
    (hp : p ∈ frontier (convexHull ℝ (range b))) (hpv : p ∉ range b) :
    ∃ f g : Plane →ᵃ[ℝ] ℝ,
      (∀ y ∈ convexHull ℝ (range b), 0 ≤ g y) ∧ g p = 0 ∧ f p = 0 ∧
      (∀ y, g y = 0 → f y = 0 → y = p) ∧
      frontier (convexHull ℝ (range b)) ∩ {y | f y = 0} ⊆ {p} ∪ range b := by
  classical
  obtain ⟨i, hi⟩ := r0m b hp
  let c := b.reindex (Equiv.swap 0 i)
  have hrange : range c = range b := r0n b i
  have hc0 : c.coord 0 p = 0 := by
    simpa only [c, AffineBasis.coord_reindex, Equiv.symm_swap, Equiv.swap_apply_left] using hi
  have hpc : p ∈ convexHull ℝ (range c) := by
    rw [hrange]
    exact ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset hp
  simpa only [hrange] using adFq c hpc hc0 (by simpa [hrange] using hpv)
private theorem nwg (N : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (hf : ∀ y ∈ N.tobzA.support, 0 ≤ f y) :
    N.aFJ f := by
  intro t ht
  left
  intro v hv
  apply hf
  rw [N.toPlaneComplex_support]
  exact mem_iUnion₂.mpr ⟨t, ht, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
private theorem adFs
    (b : Qd (Fin 3) ℝ Plane) {p : Plane} (hp : p ∈ range b) :
    ∃ f g : Plane →ᵃ[ℝ] ℝ,
      (∀ y ∈ convexHull ℝ (range b), 0 ≤ f y) ∧
      (∀ y ∈ convexHull ℝ (range b), 0 ≤ g y) ∧ f p = 0 ∧ g p = 0 ∧
      (∀ y, f y = 0 → g y = 0 → y = p) := by
  classical
  obtain ⟨i, rfl⟩ := hp
  let c := b.reindex (Equiv.swap 0 i)
  have hrange : range c = range b := r0n b i
  have hc0 : c 0 = b i := by simp [c]
  refine ⟨c.coord 1, c.coord 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact g2e c (by rwa [hrange]) 1
  · intro y hy
    exact g2e c (by rwa [hrange]) 2
  · rw [← hc0]
    simp
  · rw [← hc0]
    simp
  · intro y hy1 hy2
    rw [← hc0]
    apply g2f c
    · have hsum := c.sum_coord_apply_eq_one y
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
      change c.coord 0 y + (c.coord 1 y + c.coord 2 y) = 1 at hsum
      simpa using (show c.coord 0 y = 1 by linarith)
    · simpa using hy1
    · simpa using hy2
theorem adFt
    (b : Qd (Fin 3) ℝ Plane) (S : Finset Plane)
    (hS : (S : Set Plane) ⊆ frontier (convexHull ℝ (Set.range b)))
    (aeu : Set.range b ⊆ (S : Set Plane)) :
    ∃ N : vE,
      N.tobzA.support = convexHull ℝ (Set.range b) ∧
      Set.range N.position ∩ frontier (convexHull ℝ (Set.range b)) =
        (S : Set Plane) ∧
      (∀ (p : Plane), p ∈ S →
        ∀ (t : Finset N.Vertex), t ∈ N.triangles →
          p ∈ N.tobzA.cxE t →
            p ∈ N.position '' (t : Set N.Vertex)) ∧
      N.tobzA.caI (vE.single b b.ind).tobzA ∧
      ∃ lines : List (Plane →ᵃ[ℝ] ℝ),
        N = (vE.single b b.ind).ac7 lines := by
  classical
  let P : Finset Plane := S.filter fun p => p ∉ range b
  have ahw (p : {p // p ∈ P}) :
      ∃ f g : Plane →ᵃ[ℝ] ℝ,
        (∀ y ∈ convexHull ℝ (range b), 0 ≤ g y) ∧ g p = 0 ∧ f p = 0 ∧
        (∀ y, g y = 0 → f y = 0 → y = p) ∧
        frontier (convexHull ℝ (range b)) ∩ {y | f y = 0} ⊆ {p.1} ∪ range b := by
    have hp := Finset.mem_filter.mp p.2
    exact adFr b (hS hp.1) hp.2
  choose f g hg_nonneg hg_zero hf_zero h_unique h_frontier using ahw
  let lines : List (Plane →ᵃ[ℝ] ℝ) :=
    (Finset.univ : Finset {p // p ∈ P}).toList.map f
  let N := (vE.single b b.ind).ac7 lines
  have hsupport : N.tobzA.support = convexHull ℝ (range b) := by
    dsimp only [N]
    rw [vE.bxH, vE.bH4]
  have hmark (p : Plane) (hp : p ∈ S) (t : Finset N.Vertex)
      (ht : t ∈ N.triangles) (hpt : p ∈ N.tobzA.cxE t) :
      p ∈ N.position '' (t : Set N.Vertex) := by
    by_cases hpv : p ∈ range b
    · obtain ⟨f, g, hf, hg, hfp, hgp, huniq⟩ := adFs b hpv
      have hfN : N.aFJ f := nwg N f
        (by simpa only [hsupport] using hf)
      have hgN : N.aFJ g := nwg N g
        (by simpa only [hsupport] using hg)
      exact N.nwh hfN hgN hfp hgp huniq ht hpt
    · let q : {p // p ∈ P} := ⟨p, Finset.mem_filter.mpr ⟨hp, hpv⟩⟩
      have hfmem : f q ∈ lines := by simp [lines]
      have hfN : N.aFJ (f q) :=
        (vE.single b b.ind).dNG lines hfmem
      have hgN : N.aFJ (g q) := nwg N (g q)
        (by simpa only [hsupport] using hg_nonneg q)
      exact N.nwh hgN hfN
        (hg_zero q) (hf_zero q) (h_unique q) ht hpt
  have fq : range N.position ∩ frontier (convexHull ℝ (range b)) ⊆
      (S : Set Plane) := by
    apply (vE.single b b.ind).adFp lines
    · rintro p ⟨hp, -⟩
      exact aeu hp
    · intro h hh
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hh
      intro y hy
      rcases h_frontier p hy with hy | hy
      · have hy : y = p.1 := hy
        rw [hy]
        exact (Finset.mem_filter.mp p.2).1
      · exact aeu hy
  refine ⟨N, hsupport, subset_antisymm fq ?_, hmark,
    (vE.single b b.ind).dQy lines, lines, rfl⟩
  intro p hp
  have ah0 := hS hp
  have r0o : p ∈ N.tobzA.support := by
    rw [hsupport]
    exact ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset ah0
  rw [N.toPlaneComplex_support] at r0o
  obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp r0o
  obtain ⟨v, -, hv⟩ := hmark p hp t ht hpt
  exact ⟨⟨v, hv⟩, ah0⟩
end Poincare.Topology.Plane.anf
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Triangles
private theorem adDK {f : ℝ × ℝ → ℝ}
    (hf : Qh ℝ 1 f 0)
    (hdf : Qi f (ContinuousLinearMap.fst ℝ ℝ ℝ) 0)
    (hzero : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0) :
    ∃ δ > 0, ∀ r t : ℝ, |r| < δ → |t| < δ →
      (0 < f (r, t) ↔ 0 < r) ∧ (f (r, t) = 0 ↔ r = 0) ∧
        (0 ≤ f (r, t) ↔ 0 ≤ r) := by
  let K : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => (f p.2, p.2.2)
  have hK : Qh ℝ 1 K (0, (0, 0)) :=
    (hf.comp (0, (0, 0)) contDiffAt_snd).prodMk contDiffAt_snd.snd
  have hdS : Qi (fun p : ℝ × (ℝ × ℝ) => p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)) := hasFDerivAt_snd
  have hdK : Qi K (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)) := by
    convert! (hdf.comp (0, (0, 0)) hdS).prodMk hdS.snd using 1
  have aQm : ∀ᶠ p in 𝓝 ((0 : ℝ), ((0 : ℝ), (0 : ℝ))),
      (p.2.1 = 0 → (K p).1 = 0) ∧ (p.2.2 = 0 → (K p).2 = 0) := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with p hp
    exact ⟨hp, id⟩
  obtain ⟨δ, hδ, hsign⟩ := Poincare.Analysis.kQ3 hK hdK aQm
  exact ⟨δ, hδ, fun r t hr ht => (hsign 0 r t (by simpa using hδ) hr ht).1⟩
variable {E : Type*} [Qg E] [NormedSpace ℝ E]
private theorem adDL {g : E → ℝ} {p v d : E}
    (hg : Qh ℝ 1 g p)
    (hv : fderiv ℝ g p v = 1) (hd : fderiv ℝ g p d = 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), g (p + t • d) = 0) :
    ∃ δ > 0, ∀ r t : ℝ, |r| < δ → |t| < δ →
      (0 < g (p + r • v + t • d) ↔ 0 < r) ∧
        (g (p + r • v + t • d) = 0 ↔ r = 0) ∧
        (0 ≤ g (p + r • v + t • d) ↔ 0 ≤ r) := by
  let H : ℝ × ℝ → E := fun q => p + q.1 • v + q.2 • d
  have hH : ContDiff ℝ ∞ H := contDiff_const.add
    (contDiff_fst.smul contDiff_const) |>.add (contDiff_snd.smul contDiff_const)
  have hH0 : H 0 = p := by simp [H]
  have hcomp : Qh ℝ 1 (g ∘ H) 0 := by
    apply ContDiffAt.comp _ _ (hH.of_le (by simp)).contDiffAt
    simpa only [hH0] using hg
  have hdH : Qi H
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d) 0 := by
    have hfst : Qi (fun q : ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
    have hsnd : Qi (fun q : ℝ × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
    convert! ((hasFDerivAt_const p (0 : ℝ × ℝ)).add
      (hfst.smul_const v)).add (hsnd.smul_const d) using 1
    simp
  have hdg : Qi g (fderiv ℝ g p) (H 0) := by
    simpa only [hH0] using hg.differentiableAt_one.hasFDerivAt
  have hdf : Qi (g ∘ H) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have heq : (fderiv ℝ g p).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d) =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro q
      simp [hv, hd]
    convert! hdg.comp 0 hdH using 1
    exact heq.symm
  have hz : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → (g ∘ H) q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with q hq hq0
    simpa [H, hq0] using hq
  exact adDK hcomp hdf hz
theorem adDM
    (F : Qc (ℝ × ℝ) E)
    (hF : Qb ℝ ∞ F F.source) (hI : Qb ℝ ∞ F.symm F.target)
    {ε : ℝ} (hε : 0 < ε)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    (ahd : ∀ t : ℝ, F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε)) (terminal : Bool) :
    let a := if terminal then F (0, ε) else F (ε, 0)
    let v := if terminal then deriv (fun t : ℝ => F (0, t)) ε
      else deriv (fun s : ℝ => F (s, 0)) ε
    let d := if terminal then F (ε, 0) - F (0, ε) else F (0, ε) - F (ε, 0)
    ∃ δ > 0, ∀ r t : ℝ, |r| < δ → |t| < δ →
      (0 < bva F ε (a + r • v + t • d) ↔ 0 < r) ∧
      (bva F ε (a + r • v + t • d) = 0 ↔ r = 0) ∧
      (0 ≤ bva F ε (a + r • v + t • d) ↔ 0 ≤ r) ∧
      (0 < r → a + r • v + t • d ∉
        F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) := by
  let q₀ : ℝ × ℝ := if terminal then (0, ε) else (ε, 0)
  let a := F q₀
  let v := if terminal then deriv (fun t : ℝ => F (0, t)) ε
    else deriv (fun s : ℝ => F (s, 0)) ε
  let d := if terminal then F (ε, 0) - F (0, ε) else F (0, ε) - F (ε, 0)
  have hq₀ : q₀ ∈ F.source := by
    apply hsource
    cases terminal <;> simp [q₀, hε.le]
  have ha : a = if terminal then F (0, ε) else F (ε, 0) := by
    cases terminal <;> rfl
  have hcap : Qh ℝ 1 (bva F ε) a := by
    have hInv := ((hI a (F.map_source hq₀)).contDiffAt
      (F.open_target.mem_nhds (F.map_source hq₀))).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact (hInv.fst.add hInv.snd).sub contDiffAt_const
  obtain ⟨-, -, -, -, hv₁, hv₂, hd₁, hd₂⟩ :=
    jxv F hF hI hε hsource (fun t _ => ahd t)
  have hv : fderiv ℝ (bva F ε) a v = 1 := by
    cases terminal
    · exact hv₁
    · exact hv₂
  have hd : fderiv ℝ (bva F ε) a d = 0 := by
    cases terminal
    · exact hd₁
    · exact hd₂
  let path : ℝ → ℝ × ℝ := fun t =>
    if terminal then (t * ε, (1 - t) * ε) else ((1 - t) * ε, t * ε)
  have abf : Continuous path := by cases terminal <;> dsimp [path] <;> fun_prop
  have fF5 : path 0 = q₀ := by cases terminal <;> simp [path, q₀]
  have kQ5 : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ F.source :=
    abf.continuousAt.eventually (F.open_source.mem_nhds (by rwa [fF5]))
  have w8 (t : ℝ) : F (path t) = a + t • d := by
    cases terminal
    · dsimp [path, a, q₀, d]
      rw [ahd]
      module
    · dsimp [path, a, q₀, d]
      have h := ahd (1 - t)
      simp only [sub_sub_cancel] at h
      rw [h]
      module
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), bva F ε (a + t • d) = 0 := by
    filter_upwards [kQ5] with t ht
    rw [← w8, bva, F.left_inv ht]
    cases terminal <;> dsimp [path] <;> ring
  obtain ⟨δ, hδ, hsign⟩ := adDL hcap hv hd hzero
  dsimp only
  rw [← ha]
  refine ⟨δ, hδ, ?_⟩
  intro r t hr ht
  obtain ⟨hpos, heq, hnonneg⟩ := hsign r t hr ht
  refine ⟨hpos, heq, hnonneg, ?_⟩
  intro hrpos hmem
  exact (not_lt_of_ge (rZI F hsource _ hmem)) (hpos.mpr hrpos)
theorem oIu
    (F : Qc (ℝ × ℝ) (Qa ℝ (Fin 2)))
    (hF : Qb ℝ ∞ F F.source) (hI : Qb ℝ ∞ F.symm F.target)
    {ε : ℝ} (hε : 0 < ε)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    (ahd : ∀ t : ℝ, F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε)) (terminal : Bool) :
    let a := if terminal then F (0, ε) else F (ε, 0)
    let v := if terminal then deriv (fun t : ℝ => F (0, t)) ε
      else deriv (fun s : ℝ => F (s, 0)) ε
    let d := if terminal then F (ε, 0) - F (0, ε) else F (0, ε) - F (ε, 0)
    ∃ (ℓ : Qa ℝ (Fin 2) →L[ℝ] ℝ) (W : Set (Qa ℝ (Fin 2))),
      ℓ v = 1 ∧ ℓ d = 0 ∧ IsOpen W ∧ a ∈ W ∧
      (∀ z ∈ W, (0 < bva F ε z ↔ 0 < ℓ (z - a)) ∧
        (bva F ε z = 0 ↔ ℓ (z - a) = 0)) ∧
      ∀ z ∈ W ∩ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε},
        ℓ (z - a) ≤ 0 := by
  let a := if terminal then F (0, ε) else F (ε, 0)
  let v := if terminal then deriv (fun t : ℝ => F (0, t)) ε
    else deriv (fun s : ℝ => F (s, 0)) ε
  let d := if terminal then F (ε, 0) - F (0, ε) else F (0, ε) - F (ε, 0)
  have hind : LinearIndependent ℝ (![v, d] : Fin 2 → Qa ℝ (Fin 2)) := by
    obtain ⟨h₁, h₂, -⟩ := jxv F hF hI hε hsource
      (fun t _ => ahd t)
    cases terminal
    · exact h₁
    · exact h₂
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    B.equivFun.toContinuousLinearEquiv.symm
  have hL (q : ℝ × ℝ) : L q = q.1 • v + q.2 • d := by
    change B.equivFun.symm ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp [B, Fin.sum_univ_succ, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨δ, hδ, hsign⟩ := adDM F hF hI hε hsource ahd terminal
  let ℓ : Qa ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.symm.toContinuousLinearMap
  let W : Set (Qa ℝ (Fin 2)) :=
    {z | |(L.symm (z - a)).1| < δ ∧ |(L.symm (z - a)).2| < δ}
  have hW : IsOpen W := by
    change IsOpen ({z | |(L.symm (z - a)).1| < δ} ∩
      {z | |(L.symm (z - a)).2| < δ})
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have ha : a ∈ W := by simp [W, hδ]
  have heq (z : Qa ℝ (Fin 2)) :
      a + (L.symm (z - a)).1 • v + (L.symm (z - a)).2 • d = z := by
    rw [add_assoc, ← hL, L.apply_symm_apply]
    abel
  refine ⟨ℓ, W, ?_, ?_, hW, ha, ?_, ?_⟩
  · have hv : L (1, 0) = v := by simp [hL]
    change (L.symm v).1 = 1
    rw [← hv, L.symm_apply_apply]
  · have hd : L (0, 1) = d := by simp [hL]
    change (L.symm d).1 = 0
    rw [← hd, L.symm_apply_apply]
  · intro z hz
    have hs := hsign (L.symm (z - a)).1 (L.symm (z - a)).2 hz.1 hz.2
    change (0 < bva F ε z ↔ 0 < (L.symm (z - a)).1) ∧
      (bva F ε z = 0 ↔ (L.symm (z - a)).1 = 0)
    change (0 < bva F ε (a + _ • v + _ • d) ↔ _) ∧ _ at hs
    rw [heq] at hs
    exact ⟨hs.1, hs.2.1⟩
  · intro z hz
    have hs := hsign (L.symm (z - a)).1 (L.symm (z - a)).2 hz.1.1 hz.1.2
    change (0 < bva F ε (a + _ • v + _ • d) ↔ _) ∧ _ at hs
    rw [heq] at hs
    exact le_of_not_gt (fun h => (not_lt_of_ge
      (rZI F hsource z hz.2)) (hs.1.mpr h))
end Poincare.Topology.Plane.Triangles
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.Euler
universe u v
variable {M : Type u} [Qe M] {I : Type v}
def ali
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2))) :=
  range (fun p : I × Fin 3 => coordinates p.1 (basis p.1 p.2))
instance [Finite I]
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    Finite (ali coordinates basis) :=
  (finite_range (fun p : I × Fin 3 => coordinates p.1 (basis p.1 p.2))).to_subtype
def crz
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (i : I) (k : Fin 3) : ali coordinates basis :=
  ⟨coordinates i (basis i k), ⟨(i, k), rfl⟩⟩
theorem adKp
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    Function.Surjective (fun p : I × Fin 3 => crz coordinates basis p.1 p.2) := by
  rintro ⟨p, ⟨⟨i, k⟩, rfl⟩⟩
  exact ⟨(i, k), rfl⟩
theorem adKt
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source) (i : I) :
    Function.Injective (crz coordinates basis i) := by
  intro k l h
  apply (basis i).ind.injective
  exact (coordinates i).injOn
    (hsource i (subset_convexHull ℝ _ (mem_range_self k)))
    (hsource i (subset_convexHull ℝ _ (mem_range_self l))) (congrArg Subtype.val h)
variable [Qk (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
noncomputable def bx8 (face : I → auq M)
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (e : aSA face) : ali coordinates basis × ali coordinates basis :=
  (crz coordinates basis e.out.1 (e.out.2.succAbove 0),
    crz coordinates basis e.out.1 (e.out.2.succAbove 1))
theorem uJp (face : I → auq M)
    (coordinates : I → Qc (Qa ℝ (Fin 2)) M)
    (basis : I → Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (coordinates i).source)
    (e : aSA face) :
    (bx8 face coordinates basis e).1 ≠
      (bx8 face coordinates basis e).2 := by
  intro h
  have h01 := Fin.succAbove_right_injective
    (adKt coordinates basis hsource e.out.1 h)
  exact (by decide : (0 : Fin 2) ≠ 1) h01
end PoincareMT.Topology.Surface.Euler
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qk (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adKC (x : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hR : closedBall (chartAt (Qa ℝ (Fin 2)) x x) R ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    ∃ g : M → ℝ, ContMDiff (𝓡 2) (𝓘(ℝ, ℝ)) ∞ g ∧
      (∀ y ∈ (chartAt (Qa ℝ (Fin 2)) x).symm ''
          closedBall (chartAt (Qa ℝ (Fin 2)) x x) r,
        g y = ‖(chartAt (Qa ℝ (Fin 2)) x) y -
          (chartAt (Qa ℝ (Fin 2)) x) x‖ ^ 2) ∧
      (∀ y ∉ (chartAt (Qa ℝ (Fin 2)) x).symm ''
          ball (chartAt (Qa ℝ (Fin 2)) x x) r,
        r ^ 2 ≤ g y) := by
  let e := chartAt (Qa ℝ (Fin 2)) x
  let f : SmoothBumpFunction (𝓡 2) x :=
    { rIn := r
      rOut := R
      rIn_pos := hr
      rIn_lt_rOut := hrR
      closedBall_subset := by simpa using hR }
  let q : M → ℝ := fun y => ‖e y - e x‖ ^ 2
  have hq : ContMDiffOn (𝓡 2) (𝓘(ℝ, ℝ)) ∞ q e.source := by
    exact ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓡 2)).sub contMDiffOn_const))
  let g : M → ℝ := fun y => R ^ 2 + f y * (q y - R ^ 2)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact contMDiff_const.add (f.contMDiff_smul (hq.sub contMDiffOn_const))
  · rintro y ⟨z, hz, rfl⟩
    have hzR : z ∈ e.target := hR (closedBall_subset_closedBall hrR.le hz)
    have hf : f (e.symm z) = 1 := by
      apply f.one_of_dist_le (e.map_target hzR)
      simpa [e, extChartAt, OpenPartialHomeomorph.extend, e.right_inv hzR] using hz
    change R ^ 2 + f (e.symm z) * (q (e.symm z) - R ^ 2) = q (e.symm z)
    rw [hf]
    ring
  · intro y hy
    have hRr : r ^ 2 ≤ R ^ 2 := sq_le_sq₀ hr.le (hr.trans hrR).le |>.mpr hrR.le
    by_cases hf : f y = 0
    · simpa [g, hf] using hRr
    · have hys : y ∈ e.source := f.support_subset_source hf
      have hnorm : r ≤ ‖e y - e x‖ := by
        by_contra hn
        apply hy
        refine ⟨e y, ?_, e.left_inv hys⟩
        exact mem_ball.mpr (by simpa only [dist_eq_norm] using lt_of_not_ge hn)
      have hqr : r ^ 2 ≤ q y :=
        (sq_le_sq₀ hr.le (norm_nonneg _)).mpr hnorm
      have hnonneg := f.nonneg (x := y)
      have hle := f.le_one (x := y)
      dsimp [g]
      nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hqr),
        mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hRr)]
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qe M] [T2Space M]
  [Qk (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
omit [T2Space M] in
theorem aVx.nw6 (e : aVx M) (p : M)
    (hinj : InjOn e.map (Icc (0 : ℝ) 1))
    (hsource : e.map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {s : Set M} (hs : s ∈ 𝓝 (e.map t)) :
    ∃ W U V : Set M,
      IsOpen W ∧ e.map t ∈ W ∧ W ⊆ s ∧
      IsOpen U ∧ IsOpen V ∧ Qj U ∧ Qj V ∧
      Disjoint U V ∧ W \ (e.map '' Icc (0 : ℝ) 1) = U ∪ V ∧
      e.map t ∈ closure U ∩ closure V := by
  let c := chartAt (Qa ℝ (Fin 2)) p
  let f := c ∘ e.map
  have g2r : e.map t ∈ c.source := hsource ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have kzO : f t ∈ c.target := c.map_source g2r
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    c.continuousOn.comp e.smooth.continuousOn (fun u hu => hsource ⟨u, hu, rfl⟩)
  have hf_inj : InjOn f (Icc (0 : ℝ) 1) := by
    intro u hu v hv h
    exact hinj hu hv (c.injOn (hsource ⟨u, hu, rfl⟩) (hsource ⟨v, hv, rfl⟩) h)
  have biR : c.target ∩ c.symm ⁻¹' s ∈ 𝓝 (f t) := by
    apply Filter.inter_mem (c.open_target.mem_nhds kzO)
    apply (c.continuousAt_symm kzO).preimage_mem_nhds
    simpa only [f, Function.comp_apply, c.left_inv g2r] using hs
  obtain ⟨hsm, hreg⟩ := e.adKK p ht g2r
  obtain ⟨W, U, V, amu, htW, hWs, hUopen, hVopen, cqj, cql,
    hdisjoint, asY, bWK⟩ :=
    Poincare.Topology.Plane.Curves.adEl
      hf hf_inj ht hsm hreg biR
  have b87 : W ⊆ c.target := fun _ h => (hWs h).1
  have r2l : U ∪ V ⊆ W := by rw [← asY]; exact sdiff_subset
  have cvC : U ⊆ c.target := subset_union_left.trans (r2l.trans b87)
  have bP9 : V ⊆ c.target := subset_union_right.trans (r2l.trans b87)
  have adKL : f '' Icc (0 : ℝ) 1 ⊆ c.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact c.map_source (hsource ⟨u, hu, rfl⟩)
  have adKM : c.symm '' (f '' Icc (0 : ℝ) 1) = e.map '' Icc (0 : ℝ) 1 := by
    change c.symm '' ((c ∘ e.map) '' Icc (0 : ℝ) 1) = _
    simpa only [image_image] using! c.symm_image_image_of_subset_source hsource
  have hdiff : c.symm '' (W \ (f '' Icc (0 : ℝ) 1)) =
      (c.symm '' W) \ (e.map '' Icc (0 : ℝ) 1) := by
    rw [(c.symm.injOn.mono b87).image_sdiff,
      c.symm.injOn.image_inter b87 adKL, adKM]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  refine ⟨c.symm '' W, c.symm '' U, c.symm '' V,
    c.isOpen_image_symm_of_subset_target amu b87,
    ⟨f t, htW, c.left_inv g2r⟩, ?_,
    c.isOpen_image_symm_of_subset_target hUopen cvC,
    c.isOpen_image_symm_of_subset_target hVopen bP9,
    cqj.image' (c.continuousOn_symm.mono cvC),
    cql.image' (c.continuousOn_symm.mono bP9),
    hdisjoint.image c.symm.injOn cvC bP9, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hWs hx).2
  · rw [← hdiff, asY, image_union]
  · simpa only [f, Function.comp_apply, c.left_inv g2r] using
      (c.continuousAt_symm kzO).continuousWithinAt.mem_closure_image bWK.1
  · simpa only [f, Function.comp_apply, c.left_inv g2r] using
      (c.continuousAt_symm kzO).continuousWithinAt.mem_closure_image bWK.2
theorem nw7 {I : Type v} [Finite I]
    (edge : I → aVx M) (i : I) (p : M)
    (hinj : InjOn (edge i).map (Icc (0 : ℝ) 1))
    (hsource : (edge i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (kO : ∀ j, j ≠ i → (edge i).map t ∉ (edge j).map '' Icc (0 : ℝ) 1)
    {s : Set M} (hs : s ∈ 𝓝 ((edge i).map t)) :
    ∃ W U V : Set M,
      IsOpen W ∧ (edge i).map t ∈ W ∧ W ⊆ s ∧
      IsOpen U ∧ IsOpen V ∧ Qj U ∧ Qj V ∧
      Disjoint U V ∧ W \ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) = U ∪ V ∧
      (edge i).map t ∈ closure U ∩ closure V := by
  let K : Set M := ⋃ j : {j : I // j ≠ i}, (edge j).map '' Icc (0 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (edge j).smooth.continuousOn)
  have cdc : (edge i).map t ∉ K := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact kO j j.2 hj
  have biR : s ∩ Kᶜ ∈ 𝓝 ((edge i).map t) :=
    Filter.inter_mem hs (hKcompact.isClosed.isOpen_compl.mem_nhds cdc)
  obtain ⟨W, U, V, amu, htW, hWs, hUopen, hVopen, cqj, cql,
    hdisjoint, asY, bWK⟩ :=
    (edge i).nw6 p hinj hsource ht biR
  have hdiff : W \ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) =
      W \ ((edge i).map '' Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hnot⟩
      exact ⟨hx, fun h => hnot (mem_iUnion.mpr ⟨i, h⟩)⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, ?_⟩
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      by_cases hji : j = i
      · exact hnot (hji ▸ hj)
      · exact (hWs hx).2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  exact ⟨W, U, V, amu, htW, fun _ h => (hWs h).1, hUopen, hVopen,
    cqj, cql, hdisjoint, hdiff.trans asY, bWK⟩
theorem lfi
    {I : Type v} [Finite I] (edge : I → aVx M) (i : I) (p : M)
    (hinj : InjOn (edge i).map (Icc (0 : ℝ) 1))
    (hsource : (edge i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source)
    (nZ : ∀ j, j ≠ i →
      (edge i).map '' Icc (0 : ℝ) 1 ∩ (edge j).map '' Icc (0 : ℝ) 1 ⊆
        {(edge i).map 0, (edge i).map 1})
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {s : Set M} (hs : s ∈ 𝓝 ((edge i).map t)) :
    ∃ W U V : Set M,
      IsOpen W ∧ (edge i).map t ∈ W ∧ W ⊆ s ∧
      IsOpen U ∧ IsOpen V ∧ Qj U ∧ Qj V ∧
      Disjoint U V ∧ W \ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) = U ∪ V ∧
      (edge i).map t ∈ closure U ∩ closure V := by
  apply nw7 edge i p hinj hsource ht ?_ hs
  intro j hji hj
  have hpoint := nZ j hji ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hj⟩
  rcases hpoint with hzero | hone
  · exact ht.1.ne' (hinj ⟨ht.1.le, ht.2.le⟩ (by simp) hzero)
  · exact ht.2.ne (hinj ⟨ht.1.le, ht.2.le⟩ (by simp) hone)
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qe M]
  [Qk (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adKA {I : Type v} [Finite I]
    (e : I → aVx M)
    (he : ∀ i, InjOn (e i).map (Icc (0 : ℝ) 1))
    (hfinite : ∀ i j, i ≠ j →
      ((e i).map '' Icc (0 : ℝ) 1 ∩ (e j).map '' Icc (0 : ℝ) 1).Finite) :
    ∃ (n : I → ℕ) (c : ∀ i, Fin (n i + 1) → ℝ)
      (piece : ∀ i, Fin (n i) → aVx M),
      (∀ i, 0 < n i ∧ StrictMono (c i) ∧ c i 0 = 0 ∧ c i (Fin.last (n i)) = 1 ∧
        (∀ k t, (piece i k).map t =
          (e i).map (c i k.castSucc + t * (c i k.succ - c i k.castSucc))) ∧
        (∀ k, InjOn (piece i k).map (Icc (0 : ℝ) 1)) ∧
        (⋃ k, (piece i k).map '' Icc (0 : ℝ) 1) = (e i).map '' Icc (0 : ℝ) 1 ∧
        (∀ k l, k < l → (piece i k).map '' Icc (0 : ℝ) 1 ∩
          (piece i l).map '' Icc (0 : ℝ) 1 ⊆ {(e i).map (c i k.succ)}) ∧
        (∀ k, Disjoint ((piece i k).map '' Ioo (0 : ℝ) 1)
          ((e i).map '' range (c i)))) ∧
      (∀ i j, i ≠ j → ∀ k, Disjoint ((piece i k).map '' Ioo (0 : ℝ) 1)
        ((e j).map '' Icc (0 : ℝ) 1)) ∧
      (∀ p q : Σ i, Fin (n i), p ≠ q →
        (piece p.1 p.2).map '' Icc (0 : ℝ) 1 ∩
          (piece q.1 q.2).map '' Icc (0 : ℝ) 1 ⊆
        {(piece p.1 p.2).map 0, (piece p.1 p.2).map 1} ∩
          {(piece q.1 q.2).map 0, (piece q.1 q.2).map 1}) := by
  classical
  let crossings (i j : I) : Set ℝ :=
    {t | t ∈ Icc (0 : ℝ) 1 ∧ (e i).map t ∈ (e j).map '' Icc (0 : ℝ) 1}
  have bbo (i j : I) (hij : i ≠ j) : (crossings i j).Finite := by
    apply Finite.of_finite_image (f := (e i).map)
    · apply (hfinite i j hij).subset
      rintro x ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, rfl⟩, ht.2⟩
    · exact (he i).mono (fun _ ht => ht.1)
  let cuts (i : I) : Set ℝ := ⋃ j : {j : I // i ≠ j}, crossings i j
  have ahw (i : I) : (cuts i).Finite := finite_iUnion (fun j => bbo i j j.2)
  have hbounds (i : I) : ∀ t ∈ (ahw i).toFinset, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((ahw i).mem_toFinset.mp ht)
    exact hj.1
  choose n c piece hn hc hzero hone hrange hmap hinj hcover nZ kO using
    fun i => (e i).adKS (he i) (ahw i).toFinset (hbounds i)
  have abZ : ∀ i j, i ≠ j → ∀ k, Disjoint ((piece i k).map '' Ioo (0 : ℝ) 1)
      ((e j).map '' Icc (0 : ℝ) 1) := by
    intro i j hij k
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ (e i).map '' Icc (0 : ℝ) 1 := by
      rw [← hcover i]
      exact mem_iUnion.mpr ⟨k, image_mono Ioo_subset_Icc_self hx⟩
    obtain ⟨t, ht, rfl⟩ := hx'
    have civ : t ∈ range (c i) := by
      rw [hrange i]
      apply Or.inl
      exact (ahw i).mem_toFinset.mpr (mem_iUnion.mpr ⟨⟨j, hij⟩, ht, hy⟩)
    exact Set.disjoint_left.mp (kO i k) hx ⟨t, civ, rfl⟩
  have hdisjoint : ∀ p q : Σ i, Fin (n i), p ≠ q →
      Disjoint ((piece p.1 p.2).map '' Ioo (0 : ℝ) 1)
        ((piece q.1 q.2).map '' Icc (0 : ℝ) 1) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hpq
    by_cases hij : i = j
    · subst j
      have hkl : k ≠ l := fun h => hpq (h ▸ rfl)
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hx' := image_mono Ioo_subset_Icc_self hx
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · have hpoint := nZ i k l hlt ⟨hx', hy⟩
        exact Set.disjoint_left.mp (kO i k) hx
          ⟨c i k.succ, mem_range_self _, (mem_singleton_iff.mp hpoint).symm⟩
      · have hpoint := nZ i l k hgt ⟨hy, hx'⟩
        exact Set.disjoint_left.mp (kO i k) hx
          ⟨c i l.succ, mem_range_self _, (mem_singleton_iff.mp hpoint).symm⟩
    · apply (abZ i j hij k).mono_right
      rw [← hcover j]
      exact subset_iUnion (fun l => (piece j l).map '' Icc (0 : ℝ) 1) l
  have ao4 (p q : Σ i, Fin (n i)) (hpq : p ≠ q) {x : M}
      (hx : x ∈ (piece p.1 p.2).map '' Icc (0 : ℝ) 1)
      (hy : x ∈ (piece q.1 q.2).map '' Icc (0 : ℝ) 1) :
      x ∈ ({(piece p.1 p.2).map 0, (piece p.1 p.2).map 1} : Set M) := by
    obtain ⟨t, ht, rfl⟩ := hx
    by_cases hzero : t = 0
    · simp [hzero]
    by_cases hone : t = 1
    · simp [hone]
    exact False.elim (Set.disjoint_left.mp (hdisjoint p q hpq)
      ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩, rfl⟩ hy)
  exact ⟨n, c, piece, fun i => ⟨hn i, hc i, hzero i, hone i, hmap i, hinj i,
    hcover i, nZ i, kO i⟩, abZ,
    fun p q hpq x hx => ⟨ao4 p q hpq hx.1 hx.2,
      ao4 q p hpq.symm hx.2 hx.1⟩⟩
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
omit [T2Space M] in
theorem gpp
    (F : Qc (Qa ℝ (Fin 2)) M)
    {K : Set (Qa ℝ (Fin 2))} (hK : K ⊆ F.source) :
    interior (F '' K) = F '' interior K := by
  have himage : F '' K ⊆ F.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.map_source (hK hz)
  have adLB : F.IsImage K (F '' K) := by
    intro z hz
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injOn (hK hw) hz heq ▸ hw
    · exact mem_image_of_mem F
  simpa only [inter_eq_right.mpr (interior_subset.trans hK),
    inter_eq_right.mpr (interior_subset.trans himage)] using
    adLB.interior.image_eq.symm
omit [T2Space M] in
theorem adKf
    (F : Qc (Qa ℝ (Fin 2)) M)
    (b : Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsub : convexHull ℝ (range b) ⊆ F.source) :
    (interior (F '' convexHull ℝ (range b))).Nonempty := by
  rw [gpp F hsub]
  exact Set.Nonempty.image F ⟨_, b.centroid_mem_interior_convexHull⟩
theorem ckN
    (F : Qc (Qa ℝ (Fin 2)) M)
    (b : Qd (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsub : convexHull ℝ (range b) ⊆ F.source) :
    closure (interior (F '' convexHull ℝ (range b))) = F '' convexHull ℝ (range b) := by
  have hcompact := (finite_range b).isCompact_convexHull ℝ
  have hclosed := (hcompact.image_of_continuousOn (F.continuousOn.mono hsub)).isClosed
  have l7 : closure (interior (convexHull ℝ (range b))) = convexHull ℝ (range b) := by
    rw [(convex_convexHull ℝ (range b)).closure_interior_eq_closure_of_nonempty_interior
      ⟨_, b.centroid_mem_interior_convexHull⟩, hcompact.isClosed.closure_eq]
  apply subset_antisymm (closure_minimal interior_subset hclosed)
  rw [gpp F hsub]
  have hdomain : closure (interior (convexHull ℝ (range b))) ⊆ F.source := by
    rwa [l7]
  have himage : F '' closure (interior (convexHull ℝ (range b))) ⊆
      closure (F '' interior (convexHull ℝ (range b))) :=
    (F.continuousOn.mono hdomain).image_closure
  rwa [l7] at himage
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
noncomputable def acE (mesh : vE) (t : mesh.Triangle) :
    Qd (Fin 3) ℝ Plane :=
  a9Z (mesh.position ∘ mesh.akA t)
    (mesh.ek9 t)
theorem aJD (mesh : vE) (t : mesh.Triangle) :
    range (acE mesh t) = mesh.position '' (t.1 : Set mesh.Vertex) := by
  change range (mesh.position ∘ mesh.akA t) = _
  rw [range_comp, mesh.b0h t]
theorem dNN (mesh : vE) :
    (⋃ t : mesh.Triangle, convexHull ℝ (range (acE mesh t))) =
      mesh.tobzA.support := by
  rw [mesh.toPlaneComplex_support]
  simp only [aJD]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.1, t.2, ht⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨⟨t, ht⟩, hz⟩
theorem aMZ (mesh : vE) (t : mesh.Triangle) :
    convexHull ℝ (range (acE mesh t)) ⊆ mesh.tobzA.support := by
  rw [← dNN]
  exact subset_iUnion (fun u : mesh.Triangle => convexHull ℝ (range (acE mesh u))) t
private theorem r2V (mesh : vE)
    (t : mesh.Triangle) (k : Fin 3) :
    convexHull ℝ (mesh.bZi t k : Set Plane) =
      affineSegment ℝ (acE mesh t (k.succAbove 0))
        (acE mesh t (k.succAbove 1)) := by
  have hi : (Finset.univ.erase k : Finset (Fin 3)) =
      {k.succAbove 0, k.succAbove 1} := by
    fin_cases k <;> decide
  simp only [vE.bZi, hi, Finset.image_insert,
    Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
    affineSegment_eq_segment]
  rfl
theorem fbG (mesh : vE)
    (s t : mesh.Triangle) (hst : s ≠ t) :
    (∃ k l : Fin 3,
      convexHull ℝ (range (acE mesh s)) ∩
        convexHull ℝ (range (acE mesh t)) =
        affineSegment ℝ (acE mesh s (k.succAbove 0))
          (acE mesh s (k.succAbove 1)) ∧
      affineSegment ℝ (acE mesh s (k.succAbove 0))
          (acE mesh s (k.succAbove 1)) =
        affineSegment ℝ (acE mesh t (l.succAbove 0))
          (acE mesh t (l.succAbove 1))) ∨
    ∃ v ∈ s.1,
      convexHull ℝ (range (acE mesh s)) ∩
        convexHull ℝ (range (acE mesh t)) ⊆ {mesh.position v} := by
  classical
  rw [aJD, aJD,
    mesh.b0j s.1 s.2 t.1 t.2]
  have hle : (s.1 ∩ t.1).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (mesh.bkc s.1 s.2).le
  have hne : (s.1 ∩ t.1).card ≠ 3 := by
    intro h
    have hs : s.1 ∩ t.1 = s.1 := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [mesh.bkc s.1 s.2, h])
    have ht : s.1 ∩ t.1 = t.1 := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [mesh.bkc t.1 t.2, h])
    exact hst (Subtype.ext (hs.symm.trans ht))
  have hcases : (s.1 ∩ t.1).card = 0 ∨ (s.1 ∩ t.1).card = 1 ∨
      (s.1 ∩ t.1).card = 2 := by omega
  rcases hcases with hc | hc | hc
  · right
    refine ⟨mesh.akA s 0, mesh.bbU s 0, ?_⟩
    simp [Finset.card_eq_zero.mp hc]
  · right
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    refine ⟨v, ?_, by simp [hv]⟩
    exact (Finset.mem_inter.mp (show v ∈ s.1 ∩ t.1 by rw [hv]; simp)).1
  · left
    obtain ⟨k, hk⟩ := mesh.kzt s Finset.inter_subset_left hc
    obtain ⟨l, hl⟩ := mesh.kzt t Finset.inter_subset_right hc
    have hs : convexHull ℝ (mesh.position '' ((s.1 ∩ t.1 : Finset mesh.Vertex) : Set mesh.Vertex)) =
        affineSegment ℝ (acE mesh s (k.succAbove 0))
          (acE mesh s (k.succAbove 1)) := by
      rw [← Finset.coe_image, ← hk]
      exact r2V mesh s k
    have ht : convexHull ℝ (mesh.position '' ((s.1 ∩ t.1 : Finset mesh.Vertex) : Set mesh.Vertex)) =
        affineSegment ℝ (acE mesh t (l.succAbove 0))
          (acE mesh t (l.succAbove 1)) := by
      rw [← Finset.coe_image, ← hl]
      exact r2V mesh t l
    exact ⟨k, l, hs, hs.symm.trans ht⟩
private theorem r2W (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qk Plane M] [IsManifold (𝓡 2) ∞ M]
theorem adLN (mesh : vE)
    (F : Qc Plane M)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsub : mesh.tobzA.support ⊆ F.source) (p : M)
    (lC : F '' mesh.tobzA.support ⊆ (chartAt Plane p).source) :
    ∃ face : mesh.Triangle → auq M,
      (∀ t, (face t).map = F) ∧
      (∀ t, (face t).source = convexHull ℝ (range (acE mesh t))) ∧
      (∀ t, (face t).carrier = F '' convexHull ℝ (range (acE mesh t))) ∧
      (∀ t, InjOn (face t).map (face t).source) ∧
      (∀ t k, ((face t).boundary k).map = F ∘
        adz (acE mesh t (k.succAbove 0))
          (acE mesh t (k.succAbove 1))) ∧
      (∀ t k, InjOn ((face t).boundary k).map (Icc (0 : ℝ) 1)) ∧
      (⋃ t, (face t).carrier) = F '' mesh.tobzA.support ∧
      (∀ s t, s ≠ t →
        (∃ k l : Fin 3,
          (face s).carrier ∩ (face t).carrier = ((face s).boundary k).map '' Icc (0 : ℝ) 1 ∧
          ((face s).boundary k).map '' Icc (0 : ℝ) 1 =
            ((face t).boundary l).map '' Icc (0 : ℝ) 1) ∨
        ∃ v : mesh.Vertex,
          (face s).carrier ∩ (face t).carrier ⊆ {F (mesh.position v)}) ∧
      (∀ s t, s ≠ t → (face s).carrier ∩ (face t).carrier ⊆ frontier (face s).carrier) := by
  have adp (t : mesh.Triangle) :
      convexHull ℝ (range (acE mesh t)) ⊆ F.source :=
    (aMZ mesh t).trans hsub
  choose face hmap hsource o7 hinj fq using fun t =>
    h9C F hF auc (acE mesh t)
      (adp t) p ((image_mono (aMZ mesh t)).trans lC)
  have gRJ (t : mesh.Triangle) (k : Fin 3) :
      ((face t).boundary k).map '' Icc (0 : ℝ) 1 =
        F '' affineSegment ℝ (acE mesh t (k.succAbove 0))
          (acE mesh t (k.succAbove 1)) := by
    rw [fq, ← r2W, image_image]
    rfl
  have adLO (t : mesh.Triangle) (j : Fin 3) :
      F (acE mesh t j) ∈ frontier (face t).carrier := by
    rw [(face t).bLg]
    fin_cases j
    · refine mem_iUnion.mpr ⟨1, 0, by simp, ?_⟩
      simp [fq, adz]
    · refine mem_iUnion.mpr ⟨0, 0, by simp, ?_⟩
      simp [fq, adz]
    · refine mem_iUnion.mpr ⟨0, 1, by simp, ?_⟩
      simp [fq, adz]
  refine ⟨face, hmap, hsource, o7, hinj, fq, ?_, ?_, ?_, ?_⟩
  · intro t k u hu v hv huv
    let a := acE mesh t (k.succAbove 0)
    let b := acE mesh t (k.succAbove 1)
    have acW (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : adz a b w ∈ F.source := by
      apply adp t
      apply segment_subset_convexHull (mem_range_self (k.succAbove 0))
        (mem_range_self (k.succAbove 1))
      rw [← affineSegment_eq_segment, ← r2W]
      exact mem_image_of_mem _ hw
    have hab : b - a ≠ 0 := by
      intro h
      have he := (acE mesh t).ind.injective (sub_eq_zero.mp h)
      have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective he
      norm_num at h10
    rw [fq t k] at huv
    have heq := F.injOn (acW u hu) (acW v hv) huv
    exact smul_left_injective ℝ hab (add_left_cancel heq)
  · simp only [o7, ← image_iUnion, dNN]
  · intro s t hst
    rw [o7, o7, ← F.injOn.image_inter (adp s) (adp t)]
    rcases fbG mesh s t hst with ⟨k, l, hk, hl⟩ | ⟨v, _, hv⟩
    · exact Or.inl ⟨k, l, by rw [hk, gRJ], by rw [gRJ, gRJ, hl]⟩
    · right
      refine ⟨v, ?_⟩
      rintro z ⟨w, hw, rfl⟩
      rw [mem_singleton_iff.mp (hv hw)]
      exact mem_singleton _
  · intro s t hst z hz
    rw [o7, o7, ← F.injOn.image_inter (adp s) (adp t)] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases fbG mesh s t hst with ⟨k, l, hk, _⟩ |
      ⟨v, hvs, hv⟩
    · apply (face s).aPE k
      rw [gRJ]
      exact ⟨w, hk ▸ hw, rfl⟩
    · rw [mem_singleton_iff.mp (hv hw)]
      obtain ⟨j, hj⟩ : v ∈ range (mesh.akA s) := by
        rw [mesh.b0h]
        exact hvs
      rw [← hj]
      exact adLO s j
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qk (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adLE
    (F : Qc (Qa ℝ (Fin 2)) M)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (afm : {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} ⊆ F.source)
    (p : M) (lC : F.target ⊆ (chartAt (Qa ℝ (Fin 2)) p).source) :
    ∃ f g : auq M,
      f.map = F ∧ g.map = F ∧
      f.source = convexHull ℝ (range (bdz hab hcd)) ∧
      g.source = convexHull ℝ (range (bmf hab hcd)) ∧
      InjOn f.map f.source ∧ InjOn g.map g.source ∧
      f.carrier ∪ g.carrier =
        F '' {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} ∧
      f.carrier ∩ g.carrier = (f.boundary 1).map '' Icc (0 : ℝ) 1 ∧
      f.boundary 1 = g.boundary 1 ∧
      (∀ t : ℝ, (f.boundary 2).map t = F !₂[a + t * (b - a), c]) ∧
      (∀ i, (f.boundary i).map = F ∘ adz
        (bdz hab hcd (i.succAbove 0))
        (bdz hab hcd (i.succAbove 1))) ∧
      (∀ i, (g.boundary i).map = F ∘ adz
        (bmf hab hcd (i.succAbove 0))
        (bmf hab hcd (i.succAbove 1))) := by
  have hsub₀ : convexHull ℝ (range (bdz hab hcd)) ⊆ F.source := by
    apply Subset.trans subset_union_left
    rw [dNS hab hcd]
    exact afm
  have hsub₁ : convexHull ℝ (range (bmf hab hcd)) ⊆ F.source := by
    apply Subset.trans subset_union_right
    rw [dNS hab hcd]
    exact afm
  obtain ⟨f, aEP, bq6, dal, hfinj, cKU⟩ :=
    h9C F hF auc
      (bdz hab hcd) hsub₀ p
      (fun _ ⟨z, hz, hzy⟩ => hzy ▸ lC (F.map_source (hsub₀ hz)))
  obtain ⟨g, aQG, eAQ, gvo, hginj, f29⟩ :=
    h9C F hF auc
      (bmf hab hcd) hsub₁ p
      (fun _ ⟨z, hz, hzy⟩ => hzy ▸ lC (F.map_source (hsub₁ hz)))
  refine ⟨f, g, aEP, aQG, bq6, eAQ, hfinj, hginj, ?_, ?_, ?_, ?_,
    cKU, f29⟩
  · rw [dal, gvo, ← image_union, dNS hab hcd]
  · rw [dal, gvo, ← F.injOn.image_inter hsub₀ hsub₁,
      rZN hab hcd, cKU 1]
    change F '' affineSegment ℝ (!₂[a, c] : Qa ℝ (Fin 2)) !₂[b, d] =
      (F ∘ adz !₂[a, c] !₂[b, d]) '' Icc (0 : ℝ) 1
    have acW : adz (!₂[a, c] : Qa ℝ (Fin 2)) !₂[b, d] ''
        Icc (0 : ℝ) 1 = affineSegment ℝ (!₂[a, c] : Qa ℝ (Fin 2)) !₂[b, d] := by
      unfold affineSegment
      congr 1
      funext t
      simp [adz, AffineMap.lineMap_apply, add_comm]
    rw [← acW, image_image]
    rfl
  · have hmap : (f.boundary 1).map = (g.boundary 1).map := by
      rw [cKU 1, f29 1]
      rfl
    cases h₀ : f.boundary 1 with
    | mk m sm reg =>
      cases h₁ : g.boundary 1 with
      | mk m' sm' reg' =>
        simp only [h₀, h₁] at hmap
        cases hmap
        rfl
  · intro t
    rw [cKU 2]
    change F (adz !₂[a, c] !₂[b, c] t) = F !₂[a + t * (b - a), c]
    congr 1
    ext i
    fin_cases i <;> simp [adz]
end PoincareMT.Topology.Surface
end
