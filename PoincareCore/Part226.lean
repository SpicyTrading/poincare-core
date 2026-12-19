/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.EMetricSpace.Paracompact
import PoincareCore.Part223
import PoincareCore.Part221
import PoincareCore.Part222
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => Continuous
local notation:max "Qi" => SimpleGraph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem qzL
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (g : E2 → E3)
    (lP : g '' closedBall (0 : E2) 1 =
      Poincare.Geometry.Euclidean.agE hv c s hs A ''
        ah3 v)
    (y : E3)
    (hy : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1) :
    y ∈ g '' closedBall (0 : E2) 1 ↔
      (inner Real v y - c) / s ∈ Icc (0 : Real) 1 := by
  let T := Poincare.Geometry.Euclidean.agE hv c s hs A
  obtain ⟨z, rfl⟩ := T.surjective y
  have ju : (inner Real v (T z) - c) / s = inner Real v z := by
    rw [Poincare.Geometry.Euclidean.bKP]
    field_simp
    ring
  have hAi : Injective (A : Hemisphere.Plane v → Hemisphere.Plane v) := A.injective
  have hnorm : ‖(Hemisphere.Plane v).orthogonalProjectionOnto z‖ = 1 := by
    change (Hemisphere.Plane v).orthogonalProjectionOnto (T z) ∈ A '' sphere 0 1 at hy
    rwa [Poincare.Geometry.Euclidean.dxg,
      hAi.mem_set_image, mem_sphere_zero_iff_norm] at hy
  rw [lP]
  change T z ∈ T '' ah3 v ↔
    (inner Real v (T z) - c) / s ∈ Icc (0 : Real) 1
  have hTi : Injective (T : E3 → E3) := T.injective
  rw [hTi.mem_set_image, ju]
  exact j8o hv hnorm
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem qzM (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.ε) S.ε) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (S.D (f (S.T (q, t)))) ∈
      S.A '' sphere 0 1 := by
  rw [S.cylinder q t ht, S.dGY]
  simp [Hemisphere.Plane,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
theorem j8C (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.ε) S.ε) :
    S.D (f (S.T (q, t))) ∈ S.aKt '' closedBall (0 : E2) 1 ↔
      t ∈ Icc (-S.a) (-S.a + S.s) := by
  rw [qzL S.avY (c - S.a) S.s
    S.s_pos.ne' S.A S.aKt S.frb _
      (S.qzM q ht),
    S.ccF, S.eZe q t ht]
  constructor
  · intro h
    have nW := (le_div_iff₀ S.s_pos).mp h.1
    have tW := (div_le_iff₀ S.s_pos).mp h.2
    constructor <;> linarith
  · intro h
    exact ⟨(le_div_iff₀ S.s_pos).mpr (by linarith [h.1]),
      (div_le_iff₀ S.s_pos).mpr (by linarith [h.2])⟩
theorem j8D (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.ε) S.ε) :
    S.D (f (S.T (q, t))) ∈ S.aKs '' closedBall (0 : E2) 1 ↔
      t ∈ Icc (S.a - S.s) S.a := by
  rw [qzL S.avY (c + S.a) (-S.s)
    (neg_ne_zero.mpr S.s_pos.ne') S.A S.aKs S.frc _
      (S.qzM q ht),
    S.ccF, S.eZe q t ht]
  rw [show (c + t - (c + S.a)) / (-S.s) = (S.a - t) / S.s by ring]
  constructor
  · intro h
    have nW := (le_div_iff₀ S.s_pos).mp h.1
    have tW := (div_le_iff₀ S.s_pos).mp h.2
    constructor <;> linarith
  · intro h
    exact ⟨(le_div_iff₀ S.s_pos).mpr (by linarith [h.2]),
      (div_le_iff₀ S.s_pos).mpr (by linarith [h.1])⟩
end aAp
end Poincare.Manifold.kG
end
end
section
open Set Metric unitInterval NormedSpace
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
noncomputable def gWu : C(D, D) :=
  ⟨fun x => ⟨(3 / 4 : ℝ) • (x : V2), by
    have hx : ‖(x : V2)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property
    rw [mem_closedBall, dist_zero_right, norm_smul]
    norm_num
    linarith⟩,
    by fun_prop⟩
theorem j3.abvE
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qd F)
    (hne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (gamma : C(Q, F)) (f : C(D, Y))
    (hf : ∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) :
    ∃ (H : C(I × D, Y)) (d : C(D, Y)),
      (∀ x : D, H (0, x) = f x) ∧
      (∀ (t : I) (u : Q),
        (H (t, ⟨u, sphere_subset_closedBall u.property⟩) : X) = (gamma u : X)) ∧
      (∀ x : D, (1 / 2 : ℝ) < ‖(x : V2)‖ → ‖(x : V2)‖ < 1 →
        (H (1, x) : X) ∈ interior K) ∧
      (∀ x : D, d x = H (1, gWu x)) ∧
      (∀ x : D, (3 / 4 : ℝ) ≤ ‖(x : V2)‖ → (d x : X) ∈ interior K) ∧
      ∃ A : C(I × Q, Y),
        (∀ u : Q, (A (0, u) : X) = (gamma u : X)) ∧
        (∀ u : Q, A (1, u) = d ⟨u, sphere_subset_closedBall u.property⟩) ∧
        ∀ (t : I) (u : Q), 0 < (t : ℝ) → (A (t, u) : X) ∈ interior K := by
  obtain ⟨H, hH0, hHr, cQ2⟩ :=
    hK.abvF hY hF hne j8 gamma f hf
  let d : C(D, Y) :=
    H.comp ⟨fun x => (1, gWu x), continuous_const.prodMk gWu.continuous⟩
  refine ⟨H, d, hH0, hHr, cQ2, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    have hx1 : ‖(x : V2)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property
    have hn : ‖(gWu x : V2)‖ = (3 / 4 : ℝ) * ‖(x : V2)‖ := by
      change ‖(3 / 4 : ℝ) • (x : V2)‖ = _
      rw [norm_smul]
      norm_num
    exact cQ2 (gWu x) (by rw [hn]; linarith) (by rw [hn]; linarith)
  · let radius : I → I := fun t =>
      ⟨1 - (t : ℝ) / 4, by constructor <;> linarith [t.property.1, t.property.2]⟩
    have aao : Continuous radius := by fun_prop
    let A : C(I × Q, Y) :=
      H.comp ⟨fun z => (1, a07 V2 (radius z.1, z.2)),
        continuous_const.prodMk ((a07 V2).continuous.comp
          ((aao.comp continuous_fst).prodMk continuous_snd))⟩
    refine ⟨A, ?_, ?_, ?_⟩
    · intro u
      have hzero : a07 V2 (radius 0, u) =
          ⟨u, sphere_subset_closedBall u.property⟩ := by
        apply Subtype.ext
        change (1 - (0 : ℝ) / 4) • (u : V2) = (u : V2)
        simp
      change (H (1, a07 V2 (radius 0, u)) : X) = _
      rw [hzero]
      exact hHr 1 u
    · intro u
      change H (1, a07 V2 (radius 1, u)) =
        H (1, gWu ⟨u, sphere_subset_closedBall u.property⟩)
      congr 2
      apply Subtype.ext
      change (1 - (1 : ℝ) / 4) • (u : V2) = (3 / 4 : ℝ) • (u : V2)
      norm_num
    · intro t u ht
      apply cQ2 (a07 V2 (radius t, u))
      · rw [iWj]
        change (1 / 2 : ℝ) < 1 - (t : ℝ) / 4
        linarith [t.property.2]
      · rw [iWj]
        change 1 - (t : ℝ) / 4 < 1
        linarith
end PoincareMT.aY
end
section
open Set Metric unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abuW
    {X : Type*} [Qb X] {Y U F : Set X}
    (hUY : U ⊆ Y) (G : (F × Ioo (-1 : ℝ) 1) ≃ₜ U)
    (cth : ∀ y : F, (G (y, ⟨0, by norm_num⟩) : X) = y)
    (aoQ : ∀ z, (G z : X) ∈ F ↔ (z.2 : ℝ) = 0)
    {g : V2 → X} (hg : Qf g D) (hgY : MapsTo g D Y)
    {B : Set V2} (a : D ≃ₜ B) (c : C(Q × I, V2)) (hc : Function.Injective c)
    (b7N : ∀ u : Q, c (u, 0) = (a ⟨u, sphere_subset_closedBall u.property⟩ : V2))
    (cJf : ∀ (u : Q) (t : I), 0 < (t : ℝ) → c (u, t) ∉ B)
    (hE : IsClosed (B ∪ range c)) (hED : B ∪ range c ⊆ interior D)
    (cW : frontier (B ∪ range c) ⊆ range (fun u : Q => c (u, 1)))
    (hcU : ∀ z : Q × I, g (c z) ∈ U)
    {S : Set (Set V2)} (hS : S.Finite) (hdisj : S.PairwiseDisjoint id)
    {s : Set V2} (hs : s ∈ S) (hsB : s ⊆ B)
    (hinter : (B ∪ range c) ∩ (⋃ t ∈ S, t) = s)
    (hcover : D ∩ g ⁻¹' F = ⋃ t ∈ S, t)
    (gamma : C(Q, F))
    (kN : ∀ u : Q, (gamma u : X) = g (a ⟨u, sphere_subset_closedBall u.property⟩))
    (aag : gamma.Nullhomotopic) :
    ∃ g' : V2 → X, Qf g' D ∧ MapsTo g' D Y ∧
      EqOn g' g (B ∪ range c)ᶜ ∧ EqOn g' g (frontier D) ∧
      (∀ x ∈ B ∪ range c, g' x ∉ F) ∧
      D ∩ g' ⁻¹' F = ⋃ t ∈ S \ {s}, t ∧
      (S \ {s}).Finite ∧ (S \ {s}).PairwiseDisjoint id ∧
      (S \ {s}).ncard = S.ncard - 1 ∧ (S \ {s}).ncard < S.ncard := by
  have hcD : MapsTo c univ D := fun z _ =>
    interior_subset (hED (Or.inr (mem_range_self z)))
  have hgc : Qh (fun z : Q × I => g (c z)) :=
    hg.comp_continuous c.continuous (fun z => hcD (mem_univ z))
  let A : C(I × Q, U) :=
    ⟨fun z => ⟨g (c (z.2, z.1)), hcU (z.2, z.1)⟩,
      (hgc.comp continuous_swap).subtype_mk _⟩
  have hA0 (u : Q) : A (0, u) = G (gamma u, ⟨0, by norm_num⟩) := by
    apply Subtype.ext
    change g (c (u, 0)) = (G (gamma u, ⟨0, by norm_num⟩) : X)
    rw [b7N, cth, kN]
  have hA1 (u : Q) : (A (1, u) : X) ∉ F := by
    intro hu
    have hcE : c (u, 1) ∈ B ∪ range c := Or.inr (mem_range_self (u, 1))
    have hcs : c (u, 1) ∈ s := hinter.subset
      ⟨hcE, hcover.subset ⟨interior_subset (hED hcE), hu⟩⟩
    exact cJf u 1 (by norm_num) (hsB hcs)
  obtain ⟨f, e3Q, abuX⟩ :=
    j3.abuY G aoQ gamma A hA0 hA1 aag
  obtain ⟨rdY, _, _, abuZ, abu0⟩ :=
    abu1 a c hc b7N cJf f
      (F := (Subtype.val : U → X) ⁻¹' F) abuX
  let fill : C(↥(B ∪ range c), Y) := (ContinuousMap.inclusion hUY).comp rdY
  have abu2 (x : ↥(B ∪ range c)) (hx : (x : V2) ∈ frontier (B ∪ range c)) :
      (fill x : X) = g x := by
    obtain ⟨u, hu⟩ := cW hx
    have hx' : x = (⟨c (u, 1), Or.inr (mem_range_self (u, 1))⟩ : ↥(B ∪ range c)) :=
      Subtype.ext hu.symm
    rw [hx']
    change (rdY ⟨c (u, 1), Or.inr (mem_range_self (u, 1))⟩ : X) = g (c (u, 1))
    exact congrArg (Subtype.val : U → X) ((abuZ u).trans (e3Q u))
  have rdZ (x : ↥(B ∪ range c)) : (fill x : X) ∉ F := abu0 x
  obtain ⟨g', hg', e3R, aAc, hout, fq, aHl, hfinite, hpair,
    hcount, aRe⟩ := abu3 hE hED hg hgY
      fill abu2 rdZ hS hdisj hs hinter hcover
  refine ⟨g', hg', e3R, hout, fq, ?_, aHl, hfinite, hpair,
    hcount, aRe⟩
  intro x hx
  rw [aAc ⟨x, hx⟩]
  exact rdZ ⟨x, hx⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.dHK
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) : Qd S ∧ IsConnected S := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let : ConnectedSpace (sphere (0 : V3) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) 0 zero_le_one)
  let : CompactSpace S := s.parametrization.compactSpace
  let : ConnectedSpace S := s.parametrization.connectedSpace_iff.mp inferInstance
  exact ⟨isCompact_iff_compactSpace.mpr inferInstance,
    isConnected_iff_connectedSpace.mpr inferInstance⟩
theorem abxb
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R K : Set X}
    (hR : j3 e R) (beF : IsConnected R)
    (j6 : bKn R)
    (hK : j3 e K) (hKc : Qd K) (a89 : IsConnected K) (hKR : K ⊆ R)
    (S : κ → Set X) (hS : ∀ i, Nonempty (oG e (S i)))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aVG : ∀ i, S i ⊆ interior R)
    (cW : frontier K = frontier R ∪ ⋃ i, S i)
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (⋃ i, S i))
    (aHb : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' K)) :
    ∃ (L : Set X) (J : Finset κ), J.Nonempty ∧
      Qd L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ R ∧ j3 e L ∧
      frontier L = frontier R ∪ (⋃ i ∈ J, S i) ∧
      frontier ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' (⋃ i ∈ J, S i) ∧
      IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ) ∧
      ∀ P : Set X, (Subtype.val : R → X) ⁻¹' P ⊆
          interior ((Subtype.val : R → X) ⁻¹' K) →
        (Subtype.val : R → X) ⁻¹' P ⊆
          interior ((Subtype.val : R → X) ⁻¹' L) := by
  have hSc (i : κ) : Qd (S i) := by
    obtain ⟨s⟩ := hS i
    exact s.dHK.1
  have b6w (i : κ) : IsConnected (S i) := by
    obtain ⟨s⟩ := hS i
    exact s.dHK.2
  exact abxD hR beF j6 hK hKc a89 hKR
    S hSc b6w hdisjoint aVG cW hrel aHb
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qe ℝ U]
  [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.abfa
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {n : ℕ} (face : Fin n → Finset V) (q7 : ∀ i, face i ∈ K.faces)
    (P : ℕ → SimplicialComplex ℝ V) (hPK : ∀ k ≤ n, P k ≤ K)
    (hPn : (P n).space = K.space)
    (hsucc : ∀ i : Fin n,
      (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (face i : Set V))
    (Q : Fin n → Qa t.Carrier E)
    (B : Fin n → Qa s.Carrier E)
    (J : Fin n → SimplicialComplex ℝ E)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz E)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (hJ : ∀ i, (J i).faces.Finite) (hJQ : ∀ i, (J i).space ⊆ (Q i).target)
    (N : K.faces → Set t.Carrier)
    (aeG : ∀ i, N ⟨face i, q7 i⟩ ⊆
      (Q i).source ∩ (Q i) ⁻¹' (J i).space)
    (iPW : ∀ a, InjOn (step.projection ∘ step.inclusion) (N a))
    {R : Set M} {boundary : Set V} (states : ℕ → dZd t K N R boundary)
    (motions : ∀ i : Fin n,
      c5y step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) N R)
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hzero : InjOn ((step.projection ∘ step.inclusion) ∘ (states 0).map) (P 0).space)
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((states n).map x)) =
      step.projection (step.inclusion ((states n).map y))) :
    ∃ (i : Fin n) (x' y' : V) (old : (P i.val).faces) (a b : Finset E),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ convexHull ℝ (face i : Set V) ∧ x' ∉ (P i.val).space ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      a ∈ (motions i).aJV.faces ∧ a ∉ (motions i).aH3.faces ∧
      b ∈ ((motions i).targets old).faces ∧
      Q i ((states n).map x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((motions i).coordinates.map 1 '' (a : Set E))) ∧
      B i (step.projection (step.inclusion ((states n).map y'))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      a.card ≤ (face i).card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ ∧
      Module.finrank ℝ ((affineSpan ℝ ((motions i).coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ E =
        (a.card - 1) + (b.card - 1) := by
  let g := (step.projection ∘ step.inclusion) ∘ (states n).map
  have z5 : InjOn g (P 0).space := by
    intro u hu v hv huv
    apply hzero hu hv
    change step.projection (step.inclusion ((states 0).map u)) =
      step.projection (step.inclusion ((states 0).map v))
    rw [← aBd 0 n (Nat.zero_le _) le_rfl hu,
      ← aBd 0 n (Nat.zero_le _) le_rfl hv]
    exact huv
  have hcell (i : Fin n) : InjOn g (convexHull ℝ (face i : Set V)) := by
    intro u hu v hv huv
    have heq : (states n).map u = (states n).map v :=
      iPW ⟨face i, q7 i⟩ ((states n).retained _ hu) ((states n).retained _ hv) huv
    exact congrArg Subtype.val ((states n).embedding.injective
      (a₁ := ⟨u, K.convexHull_subset_space (q7 i) hu⟩)
      (a₂ := ⟨v, K.convexHull_subset_space (q7 i) hv⟩) heq)
  obtain ⟨i, x', y', hswap, aGG, ajL, aZ5, hpair⟩ :=
    abe9 (fun k ↦ (P k).space)
      (fun i ↦ convexHull ℝ (face i : Set V)) hsucc g z5 hcell
      (hPn.symm.subset hx) (hPn.symm.subset hy) hne hxy
  obtain ⟨f8p, e2j, bzl⟩ := (P i.val).aYl
    (hK.subset (hPK i.val i.isLt.le)) aZ5
  let old : (P i.val).faces := ⟨f8p, e2j⟩
  have hinj : InjOn (states i.val).map K.space := by
    intro z hz w hw hzw
    exact congrArg Subtype.val ((states i.val).embedding.injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw)
  have hold := aBd i.val n i.isLt.le le_rfl
  have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
      (P (i.val + 1)).space := by
    intro z hz
    exact (aBd (i.val + 1) n (by omega) le_rfl hz).trans
      (congrFun (bW0 i) z)
  have q7m := aeG i ((states i.val).retained ⟨face i, q7 i⟩ aGG)
  obtain ⟨a, b, ha, ha0, hb, hxa, hyb, cLP, cpK, hspan, hrank⟩ :=
    (motions i).iTV hK (hPK i.val i.isLt.le)
      (q7 i) (hsucc i) (states i.val).bnz hinj (hQ i) (hval i) (hmaps i)
      (hJ i) (hJQ i) hold hnext aGG ajL q7m.1 q7m.2 old
      (intrinsicInterior_subset bzl) hpair
  exact ⟨i, x', y', old, a, b, hswap, aGG, ajL, bzl,
    ha, ha0, hb, hxa, hyb, cLP, cpK, hspan, hrank⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem duB :
    ∃ J : SimplicialComplex ℝ P2, J.faces.Finite ∧ J.space = Ann := by
  obtain ⟨_, H, _, hH, _, _, _⟩ :=
    afx.gVf (S := afx.source) rfl
  obtain ⟨_, hF, _⟩ := hH
  obtain ⟨K, hK, hKS, _⟩ := hF
  exact ⟨K, hK, hKS⟩
theorem dJr : Qd Ann := by
  obtain ⟨J, hJ, hJS⟩ := duB
  exact hJS ▸ J.adC hJ
theorem bzm (x : P2) :
    x ∈ frontier Ann ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  have hclosed := dJr.isClosed
  constructor
  · intro hx
    have hmem := hclosed.frontier_subset hx
    have habs := (dhg (by norm_num) (by norm_num) hmem).mp hx
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hh | hh
    · exact Or.inr hh
    · exact Or.inl hh
  · intro hx
    have hmem : x ∈ Ann := arO.mpr (by rcases hx with h | h <;> rw [h] <;> norm_num)
    apply (dhg (by norm_num) (by norm_num) hmem).mpr
    rcases hx with h | h <;> rw [h] <;> norm_num
theorem iUo (b : Bool) (z : Circle) :
    (ab3 b z : P2) ∈ frontier Ann := by
  rw [bzm, bcZ]
  cases b <;> simp
theorem q7x
    {X : Type*} [Qb X] {f : P2 → X} {R : Set X}
    (cW : ∀ x ∈ Ann, f x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (hint : MapsTo f (aac f Ann) (interior R)) :
    Disjoint (aac f Ann) (frontier Ann) := by
  apply disjoint_left.mpr
  intro x hx hb
  exact disjoint_left.mp disjoint_interior_frontier (hint hx)
    ((cW x hx.1).mpr ((bzm x).mp hb))
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem q5h
    {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
    {f : E → X} {g : Y → X} {S U A : Set E} {T V : Set Y}
    (hUS : U ⊆ S) (hVT : V ⊆ T)
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (H : U ≃ₜ V) (aas : ∀ x : U, g (H x) = f x)
    (hA : IsOpen ((Subtype.val : S → E) ⁻¹' A))
    (he : IsEmbedding (fun x : A ↦ f x)) :
    let B := (fun x : U ↦ (H x : Y)) '' (Subtype.val ⁻¹' A)
    B ⊆ T ∧ IsOpen ((Subtype.val : T → Y) ⁻¹' B) ∧
      IsEmbedding (fun x : B ↦ g x) ∧ g '' B = f '' (U ∩ A) := by
  let h : U → Y := fun x ↦ H x
  let W : Set U := Subtype.val ⁻¹' A
  have hW : IsOpen W := hA.preimage
    (continuous_subtype_val.subtype_mk (fun x ↦ hUS x.property))
  have hh : IsEmbedding h := IsEmbedding.subtypeVal.comp H.isEmbedding
  let F := hh.homeomorphImage W
  have hF (x : W) : (F x : Y) = h x.val := rfl
  have hinc : IsEmbedding (fun x : W ↦ (⟨x.val, x.property⟩ : A)) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
  have he' : IsEmbedding (fun x : W ↦ f x.val) := he.comp hinc
  have hnew : IsEmbedding (fun x : h '' W ↦ g x) := by
    have hem := he'.comp F.symm.isEmbedding
    have heq : (fun x : h '' W ↦ f (F.symm x).val) = (fun x : h '' W ↦ g x) := by
      funext x
      have hk := aas (F.symm x).val
      change g (h (F.symm x).val) = _ at hk
      rw [← hF, F.apply_symm_apply] at hk
      exact hk.symm
    exact heq ▸ hem
  refine ⟨?_, ?_, hnew, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hVT (H x).property
  · let q : U → T := fun x ↦ ⟨H x, hVT (H x).property⟩
    have hq : IsOpenMap q :=
      (IsOpenEmbedding.inclusion hVT hV).isOpenMap.comp H.isOpenMap
    have heq : (Subtype.val : T → Y) ⁻¹' (h '' W) = q '' W := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    change IsOpen ((Subtype.val : T → Y) ⁻¹' (h '' W))
    rw [heq]
    exact hq _ hW
  · ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨x.property, hx⟩, (aas x).symm⟩
    · rintro ⟨x, ⟨hxU, hxA⟩, rfl⟩
      exact ⟨H ⟨x, hxU⟩, ⟨⟨x, hxU⟩, hxA, rfl⟩, aas ⟨x, hxU⟩⟩
theorem q5j
    {E : Type*} [Qb E] {S U : Set E} (hS : Qd S)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U)) : Qd (S \ U) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have heq : (Subtype.val : S → E) '' ((Subtype.val : S → E) ⁻¹' U)ᶜ = S \ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact hU.isClosed_compl.isCompact.image continuous_subtype_val
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
variable {E X : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] {f : E → X} {S : Set E}
local notation "I01" => Icc (0 : ℝ) 1
theorem asJ.mUm
    (M : asJ f S)
    (i : M.Index) (hself : M.mate i = i) :
    ∃ (a b : E) (U V : Set E) (alpha : I01 ≃ₜ U) (beta : I01 ≃ₜ V),
      a ≠ b ∧ c8 ℝ U {a, b} ∧ c8 ℝ V {a, b} ∧
      U ∪ V = M.pieces i ∧ U ∩ V = {a, b} ∧
      alpha.f8 ∧ beta.f8 ∧
      (alpha 0 : E) = a ∧ (alpha 1 : E) = b ∧
      (beta 0 : E) = b ∧ (beta 1 : E) = a ∧
      (∀ u : I01, ∃ hx : (alpha u : E) ∈ M.graph.space,
        (beta u : E) = (M.ae4 ⟨alpha u, hx⟩ : E)) ∧
      (∀ u : I01, f (alpha u) = f (beta u)) ∧
      (∀ u v : I01, f (alpha u) = f (alpha v) ↔
        u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      f '' U = f '' M.pieces i ∧ f '' V = f '' M.pieces i := by
  classical
  let P := M.polygon i
  have hPi : Function.Injective P := (M.model i).1
  have hP : P.vH := (M.model i).2.1
  have hPs : P.boundary ℝ = M.pieces i := rfl
  obtain ⟨p, hp, anH⟩ := M.dI9
  have hsub : M.pieces i ⊆ M.graph.space := fun _ hx ↦
    M.space.symm.subset (M.aDw i hx)
  have cV7 (x : E) (hx : x ∈ M.graph.space) :
      p x = (M.ae4 ⟨x, hx⟩ : E) := (anH ⟨x, hx⟩).symm
  have hpM : MapsTo p (M.pieces i) (M.pieces i) := by
    intro x hx
    rw [cV7 x (hsub hx)]
    have hmem : (M.ae4 ⟨x, hsub hx⟩ : E) ∈ M.pieces (M.mate i) :=
      (M.bU3 i ⟨x, hsub hx⟩).mp hx
    exact hself ▸ hmem
  have hinv (x : E) (hx : x ∈ M.pieces i) : p (p x) = x := by
    calc
      p (p x) = p (M.ae4 ⟨x, hsub hx⟩) := congrArg p (cV7 x (hsub hx))
      _ = (M.ae4 (M.ae4 ⟨x, hsub hx⟩) : E) := (anH _).symm
      _ = x := congrArg Subtype.val (M.involutive ⟨x, hsub hx⟩)
  have hfree (x : E) (hx : x ∈ M.pieces i) : p x ≠ x := by
    rw [cV7 x (hsub hx)]
    exact M.free ⟨x, hsub hx⟩
  obtain ⟨a, ha⟩ := (M.cwY i).nonempty
  let b := p a
  have hb : b ∈ M.pieces i := hpM ha
  have hab : a ≠ b := (hfree a ha).symm
  obtain ⟨U, V, hU, hV, hUV, hinter⟩ := P.e1m hP hPi
    (hPs.symm ▸ ha) (hPs.symm ▸ hb) hab
  have hcover : U ∪ V = M.pieces i := hUV.trans hPs
  have hUG : U ⊆ M.graph.space := subset_union_left.trans (hcover.subset.trans hsub)
  have hVG : V ⊆ M.graph.space := subset_union_right.trans (hcover.subset.trans hsub)
  have hswap : p '' U = V ∧ p '' V = U := q51
    hU hV hab hinter (hp.continuousOn.mono (hcover.subset.trans hsub))
    (by simpa only [hcover] using hpM) (by simpa only [hcover] using hinv)
    (by simpa only [hcover] using hfree) rfl (hinv a ha)
  have hmem (x : M.graph.space) :
      (x : E) ∈ U ↔ (M.ae4 x : E) ∈ V := by
    rw [← cV7 x x.property]
    constructor
    · intro hx
      exact hswap.1.subset ⟨x, hx, rfl⟩
    · intro hx
      have hpx := hswap.2.subset (mem_image_of_mem p hx)
      have hxx : p (p x) = (x : E) := by
        calc
          p (p x) = p (M.ae4 x) := congrArg p (anH x).symm
          _ = (M.ae4 (M.ae4 x) : E) := (anH _).symm
          _ = x := congrArg Subtype.val (M.involutive x)
      exact hxx ▸ hpx
  let d := M.ae4.aqz hUG hVG hmem
  have htri := hU
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := htri
  have hd : d.f8 := M.dI9.aqz hUG hVG hmem K hK hKs
  obtain ⟨alpha, aal, ha0, ha1⟩ := hU.aDH hab
  change (alpha (0 : I01) : E) = a at ha0
  change (alpha (1 : I01) : E) = b at ha1
  let beta := alpha.trans d
  have aam : beta.f8 := aal.trans hd
  have ehZ (u : I01) : (beta u : E) = p (alpha u) :=
    (cV7 (alpha u) (hUG (alpha u).property)).symm
  have hb0 : (beta 0 : E) = b := by rw [ehZ, ha0]
  have hb1 : (beta 1 : E) = a := by rw [ehZ, ha1]; exact hinv a ha
  have caH (u : I01) : f (alpha u) = f (beta u) :=
    (M.value ⟨alpha u, hUG (alpha u).property⟩).symm
  have j6 : f (alpha (0 : I01)) = f (alpha (1 : I01)) := by
    rw [caH, hb0, ha1]
  have abD (u v : I01) : f (alpha u) = f (alpha v) ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    constructor
    · intro huv
      by_cases heq : (alpha u : E) = (alpha v : E)
      · exact Or.inl (alpha.injective (Subtype.ext heq))
      · have hvp := M.unique ⟨alpha u, hUG (alpha u).property⟩ (alpha v)
          (M.space.subset (hUG (alpha v).property)).1 heq huv
        have hvV : (alpha v : E) ∈ V := hvp ▸ (hmem ⟨alpha u,
          hUG (alpha u).property⟩).mp (alpha u).property
        rcases hinter.subset ⟨(alpha v).property, hvV⟩ with hv0 | hv1
        · have hv : v = 0 := alpha.injective (Subtype.ext (hv0.trans ha0.symm))
          have hu : u = 1 := by
            have h := congrArg p hvp
            rw [← cV7 (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv0] at h
            exact alpha.injective (Subtype.ext (h.symm.trans ha1.symm))
          exact Or.inr (Or.inr ⟨hu, hv⟩)
        · have hv : v = 1 := alpha.injective (Subtype.ext (hv1.trans ha1.symm))
          have hu : u = 0 := by
            have h := congrArg p hvp
            rw [← cV7 (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv1] at h
            have h' : a = (alpha u : E) := (hinv a ha).symm.trans h
            exact alpha.injective (Subtype.ext (h'.symm.trans ha0.symm))
          exact Or.inr (Or.inl ⟨hu, hv⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact j6
      · exact j6.symm
  have aar : f '' U = f '' V := by
    rw [← hswap.1, image_image]
    apply image_congr
    intro x hx
    rw [cV7 x (hUG hx)]
    exact (M.value ⟨x, hUG hx⟩).symm
  refine ⟨a, b, U, V, alpha, beta, hab, hU, hV, hcover, hinter, aal, aam,
    ha0, ha1, hb0, hb1, fun u => ⟨hUG (alpha u).property, rfl⟩, caH, abD, ?_, ?_⟩
  · rw [← hcover, image_union, ← aar, union_self]
  · rw [← hcover, image_union, aar, union_self]
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A2" => m9 8 1
def b7U {X : Type*} [Qb X] {T : Set X} {L d : ℝ}
    (c : m9 L d ≃ₜ T) (S : Set P2) : Set X :=
  (fun p : m9 L d ↦ (c p : X)) ''
    ((Subtype.val : m9 L d → P2) ⁻¹' S)
theorem kiE {X : Type*} [Qb X]
    {T : Set X} {L d : ℝ} (c : m9 L d ≃ₜ T) (S : Set P2) :
    b7U c S ⊆ T := by
  rintro z ⟨p, _, rfl⟩
  exact (c p).property
theorem kiF
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} {L d : ℝ} (c : m9 L d ≃ₜ T) (hc : c.f8)
    {A : Set P2} (hA : A ⊆ m9 L d) (a : A2 ≃ₜ A) (ha : a.f8) :
    ∃ b : A2 ≃ₜ b7U c A, b.f8 ∧ b.symm.f8 ∧
      (∀ p : A2, (b p : E) = c ⟨a p, hA (a p).property⟩) ∧
      ∀ u : ℝ, bNA b u = b7U c (bNA a u) := by
  obtain ⟨f, hf, hfv⟩ := hc
  obtain ⟨g, hg, hgv⟩ := ha
  have aQG : MapsTo g A2 (m9 L d) := by
    intro p hp
    rw [← hgv ⟨p, hp⟩]
    exact hA (a ⟨p, hp⟩).property
  have hfi : InjOn f (m9 L d) := by
    intro x hx y hy hxy
    have hh : c ⟨x, hx⟩ = c ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.injective hh)
  have hgi : InjOn g A2 := by
    intro x hx y hy hxy
    have hh : a ⟨x, hx⟩ = a ⟨y, hy⟩ :=
      Subtype.ext ((hgv ⟨x, hx⟩).trans (hxy.trans (hgv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (a.injective hh)
  have hk := hf.comp hg aQG
  obtain ⟨b₀, hb₀, cMs⟩ := hk.akI (hfi.comp hgi aQG)
  have himage : (f ∘ g) '' A2 = b7U c A := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨g p, aQG hp⟩, ?_, ?_⟩
      · change g p ∈ A
        rw [← hgv ⟨p, hp⟩]
        exact (a ⟨p, hp⟩).property
      · exact hfv ⟨g p, aQG hp⟩
    · rintro ⟨p, hp, rfl⟩
      let q := a.symm ⟨p, hp⟩
      refine ⟨q, q.property, ?_⟩
      change f (g q) = (c p : E)
      rw [← hgv q]
      have hh : (a q : P2) = p := congrArg Subtype.val (a.apply_symm_apply ⟨p, hp⟩)
      rw [hh]
      exact (hfv p).symm
  let b := b₀.trans (Homeomorph.setCongr himage)
  have hb : b.f8 := ⟨f ∘ g, hk, fun p ↦ cMs p⟩
  have hval (p : A2) : (b p : E) = c ⟨a p, hA (a p).property⟩ := by
    change (b₀ p : E) = _
    rw [cMs]
    change f (g p) = _
    rw [← hgv p]
    exact (hfv ⟨a p, hA (a p).property⟩).symm
  refine ⟨b, hb, hb.symm, hval, ?_⟩
  intro u
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨a p, hA (a p).property⟩, ⟨p, hp, rfl⟩, (hval p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hp
    refine ⟨q, hq, ?_⟩
    exact (hval q).trans
      (congrArg (fun w : m9 L d ↦ (c w : E)) (Subtype.ext hqp))
theorem aa3G
    {R B T : Set V3} {L d : ℝ} (hR : Qd R)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (c : m9 L d ≃ₜ T) (hc : c.f8) (hT : T ⊆ frontier R)
    {A₀ A₁ S₀ S₁ Q : Set P2}
    (hA₀ : A₀ ⊆ m9 L d) (hA₁ : A₁ ⊆ m9 L d)
    (a₀ : A2 ≃ₜ A₀) (a₁ : A2 ≃ₜ A₁)
    (ha₀ : a₀.f8) (ha₁ : a₁.f8)
    (ehv : bNA a₀ 1 = S₀)
    (ehw : bNA a₁ 1 = S₁)
    (ehx : bNA a₀ (-1) = Q)
    (ehy : bNA a₁ (-1) = Q)
    (hB : c8 P2 B (b7U c S₀)) (hBR : B ⊆ R) :
    ∃ bpq : Set V3, c8 P2 bpq (b7U c S₁) ∧
      bpq ⊆ R ∧ bpq ∩ frontier R = b7U c S₁ := by
  obtain ⟨b₀, hb₀, _, _, iSd⟩ := kiF c hc hA₀ a₀ ha₀
  obtain ⟨b₁, hb₁, _, _, iSe⟩ := kiF c hc hA₁ a₁ ha₁
  exact mSI hR he hB hBR b₀ b₁ hb₀ hb₁
    ((kiE c A₀).trans hT)
    ((kiE c A₁).trans hT)
    ((iSd 1).trans (congrArg (b7U c) ehv))
    ((iSe 1).trans (congrArg (b7U c) ehw))
    ((iSd (-1)).trans (congrArg (b7U c) ehx))
    ((iSe (-1)).trans (congrArg (b7U c) ehy))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem bnA.mYa
    {X ι : Type*} [Qb X] {e : ι → Qa X V3}
    {f g : V2 → X} {R : Set X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j) (old : anM e f R)
    (hK : Qd K)
    (hPL : ∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x)
    (oL : ∀ i, old.pieces i ⊆ K ∨ Disjoint (old.pieces i) K)
    (mD : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → g x = g y →
      Nonempty (aU6 e g R x y)) :
    Nonempty (anM e g R) := by
  let : Finite old.Index := old.finiteIndex
  let I := {i // old.pieces i ⊆ K ∧ old.pieces (old.mate i) ⊆ K}
  let V (i : I) := j '' ((Subtype.val : K → V2) ⁻¹' old.pieces i.val)
  let mate := rcA old.pieces K old.mate old.eDs
  obtain ⟨hcover, oq, hcompact, hdisj⟩ := facts.abqe hPL
    old.pieces old.mate old.ae4 old.cover old.compact old.connected old.disjoint old.models
    (fun x ↦ (old.cMq x).symm) (fun x ↦ Ne.symm (old.dg7 x))
    old.dub old.bU3 oL
  have hL := abpW facts.bur old.pieces old.mate
    old.ae4 old.cover old.models (fun x ↦ (old.cMq x).symm)
    (fun x ↦ Ne.symm (old.dg7 x)) old.dub old.bU3 oL
  obtain ⟨q, akv, _, hq2, abR, gV4, cMh, eQB⟩ := facts.abpY
    hK hPL hL old.ae4 old.dI9 old.gVD old.cMq
    old.dg7 old.gaW old.dub
  refine ⟨{
    Index := I
    finiteIndex := inferInstance
    pieces := V
    mate := mate
    eDs := abqf _ _ _ _
    cover := hcover
    compact := fun i ↦ (hcompact i).1
    connected := fun i ↦ (hcompact i).2
    disjoint := hdisj
    models := oq
    ae4 := q
    dI9 := akv
    gVD := hq2
    cMq := abR
    dg7 := gV4
    gaW := cMh
    dub := eQB
    bU3 := ?_
    crossings := mD }⟩
  intro i x hx
  exact facts.abqg old.pieces old.mate old.cover old.ae4
    old.cMq old.dg7 old.bU3 q eQB i.val i.property.2 x hx
theorem bG8.aa7y
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {f : V2 → X} {Z R : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : cEH f Z base G c τ (1 / 4)}
    (P : bG8 e D)
    (old : anM e f R)
    (hf : Qf f D2) (hτc : Qf τ iG)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (a b : old.Index) (ha : old.pieces a = c false '' arm 0)
    (hb : old.pieces b = c true '' arm 0) :
    Nonempty (anM e P.gU R) ∧
      Nonempty (anM e P.gV R) := by
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  obtain ⟨hPLU, hPLV⟩ := P.abp7
  obtain ⟨iRD, iRE, _⟩ := D.q16 hci hcS hcQ hdisj hτ kL h0 h1
    old.pieces a b old.cover old.connected old.disjoint ha hb
  obtain ⟨lTX, abqj⟩ := P.abpQ hf hτc apZ hci hcS hdisj hτ kL
    h0 h1 hfZ old.ae4 old.dub old.crossings
  exact ⟨c5i.mYa old (D.ehF.isCompact.union D.ehG.isCompact)
      hPLU iRD (fun x hx y hy hne hxy ↦ ⟨(lTX x hx y hy hne hxy).choose⟩),
    cVW.mYa old
      ((D.ehF.isCompact.union D.eC0.isCompact).union D.ehG.isCompact)
      hPLV iRE (fun x hx y hy hne hxy ↦ ⟨(abqj x hx y hy hne hxy).choose⟩)⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
theorem anM.ehY
    (M : anM e f R) (i : M.Index) (hi : M.mate i ≠ i) :
    InjOn f (M.pieces i) := by
  intro x hx y hy hxy
  by_contra hne
  have hxG := M.aDw i hx
  have bYS := M.dub ⟨x, hxG⟩ y
    (M.aDw i hy).1 hxy hne
  exact disjoint_left.mp (M.disjoint hi)
    (M.bU3 i ⟨x, hxG⟩ hx) (bYS ▸ hy)
theorem anM.cES
    (M : anM e f R) (i : M.Index) (x : V2) (hx : x ∈ D2) :
    f x ∈ f '' M.pieces i ↔ x ∈ M.pieces i ∪ M.pieces (M.mate i) := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ hy)
    · have h := M.dub ⟨y, M.aDw i hy⟩ x hx hfy hyx
      exact Or.inr (h.symm ▸ M.bU3 i ⟨y, M.aDw i hy⟩ hy)
  · rintro (hi | hm)
    · exact ⟨x, hi, rfl⟩
    · let z : aac f D2 := ⟨x, M.aDw (M.mate i) hm⟩
      have hz := M.bU3 (M.mate i) z hm
      rw [M.eDs i] at hz
      exact ⟨M.ae4 z, hz, M.cMq z⟩
theorem anM.gVr
    (M : anM e f R) (i : M.Index) :
    f '' M.pieces (M.mate i) = f '' M.pieces i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (M.cES i x (M.aDw (M.mate i) hx).1).mpr
      (Or.inr hx)
  · rintro ⟨x, hx, rfl⟩
    apply (M.cES (M.mate i) x (M.aDw i hx).1).mpr
    right
    simpa only [M.eDs i] using hx
theorem anM.mZB
    [T2Space X] (M : anM e f R)
    (hf : e5 e f D2) (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces i ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces (M.mate i) ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      M.pieces i ⊆ P.space ∧ M.pieces (M.mate i) ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      e5 e f P.space ∧ e5 e f Q.space ∧
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧
      (∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space) ∧
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.finiteIndex
  have him : M.mate (M.mate i) ≠ M.mate i := by
    rw [M.eDs i]
    exact hi.symm
  obtain ⟨P, Q, U, V, O₀, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hPi, hQi, bpB, akn, hO₀, mZC, kL⟩ :=
    M.mZD hf (M.compact i) (M.compact (M.mate i))
      (M.aDw i) (M.aDw (M.mate i))
      (M.disjoint hi.symm) (M.ehY i hi)
      (M.ehY (M.mate i) him) (M.cES i)
  have hiP : M.pieces i ⊆ P.space := by
    intro x hx
    exact hUP ⟨⟨x, (M.aDw i hx).1⟩, hiU hx, rfl⟩
  have hmQ : M.pieces (M.mate i) ⊆ Q.space := by
    intro x hx
    exact hVQ ⟨⟨x, (M.aDw (M.mate i) hx).1⟩, hmV hx, rfl⟩
  let C : Set V2 := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : Qd C := isCompact_iUnion (fun j ↦ M.compact j.val)
  have hCD : C ⊆ D2 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.aDw j.val hj).1
  have mZE : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := O₀ \ (f '' C)
  have hTO : f '' M.pieces i ⊆ O := by
    intro y hy
    refine ⟨mZC hy, ?_⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxT : f x ∈ f '' M.pieces i := hxy.symm ▸ hy
    rcases (M.cES i x (M.aDw j.val hj).1).mp hxT with ha | hb
    · exact disjoint_left.mp (M.disjoint j.property.1) hj ha
    · exact disjoint_left.mp (M.disjoint j.property.2) hj hb
  refine ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV, hiU, hmV, hUP, hVQ,
    hiP, hmQ, hPi, hQi, bpB, akn, hO₀.sdiff mZE, hTO,
    fun x hx hfx ↦ kL x hx hfx.1, ?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨hyO, ⟨x, hxP, hxy⟩, z, hzQ, hzy⟩
    have hxz : x ≠ z := by
      rintro rfl
      exact disjoint_left.mp hPQ hxP hzQ
    have hxG : x ∈ aac f D2 := ⟨hPD hxP, z, hQD hzQ, hxy.trans hzy.symm, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.cover.symm ▸ hxG)
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxy⟩
    by_cases hjm : j = M.mate i
    · rw [← M.gVr i]
      exact ⟨x, hjm ▸ hj, hxy⟩
    · exact (hyO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxy⟩).elim
  · intro y hy
    refine ⟨hTO hy, image_mono hiP hy, ?_⟩
    exact image_mono hmQ (M.gVr i ▸ hy)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem khl
    {X Y ι : Type*} [Qb X] [Qb Y]
    (charts : ι → Qa Y V3) (p : X → Y) (w : a3z p)
    (A : Set X) (Q : Qa Y V3) (c : V3 ≃L[ℝ] C3)
    (J K : Set V3) (region W : Set Y)
    (hQw : Q.source ⊆ w.target)
    (akn : ∀ k, (charts k).symm.trans Q ∈ jz V3)
    (hJ : J ⊆ Q.target)
    (hK : (w.right.trans Q) '' (A ∩ (w.right.trans Q).source) ∩ J = K)
    {z : V3} (hzJ : z ∈ interior J)
    (T : Qa V3 C3) (hzT : z ∈ T.source) (hTz : T z = 0)
    (hTs : T.source ⊆ interior J ∩ (Q.target ∩ Q.symm ⁻¹' W))
    (aw1 : k7 T T.source)
    (wD : ∀ y ∈ Q.source, Q y ∈ T.source → y ∈ region)
    (hleft : ∀ y ∈ Q.source, Q y ∈ T.source →
      (y ∈ p '' (A ∩ w.left.source) ↔ (T (Q y)).1.1 = 0))
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).2 = 0) :
    ∃ B : Qa Y V3,
      Q.symm z ∈ B.source ∧ B (Q.symm z) = 0 ∧
      B.source ⊆ W ∩ (Q.source ∩ region) ∧
      (∀ k, (charts k).symm.trans B ∈ jz V3) ∧
      p ⁻¹' B.source = (w.left.source ∩ p ⁻¹' B.source) ∪
        (w.right.source ∩ p ⁻¹' B.source) ∧
      (∀ y ∈ B.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (B y)).1.1 = 0) ∧
      ∀ y ∈ B.source, y ∈ p '' (A ∩ w.right.source) ↔ (c (B y)).2 = 0 := by
  let B := Q.trans (T.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzB : Q.symm z ∈ B.source := by
    refine ⟨Q.map_target (hJ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ T.source
    rwa [Q.right_inv (hJ (interior_subset hzJ))]
  have hvalue (y : Y) : c (B y) = T (Q y) := c.apply_symm_apply _
  have hsource (y : Y) (hy : y ∈ B.source) : y ∈ W ∩ (Q.source ∩ region) := by
    have hW : Q.symm (Q y) ∈ W := (hTs hy.2.1).2.2
    rw [Q.left_inv hy.1] at hW
    exact ⟨hW, hy.1, wD y hy.1 hy.2.1⟩
  refine ⟨B, hzB, ?_, hsource, ?_, ?_, ?_, ?_⟩
  · change c.symm (T (Q (Q.symm z))) = 0
    rw [Q.right_inv (hJ (interior_subset hzJ)), hTz, map_zero]
  · intro k
    apply (amL _).mpr
    have hf := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp aw1
    exact (hf.comp (akn k).1).mono ((charts k).symm.trans B).open_source
      (fun x hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, mem_univ _⟩)
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun h ↦ h.elim And.right And.right
  · intro y hy
    rw [hvalue]
    exact hleft y hy.1 hy.2.1
  · intro y hy
    have hyJ : Q y ∈ J := interior_subset (hTs hy.2.1).1
    have hright : y ∈ p '' (A ∩ w.right.source) ↔ Q y ∈ K := by
      rw [← hK]
      constructor
      · rintro ⟨x, ⟨hxA, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxA, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x, hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x, hxy]
      · rintro ⟨⟨x, ⟨hxA, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxA, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.arF x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rwa [congrFun w.arF x] at hxy
    rw [hright, hvalue]
    exact hTK (Q y) hy.2.1
theorem fuT
    (K : Set V3) (ell : V3 → ℝ) (T : Qa V3 C3)
    (aw1 : k7 T T.source)
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).1.1 = 0)
    (ju : ∀ x ∈ T.source, (T x).2 = ell x) :
    ∃ B : Qa V3 C3,
      B.source = T.source ∧ (∀ x, T x = 0 → B x = 0) ∧
      k7 B B.source ∧
      (∀ x ∈ B.source, ell x = 0 ↔ (B x).1.1 = 0) ∧
      ∀ x ∈ B.source, x ∈ K ↔ (B x).2 = 0 := by
  let swap : C3 ≃L[ℝ] C3 :=
    { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B := T.trans swap.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext x; simp [B]
  refine ⟨B, hBs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change swap (T x) = 0
    rw [hx, map_zero]
  · exact (adV
      swap.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp aw1
  · intro x hx
    change ell x = 0 ↔ (T x).2 = 0
    rw [ju x (hBs.subset hx)]
  · intro x hx
    exact hTK x (hBs.subset hx)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
theorem mOp
    (L : Submodule ℤ V2) [DiscreteTopology L] {α : Type*}
    {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
    (T : dID L e)
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (h : Qa (V1 × V2) V3)
    (hsource : D1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N : Set (V1 × V2)} (fq : frontier (D1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 1) (Fin 2) L e h) :
    Nonempty (dgT (Fin 1) (Fin 2) L e T.surface) := by
  obtain ⟨s⟩ := T.kg5 he h hsource N fq hPL retained
  obtain ⟨U, hU, hbounded, cW, iQy⟩ :=
    mOq L T retained he hsource s
  have himage := aa0A L T
  have hs : oG e
      ((awr (Fin 1) (Fin 2) L '' f8a L T) ∪
        aCn (Fin 1) (Fin 2) L (3 / 2)) := himage.symm ▸ s
  have wD := q0h L e retained hU hbounded
    (aa0B L T).isClosed
    (aa0C L T) (aa0D L T retained)
    (aa0E L T retained)
    (cW.trans (mOr L T retained))
    (iQy.trans cW.symm) hs
  rwa [himage] at wD
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abgJ
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : V2 → t.Carrier} (hj : e5 t.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (t.projection ⁻¹' R))
    (kZ : ∀ x : D, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V2) ∈ Qrim)
    (hjF : ∀ x : Qrim, t.projection (j x) ∈ wS) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V2),
      IsOpen W ∧ wS = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Qrim ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V2,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → Qa t.Carrier V3)
            (B : Fin n → Qa s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V2)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ Qrim) ∧
              (boundary i = false → Qrim ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ jz V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ jz V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → e2h t K U R wS,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : bBs step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R wS (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                (convexHull ℝ (a.val : Set V2)) := by
  obtain ⟨K₀, A₀, hK₀, aw5, hA₀, e3m, duw, _, _⟩ :=
    SimplicialComplex.abgK (fun _ : Unit => (univ : Set D))
      (fun _ => isOpen_univ) (fun _ => ⟨(), mem_univ _⟩)
  have history :=
    step.q76 K₀ A₀ hK₀ hA₀
      (SimplicialComplex.zV e3m) he hF hopen
      (by rw [aw5]; exact hj) (by rw [aw5]; exact hji)
      (by rw [aw5]; exact hjR) (by rw [aw5, duw]; exact kZ)
      (by rw [duw]; exact hjF)
  rw [aw5, duw] at history
  exact history
end Geometry.aaU
end
section
open Set Geometry
namespace bjR
theorem abI7 :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let q := AddCircle.bRf (4 * (16 : ℝ)) 0
    ∃ f : (Circle × Circle) × Circle → ayp.Ambient,
      IsLocalHomeomorphOn f {q}ᶜ ∧
      (∀ r s t : ℝ, |r| ≤ 1 / 64 → |s| ≤ 1 / 64 → |t| ≤ 1 / 64 →
        f (((r : Circle), (s : Circle)), (t : Circle)) = ((r, s), t)) ∧
      ∀ a b c : ℝ,
        let T := ((AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) b)).prod
            (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) c)
        k7 (f ∘ T) (T.source ∩ T ⁻¹' {q}ᶜ) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let p : ℝ := 4 * 16
  let Q := AddCircle.bBB p
  let A := aAJ (aAJ Q Q) Q
  let B := aAJ (aAJ (aNo ℝ) Q) Q
  obtain ⟨g, hg, abw, aUM, h1S⟩ := acNP
  obtain ⟨H, hHS, _, bk8, acO4⟩ := kt4.jjC
  have apQ : aCq B (aNo ayp.Ambient) H H.source := by
    apply rIK B H H.source H.open_source H.continuousOn_toFun
    intro i
    exact acO4 i.1.2 i.2
  have ax9 : MapsTo g (d0Y (1 / 16)) H.source := by
    intro z hz
    rw [hHS]
    exact lt_of_le_of_lt (aUM z hz) (by norm_num)
  have sW := (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn H).comp hg ax9
  have m9T := apQ.comp_mapsTo abw
    (cjE (aAJ (aNo ℝ) Q) Q
      (cjE (aNo ℝ) Q (dKz ℝ) (AddCircle.fzd p))
      (AddCircle.fzd p)) ax9
  have aQl : d0Y (1 / 16) = eko.cqe p (1 / 16) := by
    ext z
    simp only [d0Y, cFq, arc, eko.cqe, mem_union,
      mem_prod, mem_univ, and_true, true_and, or_assoc]
    rfl
  have dyr : IsLocalHomeomorphOn (H ∘ g) (eko.cqe p (1 / 16)) :=
    aQl ▸ sW
  have acO5 : ∀ a b c : ℝ,
      let T := ((AddCircle.openPartialHomeomorphCoe p a).prod
        (AddCircle.openPartialHomeomorphCoe p b)).prod (AddCircle.openPartialHomeomorphCoe p c)
      k7 ((H ∘ g) ∘ T)
        (T.source ∩ T ⁻¹' eko.cqe p (1 / 16)) := by
    intro a b c
    rw [← aQl]
    exact m9T.acO6 ((a, b), c)
  obtain ⟨f, hf, nT, asx⟩ := eko.acMD p
    (d := (1 / 16 : ℝ)) (by norm_num) (by norm_num [p]) (H ∘ g) dyr acO5
  refine ⟨f, hf, ?_, asx⟩
  intro r s t hr hs ht
  have jzc : r ∈ Ioo (-((1 / 16) / 2)) ((1 / 16) / 2) := by
    constructor <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
  have hmem : (((r : Circle), (s : Circle)), (t : Circle)) ∈
      eko.cqe p ((1 / 16) / 2) :=
    Or.inl ⟨r, jzc, rfl⟩
  rw [nT hmem]
  change H (g (((r : Circle), (s : Circle)), (t : Circle))) = _
  rw [h1S r s t (by linarith)]
  exact bk8 r s t (by linarith) (by linarith) (by linarith)
end bjR
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
private theorem qNk
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {f : V3 → V3} (hf : EqOn f id K.space) :
    e5 (fun _ : Unit => OpenPartialHomeomorph.refl V3) f K.space := by
  refine ⟨continuousOn_id.congr hf, ?_⟩
  intro x
  refine ⟨(), K, univ, hK, Subset.rfl, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · intro z hz
    exact mem_univ _
  · apply ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK).congr
    intro z hz
    exact (hf hz).symm
open Classical in
theorem aapR
    {κ : Type*} [Finite κ]
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {R A : Set V3} {a b : V3} (hd : c8 ℝ A {a, b}) (hab : a ≠ b)
    (hAK : A ⊆ interior K.space) (hAR : A ⊆ R)
    (hAF : A ∩ frontier R = {a, b})
    (S : Fin 2 → Set V3) (M : κ → SimplicialComplex ℝ V3)
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : (M reg).space = K.space ∩ R)
    (hfr : (M fr).space = K.space ∩ frontier R)
    (afn : (M arc).space = A)
    (aer : ∀ i, (M (sheet i)).space = K.space ∩ S i)
    (abp : ∀ x ∈ A, ∃ B : OpenPartialHomeomorph V3 V3,
      x ∈ B.source ∧ B ∈ jz V3 ∧
      (∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0) ∧
      (∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0)) ∧
      (B.source ⊆ interior R ∨
        (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
        ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)) :
    ∃ (N : SimplicialComplex ℝ V3) (L : κ → SimplicialComplex ℝ V3)
      (hN : N.faces.Finite)
      (hL : ∀ j, L j ≤ N ∧ (L j).space = (M j).space ∧
        ∀ f ∈ N.faces, (∀ v ∈ f, v ∈ (L j).vertices) → f ∈ (L j).faces),
      N.aqi K ∧
      letI : Fintype N.faces := hN.fintype
      letI : ∀ i, Fintype (L i).faces := fun i => (hN.subset (hL i).1).fintype
      ∃ (aGs : I ≃ₜ (L arc).space)
        (iG : ↥(dO.oN ×ˢ I) ≃ₜ ((L reg).ai9 (L arc)).space),
        aGs.f8 ∧
        (aGs ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : V3) = a ∧
        (aGs ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : V3) = b ∧
        iG.f8 ∧
        (∀ t : I, (iG ⟨((0, 0), t), dO.axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : V3) = aGs t) ∧
        (∀ i (x : ↥(dO.oN ×ˢ I)),
          (x : P2 × ℝ).1 ∈ dO.alP i ↔ (iG x : V3) ∈ S i) ∧
        ∀ x : ↥(dO.oN ×ˢ I),
          (iG x : V3) ∈ frontier R ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1 := by
  classical
  let : DecidableEq V3 := Classical.decEq V3
  let e := fun _ : Unit => OpenPartialHomeomorph.refl V3
  have he (i j : Unit) : (e i).symm.trans (e j) ∈ jz V3 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using
      (jz V3).id_mem
  have hcover (x : V3) : ∃ i, x ∈ (e i).source := ⟨(), mem_univ x⟩
  have hid : e5 e id K.space := qNk K hK (fun _ _ => rfl)
  choose G hpG anu hGA hGS hGR using abp
  let charts : ↥(K.space ∩ id ⁻¹' A) → OpenPartialHomeomorph V3 V3 :=
    fun x => G x x.property.2
  have lV (x : ↥(K.space ∩ id ⁻¹' A)) (i : Unit) :
      (e i).symm.trans (charts x) ∈ jz V3 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using
      anu x x.property.2
  have hmark : (M arc).space = K.space ∩ id ⁻¹' A := by
    rw [afn]
    exact (inter_eq_right.mpr (fun x hx => interior_subset (hAK hx))).symm
  obtain ⟨N, L, hN, hNK, hL, ac6⟩ :=
    dO.f5W e he hcover K hK hid hd.isCompact.isClosed
      charts lV (fun x => hpG x x.property.2) M
      (fun i => hK.subset (hMK i)) (fun i => zV (hMK i)) arc hmark
  have hLs : (L arc).space = A := (hL arc).2.1.trans afn
  obtain ⟨aGs, bNg, hb0, hb1⟩ :=
    (show c8 ℝ (L arc).space {a, b} from hLs.symm ▸ hd).aDH hab
  have haN : a ∈ N.space := hb0 ▸ zV (hL arc).1 (aGs ⟨0, ⟨le_rfl, zero_le_one⟩⟩).property
  let g : V3 → N.space := fun x => if hx : x ∈ N.space then ⟨x, hx⟩ else ⟨a, haN⟩
  have hg (x : V3) (hx : x ∈ N.space) : (g x : V3) = x := by simp only [g, dif_pos hx]
  have abw : e5 e (fun x => (g x : V3)) N.space :=
    qNk N hN hg
  have hLg (i : κ) (x : V3) (hx : x ∈ N.space) :
      x ∈ (L i).space ↔ (g x : V3) ∈ (M i).space := by rw [hg x hx, (hL i).2.1]
  have a2v (x : V3) (hx : x ∈ N.space) : x ∈ (L reg).space ↔ (g x : V3) ∈ R := by
    rw [hLg reg x hx, hreg, mem_inter_iff, hg x hx]
    exact and_iff_right (hNK.aaN.subset hx)
  have hfr' (x : V3) (hx : x ∈ N.space) : x ∈ (L fr).space ↔ (g x : V3) ∈ frontier R := by
    rw [hLg fr x hx, hfr, mem_inter_iff, hg x hx]
    exact and_iff_right (hNK.aaN.subset hx)
  have k1B (x : V3) (hx : x ∈ N.space) : x ∈ (L arc).space ↔ (g x : V3) ∈ A := by
    rw [hLg arc x hx, afn]
  have c4u (i : Fin 2) (x : V3) (hx : x ∈ N.space) :
      x ∈ (L (sheet i)).space ↔ (g x : V3) ∈ S i := by
    rw [hLg (sheet i) x hx, aer, mem_inter_iff, hg x hx]
    exact and_iff_right (hNK.aaN.subset hx)
  choose q hmaps aWW using fun p : (L arc).vertices => ac6 p p.property
  let B : (L arc).vertices → OpenPartialHomeomorph V3 V3 := fun p => charts (q p)
  have hB (p : (L arc).vertices) :
      MapsTo (fun z => (g z : V3)) (N.jZ p).space (B p).source ∧
      (N.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0) := by
    have ab8 : (N.jZ p).space ⊆ N.space :=
      zV (fun _ hs => hs.1)
    refine ⟨?_, ?_, hGA (q p) (q p).property.2, hGS (q p) (q p).property.2⟩
    · intro x hx
      change (g x : V3) ∈ (B p).source
      rw [hg x (ab8 hx)]
      exact hmaps p hx
    · apply (aWW p).congr
      intro x hx
      exact congrArg (B p) (hg x (ab8 hx)).symm
  have wD (p : (L arc).vertices) := hGR (q p) (q p).property.2
  have kS : (L arc).space ∩ (L fr).space =
      {(aGs ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : V3), (aGs ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : V3)} := by
    rw [hb0, hb1, hLs, (hL fr).2.1, hfr, ← inter_assoc,
      inter_eq_left.mpr (fun x hx => interior_subset (hAK hx)), hAF]
  let : Fintype N.faces := hN.fintype
  let : ∀ i, Fintype (L i).faces := fun i => (hN.subset (hL i).1).fintype
  obtain ⟨iG, ajU, mJ, blK, rP⟩ := dO.mEd
    (show A ⊆ interior N.space by simpa only [hNK.aaN] using hAK) hAR
    (hAF ▸ (finite_singleton b).insert a) S N id continuous_id (Homeomorph.refl N.space)
    (fun _ => rfl) g (fun z => hg z z.property) abw L
    (fun i => (hL i).1) (fun i => (hL i).2.2) reg fr arc sheet
    a2v hfr' k1B c4u B hB wD aGs bNg kS
  have htN (x : ↥(dO.oN ×ˢ I)) : (iG x : V3) ∈ N.space :=
    zV (hL reg).1
      ((L reg).azA.aaN.subset
        (zV ((L reg).bJ4 (L arc)) (iG x).property))
  refine ⟨N, L, hN, hL, hNK, aGs, iG, bNg, hb0, hb1, ajU, mJ, ?_, ?_⟩
  · intro i x
    exact (blK i x).trans ((c4u i (iG x) (htN x)).trans (by rw [hg _ (htN x)]))
  · intro x
    rw [← hg (iG x) (htN x), ← hfr' (iG x) (htN x)]
    exact rP x
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem oG.gQ3
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (N : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : N.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X),
      Qh F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ N.space = F '' S ∧
      N.faces.Finite ∧ e5 e c (N.space ×ˢ J) ∧
      Topology.IsEmbedding (fun z : (N.space ×ˢ J : Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (N.space ×ˢ J) R ∧
      (∀ x : N.space, c ((x : t → ℝ × V3), 0) = HB x) ∧
      (∀ z : (N.space ×ˢ J : Set ((t → ℝ × V3) × ℝ)),
        c z ∈ S ↔ (z : (t → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        MapsTo c (N.space ×ˢ Icc (-δ) δ) (U ∩ interior R) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ → IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) := by
  classical
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    FP, FM, EP, EM, VP, VM, CP, CM, C, hC, _, _, _, _, hC0, hCb,
    _, _, _, _, _, z4⟩ := s.aaqg hR he hSR
  let : Fintype K.faces := hK.fintype
  let : Fintype N.faces := hN.fintype
  obtain ⟨hFc, aaqh, _, hTK, hNT, _, _, _, _, _, _, _, _, _, _, _, hNs,
    hHF, _, hg, abw, _⟩ := z4
  have hFi : InjOn F R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))))
  let E := t → ℝ × V3
  have hNK : N ≤ K := fun _ ha => hTK (hNT ha)
  have f5X : N.space ⊆ K.space := SimplicialComplex.zV hNK
  have hDK : (K.ai9 N).space ⊆ K.space :=
    (SimplicialComplex.zV (K.bJ4 N)).trans
      K.azA.aaN.subset
  have aaW (z : K.space) : (H.symm z : X) ∈ S ↔ (z : E) ∈ N.space := by
    constructor
    · intro hz
      apply hNs.symm.subset
      have hval := hHF (H.symm z)
      rw [H.apply_symm_apply] at hval
      exact ⟨H.symm z, hz, hval.symm⟩
    · intro hz
      obtain ⟨x, hx, hFx⟩ := hNs.subset hz
      have hHx : H ⟨x, interior_subset (hSR hx)⟩ = z :=
        Subtype.ext ((hHF ⟨x, interior_subset (hSR hx)⟩).trans hFx)
      have wL := congrArg H.symm hHx
      rw [H.symm_apply_apply] at wL
      have hval := congrArg Subtype.val wL
      exact hval ▸ hx
  let HB : N.space ≃ₜ S := {
    toFun := fun x => ⟨H.symm ⟨x, f5X x.property⟩,
      (aaW ⟨x, f5X x.property⟩).mpr x.property⟩
    invFun := fun x => ⟨F x, hNs.symm.subset ⟨x, x.property, rfl⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact (hHF (H.symm ⟨x, f5X x.property⟩)).symm.trans
        (congrArg Subtype.val (H.apply_symm_apply ⟨x, f5X x.property⟩))
    right_inv := by
      intro x
      apply Subtype.ext
      have hfx : (⟨F x, f5X (hNs.symm.subset ⟨x, x.property, rfl⟩)⟩ : K.space) =
          H ⟨x, interior_subset (hSR x.property)⟩ :=
        Subtype.ext (hHF ⟨x, interior_subset (hSR x.property)⟩).symm
      change (H.symm ⟨F x, _⟩ : X) = x
      rw [hfx, H.symm_apply_apply]
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (H.symm.continuous.comp (continuous_inclusion f5X))
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact hFc.comp continuous_subtype_val }
  have hHB (x : N.space) : (HB x : X) = (g x : X) :=
    (hg ⟨x, f5X x.property⟩).symm
  let UK : Set K.space := (fun z : K.space => (H.symm z : X)) ⁻¹' (U ∩ interior R)
  have hUK : IsOpen UK := (hU.inter isOpen_interior).preimage
    (continuous_subtype_val.comp H.symm.continuous)
  have hNUK : (Subtype.val : K.space → E) ⁻¹' N.space ⊆ UK := by
    intro z hz
    have hzS := (aaW z).mpr hz
    exact ⟨hSU hzS, hSR hzS⟩
  obtain ⟨f, aeh, hf, δ, hδ, aqC, aG1, hopen⟩ :=
    SimplicialComplex.aaqj hNK C hC0 hUK hNUK
  obtain ⟨cE, hcE, azf⟩ := hC
  let c : E × ℝ → X := fun z => (g (cE z) : X)
  have hcF (z : N.space × J) : c ((z.1 : E), (z.2 : ℝ)) = (H.symm (f z) : X) := by
    change (g (cE ((z.1 : E), (z.2 : ℝ))) : X) = _
    rw [← azf ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩, ← aeh z]
    exact hg (f z)
  have apZ : e5 e c (N.space ×ˢ J) := by
    obtain ⟨A, hA, hAs, hAa⟩ := hcE
    have hcA : fF cE A.space := ⟨A, hA, rfl, hAa⟩
    have hmap : MapsTo cE A.space K.space := by
      intro z hz
      rw [← azf ⟨z, hAs.subset hz⟩]
      exact hDK (C ⟨z, hAs.subset hz⟩).property
    exact hAs ▸ abw.afH A hA hcA hmap
  have hemb : Topology.IsEmbedding (fun z : N.space × J => c ((z.1 : E), (z.2 : ℝ))) := by
    have h := Topology.IsEmbedding.subtypeVal.comp (H.symm.isEmbedding.comp hf)
    convert h using 1
    funext z
    exact hcF z
  have f5Y : Topology.IsEmbedding (fun z : (N.space ×ˢ J : Set (E × ℝ)) => c z) :=
    hemb.comp (Homeomorph.Set.prod N.space J).isEmbedding
  have qNi : MapsTo c (N.space ×ˢ Icc (-δ) δ) (U ∩ interior R) := by
    intro z hz
    have ht : z.2 ∈ J := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rw [hcF (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)]
    exact aG1 ⟨z.1, hz.1⟩ ⟨z.2, ht⟩ (abs_le.mpr hz.2)
  refine ⟨t, F, N, HB, c, hFc, aaqh, hFi, hNs, hN, apZ, f5Y,
    (fun z _ => (g (cE z)).property), ?_, ?_,
    δ, hδ, aqC, qNi, ?_⟩
  · intro x
    change (g (cE ((x : E), 0)) : X) = _
    rw [← azf ⟨((x : E), 0), ⟨x.property, by norm_num⟩⟩, hC0 x x.property]
    exact (hHB x).symm
  · intro z
    have h := hcF ((Homeomorph.Set.prod N.space J) z)
    change c z = _ at h
    rw [h, aaW, aeh]
    exact hCb z
  · intro ε hε hεδ
    let A := c '' (N.space ×ˢ Ioo (-ε) ε)
    have hAint : A ⊆ interior R := by
      rintro y ⟨z, hz, rfl⟩
      exact (qNi ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩).2
    have heq : H ⁻¹' (f '' {z : N.space × J | |(z.2 : ℝ)| < ε}) =
        (Subtype.val : R → X) ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        refine ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, abs_lt.mp hz⟩, ?_⟩
        rw [hcF z, hzy, H.symm_apply_apply]
      · rintro ⟨z, hz, hzy⟩
        have ht : z.2 ∈ J := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
        let w : N.space × J := (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)
        have hval : (H.symm (f w) : X) = y := (hcF w).symm.trans hzy
        have hsub : H.symm (f w) = y := Subtype.ext hval
        exact ⟨w, abs_lt.mpr hz.2,
          H.symm.injective (hsub.trans (H.symm_apply_apply y).symm)⟩
    have hrel : IsOpen ((Subtype.val : R → X) ⁻¹' A) := by
      rw [← heq]
      exact (hopen ε hε hεδ).preimage H.continuous
    have aaqk : IsOpen ((Subtype.val : interior R → X) ⁻¹' A) :=
      hrel.preimage (continuous_inclusion (interior_subset (s := R)))
    have hAopen : IsOpen (interior R ∩ A) := isOpen_interior.inter_preimage_val_iff.mp aaqk
    simpa only [inter_eq_right.mpr hAint] using hAopen
theorem oG.qNj
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : N.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X),
      N.faces.Finite ∧ e5 e c (N.space ×ˢ J) ∧
      Topology.IsEmbedding (fun z : (N.space ×ˢ J : Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (N.space ×ˢ J) R ∧
      (∀ x : N.space, c ((x : t → ℝ × V3), 0) = HB x) ∧
      (∀ z : (N.space ×ˢ J : Set ((t → ℝ × V3) × ℝ)),
        c z ∈ S ↔ (z : (t → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        MapsTo c (N.space ×ˢ Icc (-δ) δ) (U ∩ interior R) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ → IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) := by
  obtain ⟨t, F, N, HB, c, _, _, _, _, hrest⟩ :=
    s.gQ3 hR he hSR hU hSU
  exact ⟨t, N, HB, c, hrest⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem aazc
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qg E] (K : SimplicialComplex ℝ E) {p q w : E}
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces) :
    intrinsicFrontier ℝ (convexHull ℝ ({w, p, q} : Set E)) =
      segment ℝ p q ∪ (segment ℝ w q ∪ segment ℝ w p) := by
  ext x
  have hh := (K.indep ht).bYE
    (K.nonempty_of_mem_faces ht) x
  have hp : ({w, p, q} : Set E) \ {p} = {w, q} := by ext z; simp; aesop
  have hq : ({w, p, q} : Set E) \ {q} = {w, p} := by ext z; simp; aesop
  simpa [hpq, hwp, hwq, hpq.symm, hwp.symm, hwq.symm, convexHull_pair,
    hp, hq, or_assoc] using hh
private theorem aazd {u : V2} (hu : u ≠ 0) :
    ∃ L : V2 ≃L[ℝ] V2, L u = (0, 1) := by
  let d := u.1 * u.1 + u.2 * u.2
  have hd : d ≠ 0 := by
    intro h
    have h1 : u.1 = 0 := by dsimp only [d] at h; nlinarith [sq_nonneg u.2]
    have h2 : u.2 = 0 := by dsimp only [d] at h; nlinarith [sq_nonneg u.1]
    exact hu (Prod.ext h1 h2)
  let f : V2 →ₗ[ℝ] V2 :=
    { toFun := fun x => (u.2 * x.1 - u.1 * x.2, (u.1 * x.1 + u.2 * x.2) / d)
      map_add' := by intro x y; ext <;> dsimp <;> ring
      map_smul' := by intro r x; ext <;> dsimp <;> ring }
  let g : V2 → V2 := fun x => (u.2 / d * x.1 + u.1 * x.2,
    -u.1 / d * x.1 + u.2 * x.2)
  let L : V2 ≃ₗ[ℝ] V2 :=
    { f with
      invFun := g
      left_inv := by
        intro x
        apply Prod.ext <;> dsimp only [f, g, LinearMap.coe_mk, AddHom.coe_mk]
        all_goals field_simp [hd]; dsimp only [d]; ring
      right_inv := by
        intro x
        apply Prod.ext <;> dsimp only [f, g, LinearMap.coe_mk, AddHom.coe_mk]
        all_goals field_simp [hd]; dsimp only [d]; ring }
  refine ⟨L.toContinuousLinearEquiv, ?_⟩
  change (u.2 * u.1 - u.1 * u.2, d / d) = (0, 1)
  rw [div_self hd]
  congr 1
  ring
private theorem aaze
    (F : C3 ≃ᴬ[ℝ] V3) {p q y : V3} {V : Set V3}
    (hF : F 0 = y) (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ segment ℝ p q)
    (mJ : ∀ x ∈ V, x ∈ segment ℝ p q → (F.symm x).1 = 0) :
    (F.symm p).1 = 0 ∧ (F.symm q).1 = 0 := by
  have hy0 : F.symm y = 0 := by rw [← hF, F.symm_apply_apply]
  have each (v : V3) (hv : v ∈ segment ℝ p q) : (F.symm v).1 = 0 := by
    have hopen : IsOpen ((AffineMap.lineMap y v : ℝ → V3) ⁻¹' V) :=
      hV.preimage (lipschitzWith_lineMap y v).continuous
    have hzero : (0 : ℝ) ∈ (AffineMap.lineMap y v : ℝ → V3) ⁻¹' V := by
      simpa only [mem_preimage, AffineMap.lineMap_apply_zero] using hyV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    let t := min (δ / 2) (1 / 2)
    have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have htV : AffineMap.lineMap y v t ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have fO := mJ _ htV ((convex_segment p q).segment_subset hy hv
      (lineMap_mem_segment ℝ y v ⟨ht.le, ht1.le⟩))
    change (F.symm.toAffineEquiv.toAffineMap (AffineMap.lineMap y v t)).1 = 0 at fO
    rw [AffineMap.apply_lineMap] at fO
    change (AffineMap.lineMap (F.symm y) (F.symm v) t).1 = 0 at fO
    rw [hy0] at fO
    simp only [AffineMap.lineMap_apply_module, smul_zero, zero_add] at fO
    have hmul : t • (F.symm v).1 = 0 := fO
    exact (smul_eq_zero.mp hmul).resolve_left ht.ne'
  exact ⟨each p (left_mem_segment ℝ _ _), each q (right_mem_segment ℝ _ _)⟩
theorem aazf
    (F : C3 ≃ᴬ[ℝ] V3) {p q w y : V3} {V : Set V3}
    (hF : F 0 = y) (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ openSegment ℝ p q) (hpq : p ≠ q)
    (mJ : ∀ x ∈ V, x ∈ segment ℝ p q → (F.symm x).1 = 0)
    (hw : w ∉ affineSpan ℝ ({p, q} : Set V3)) :
    ∃ (T : C3 ≃ᴬ[ℝ] V3) (U : Set V3),
      IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧ T 0 = y ∧
      (∀ z, (F.symm (T z)).2 = z.2) ∧
      (∀ z, (F.symm (T z)).1 = 0 ↔ z.1 = 0) ∧
      ∀ x ∈ U,
        x ∈ convexHull ℝ ({p, q, w} : Set V3) ↔
          (T.symm x).1.1 = 0 ∧ 0 ≤ (T.symm x).1.2 := by
  have hy0 : F.symm y = 0 := by rw [← hF, F.symm_apply_apply]
  obtain ⟨hp0, hq0⟩ := aaze F hF hV hyV
    (openSegment_subset_segment ℝ p q hy) mJ
  have c93 : F.symm p = (0, (F.symm p).2) := Prod.ext hp0 rfl
  have biv : F.symm q = (0, (F.symm q).2) := Prod.ext hq0 rfl
  have aazg : (F.symm p).2 ≠ (F.symm q).2 := by
    intro h
    exact hpq (F.symm.injective (c93.trans ((congrArg (fun t : ℝ => ((0 : V2), t)) h).trans biv.symm)))
  have hw0 : (F.symm w).1 ≠ 0 := by
    intro hw0
    apply hw
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨((F.symm w).2 - (F.symm p).2) / ((F.symm q).2 - (F.symm p).2), ?_⟩
    apply F.symm.injective
    change F.symm.toAffineEquiv.toAffineMap (AffineMap.lineMap p q _) = _
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (F.symm p) (F.symm q) _ = F.symm w
    apply Prod.ext
    · simpa [AffineMap.lineMap_apply_module, hp0, hq0] using hw0.symm
    · rw [AffineMap.lineMap_apply_module]
      change (1 - ((F.symm w).2 - (F.symm p).2) / ((F.symm q).2 - (F.symm p).2)) *
          (F.symm p).2 + (((F.symm w).2 - (F.symm p).2) /
          ((F.symm q).2 - (F.symm p).2)) * (F.symm q).2 = (F.symm w).2
      field_simp [sub_ne_zero.mpr aazg.symm]
      ring
  obtain ⟨L, hLu⟩ := aazd hw0
  let N := (L.toContinuousAffineEquiv.prodCongr (ContinuousAffineEquiv.refl ℝ ℝ))
  let T := N.symm.trans F
  have aGz : T 0 = y := by
    change F (N.symm 0) = y
    change F (L.symm 0, (0 : ℝ)) = y
    rw [map_zero]
    exact hF
  have ju (z : C3) : (F.symm (T z)).2 = z.2 := by
    change (F.symm (F (N.symm z))).2 = z.2
    rw [F.symm_apply_apply]
    rfl
  have fO (z : C3) : (F.symm (T z)).1 = 0 ↔ z.1 = 0 := by
    change (F.symm (F (N.symm z))).1 = 0 ↔ z.1 = 0
    rw [F.symm_apply_apply]
    change L.symm z.1 = 0 ↔ z.1 = 0
    exact L.symm.map_eq_zero_iff
  have rP := iLU F hF hV hyV hy hpq mJ
  obtain ⟨t, ht, hty⟩ := (openSegment_eq_image_lineMap ℝ p q).symm ▸ hy
  have djW : (1 - t) * (F.symm p).2 + t * (F.symm q).2 = 0 := by
    rw [← hty] at hy0
    have hh := congrArg Prod.snd hy0
    change (F.symm.toAffineEquiv.toAffineMap (AffineMap.lineMap p q t)).2 = 0 at hh
    rw [AffineMap.apply_lineMap] at hh
    change (AffineMap.lineMap (F.symm p) (F.symm q) t).2 = 0 at hh
    rw [AffineMap.lineMap_apply_module] at hh
    exact hh
  have atY : ((F.symm p).2 < 0 ∧ 0 < (F.symm q).2) ∨
      ((F.symm q).2 < 0 ∧ 0 < (F.symm p).2) := by
    rcases lt_or_gt_of_ne rP.1 with hp | hp
    · left
      refine ⟨hp, ?_⟩
      by_contra! hq
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hp,
        mul_nonpos_of_nonneg_of_nonpos ht.1.le hq]
    · right
      refine ⟨?_, hp⟩
      by_contra! hq
      nlinarith [mul_pos (sub_pos.mpr ht.2) hp, mul_nonneg ht.1.le hq]
  have acP : ∃ O : Set C3, IsOpen O ∧ (0 : C3) ∈ O ∧
      ∀ z ∈ O, z ∈ convexHull ℝ ({F.symm p, F.symm q, F.symm w} : Set C3) ↔
        ∃ r : ℝ, 0 ≤ r ∧ z.1 = r • (F.symm w).1 := by
    have hset : ({F.symm p, F.symm q, F.symm w} : Set C3) =
        {(0, (F.symm p).2), (0, (F.symm q).2), ((F.symm w).1, (F.symm w).2)} := by
      conv_lhs => rw [c93, biv]
    rw [hset]
    rcases atY with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact dXT hw0 hp hq (F.symm w).2
    · obtain ⟨O, hO, hzero, hlocal⟩ := dXT hw0 hq hp (F.symm w).2
      refine ⟨O, hO, hzero, ?_⟩
      intro z hz
      simpa only [insert_comm] using hlocal z hz
  obtain ⟨O, hO, hzero, hlocal⟩ := acP
  refine ⟨T, V ∩ F '' O, hV.inter (F.toHomeomorph.isOpenMap _ hO),
    ⟨hyV, 0, hzero, hF⟩, inter_subset_left, aGz, ju, fO, ?_⟩
  intro x hx
  have xQ : F.symm x ∈ O := by
    obtain ⟨z, hz, rfl⟩ := hx.2
    simpa only [F.symm_apply_apply] using hz
  have htri : x ∈ convexHull ℝ ({p, q, w} : Set V3) ↔
      F.symm x ∈ convexHull ℝ ({F.symm p, F.symm q, F.symm w} : Set C3) := by
    have himage := F.symm.toAffineEquiv.toAffineMap.image_convexHull ({p, q, w} : Set V3)
    change F.symm '' _ = convexHull ℝ (F.symm '' ({p, q, w} : Set V3)) at himage
    simp only [image_insert_eq, image_singleton] at himage
    rw [← himage]
    exact F.symm.injective.mem_set_image.symm
  rw [htri, hlocal _ xQ]
  have jU : (T.symm x).1 = L (F.symm x).1 := rfl
  rw [jU]
  constructor
  · rintro ⟨r, hr, hxr⟩
    rw [hxr, map_smul, hLu]
    simpa using hr
  · intro hx
    refine ⟨(L (F.symm x).1).2, hx.2, L.injective ?_⟩
    rw [map_smul, hLu]
    exact Prod.ext (by simpa using hx.1) (by simp)
theorem apP.aay2
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hgi : InjOn g K.space) {y : X} (kcP : y ∉ g '' K.vertices)
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    (hy : y ∈ S ∩ (g '' segment ℝ p q)) :
    ∃ (B : Qa X V3) (V : Set V3) (T : C3 ≃ᴬ[ℝ] V3),
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      y ∈ B.source ∧ IsOpen V ∧ B y ∈ V ∧ V ⊆ B.target ∧ T 0 = B y ∧
      (∀ z, T z ∈ V → (B.symm (T z) ∈ S ↔ z.2 = 0)) ∧
      (∀ z, T z ∈ V →
        (B.symm (T z) ∈ g '' convexHull ℝ ({w, p, q} : Set E) ↔
          z.1.1 = 0 ∧ 0 ≤ z.1.2)) ∧
      (∀ z, T z ∈ V → (B.symm (T z) ∈ g '' segment ℝ p q ↔ z.1 = 0)) ∧
      (∀ z, T z ∈ V →
        (B.symm (T z) ∈ g '' intrinsicFrontier ℝ (convexHull ℝ ({w, p, q} : Set E)) ↔
          z.1 = 0)) := by
  classical
  have hat : ({p, q} : Finset E) ⊆ {w, p, q} := by simp
  have ha : ({p, q} : Finset E) ∈ K.faces :=
    K.down_closed ht hat (Finset.insert_nonempty _ _)
  have mCM : y ∈ S ∩ (g '' convexHull ℝ (({p, q} : Finset E) : Set E)) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, hco⟩ := h y mCM
  obtain ⟨hmap, A, hA⟩ := hco {w, p, q} ht hat
  have hA' : EqOn (B ∘ g) A (convexHull ℝ ({w, p, q} : Set E)) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hA
  have hmap' : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) B.source := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hmap
  have b0B : convexHull ℝ ({w, p, q} : Set E) ⊆ K.space := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using K.convexHull_subset_space ht
  have coK : segment ℝ p q ⊆ convexHull ℝ ({w, p, q} : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; exact Or.inr hx)
  have hAi : InjOn A.toAffineMap (convexHull ℝ ({w, p, q} : Set E)) := by
    intro x hx x' hx' heq
    exact hgi (b0B hx) (b0B hx')
      (B.injOn (hmap' hx) (hmap' hx') ((hA' hx).trans (heq.trans (hA' hx').symm)))
  have gQz : MapsTo g (segment ℝ p q) B.source := hmap'.mono_left coK
  have u6 : (B ∘ g) '' segment ℝ p q = segment ℝ (A p) (A q) := by
    calc
      _ = A.toAffineMap '' segment ℝ p q := image_congr (fun x hx => hA' (coK hx))
      _ = _ := image_segment ℝ A.toAffineMap p q
  have aar (x : V3) (hx : x ∈ B.target) :
      B.symm x ∈ g '' segment ℝ p q ↔ x ∈ segment ℝ (A p) (A q) := by
    constructor
    · rintro ⟨u, hu, heq⟩
      rw [← u6]
      exact ⟨u, hu, by change B (g u) = x; rw [heq, B.right_inv hx]⟩
    · intro hxe
      obtain ⟨u, hu, heq⟩ := u6.symm.subset hxe
      refine ⟨u, hu, ?_⟩
      rw [← heq]
      exact (B.left_inv (gQz hu)).symm
  have cUZ : B y ∈ segment ℝ (A p) (A q) :=
    (aar (B y) (B.map_source hyB)).mp (by simpa only [B.left_inv hyB] using hy.2)
  have qQF (v : E) (hv : v ∈ ({p, q} : Finset E)) : A v ≠ B y := by
    have hve : v ∈ segment ℝ p q := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact left_mem_segment ℝ _ _
      · exact Finset.mem_singleton.mp hv ▸ right_mem_segment ℝ _ _
    intro heq
    have hgy : g v = y := B.injOn (gQz hve) hyB ((hA' (coK hve)).trans heq)
    exact kcP ⟨v, K.ala ha hv, hgy⟩
  have eAy : B y ∈ openSegment ℝ (A p) (A q) :=
    mem_openSegment_of_ne_left_right (qQF p (by simp)) (qQF q (by simp)) cUZ
  have iLW : A p ≠ A q := fun heq => hpq (hAi
    (coK (left_mem_segment ℝ p q)) (coK (right_mem_segment ℝ p q)) heq)
  have hrange : range ((↑) : ({w, p, q} : Finset E) → E) = ({w, p, q} : Set E) := by
    rw [Subtype.range_coe]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  have hind := A.toAffineMap.c4o
    (p := ((↑) : ({w, p, q} : Finset E) → E)) (K.indep ht)
    (by rw [hrange]; exact hAi)
  let ip : ({w, p, q} : Finset E) := ⟨p, by simp⟩
  let iq : ({w, p, q} : Finset E) := ⟨q, by simp⟩
  let iw : ({w, p, q} : Finset E) := ⟨w, by simp⟩
  have hnot := hind.notMem_affineSpan_sdiff iw {ip, iq}
  have hset : ({ip, iq} : Set ({w, p, q} : Finset E)) \ {iw} = {ip, iq} := by
    apply sdiff_eq_left.mpr
    apply disjoint_singleton_right.mpr
    simp [ip, iq, iw, Subtype.ext_iff, hwp, hwq]
  rw [hset, image_pair] at hnot
  change A w ∉ affineSpan ℝ ({A p, A q} : Set V3) at hnot
  have mJ (x : V3) (hx : x ∈ V) (hxe : x ∈ segment ℝ (A p) (A q)) :
      (F.symm x).1 = 0 := by
    have hh := hFL (F.symm x) (by simpa only [F.apply_symm_apply] using hx)
    apply hh.mp
    simpa only [F.apply_symm_apply, Finset.coe_pair, convexHull_pair] using
      (aar x (hVB hx)).mpr hxe
  obtain ⟨T, U, hU, hyU, hUV, hT, ju, edW, htri⟩ :=
    aazf F hF hV hyV eAy iLW mJ hnot
  have adp : (B ∘ g) '' convexHull ℝ ({w, p, q} : Set E) =
      convexHull ℝ ({A p, A q, A w} : Set V3) := by
    calc
      _ = A.toAffineMap '' convexHull ℝ ({w, p, q} : Set E) := image_congr hA'
      _ = convexHull ℝ ({A w, A p, A q} : Set V3) := by
        rw [A.toAffineMap.image_convexHull, image_insert_eq, image_pair]
        rfl
      _ = _ := by congr 1; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have mHL (v : E) (hv : v = p ∨ v = q) :
      segment ℝ w v ⊆ convexHull ℝ ({w, p, q} : Set E) := by
    rw [← convexHull_pair]
    apply convexHull_mono
    rintro z (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr hv
  have mHM (v : E) (hv : v = p ∨ v = q) :
      (B ∘ g) '' segment ℝ w v = segment ℝ (A w) (A v) := by
    calc
      _ = A.toAffineMap '' segment ℝ w v := image_congr (fun x hx => hA' (mHL v hv hx))
      _ = _ := image_segment ℝ A.toAffineMap w v
  have qQG (v : E) (hv : v = p ∨ v = q) : B y ∉ segment ℝ (A w) (A v) := by
    intro b7s
    obtain ⟨x, hx, hxy⟩ := hy.2
    obtain ⟨x', hx', kdQ⟩ := (mHM v hv).symm.subset b7s
    have hxy' : B (g x) = B y := congrArg B hxy
    have hxx' : x = x' := hAi (coK hx) (mHL v hv hx')
      ((hA' (coK hx)).symm.trans (hxy'.trans
        (kdQ.symm.trans (hA' (mHL v hv hx')))))
    have eoV : ({w, v} : Finset E) ∈ K.faces := K.down_closed ht
      (by rcases hv with rfl | rfl <;> simp) (Finset.insert_nonempty _ _)
    have nZ := K.inter_subset_convexHull ha eoV
      ⟨by simpa only [Finset.coe_pair, convexHull_pair] using hx,
        by simpa only [Finset.coe_pair, convexHull_pair, hxx'] using hx'⟩
    have hinter : ({p, q} : Set E) ∩ {w, v} ⊆ {v} := by
      rintro z ⟨hz, rfl | hz⟩
      · rcases hz with hp | hq
        · exact (hwp hp).elim
        · exact (hwq hq).elim
      · exact hz
    have hxv : x = v := by
      have hm : x ∈ convexHull ℝ (({p, q} : Set E) ∩ {w, v}) := by
        simpa only [Finset.coe_pair] using nZ
      simpa only [convexHull_singleton, mem_singleton_iff] using
        convexHull_mono hinter hm
    exact kcP
      ⟨v, K.ala ha (by simpa using hv), hxv ▸ hxy⟩
  let D := segment ℝ (A w) (A p) ∪ segment ℝ (A w) (A q)
  have hD : IsClosed D := by
    apply IsClosed.union
    · simpa only [convexHull_pair] using
        ((Set.toFinite ({A w, A p} : Set V3)).isCompact_convexHull ℝ).isClosed
    · simpa only [convexHull_pair] using
        ((Set.toFinite ({A w, A q} : Set V3)).isCompact_convexHull ℝ).isClosed
  have hyD : B y ∉ D := fun hh => hh.elim
    (qQG p (Or.inl rfl)) (qQG q (Or.inr rfl))
  have dr5 : U ∩ Dᶜ ⊆ B.target := inter_subset_left.trans (hUV.trans hVB)
  have cLR (z : C3) (hz : T z ∈ U) :
      B.symm (T z) ∈ g '' segment ℝ p q ↔ z.1 = 0 := by
    have hh := hFL (F.symm (T z)) (by simpa only [F.apply_symm_apply] using hUV hz)
    have heq : B.symm (T z) ∈ g '' segment ℝ p q ↔ (F.symm (T z)).1 = 0 := by
      simpa only [F.apply_symm_apply, Finset.coe_pair, convexHull_pair] using hh
    exact heq.trans (edW z)
  refine ⟨B, U ∩ Dᶜ, T, hB, hyB, hU.inter hD.isOpen_compl, ⟨hyU, hyD⟩,
    dr5, hT, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hh := hFS (F.symm (T z)) (by simpa only [F.apply_symm_apply] using hUV hz.1)
    simpa only [F.apply_symm_apply, ju] using hh
  · intro z hz
    have hTx := dr5 hz
    have heq : B.symm (T z) ∈ g '' convexHull ℝ ({w, p, q} : Set E) ↔
        T z ∈ convexHull ℝ ({A p, A q, A w} : Set V3) := by
      rw [← adp]
      constructor
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, hx, by change B (g x) = T z; rw [heq, B.right_inv hTx]⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨x, hx, by rw [← heq]; exact (B.left_inv (hmap' hx)).symm⟩
    exact heq.trans (by simpa only [T.symm_apply_apply] using htri (T z) hz.1)
  · intro z hz
    exact cLR z hz.1
  · intro z hz
    rw [← cLR z hz.1, aazc K hpq hwp hwq ht,
      image_union, image_union]
    constructor
    · rintro (hxe | bcD | bcD)
      · exact hxe
      · exfalso
        apply hz.2
        apply Or.inr
        rw [← mHM q (Or.inr rfl)]
        obtain ⟨x, hx, heq⟩ := bcD
        exact ⟨x, hx, by change B (g x) = T z; rw [heq, B.right_inv (dr5 hz)]⟩
      · exfalso
        apply hz.2
        apply Or.inl
        rw [← mHM p (Or.inl rfl)]
        obtain ⟨x, hx, heq⟩ := bcD
        exact ⟨x, hx, by change B (g x) = T z; rw [heq, B.right_inv (dr5 hz)]⟩
    · exact Or.inl
end PoincareMT.aY
end
section
open Set Geometry Module Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "W3" => ((ℝ × ℝ) × ℝ)
theorem apP.qOv
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (h : apP e S K g a)
    (hs : s ∈ K.faces) (hs3 : s.card = 3) (has : a ⊆ s) (ha2 : a.card = 2)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E)))
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (L : V3 →ᵃ[ℝ] ℝ) (hL : L.linear ≠ 0)
    (bUD : ∀ x, L x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
        intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) ∩ U,
        x ∈ closure ((Q '' (S ∩ Q.source)) ∩ {z | L z < 0}) ∧
          x ∈ closure ((Q '' (S ∩ Q.source)) ∩ {z | 0 < L z}) := by
  classical
  obtain ⟨B, V, F, _, hyB, hV, hyV, hVB, hF, hFS, hFL, hco⟩ := h y hy
  obtain ⟨czZ, R, hR⟩ := hco s hs has
  let D := convexHull ℝ (s : Set E)
  have a90 : D.Nonempty := (K.nonempty_of_mem_faces hs).to_set.convexHull
  have hDi (C : Qa X V3) (T : E →ᴬ[ℝ] V3)
      (hm : MapsTo g D C.source) (he : EqOn (C ∘ g) T D) : InjOn T D := by
    intro x hx z hz hxz
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hz)
      (C.injOn (hm hx) (hm hz) ((he hx).trans (hxz.trans (he hz).symm)))
  have hAi := hDi Q A hmap hA
  have hRi := hDi B R czZ hR
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) a90 hAi
  have mli := R.toAffineMap.bYI
    (convex_convexHull ℝ _) a90 hRi
  have hAR : A '' D = convexHull ℝ (A '' (s : Set E)) := A.toAffineMap.image_convexHull _
  have hRR : R '' D = convexHull ℝ (R '' (s : Set E)) := R.toAffineMap.image_convexHull _
  have iN8 : finrank ℝ (affineSpan ℝ (R '' (s : Set E))).direction = 2 := by
    have hi := R.toAffineMap.c4o
      (p := ((↑) : s → E)) (K.indep hs) (by rw [Subtype.range_coe]; exact hRi)
    have hrange : range (R.toAffineMap ∘ ((↑) : s → E)) = R '' (s : Set E) := by
      rw [range_comp, Subtype.range_coe]
      rfl
    have hh := hi.finrank_vectorSpan (n := 2) (by simpa using hs3)
    rw [hrange] at hh
    rw [direction_affineSpan]
    exact hh
  obtain ⟨H, hH, iJp⟩ :=
    (affineSpan ℝ (R '' (s : Set E))).f5Z
      (by simp) iN8 ((a90.image R).mono (by
        rw [hRR]; exact convexHull_subset_affineSpan _))
  let C : V3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap.comp
    F.symm.toAffineEquiv.toAffineMap
  have dHW : y ∈ g '' D := image_mono (convexHull_mono has) hy.2
  obtain ⟨y₀, hy₀, hgy₀⟩ := dHW
  have hyQ : y ∈ Q.source := hgy₀ ▸ hmap hy₀
  have a95 : ∃ u, H u = 0 ∧ C u ≠ 0 := by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
    have coK : segment ℝ p q ⊆ D := by
      rw [← convexHull_pair]
      apply convexHull_mono
      intro z hz
      exact has (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton] using hz)
    have aar (z : V3) (hz : z ∈ B.target) :
        B.symm z ∈ g '' segment ℝ p q ↔ z ∈ segment ℝ (R p) (R q) := by
      have himage : (B ∘ g) '' segment ℝ p q = segment ℝ (R p) (R q) := by
        rw [image_congr (fun x hx => hR (coK hx))]
        exact image_segment ℝ R.toAffineMap p q
      constructor
      · rintro ⟨u, hu, hgu⟩
        rw [← himage]
        exact ⟨u, hu, by change B (g u) = z; rw [hgu, B.right_inv hz]⟩
      · intro hzt
        obtain ⟨u, hu, huz⟩ := himage.symm.subset hzt
        exact ⟨u, hu, by rw [← huz]; exact (B.left_inv (czZ (coK hu))).symm⟩
    have hypq : B y ∈ segment ℝ (R p) (R q) :=
      (aar _ (B.map_source hyB)).mp (by
        simpa only [B.left_inv hyB, Finset.coe_pair, convexHull_pair] using hy.2)
    have mHN : p ∈ K.vertices := K.ala hs (has (by simp))
    have aazk : q ∈ K.vertices := K.ala hs (has (by simp))
    have hpy : R p ≠ B y := by
      intro hp
      have he := B.injOn (czZ (coK (left_mem_segment ℝ p q))) hyB
        ((hR (coK (left_mem_segment ℝ p q))).trans hp)
      exact disjoint_left.mp hSV hy.1 ⟨p, mHN, he⟩
    have hqy : R q ≠ B y := by
      intro hq
      have he := B.injOn (czZ (coK (right_mem_segment ℝ p q))) hyB
        ((hR (coK (right_mem_segment ℝ p q))).trans hq)
      exact disjoint_left.mp hSV hy.1 ⟨q, aazk, he⟩
    have hRpq : R p ≠ R q := fun he => hpq (hRi
      (coK (left_mem_segment ℝ p q)) (coK (right_mem_segment ℝ p q)) he)
    have mJ : ∀ z ∈ V, z ∈ segment ℝ (R p) (R q) → (F.symm z).1 = 0 := by
      intro z hzV hzt
      have hh := hFL (F.symm z) (by simpa only [F.apply_symm_apply] using hzV)
      apply hh.mp
      simpa only [F.apply_symm_apply, Finset.coe_pair, convexHull_pair] using
        (aar z (hVB hzV)).mpr hzt
    have rP := iLU F hF hV hyV
      (mem_openSegment_of_ne_left_right hpy hqy hypq) hRpq mJ
    refine ⟨R p, (iJp _).mpr ?_, rP.1⟩
    exact subset_affineSpan ℝ _ (mem_image_of_mem R (has (by simp)))
  obtain ⟨u, huH, huC⟩ := a95
  let f := B.symm.trans Q
  have hyf : B y ∈ f.source := by
    change B y ∈ B.target ∧ B.symm (B y) ∈ Q.source
    exact ⟨B.map_source hyB, by simpa only [B.left_inv hyB] using hyQ⟩
  have hfy : f (B y) = Q y := by change Q (B.symm (B y)) = Q y; rw [B.left_inv hyB]
  let U := f.target ∩ f.symm ⁻¹' V
  have hU : IsOpen U := f.symm.isOpen_inter_preimage hV
  have hyU : Q y ∈ U := by
    rw [← hfy]
    refine ⟨f.map_source hyf, ?_⟩
    change f.symm (f (B y)) ∈ V
    simpa only [f.left_inv hyf] using hyV
  refine ⟨U, hU, hyU, fun x hx => hx.1.1, ?_⟩
  rintro x ⟨⟨hxS, hxi⟩, hxU⟩
  let b := f.symm x
  have hbf : b ∈ f.source := f.map_target hxU.1
  have hfb : f b = x := f.right_inv hxU.1
  have hbV : b ∈ V := hxU.2
  have hbC : C b = 0 := by
    obtain ⟨z, ⟨hzS, hzQ⟩, hzx⟩ := hxS
    have a5u : B.symm b = z := Q.injOn hbf.2 hzQ (hfb.trans hzx.symm)
    have hh := hFS (F.symm b) (by simpa only [F.apply_symm_apply] using hbV)
    exact hh.mp (by simpa only [F.apply_symm_apply, a5u] using hzS)
  have hxim : x ∈ intrinsicInterior ℝ (A '' D) := hAR.symm ▸ hxi
  change x ∈ intrinsicInterior ℝ (A.toAffineMap '' D) at hxim
  rw [A.toAffineMap.eBJ D cLJ] at hxim
  obtain ⟨z, hzi, hzx⟩ := hxim
  have hzD := intrinsicInterior_subset hzi
  have hbR : b = R z := by
    apply B.symm.injOn hbf.1 (by rw [← hR hzD]; exact B.map_source (czZ hzD))
    rw [← hR hzD, Function.comp_apply, B.left_inv (czZ hzD)]
    exact Q.injOn hbf.2 (hmap hzD) (hfb.trans (hzx.symm.trans (hA hzD).symm))
  have hbi : b ∈ intrinsicInterior ℝ (R '' D) := by
    change b ∈ intrinsicInterior ℝ (R.toAffineMap '' D)
    rw [R.toAffineMap.eBJ D mli, hbR]
    exact mem_image_of_mem R hzi
  have hbH : H b = 0 := (iJp b).mpr
    (convexHull_subset_affineSpan _ (hRR.subset (intrinsicInterior_subset hbi)))
  have hpair (v : V3) (hv : v ∈ f.source) : v ∈ R '' D ↔ f v ∈ A '' D := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by
        change A z = Q (B.symm (R z))
        rw [← hR hz, Function.comp_apply, B.left_inv (czZ hz)]
        exact (hA hz).symm⟩
    · rintro ⟨z, hz, hzfv⟩
      have he : B.symm v = g z := Q.injOn hv.2 (hmap hz)
        (hzfv.symm.trans (hA hz).symm)
      exact ⟨z, hz, by rw [← hR hz, Function.comp_apply, ← he, B.right_inv hv.1]⟩
  have acP : ∀ᶠ v in 𝓝 b, H v = 0 ↔ L (f v) = 0 := by
    have aazn := fsL hbi
    have fGH := (f.continuousAt hbf).eventually
      (hfb.symm ▸ fsL
        (hAR.symm ▸ hxi))
    filter_upwards [aazn, fGH, f.open_source.mem_nhds hbf] with v hvB hvQ hvf
    have mHO : affineSpan ℝ (R '' D) = affineSpan ℝ (R '' (s : Set E)) := by
      rw [hRR, affineSpan_convexHull]
    have aazo : affineSpan ℝ (A '' D) = affineSpan ℝ (A '' (s : Set E)) := by
      rw [hAR, affineSpan_convexHull]
    rw [mHO] at hvB
    rw [aazo] at hvQ
    exact (iJp v).trans (hvB.symm.trans ((hpair v hvf).trans
      (hvQ.trans (bUD (f v)).symm)))
  obtain ⟨O, b0w, hO, hbO⟩ := mem_nhds_iff.mp acP
  have ajv := H.aayQ C hH hbH hbC huH huC
  let Z := {v | C v = 0} ∩ V
  have hn : b ∈ closure (Z ∩ {v | H v < 0}) := by
    apply closure_mono (s := ({v | C v = 0} ∩ {v | H v < 0}) ∩ V)
      (t := Z ∩ {v | H v < 0})
      (fun v hv => ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩)
    exact hV.closure_inter ⟨ajv.1, hbV⟩
  have hp : b ∈ closure (Z ∩ {v | 0 < H v}) := by
    apply closure_mono (s := ({v | C v = 0} ∩ {v | 0 < H v}) ∩ V)
      (t := Z ∩ {v | 0 < H v})
      (fun v hv => ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩)
    exact hV.closure_inter ⟨ajv.2, hbV⟩
  have hxL : L (f b) = 0 := by
    rw [hfb]
    exact (bUD x).mpr (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxi))
  have aeF := f.aayO H L hL hbf hxL hO hbO
    (fun v hv => b0w hv.1) hn hp
  have hsub : f '' (Z ∩ f.source) ⊆ Q '' (S ∩ Q.source) := by
    rintro _ ⟨v, ⟨⟨hvC, hvV⟩, hvf⟩, rfl⟩
    refine ⟨B.symm v, ⟨?_, hvf.2⟩, rfl⟩
    have hh := hFS (F.symm v) (by simpa only [F.apply_symm_apply] using hvV)
    simpa only [F.apply_symm_apply] using hh.mpr hvC
  rw [hfb] at aeF
  exact ⟨closure_mono (inter_subset_inter_left _ hsub) aeF.1,
    closure_mono (inter_subset_inter_left _ hsub) aeF.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem mEY
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ] [Qg κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hG : G.faces.Finite) (hGQ : G.space ⊆ Q.target) {T : Set X}
    (aar : Q.symm '' G.space = (⋃ j, aS0 S i new j) ∩ T) :
    ∃ (H : SimplicialComplex ℝ V3) (hHG : H ≤ G), H.faces.Finite ∧
      H.space = G.space ∩ Q.symm ⁻¹' (⋃ j, bui S i new b j) ∧
      Q.symm '' H.space = (⋃ j, bui S i new b j) ∩ T ∧
      H.faces.ncard ≤ G.faces.ncard ∧
      ∀ v : H.vertices,
        (H.lJ.pZ.neighborSet v).ncard =
          (G.lJ.pZ.neighborSet ⟨v.val, hHG v.property⟩).ncard := by
  have hclosed : IsClosed (⋃ j, bui S i new b j) := by
    apply isClosed_iUnion_of_finite
    intro j
    rw [dXH]
    exact (b7H _).isCompact.isClosed
  have cD8 : IsClosed (new (!b)) := (b7H (Sum.inr (!b))).isCompact.isClosed
  have hcover : Q.symm '' G.space ⊆
      (⋃ j, bui S i new b j) ∪ new (!b) := by
    rw [qU3, aar]
    exact inter_subset_left
  obtain ⟨H, hHG, hH, oD, himage, hdegree⟩ :=
    G.mIT hG Q.symm
      (Q.continuousOn_symm.mono hGQ) hclosed cD8
      (qU4 S i new b kL) hcover
  refine ⟨H, hHG, hH, oD, ?_, Set.ncard_le_ncard hHG hG, hdegree⟩
  rw [himage, aar]
  ext x
  constructor
  · exact fun hx => ⟨hx.2, hx.1.2⟩
  · exact fun hx => ⟨⟨kfo S i new b hx.1, hx.2⟩, hx.1⟩
theorem mEZ
    {X ι κ : Type*} [Qb X] [T2Space X] [Qg κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    (Q : Qa X V3) {w : V3} {T : Set V3}
    (hwQ : w ∈ Q.target)
    (hw : Q.symm w ∈ ⋃ j, bui S i new b j)
    (f6m : ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ ⋃ j, aS0 S i new j ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) :
    ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ ⋃ j, bui S i new b j ↔
          (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0 := by
  have hdis := qU4 S i new b kL
  have abY : (⋃ j, bui S i new b j) \ new (!b) =
      (⋃ j, aS0 S i new j) \ new (!b) := by
    rw [← qU3 S i new b, union_sdiff_right]
  exact mEX Q
    (b7H (Sum.inr (!b))).isCompact.isClosed abY hwQ
    (fun hx => disjoint_left.mp hdis hw hx) f6m
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem mEv
    {X Y : Type*} [Qb X] [T2Space X]
    [Qb Y] [T2Space Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) {K : Set X} (hK : Qd K)
    (hi : InjOn f K) : frontier (f '' K) = f '' frontier K := by
  have hinterior (x : X) (hx : x ∈ K) :
      f x ∈ interior (f '' K) ↔ x ∈ interior K := by
    constructor
    · intro hfx
      obtain ⟨B, hxB, hB⟩ := hf x
      have aUp : (B : X → Y) = f := hB.symm
      let T := f '' (K \ B.source)
      have hT : IsClosed T := ((hK.diff B.open_source).image hf.continuous).isClosed
      have hxT : f x ∉ T := by
        rintro ⟨z, hz, hzx⟩
        exact hz.2 (hi hz.1 hx hzx ▸ hxB)
      apply mem_interior.mpr
      refine ⟨B.source ∩ f ⁻¹' Tᶜ ∩ f ⁻¹' interior (f '' K), ?_,
        (B.open_source.inter (hT.isOpen_compl.preimage hf.continuous)).inter
          (isOpen_interior.preimage hf.continuous), ⟨⟨hxB, hxT⟩, hfx⟩⟩
      rintro z ⟨⟨hzB, hzT⟩, hzf⟩
      obtain ⟨w, hw, hwz⟩ := interior_subset hzf
      have hwB : w ∈ B.source := by
        by_contra hn
        exact hzT ⟨w, ⟨hw, hn⟩, hwz⟩
      have e0q : w = z := B.injOn hwB hzB (by simpa only [aUp] using hwz)
      exact e0q ▸ hw
    · intro aga
      exact mem_interior.mpr ⟨f '' interior K, image_mono interior_subset,
        hf.isOpenMap _ isOpen_interior, mem_image_of_mem f aga⟩
  rw [(hK.image hf.continuous).isClosed.frontier_eq, hK.isClosed.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ((hinterior x hx).mpr h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨mem_image_of_mem f hx, fun h => hn ((hinterior x hx).mp h)⟩
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarl
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {S : Set (lY ι κ L)}
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ p7 ι κ L) :
    ∃ D : Set (lY ι κ L),
      IsOpen D ∧ IsConnected D ∧ Qd (closure D) ∧
      frontier D = S ∧ frontier (closure D) = S ∧
      closure D ⊆ p7 ι κ L := by
  classical
  let V := (ι → ℝ) × (κ → ℝ)
  let a : V ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_fin] using hdim)
  let p : V →+ lY ι κ L :=
    (AddMonoidHom.id (ι → ℝ)).prodMap (QuotientAddGroup.mk' L.toAddSubgroup)
  have hp : IsLocalHomeomorph p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod.isLocalHomeomorph
  obtain ⟨l, hli, hl⟩ := s.iMS ι κ L
  have hpl (x : sphere (0 : V3) 1) :
      p (l x) = (s.parametrization x : lY ι κ L) := hl x
  let l' : C(sphere (0 : V3) 1, V3) := ⟨fun x => a (l x), a.continuous.comp l.continuous⟩
  have hl' (x : sphere (0 : V3) 1) :
      (p ∘ a.symm) (l' x) = (s.parametrization x : lY ι κ L) := by
    simpa only [Function.comp_apply, l', ContinuousMap.coe_mk, a.symm_apply_apply] using hpl x
  obtain ⟨hflat⟩ := s.mEr he.compatible (fun x _ => he.cover x)
    (hp.comp a.symm.toHomeomorph.isLocalHomeomorph) l' (a.injective.comp hli) hl'
  obtain ⟨U₀, _, hU₀, _, hUc₀, _, _, _, aJg, _, _, _, eHd, aarn, _⟩ :=
    hflat.iMT
  let U := a.symm '' U₀
  have hU : IsOpen U := a.symm.toHomeomorph.isOpenMap _ hU₀
  have hUc : IsConnected U := hUc₀.image a.symm a.symm.continuous.continuousOn
  have hcl : closure U = a.symm '' closure U₀ :=
    (a.symm.toHomeomorph.image_closure U₀).symm
  have hcompact : Qd (closure U) := hcl ▸ eHd.image a.symm.continuous
  have cW : frontier U = range l := by
    change frontier (a.symm.toHomeomorph '' U₀) = _
    rw [← a.symm.toHomeomorph.image_frontier, aJg]
    ext x
    simp only [mem_image, mem_range, l', ContinuousMap.coe_mk]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (a.symm_apply_apply _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨a (l z), ⟨z, rfl⟩, a.symm_apply_apply _⟩
  have f54 : frontier (closure U) = range l := by
    rw [hcl]
    change frontier (a.symm.toHomeomorph '' closure U₀) = _
    rw [← a.symm.toHomeomorph.image_frontier, aarn]
    rw [← aJg, a.symm.toHomeomorph.image_frontier]
    exact cW
  have hpT : InjOn p (range l) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have hxy' : s.parametrization x = s.parametrization y :=
      Subtype.ext ((hl x).symm.trans (hxy.trans (hl y)))
    exact congrArg l (s.parametrization.injective hxy')
  have hTc : IsConnected (range l) := by
    let : ConnectedSpace (sphere (0 : V3) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) (0 : V3) zero_le_one)
    exact isConnected_range l.continuous
  have bMK : InjOn p (closure U) :=
    kcE p hU
      (hcompact.isBounded.subset subset_closure) hUc (cW ▸ hTc) (cW ▸ hpT)
  have himage : p '' range l = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [hpl]
      exact (s.parametrization z).property
    · intro hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      exact ⟨l z, mem_range_self z, (hl z).trans (congrArg Subtype.val hz)⟩
  have gQ7 : closure (p '' U) = p '' closure U :=
    (image_closure_of_isCompact hcompact hp.continuous.continuousOn).symm
  refine ⟨p '' U, hp.isOpenMap _ hU, hUc.image p hp.continuous.continuousOn,
    gQ7 ▸ hcompact.image hp.continuous, ?_, ?_, ?_⟩
  · rw [(hp.isOpenMap _ hU).frontier_eq, gQ7, ← bMK.image_sdiff_subset subset_closure,
      ← hU.frontier_eq, cW, himage]
  · rw [gQ7, mEv hp hcompact bMK,
      f54, himage]
  · rw [gQ7]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    change ‖x.1 i‖ ≤ 1
    have dlR (y : V) (hy : y ∈ frontier U) : |y.1 i| ≤ 1 := by
      have hyS : p y ∈ S := himage ▸ mem_image_of_mem p (cW ▸ hy)
      have hnorm : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (hSR hyS).1
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y.1 i).trans hnorm
    let A : V →ᵃ[ℝ] ℝ :=
      ((LinearMap.proj i).comp (LinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).toAffineMap
    have hv : 0 < A.linear (Pi.single i 1, 0) := by simp [A]
    have j4 : x.1 i ≤ 1 := hU.dHS
      (hcompact.isBounded.subset subset_closure) A _ hv
      (fun y hy => (abs_le.mp (dlR y hy)).2) x hx
    have hnv : 0 < (-A).linear (-(Pi.single i 1, 0)) := by
      change 0 < -(A.linear (-((Pi.single i 1, 0) : V)))
      rw [map_neg, neg_neg]
      exact hv
    have hneg := hU.dHS
      (hcompact.isBounded.subset subset_closure) (-A) _ hnv
      (a := 1) (fun y hy => by
        change -y.1 i ≤ 1
        linarith [(abs_le.mp (dlR y hy)).1]) x hx
    change -x.1 i ≤ 1 at hneg
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, j4⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => Metric.closedBall (0 : V2) 1
local notation "Band" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem c4N.qTL
    {X ι V : Type*} [Qb X]
    [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qa X V3} {D W O K : Set X}
    {j : V2 → X} {s : Finset (D ∪ K : Set X)}
    (P : c4N e D W O j K s)
    {A B : Set V} (hA : c8 P2 A B)
    {a : V → X} (ha : e5 e a A) (hai : InjOn a A)
    (haS : MapsTo a A (frontier D ∩ W))
    {U : Set X} (hU : IsOpen U) (haU : a '' A ⊆ U) :
    ∃ (ε : ℝ) (v : V × ℝ → X),
      0 < ε ∧ ε ≤ P.delta ∧
      (∀ z,v z = P.inverse (P.product (P.graph (a z.1),ε*z.2))) ∧
      e5 e v (A ×ˢ J) ∧ InjOn v (A ×ˢ J) ∧
      MapsTo v (A ×ˢ J) (D ∩ W ∩ (U ∩ P.agreement)) ∧
      (∀ z ∈ A,v (z,0) = a z) ∧
      (∀ z ∈ A ×ˢ J,v z ∈ frontier D ↔ z.2 = 0) ∧
      (∀ z ∈ A ×ˢ J,v z ∈ frontier W ↔ a z.1 ∈ frontier W) ∧
      (∀ z ∈ A ×ˢ J,P.dtF (P.graph (v z)) = (P.graph (a z.1),ε*z.2)) ∧
      ∀ z ∈ A ×ˢ J,v z ∈ P.map '' (Disk ×ˢ J) ↔ a z.1 ∈ j '' Disk := by
  classical
  have hAc := hA.isCompact
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hA
  have haL : e5 e a L.space := hLs.symm ▸ ha
  let b := P.graph ∘ a
  have hb : fF b A := hLs ▸ haL.aQN L hL P.dYd
  have hbS : MapsTo b A (P.stars.marked 2).space :=
    fun z hz => P.mJJ.symm.subset ⟨a z,haS hz,rfl⟩
  obtain ⟨_,_,_,_,_,_,⟨_,⟨T,hT,hTs,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hid : fF (id : ℝ → ℝ) Band :=
    ⟨T,hT,hTs,T.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let q := P.product ∘ Prod.map b (id : ℝ → ℝ)
  have u7 : MapsTo (Prod.map b (id : ℝ → ℝ)) (A ×ˢ Band)
      ((P.stars.marked 2).space ×ˢ Band) := fun z hz => ⟨hbS hz.1,hz.2⟩
  have hq : fF q (A ×ˢ Band) := P.qTM.comp (hb.prodMap hid) u7
  have hqA : MapsTo q (A ×ˢ Band) P.stars.ambient.space :=
    fun z hz => P.qS7 (u7 hz)
  let f : V × ℝ → X := fun z => P.inverse (q z)
  have hf : e5 e f (A ×ˢ Band) := by
    obtain ⟨M,hM,hMs,hMf⟩ := hq
    rw [←hMs]
    exact P.bbs.afH M hM ⟨M,hM,rfl,hMf⟩
      (fun z hz => hqA (hMs.subset hz))
  have qTN (z : V × ℝ) (hz : z ∈ A ×ˢ Band) :
      P.dtF (P.graph (f z)) = (P.graph (a z.1),z.2) :=
    P.mJI (haS hz.1) hz.2
  have hfi : InjOn f (A ×ˢ Band) := by
    intro z hz w hw heq
    have h := congrArg (fun x => P.dtF (P.graph x)) heq
    rw [qTN z hz,qTN w hw] at h
    apply Prod.ext
    · apply hai hz.1 hw.1
      have hb := congrArg (fun z => (P.inverse z.1 : X)) h
      simpa only [P.inverse_graph _ (P.gSq (haS hz.1)),
        P.inverse_graph _ (P.gSq (haS hw.1))] using hb
    · exact congrArg (fun z : (s → ℝ × V3) × ℝ => z.2) h
  have hf0 (z : V) (hz : z ∈ A) : f (z,0) = a z := by
    change (P.inverse (P.product (b z,0)) : X) = a z
    rw [P.qTO _ (hbS hz)]
    exact P.inverse_graph _ (P.gSq (haS hz))
  let f0 : A × Band → X := fun z => f ((z.1 : V),(z.2 : ℝ))
  have hf0c : Qh f0 := hf.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  obtain ⟨δ,hδ,aqC,aG1⟩ := hf0c.ciJ (hU.inter P.qTP) (by
    intro z
    change f ((z : V),0) ∈ U ∩ P.agreement
    rw [hf0 z z.property]
    exact ⟨haU ⟨z,z.property,rfl⟩,P.mKd (haS z.property)⟩)
  let ε := min δ P.delta
  have hε : 0 < ε := lt_min hδ P.avI
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεP : ε ≤ P.delta := min_le_right _ _
  have htime (t : ℝ) (ht : t ∈ J) : ε*t ∈ Band := by
    constructor <;> nlinarith [ht.1,ht.2,P.bcC]
  let scale : ℝ →ᴬ[ℝ] ℝ := ε • ContinuousAffineMap.id ℝ ℝ
  obtain ⟨_,_,_,_,_,_,⟨_,⟨T',hT',czz,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (0 : ℝ) < 1)
  have hs : fF scale J := ⟨T',hT',czz,T'.wY scale⟩
  have hId : fF (id : V → V) A :=
    ⟨L,hL,hLs,L.wY (ContinuousAffineMap.id ℝ V)⟩
  let r : V × ℝ → V × ℝ := Prod.map id scale
  have hr : fF r (A ×ˢ J) := hId.prodMap hs
  have aLk : MapsTo r (A ×ˢ J) (A ×ˢ Band) := fun z hz => ⟨hz.1,htime z.2 hz.2⟩
  let v := f ∘ r
  have hv : e5 e v (A ×ˢ J) := by
    obtain ⟨M,hM,hMs,hMf⟩ := hr
    rw [←hMs]
    exact hf.afH M hM ⟨M,hM,rfl,hMf⟩
      (fun z hz => aLk (hMs.subset hz))
  have hin (z : V × ℝ) (hz : z ∈ A ×ˢ J) :
      (P.graph (a z.1),ε*z.2) ∈ (P.stars.marked 2).space ×ˢ Band :=
    ⟨hbS hz.1,htime z.2 hz.2⟩
  have hvU (z : V × ℝ) (hz : z ∈ A ×ˢ J) : v z ∈ U ∩ P.agreement :=
    aG1 ⟨z.1,hz.1⟩ ⟨ε*z.2,htime z.2 hz.2⟩ (by
      rw [abs_of_nonneg (mul_nonneg hε.le hz.2.1)]
      exact (mul_le_of_le_one_right hε.le hz.2.2).trans hεδ)
  refine ⟨ε,v,hε,hεP,fun _ => rfl,hv,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz w hw heq
    have h := hfi (aLk hz) (aLk hw) heq
    have hbase := congrArg (fun z : V × ℝ => z.1) h
    have ju := congrArg (fun z : V × ℝ => z.2) h
    change z.1 = w.1 at hbase
    change ε*z.2 = ε*w.2 at ju
    exact Prod.ext hbase (mul_left_cancel₀ hε.ne' ju)
  · intro z hz
    exact ⟨⟨(P.qTQ _ (hin z hz)).mpr (mul_nonneg hε.le hz.2.1),
      P.dnt (P.qTR _ (hin z hz))⟩,hvU z hz⟩
  · intro z hz
    change f (z,ε*0) = a z
    simpa only [mul_zero] using hf0 z hz
  · intro z hz
    change (P.inverse (P.product (P.graph (a z.1),ε*z.2)) : X) ∈ frontier D ↔ _
    rw [P.qTS _ (hin z hz),mul_eq_zero]
    exact or_iff_right hε.ne'
  · intro z hz
    rw [←P.mKe _ (hvU z hz).2]
    change (P.inverse (P.product (P.graph (a z.1),ε*z.2)) : X) ∈ frontier K ↔ _
    rw [P.qTT _ (hin z hz),P.inverse_graph _ (P.gSq (haS hz.1))]
    exact P.mKe _ (P.mKd (haS hz.1))
  · intro z hz
    exact P.mJI (haS hz.1) (htime z.2 hz.2)
  · intro z hz
    change (P.inverse (P.product (P.graph (a z.1),ε*z.2)) : X) ∈ P.map '' (Disk ×ˢ J) ↔ _
    rw [P.aaG7 (haS hz.1) (htime z.2 hz.2)]
    exact and_iff_left ⟨mul_nonneg hε.le hz.2.1,
      (mul_le_of_le_one_right hε.le hz.2.2).trans hεP⟩
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Base" => Set.prod Band J
local notation "Plus" => Set.prod (Set.prod J Band) J
theorem c4N.aaG4
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {D W O K : Set X}
    {j : V2 → X} {s : Finset (D ∪ K : Set X)}
    (P : c4N e D W O j K s)
    {a : P2 → X} (ha : e5 e a Base) (hai : InjOn a Base)
    (haS : MapsTo a Base (frontier D ∩ W))
    (haW : ∀ z ∈ Base,a z ∈ frontier W ↔ z.2 = 0)
    (f7e : ∀ z ∈ Base,a z ∈ j '' Disk ↔ z.1 ≤ 0)
    {U : Set X} (hU : IsOpen U) (haU : a '' Base ⊆ U) :
    ∃ (ε : ℝ) (v : C3 → X),0 < ε ∧ ε ≤ P.delta ∧
      (∀ z,v z = P.inverse (P.product (P.graph (a (z.1.2,z.2)),ε*z.1.1))) ∧
      e5 e v Plus ∧ InjOn v Plus ∧
      MapsTo v Plus (D ∩ W ∩ (U ∩ P.agreement)) ∧
      (∀ z ∈ Base,v ((0,z.1),z.2) = a z) ∧
      (∀ z ∈ Plus,v z ∈ frontier D ↔ z.1.1 = 0) ∧
      (∀ z ∈ Plus,v z ∈ frontier W ↔ z.2 = 0) ∧
      ∀ z ∈ Plus,v z ∈ P.map '' (Disk ×ˢ J) ↔ z.1.2 ≤ 0 := by
  have hBase := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨ε,k,hε,hεP,aCY,hk,hki,gSi,hk0,hkD,hkW,_,l1a⟩ :=
    P.qTL hBase ha hai haS hU haU
  let L : C3 →L[ℝ] (P2 × ℝ) :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)).prod
      (ContinuousLinearMap.snd ℝ P2 ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ))
  have daM (z : C3) : L z = ((z.1.2,z.2),z.1.1) := rfl
  have egQ : MapsTo L Plus (Base ×ˢ J) := fun z hz => ⟨⟨hz.1.2,hz.2⟩,hz.1.1⟩
  have hLf : fF L Plus := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨T,hT,hTs,_⟩,_⟩,_⟩ :=
      ((aa2 (by norm_num : (0 : ℝ) < 1)).prod
        (aa2 (by norm_num : (-1 : ℝ) < 1))).prod
        (aa2 (by norm_num : (0 : ℝ) < 1))
    exact ⟨T,hT,hTs,T.wY L.toContinuousAffineMap⟩
  let v := k ∘ L
  have hv : e5 e v Plus := by
    obtain ⟨T,hT,hTs,hTf⟩ := hLf
    rw [←hTs]
    exact hk.afH T hT ⟨T,hT,rfl,hTf⟩
      (fun z hz => egQ (hTs.subset hz))
  refine ⟨ε,v,hε,hεP,fun z => aCY (L z),hv,?_,fun z hz => gSi (egQ hz),?_,?_,?_,?_⟩
  · intro z hz w hw heq
    have hh := hki (egQ hz) (egQ hw) heq
    have ht := congrArg (fun z : P2 × ℝ => z.2) hh
    have hb := congrArg (fun z : P2 × ℝ => z.1.1) hh
    have hs := congrArg (fun z : P2 × ℝ => z.1.2) hh
    exact Prod.ext (Prod.ext ht hb) hs
  · intro z hz
    exact hk0 z hz
  · intro z hz
    exact hkD (L z) (egQ hz)
  · intro z hz
    exact (hkW (L z) (egQ hz)).trans (haW (z.1.2,z.2) ⟨hz.1.2,hz.2⟩)
  · intro z hz
    exact (l1a (L z) (egQ hz)).trans (f7e (z.1.2,z.2) ⟨hz.1.2,hz.2⟩)
theorem c4N.aaIA
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {D W O K : Set X}
    {j : V2 → X} {s : Finset (D ∪ K : Set X)}
    (P : c4N e D W O j K s)
    {a : P2 → X} (ha : e5 e a (Band ×ˢ Band))
    (hai : InjOn a (Band ×ˢ Band)) (haS : MapsTo a (Band ×ˢ Band) (frontier D ∩ W))
    (haW : ∀ z ∈ Band ×ˢ Band,a z ∉ frontier W)
    (f7e : ∀ z ∈ Band ×ˢ Band,a z ∈ j '' Disk ↔ z.1 ≤ 0)
    {U : Set X} (hU : IsOpen U) (haU : a '' (Band ×ˢ Band) ⊆ U) :
    ∃ (ε : ℝ) (v : C3 → X),0 < ε ∧ ε ≤ P.delta ∧
      (∀ z,v z = P.inverse (P.product (P.graph (a z.1),ε*z.2))) ∧
      e5 e v ((Band ×ˢ Band) ×ˢ J) ∧
      InjOn v ((Band ×ˢ Band) ×ˢ J) ∧
      MapsTo v ((Band ×ˢ Band) ×ˢ J) ((D ∩ W ∩ (U ∩ P.agreement)) \ frontier W) ∧
      (∀ z ∈ Band ×ˢ Band,v (z,0) = a z) ∧
      (∀ z ∈ (Band ×ˢ Band) ×ˢ J,v z ∈ frontier D ↔ z.2 = 0) ∧
      ∀ z ∈ (Band ×ˢ Band) ×ˢ J,v z ∈ P.map '' (Disk ×ˢ J) ↔ z.1.1 ≤ 0 := by
  have hi := aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨ε,v,hε,hεP,atL,hv,hvi,ke5,hv0,hvD,hvW,_,df4⟩ :=
    P.qTL (hi.prod hi) ha hai haS hU haU
  refine ⟨ε,v,hε,hεP,atL,hv,hvi,?_,hv0,hvD,?_⟩
  · intro z hz
    exact ⟨ke5 hz,fun h => haW z.1 hz.1 ((hvW z hz).mp h)⟩
  · intro z hz
    exact (df4 z hz).trans (f7e z.1 hz.1)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aaya
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q)) :
    ∃ (B : Qa X V3) (z : V3) (r : ℝ)
      (N J : SimplicialComplex ℝ V3),
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      y ∈ B.source ∧ z ≠ B y ∧ 0 < r ∧ r < dist (B y) z ∧
      Metric.ball (B y) r ⊆ B.target ∧
      (B '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ B.source)) ∩
          Metric.ball (B y) r =
        AffineMap.lineMap (B y) z '' Ico (0 : ℝ) (r / dist (B y) z) ∧
      N.faces.Finite ∧ Qd N.space ∧ IsClosed N.space ∧
      B y ∈ interior N.space ∧ N.space ⊆ Metric.ball (B y) r ∧
      J.faces.Finite ∧ B y ∈ J.space ∧
      J.space =
        (B '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ B.source)) ∩ N.space ∧
      J.space = segment ℝ (B y) z ∩ N.space ∧
      ∀ a ∈ J.faces, a.card ≤ 2 := by
  classical
  obtain ⟨B, z, r, hB, hyB, hzy, hr, kbG, dlm, adi, _, _⟩ :=
    h.mCL hgi hSV hpq hwp hwq ht hy
  obtain ⟨N, hN, hyN, bJy⟩ :=
    SimplicialComplex.a3s
      (isCompact_singleton (x := B y)) Metric.isOpen_ball
      (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
  have qP9 : B y ∈ interior N.space := hyN (mem_singleton (B y))
  have hcompact : Qd N.space := N.adC hN
  have hdist : 0 < dist (B y) z := dist_pos.mpr hzy.symm
  have hlocal :
      (B '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ B.source)) ∩ N.space =
        segment ℝ (B y) z ∩ N.space := by
    ext x
    constructor
    · rintro ⟨hx, hxN⟩
      obtain ⟨t, fsw, rfl⟩ := adi.subset ⟨hx, bJy hxN⟩
      exact ⟨lineMap_mem_segment ℝ (B y) z
        ⟨fsw.1, (fsw.2.trans ((div_lt_one hdist).mpr kbG)).le⟩, hxN⟩
    · rintro ⟨aPP, hxN⟩
      rw [segment_eq_image_lineMap] at aPP
      obtain ⟨t, fsw, rfl⟩ := aPP
      have a0p : t < r / dist (B y) z := by
        apply (lt_div_iff₀ hdist).mpr
        simpa only [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs,
          abs_of_nonneg fsw.1] using bJy hxN
      exact ⟨(adi.symm.subset ⟨t, ⟨fsw.1, a0p⟩, rfl⟩).1, hxN⟩
  obtain ⟨T, hT, hTs, _⟩ := SimplicialComplex.mHh
    (fun _ : Unit => ({B y, z} : Finset V3))
  have b0B : T.space = segment ℝ (B y) z := by
    simpa only [iUnion_const, Finset.coe_pair, convexHull_pair] using hTs
  obtain ⟨J, hJ, hJs⟩ := T.a2f N hT hN
  rw [b0B] at hJs
  have hyJ : B y ∈ J.space := hJs.symm.subset
    ⟨left_mem_segment ℝ (B y) z, interior_subset qP9⟩
  let A : AffineSubspace ℝ V3 := affineSpan ℝ ({B y, z} : Set V3)
  have bXi : Module.finrank ℝ A.direction ≤ 1 := by
    change Module.finrank ℝ (affineSpan ℝ ({B y, z} : Set V3)).direction ≤ 1
    rw [direction_affineSpan]
    exact (collinear_pair ℝ (B y) z).finrank_le_one
  have hcover : ∀ x ∈ J.space, ∃ L ∈ ({A} : Finset (AffineSubspace ℝ V3)), x ∈ L := by
    intro x hx
    have f6G := hlocal.symm.subset (hJs.subset hx)
    obtain ⟨t, _, rfl⟩ := adi.subset ⟨f6G.1, bJy f6G.2⟩
    exact ⟨A, Finset.mem_singleton_self A, AffineMap.lineMap_mem_affineSpan_pair _ _ _⟩
  refine ⟨B, z, r, N, J, hB, hyB, hzy, hr, kbG, dlm, adi,
    hN, hcompact, hcompact.isClosed, qP9, bJy, hJ, hyJ,
    hJs.trans hlocal.symm, hJs, ?_⟩
  intro a ha
  exact J.cLB {A}
    (by intro L hL; rcases Finset.mem_singleton.mp hL with rfl; exact bXi) hcover ha
end PoincareMT.aY
end
section
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavp
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [Qg E] [Qb X]
    {e : ι → Qa X V3} {S : κ → Set X}
    {K : Geometry.SimplicialComplex ℝ E}
    (g : E → X) (Z : Set X)
    (hmin : fs0 e S K g Z)
    (F : X ≃ₜ X) (W : Set X)
    (hW : IsOpen W) (hmarks : Z ∪ g '' K.vertices ⊆ W)
    (hfix : EqOn F id W)
    (akw : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (aawv : ∀ a ∈ K.faces, a.card = 2 →
      ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (mGL : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (F '' S i) K g a)
    (bqZ :
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard + 2 =
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (⋃ i, S i)).ncard) :
    False := by
  have hle := hmin F W hW hmarks hfix akw auc aawv mGL
  omega
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "D" => closedBall (0 : P2) 1
local notation "rim" => sphere (0 : P2) 1
theorem oG.aaSJ
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S R O : Set X}
    (s : oG e S) (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ i, c8 P2 (d i) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (hR : IsClosed R) (hO : IsOpen O) (hrO : s.map '' r ⊆ O)
    (bx9 : s.map '' r ⊆ frontier R)
    (aZ6 : (S ∩ O) ∩ frontier R ⊆ s.map '' r)
    (as2 : (s.map '' r ∩ closure (S ∩ interior R)).Nonempty) :
    ∃ (a : ℝ) (f : P2 → X) (E : Set X),
      0 < a ∧ a < 1 ∧ e5 e f D ∧ InjOn f D ∧
      MapsTo f D S ∧ f '' rim = s.map '' r ∧ IsClosed E ∧
      (f '' D) ∪ E = S ∧ (f '' D) ∩ E = f '' rim ∧
      f '' {x : P2 | ‖x‖ ∈ Icc a 1} ⊆ O ∧
      f '' {x : P2 | ‖x‖ ∈ Icc a 1} ⊆ R ∧
      (f '' {x : P2 | ‖x‖ ∈ Icc a 1}) \ (f '' rim) ⊆ interior R ∧
      ((s.map '' r ∩ closure (S ∩ Rᶜ)).Nonempty →
        ∀ P : Set X, IsPreconnected P → P ⊆ S → P ⊆ R →
          (P ∩ s.map '' r).Nonempty → P ⊆ f '' D) := by
  obtain ⟨i,a,f,k,q,b,ha,ha1,_,hfi,hfd,hfr,_,_,hb,hkp,hkb,_,hkr,_,hbSO,_,hsf,efg,_,_,_,_⟩ :=
    s.aaSL d hd oL hinter hO hrO bx9 aZ6 as2
  have hdS (j : Fin 2) : d j ⊆ Sphere := by
    fin_cases j
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hfS : MapsTo f D Sphere := fun x hx => hdS i (hfd.subset ⟨x,hx,rfl⟩)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have bSy : s.map '' Sphere = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [s.map_eq ⟨y,hy⟩]
      exact (s.parametrization ⟨y,hy⟩).property
    · intro hx
      refine ⟨s.parametrization.symm ⟨x,hx⟩,(s.parametrization.symm ⟨x,hx⟩).property,?_⟩
      rw [s.map_eq]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x,hx⟩)
  let E := s.map '' d i.rev
  have abZ : IsClosed E := ((hd i.rev).isCompact.image_of_continuousOn
    (s.afd.continuousOn.mono (hdS i.rev))).isClosed
  have mMr : (s.map ∘ f) '' D = s.map '' d i := by rw [image_comp,hfd]
  have iPO : (s.map ∘ f) '' rim = s.map '' r := by rw [image_comp,hfr]
  have mMs : (s.map ∘ f) '' {x : P2 | ‖x‖ ∈ Icc a 1} = s.map '' b := by
    rw [image_comp,hb]
  have evh : d i ∪ d i.rev = Sphere := by
    fin_cases i
    · exact oL
    · exact (union_comm _ _).trans oL
  have bSM : d i ∩ d i.rev = r := by
    fin_cases i
    · exact hinter
    · exact (inter_comm _ _).trans hinter
  refine ⟨a,s.map ∘ f,E,ha,ha1,hsf,hsi.comp hfi hfS,
    fun x hx => bSy.subset (mem_image_of_mem s.map (hfS hx)),iPO,abZ,?_,?_,?_,?_,?_,?_⟩
  · rw [mMr,←image_union,evh,bSy]
  · rw [mMr,←hsi.image_inter (hdS i) (hdS i.rev),bSM,iPO]
  · rw [mMs]
    exact fun _ hx => (hbSO hx).2
  · intro x hx
    by_cases hxr : x ∈ (s.map ∘ f) '' rim
    · exact hR.frontier_subset (bx9 (iPO.subset hxr))
    · exact interior_subset (efg ⟨mMs.subset hx,fun h => hxr (iPO.symm.subset h)⟩)
  · rw [mMs,iPO]
    exact efg
  · intro iPP P hP hPS hPR nZ
    obtain ⟨l,U,hU,hrU,_,hl,_,_,bSo⟩ :=
      s.aaSM d hd oL hinter hR hO hrO bx9 aZ6
        as2 iPP
    have hkS : k ⊆ Sphere := (subset_union_left.trans hkb.subset).trans (hdS i)
    have kga : IsClosed (s.map '' k) := (hkp.isCompact.image_of_continuousOn
      (s.afd.continuousOn.mono hkS)).isClosed
    have hkdis : Disjoint (s.map '' k) (s.map '' r) := by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
      exact disjoint_left.mp hkr hx
        ((hsi ((hd 0).1.trans (hdS 0) hy) (hkS hx) hyx) ▸ hy)
    have hbR : s.map '' b ⊆ R := by
      intro x hx
      by_cases hr : x ∈ s.map '' r
      · exact hR.frontier_subset (bx9 hr)
      · exact interior_subset (efg ⟨hx,hr⟩)
    have hil := s.aaSE d hd oL hinter l i hU hrU hl
      kga hkdis hkb hbR (as2.mono inter_subset_left)
    rw [mMr,hil]
    exact bSo P hP hPS hPR nZ
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aaSP
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {S : Set X} {K : SimplicialComplex ℝ E} {g : E → X} {p q : E}
    (h : apP e S K g {p,q})
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hat : ({p,q} : Finset E) ⊆ t) {y : X}
    (hy : y ∈ S ∩ (g '' segment ℝ p q)) {O : Set X} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x ∈ g '' convexHull ℝ (t : Set E),
        H x ∈ interior (g '' convexHull ℝ (t : Set E)) ∨ H x = x) ∧
      H y ∈ interior (g '' convexHull ℝ (t : Set E)) := by
  obtain ⟨B,V,F,A,w,hB,hyB,hV,hyV,hVT,hF,hS,hmap,hA,_,hw,hw0⟩ :=
    h.aaTd hgi hSV hpq ht ht4 hat hy
  let L : V3 →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap.comp F.symm.toAffineEquiv.toAffineMap
  have ju : L w = L (B y) := by
    change (F.symm w).2 = (F.symm (B y)).2
    rw [hw0,← hF,F.symm_apply_apply]
    rfl
  have adH (z : V3) (hz : z ∈ V) : B.symm z ∈ S ↔ L z = 0 := by
    change B.symm z ∈ S ↔ (F.symm z).2 = 0
    simpa only [F.apply_symm_apply] using hS (F.symm z) (by simpa using hz)
  have o7 (z : V3) (hz : z ∈ V) :
      B.symm z ∈ g '' convexHull ℝ (t : Set E) ↔
        z ∈ A '' convexHull ℝ (t : Set E) := by
    constructor
    · rintro ⟨x,hx,hxz⟩
      refine ⟨x,hx,?_⟩
      rw [← hA hx,Function.comp_apply,hxz,B.right_inv (hVT hz)]
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x,hx,?_⟩
      rw [← hA hx,Function.comp_apply,B.left_inv (hmap hx)]
  have hyR : y ∈ g '' convexHull ℝ (t : Set E) := by
    apply image_mono (convexHull_mono (Finset.coe_subset.mpr hat))
    simpa only [Finset.coe_pair,convexHull_pair] using hy.2
  exact mMw e he B hB hO hV hVT
    ((convex_convexHull ℝ _).affine_image A.toAffineMap) o7 L adH
    hyB hyV hyR hyO hw ju
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
theorem aaSh
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hP : MapsTo P.map Source (g '' K.space)) :
    ∃ f : V2 × ℝ → E, fF f Source ∧ InjOn f Source ∧
      MapsTo f Source K.space ∧ (∀ z ∈ Source, g (f z) = P.map z) ∧
      ∀ A : Set (V2 × ℝ), A ⊆ Source → f '' A = K.space ∩ g ⁻¹' (P.map '' A) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let H := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    H.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  let f : V2 × ℝ → E := fun z => if hz : z ∈ Source then pr.symm ⟨P.map z,hP hz⟩ else 0
  have aeh (z : Source) : f z = (pr.symm ⟨P.map z,hP z.property⟩ : E) := by
    simp only [f,dif_pos z.property]
  have hfK : MapsTo f Source K.space := by
    intro z hz
    rw [aeh ⟨z,hz⟩]
    exact (pr.symm ⟨P.map z,hP hz⟩).property
  have hvalue (z : V2 × ℝ) (hz : z ∈ Source) : g (f z) = P.map z := by
    rw [aeh ⟨z,hz⟩]
    exact congrArg Subtype.val (pr.apply_symm_apply ⟨P.map z,hP hz⟩)
  have hfc : Qf f Source := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (pr.symm.continuous.comp
      (P.polyhedral.continuousOn.domRestrict.subtype_mk (fun z => hP z.property)))
    convert hc using 1
    funext z
    exact aeh z
  have hsource := (arl (ι := Fin 2)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨A,_,hA,hAs,_,_⟩ := hsource.aN8
  have hf : fF f Source := by
    rw [←hAs]
    exact hg.a4T he hgi A hA
      (hfc.mono hAs.subset) (fun _ hz => hfK (hAs.subset hz))
      ((P.polyhedral.restrict_finite A hA hAs.subset).congr
        (fun z hz => (hvalue z (hAs.subset hz)).symm))
  refine ⟨f,hf,?_,hfK,hvalue,?_⟩
  · intro x hx y hy hxy
    exact P.injective hx hy ((hvalue x hx).symm.trans ((congrArg g hxy).trans (hvalue y hy)))
  · intro A hAS
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hfK (hAS hz),⟨z,hz,(hvalue z (hAS hz)).symm⟩⟩
    · rintro x ⟨hx,z,hz,hzx⟩
      exact ⟨z,hz,hgi (hfK (hAS hz)) hx ((hvalue z (hAS hz)).trans hzx)⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.brI (P : uY e R j)
    {δ : ℝ} (hδ : δ ≤ 1) :
    Qd (P.map '' (D ×ˢ Icc (-δ) δ)) := by
  apply ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc).image_of_continuousOn
  apply P.polyhedral.continuousOn.mono
  intro z hz
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem uY.rwm [T2Space X]
    (P : uY e R j) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-δ) δ)))) :
    closure (interior (P.map '' (D ×ˢ Icc (-δ) δ))) =
      P.map '' (D ×ˢ Icc (-δ) δ) := by
  rw [P.nc8 hδ1 hopen]
  have hclosure : closure (ball (0 : V2) 1 ×ˢ Ioo (-δ) δ) =
      D ×ˢ Icc (-δ) δ := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero, closure_Ioo (by linarith : -δ ≠ δ)]
  apply Subset.antisymm
  · exact closure_minimal
      (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
      (P.brI hδ1.le).isClosed
  · have hc : Qf P.map (closure (ball (0 : V2) 1 ×ˢ Ioo (-δ) δ)) := by
      rw [hclosure]
      apply P.polyhedral.continuousOn.mono
      intro z hz
      exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have h := hc.image_closure
    rwa [hclosure] at h
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.achr (P : uY e R j)
    (he : j3 e R) {t : ℝ} (ht : t ∈ I) (z : D) :
    ∃ H : Qa X C3,
      P.slice t z ∈ H.source ∧ H.target = interior (alF.box 1) ∧
      H (P.slice t z) = 0 ∧
      (∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        ∀ x ∈ H.source, x ∈ P.slice t '' D ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ P.slice t '' D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0)) :=
  mYr he (P.gSy ht) (P.ke2 ht)
    (P.ke4 ht) (P.ke3 ht) z
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.i0N {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (c : ℝ) (i : ι) :
    let C := AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) c
    let q := rG phi
    k7 ((C.symm ∘ q) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' C.target)) := by
  intro C q
  let U := (e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' C.target)
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target (C.open_target.preimage q.continuous)
  let B : Set ℝ := ((↑) : ℝ → C0) ⁻¹' {(c : C0)}ᶜ
  have hB : IsOpen B := isClosed_singleton.isOpen_compl.preimage (AddCircle.continuous_mk' _)
  have hmod : k7 (toIcoMod (by norm_num : 0 < 4 * (16 : ℝ)) c) B :=
    gcM                         _ c hB (fun _ h => h)
  apply k7.locality
  intro z hz
  obtain ⟨j, K, w, hK, hxj, hxK, hKt, hw, r8⟩ :=
    rwz e d hd phi jw ((e i).symm z)
  let T := (e i).symm.trans (e j)
  have hT : k7 (T : V3 → V3) T.source :=
    ((aTW V3 T).mp (jw.bh2.compatible i j)).1
  let V := (T.source ∩ T ⁻¹' interior K.space) ∩ U
  have hV : IsOpen V := (T.continuousOn.isOpen_inter_preimage T.open_source isOpen_interior).inter hU
  have hzV : z ∈ V := ⟨⟨⟨hz.1, hxj⟩, hxK⟩, hz⟩
  have i0E := (hw.afb hK).c4Q
    isOpen_interior (Subset.rfl : interior K.space ⊆ interior K.space)
  have hwT : k7 (w ∘ T) V :=
    (i0E.comp hT).mono hV inter_subset_left
  have ejg (y : V3) (hy : y ∈ V) : q ((e i).symm y) = (w (T y) : C0) := by
    have h := r8 (T y) (interior_subset hy.1.2)
    change q ((e j).symm ((e j) ((e i).symm y))) = (w (T y) : C0) at h
    have hyj : (e i).symm y ∈ (e j).source := hy.1.1.2
    rwa [(e j).left_inv hyj] at h
  have hwB : MapsTo (w ∘ T) V B := by
    intro y hy
    change (w (T y) : C0) ≠ (c : C0)
    rw [← ejg y hy]
    exact hy.2.2
  have oA : k7 ((C.symm ∘ q) ∘ (e i).symm) V := by
    apply ((hmod.comp hwT).mono hV (fun y hy => ⟨hy, hwB hy⟩)).congr
    intro y hy
    change toIcoMod (by norm_num : 0 < 4 * (16 : ℝ)) c (w (T y)) = C.symm (q ((e i).symm y))
    rw [ejg y hy]
    rfl
  exact ⟨V, hzV, oA.mono (hU.inter hV) inter_subset_right⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
noncomputable def cMZ (a : ℝ) : E →ᴬ[ℝ] E :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
    (a⁻¹ • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
noncomputable def cM0 (a p : ℝ) : E →ᴬ[ℝ] E :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
    (a⁻¹ • ((ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E p))
theorem dJ3 (a : ℝ) (z : E) :
    cMZ a z = (z.1, z.2 / a) := by
  change (z.1, a⁻¹ * z.2) = (z.1, z.2 / a)
  rw [div_eq_mul_inv, mul_comm]
theorem dJ4 (a p : ℝ) (z : E) :
    cM0 a p z = (z.1, (z.2 - p) / a) := by
  change (z.1, a⁻¹ * (z.2 - p)) = (z.1, (z.2 - p) / a)
  rw [div_eq_mul_inv, mul_comm]
theorem fx7 {a : ℝ} (ha : 0 < a) :
    MapsTo (cMZ a) (D ×ˢ Icc 0 (a / 2))
      (D ×ˢ Icc (0 : ℝ) (1 / 2)) := by
  intro z hz
  rw [dJ3]
  refine ⟨hz.1, div_nonneg hz.2.1 ha.le, (div_le_iff₀ ha).mpr ?_⟩
  nlinarith [hz.2.2]
theorem fx8 {a p : ℝ} (ha : 0 < a) :
    MapsTo (cM0 a p) (D ×ˢ Icc (p - a / 2) p)
      (D ×ˢ Icc (-(1 / 2 : ℝ)) 0) := by
  intro z hz
  rw [dJ4]
  refine ⟨hz.1, (le_div_iff₀ ha).mpr ?_, (div_le_iff₀ ha).mpr ?_⟩
  · nlinarith [hz.2.1]
  · linarith [hz.2.2]
theorem ab00 {a : ℝ} (ha : a ≠ 0) (z : V2) (t : ℝ) :
    cMZ a (z, a * t) = (z, t) := by
  simp [dJ3, ha]
theorem ab01 {a : ℝ} (ha : a ≠ 0)
    (p : ℝ) (z : V2) (t : ℝ) :
    cM0 a p (z, p + a * t) = (z, t) := by
  simp [dJ4, ha]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem i0l :
    InjOn T.parameter (T.marked 2).space ∧ T.parameter '' (T.marked 2).space = D := by
  rw [T.beI]
  exact rqg T.graph j T.parameter T.gX6
theorem m9B :
    (T.marked 3).space ⊆ (T.marked 2).space ∧
      (T.marked 3).space ⊆ (T.marked 1).space := by
  rw [← T.gX7]
  exact ⟨inter_subset_left, inter_subset_right⟩
theorem rqh {x : T.index → ℝ × V3}
    (hx : x ∈ (T.marked 2).space) : T.parameter x ∈ Q ↔ x ∈ (T.marked 3).space := by
  obtain ⟨hi, _⟩ := T.i0l
  obtain ⟨_, hQ⟩ := T.m9C
  constructor
  · intro hxQ
    obtain ⟨y, hy, hyx⟩ := hQ.symm.subset hxQ
    exact hi (T.m9B.1 hy) hx hyx ▸ hy
  · intro hxQ
    exact hQ.subset (mem_image_of_mem T.parameter hxQ)
theorem fyk : (T.marked 2).space ⊆ (T.marked 0).space := by
  intro x hx
  have hxK : x ∈ T.ambient.space := SimplicialComplex.zV (T.arG 2) hx
  obtain ⟨hz, hjz⟩ := T.i0m hx
  exact (T.ejJ hxK).mp (hjz ▸ T.dKe hz)
theorem ab1x : T.marked 3 ≤ T.marked 2 := by
  intro s hs
  apply T.cWv 2 s (T.arG 3 hs)
  intro x hx
  have hxK := T.ambient.ala (T.arG 3 hs) hx
  exact (SimplicialComplex.fux (T.arG 2) hxK).mp
    (T.m9B.1 ((T.marked 3).subset_space hs hx))
theorem eD2 : T.marked 3 ≤ T.marked 1 := by
  intro s hs
  apply T.cWv 1 s (T.arG 3 hs)
  intro x hx
  have hxK := T.ambient.ala (T.arG 3 hs) hx
  exact (SimplicialComplex.fux (T.arG 1) hxK).mp
    (T.m9B.2 ((T.marked 3).subset_space hs hx))
theorem gX4 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    s ∈ (T.marked 1).faces ↔ s ∈ (T.marked 3).faces := by
  constructor
  · intro hsB
    apply T.cWv 3 s (T.arG 2 hs)
    intro x hx
    have hxK := T.ambient.ala (T.arG 2 hs) hx
    apply (SimplicialComplex.fux (T.arG 3) hxK).mp
    exact T.gX7 ▸
      ⟨(T.marked 2).subset_space hs hx, (T.marked 1).subset_space hsB hx⟩
  · exact fun hsQ => T.eD2 hsQ
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {α β : Type*}
  {e : α → Qa X (Fin 3 → ℝ)}
  {d : β → Qa X (Fin 3 → ℝ)}
theorem ab0t
    (he : j3 e R) (f : C(R, R))
    (j8 : e5 e (fun z => (f (bHj z) : X))
      (D ×ˢ Icc 0 p)) :
    e5 e (fun z => (f (bHj z) : X))
      (D ×ˢ Icc (-1) 1) := by
  obtain ⟨K, hK, bRk⟩ := dhU
    (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨bkl, gLL, rp0⟩ := dhU
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨dru, m9m, rp1⟩ := dhU
    (show (-1 : ℝ) < 0 by norm_num)
  let F : (V2 × ℝ) → X := fun z => f (bHj z)
  have aeB : e5 e F bkl.space :=
    j8.restrict_finite bkl gLL (by
      intro z hz
      obtain ⟨hzD, hz0, hz1⟩ := rp0.subset hz
      exact ⟨hzD, hz0, by linarith⟩)
  let A : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ (V2 × ℝ) (0, p)).toContinuousAffineMap
  have czs (z : V2 × ℝ) : A z = (z.1, z.2 + p) := by
    change ((0 : V2) + z.1, p + z.2) = (z.1, z.2 + p)
    rw [zero_add, add_comm p z.2]
  have hA : fF A dru.space :=
    ⟨dru, m9m, rfl, dru.wY A⟩
  have hmap : MapsTo A dru.space (D ×ˢ Icc 0 p) := by
    intro z hz
    rw [czs]
    obtain ⟨hzD, hzm, hz0⟩ := rp1.subset hz
    exact ⟨hzD, by linarith, by linarith⟩
  have aec : e5 e F dru.space :=
    (j8.afH dru m9m hA hmap).congr (by
      intro z _
      change (f (bHj (A z)) : X) =
        (f (bHj z) : X)
      rw [czs, rp2])
  let J : Bool → SimplicialComplex ℝ (V2 × ℝ) := fun i => cond i bkl dru
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    cases i
    · exact m9m
    · exact gLL
  have hPL : ∀ i, e5 e F (J i).space := by
    intro i
    cases i
    · exact aec
    · exact aeB
  have hcont : Qf F K.space :=
    continuous_subtype_val.comp_continuousOn
      (f.continuous.comp_continuousOn (m9n.mono
        (fun z hz => ⟨(bRk.subset hz).1, mem_univ _⟩)))
  have hcover : K.space ⊆ ⋃ i, (J i).space := by
    intro z hz
    obtain ⟨hzD, hzm, hz1⟩ := bRk.subset hz
    by_cases ht : 0 ≤ z.2
    · exact mem_iUnion.mpr ⟨true, rp0.symm.subset ⟨hzD, ht, hz1⟩⟩
    · exact mem_iUnion.mpr ⟨false,
        rp1.symm.subset ⟨hzD, hzm, (lt_of_not_ge ht).le⟩⟩
  have hF := dJD he.cover he.compatible
    K hK J hJ hcont hPL hcover
  exact bRk ▸ hF
theorem aex.ab0u
    (hd : aex (Fin 2) (Fin 1) L d)
    (he : j3 e R) (f : C(R, R))
    (j8 : e5 e (fun z => (f (bHj z) : X))
      (D ×ˢ Icc 0 p)) :
    aa8 d e f := by
  apply gXQ (E := V2 × ℝ) d e hd.domain he f
  intro x
  obtain ⟨a, b, K, z, hab, hK, bRk, hqz, hQ, biR, hcase⟩ :=
    ab0v x
  refine ⟨K, bHj, z, hK,
    m9n.mono
      (fun u hu => ⟨(bRk.subset hu).1, mem_univ _⟩), hQ, hqz, biR, ?_, ?_⟩
  · exact bRk.symm ▸ hd.ab0w hab
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · exact bRk.symm ▸ ab0t he f j8
    · apply j8.restrict_finite K hK
      intro u hu
      obtain ⟨huD, hua, hub⟩ := bRk.subset hu
      exact ⟨huD, (ha.trans_le hua).le, (hub.trans_lt hb).le⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
noncomputable def cp6 (theta : ℝ) : C(X0, X0) :=
  ⟨fun y => (Q0).symm ((Q0 y).1, (theta : C0)),
    (Q0).symm.continuous.comp
      ((continuous_fst.comp (Q0).continuous).prodMk continuous_const)⟩
theorem gdb (theta : ℝ) (y : X0) :
    Q0 (cp6 theta y) = ((Q0 y).1, (theta : C0)) :=
  (Q0).apply_symm_apply _
theorem ab0S (theta : ℝ)
    (x : Fin 0 → ℝ) (v : Fin 3 → ℝ) :
    cp6 theta (x, QuotientAddGroup.mk v) =
      (x, QuotientAddGroup.mk ![v 0, v 1, theta]) := by
  apply (Q0).injective
  rw [gdb]
  rfl
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V0" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "pi" => aU8 (Fin 0) (Fin 3) L0
theorem aex.m9q
    {E κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {Y : E → X0} {w : E → ℝ} {S : Set E}
    (hY : e5 d Y S) (hw : fF w S) :
    e5 d (fun x => bzv (w x, Y x)) S := by
  classical
  let n : ℝ →L[ℝ] V0 := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (2 : Fin 3) then ContinuousLinearMap.id ℝ ℝ else 0
  have bWy (u : ℝ) (v : V0) :
      bzv (u, pi v) = pi (v + n u) := by
    change bzv
      (u, ((fun i => v (Sum.inl i)), QuotientAddGroup.mk (fun j => v (Sum.inr j)))) = _
    rw [ab0K]
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply congrArg QuotientAddGroup.mk
      funext j
      fin_cases j <;> simp [n]
  refine ⟨bzv.continuous.comp_continuousOn
    (hw.continuousOn.prodMk hY.continuousOn), ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
    (fun _ => ℝ)).toContinuousAffineEquiv
  let a := a0.trans split.symm
  have ha (z : V3) (hz : z ∈ (d i).target) : pi (a z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v : E → V0 := a ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp a.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (a (d i (Y y))) = Y y
    rw [ha _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hlocal : e5 d
      (fun y => bzv (w y, Y y)) J.space := by
    apply (hd.rnv hv (hw.restrict J hJ hJS) n).congr
    intro y hy
    change pi (v y + n (w y)) = bzv (w y, Y y)
    rw [← bWy, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, V ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem e4X (p : (T.marked 2).vertices) :
    (T.aiQ p).space ⊆ T.ambient.space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  exact (SimplicialComplex.zV
    (T.ambient.bbp {p.val})).trans
      T.ambient.azA.aaN.subset
theorem ab1g [T2Space X]
    (p : (T.marked 2).vertices) (ah0 : (T.inverse p : X) ∉ frontier R) :
    MapsTo (fun x => (T.inverse x : X)) (T.aiQ p).space (interior R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  let N := T.aiQ p
  obtain ⟨_, hpN, ab8, _, _⟩ := T.dhH p
  have f6T : N.jZ p = N := ab8
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.arG 2 p.property
  have oD : N.space ∩ (T.marked 1).space = ∅ := by
    have hnot : {p.val} ∉ (T.marked 1).faces := by
      intro hp
      exact ah0 ((T.c50
        (T.ambient.vertices_subset_space hpK)).mpr
          ((T.marked 1).vertices_subset_space hp))
    calc
      N.space ∩ (T.marked 1).space =
          ((T.marked 1).m6 {p.val}).space :=
        T.ambient.aQO
          (T.marked 1) (T.arG 1) {p.val}
      _ = ∅ := (T.marked 1).bh1
        (Finset.singleton_nonempty _) hnot
  have hconv : StarConvex ℝ (p : T.index → ℝ × V3) N.space := by
    have h := N.gWB {p.val} (p := p.val) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [N.bUL, f6T] using h
  have hpS : (p : T.index → ℝ × V3) ∈ N.space := N.vertices_subset_space hpN
  have hgc : Qf (fun x => (T.inverse x : X)) N.space :=
    continuous_subtype_val.comp_continuousOn
      (T.b6b.mono (T.e4X p))
  have hconn := (hconv.isPathConnected hpS).isConnected.isPreconnected.image
    (fun x => (T.inverse x : X)) hgc
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.gX5 (T.ambient.vertices_subset_space hpK)).mpr
      ((T.marked 2).vertices_subset_space p.property)
  have hpR : (T.inverse p : X) ∈ R := by
    obtain ⟨z, hz, hzp⟩ := hpD
    exact hzp ▸ T.dKe hz
  have aMk : (T.inverse p : X) ∈ interior R := by
    by_contra hnot
    exact ah0 ⟨subset_closure hpR, hnot⟩
  have hdisjoint : Disjoint (frontier (interior R))
      ((fun x => (T.inverse x : X)) '' N.space) := by
    apply Set.disjoint_left.mpr
    rintro _ ag8 ⟨x, hx, rfl⟩
    exact oD.subset ⟨hx, (T.c50
      (T.e4X p hx)).mp (frontier_interior_subset ag8)⟩
  have hsub := hconn.aTT isOpen_interior hdisjoint
    ⟨T.inverse p, ⟨p, hpS, rfl⟩, aMk⟩
  exact fun x hx => hsub ⟨x, hx, rfl⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
noncomputable def wM (phi : C(H0, H0)) : C(X0, C0) :=
  ⟨fun x => (ahg (phi (afz x))).1.2,
    (ahg.continuous.comp
      (phi.continuous.comp afz.continuous)).fst.snd⟩
theorem bnI (phi : C(H0, H0)) (x : X0) :
    wM phi x =
      ((afz.trans ahg)
        (q5 phi x)).1.2 := by
  change _ = (ahg (afz
    (afz.symm (phi (afz x))))).1.2
  rw [afz.apply_symm_apply]
  rfl
theorem ab60 (phi : C(H0, H0)) (x : R0) :
    wM phi (x : X0) =
      (ahg (afz
        (acD (Fin 0) (Fin 3) L0 phi x : X0))).1.2 := by
  let q := aoO (Fin 0) (Fin 3) L0
  change (ahg (phi (afz x))).1.2 = _
  rw [gdk, gdk]
  change (ahg (phi (q x))).1.2 =
    (ahg (q (q.symm (phi (q x))))).1.2
  rw [q.apply_symm_apply]
theorem rsW {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (x : X0) :
    ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.n9 w ∧
      ∀ z ∈ K.space,
        wM phi ((e i).symm z) = (w z : C0) := by
  let xR : R0 := ⟨x, by rw [br7]; trivial⟩
  obtain ⟨i, j, K, V, F, _, hV, hxV, _, hVi, hVK, hKt, _, hF, oA⟩ :=
    jw.coordinates xR (mem_univ xR)
  have czw : IsOpen R0 := by rw [br7]; exact isOpen_univ
  let U : Set X0 := (Subtype.val : R0 → X0) '' V
  have hU : IsOpen U := czw.isOpenMap_subtype_val V hV
  have ebW : U ⊆ (e i).source := by
    rintro y ⟨z, hz, rfl⟩
    exact hVi hz
  have hUK : (e i) '' U ⊆ K.space := by
    rintro z ⟨y, ⟨yR, hyR, rfl⟩, rfl⟩
    exact hVK ⟨yR, hyR, rfl⟩
  have aIa : e i x ∈ (e i) '' U := ⟨x, ⟨xR, hxV, rfl⟩, rfl⟩
  have hxK : e i x ∈ interior K.space :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset
        (((e i).isOpen_image_of_subset_source hU ebW).mem_nhds aIa) hUK)
  obtain ⟨a, ha⟩ := hd.cMT j
  let lam : V3 →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (1 : Fin 3) : V3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ V0 V3)).toContinuousAffineMap.comp
        a.toContinuousAffineMap
  obtain ⟨J, hJ, hJK, hw⟩ := hF.postcomp lam
  refine ⟨i, J, lam ∘ F, hJ, hVi hxV, ?_, ?_, hw, ?_⟩
  · simpa only [hJK] using hxK
  · exact hJK.subset.trans hKt
  · intro z hz
    have hzK : z ∈ K.space := hJK.subset hz
    let y : R0 := ⟨(e i).symm z, by rw [br7]; trivial⟩
    have hyi : (y : X0) ∈ (e i).source := (e i).map_target (hKt hzK)
    have hiy : e i (y : X0) = z := (e i).right_inv (hKt hzK)
    obtain ⟨hys, heq⟩ := oA y hyi (by simpa only [hiy] using hzK)
    rw [hiy] at heq
    have hFt : F z ∈ (d j).target := heq.symm ▸ (d j).map_source hys
    have adD :
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
          ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := by
      calc
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
            (d j).symm (d j (acD (Fin 0) (Fin 3) L0 phi y)) :=
          ((d j).left_inv hys).symm
        _ = (d j).symm (F z) := congrArg (d j).symm heq.symm
        _ = ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := ha (F z) hFt
    change wM phi (y : X0) = ((lam (F z) : ℝ) : C0)
    rw [ab60, adD]
    rfl
theorem rsV {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (x : X0) (G : Qa X0 V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3)
    (hxG : x ∈ G.source) :
    ∃ (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ G x ∈ interior K.space ∧ K.space ⊆ G.target ∧
      K.n9 w ∧
      ∀ y ∈ G.source, G y ∈ K.space → wM phi y = (w (G y) : C0) := by
  obtain ⟨i, K, w, hK, hxi, hxK, _, hw, hlift⟩ :=
    rsW e d hd phi jw x
  let Q := G.symm.trans (e i)
  have hQ : k7 Q Q.source := by
    have hinv := ((aTW V3 _).mp (hG i)).2
    change k7 ((e i).symm.trans G).symm
      ((e i).symm.trans G).symm.source at hinv
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using hinv
  have i0E : k7 w (interior K.space) :=
    (hw.afb hK).c4Q
      isOpen_interior (Subset.refl _)
  have hxQ : G x ∈ Q.source ∩ Q ⁻¹' interior K.space := by
    refine ⟨⟨G.map_source hxG, ?_⟩, ?_⟩
    · change G.symm (G x) ∈ (e i).source
      rwa [G.left_inv hxG]
    · change e i (G.symm (G x)) ∈ interior K.space
      rwa [G.left_inv hxG]
  obtain ⟨J, hJ, hxJ, hJU, hfJ⟩ := (i0E.comp hQ) (G x) hxQ
  refine ⟨J, w ∘ Q, hJ, hxJ, fun z hz => (hJU hz).1.1, hfJ, ?_⟩
  intro y hyG hyJ
  have hyi : y ∈ (e i).source := by
    have h := (hJU hyJ).1.2
    change G.symm (G y) ∈ (e i).source at h
    rwa [G.left_inv hyG] at h
  have hyK : e i y ∈ K.space := by
    have h := interior_subset (hJU hyJ).2
    change e i (G.symm (G y)) ∈ K.space at h
    rwa [G.left_inv hyG] at h
  have h := hlift (e i y) hyK
  rw [(e i).left_inv hyi] at h
  change wM phi y = (w (e i (G.symm (G y))) : C0)
  rwa [G.left_inv hyG]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m7J
    {X α : Type*} [Qb X] {R : Set X}
    (e : α → Qa X V3)
    (p : ℝ) [Fact (0 < p)] (q : C(R, AddCircle p))
    (G : Qa X V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3)
    (psi : V3 →ᴬ[ℝ] ℝ) (u : V3) (hu : psi.contLinear u = 1)
    (hGR : ∀ y ∈ G.source, y ∈ R ↔ 0 ≤ psi (G y))
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (aRQ : K.aTV psi.toAffineMap)
    (w : V3 → ℝ) (hw : K.n9 w)
    (hlift : ∀ (y : R), (y : X) ∈ G.source → G y ∈ K.space →
      q y = (w (G y) : AddCircle p))
    (x : R) (hx : (x : X) ∈ frontier R) (hxG : (x : X) ∈ G.source)
    (hxK : G x ∈ interior K.space)
    (hreg : ∀ z ∈ K.vertices, w z ≠ w (G x)) :
    ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
      (T : Qa X V3),
      (a : AddCircle p) = q x ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
      (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
      (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
      (∀ (y : R), (y : X) ∈ T.source →
        q y = ((ell (T y) + a : ℝ) : AddCircle p)) ∧
      ∀ (y : R), (y : X) ∈ T.source → (q y = q x ↔ ell (T y) = 0) := by
  have aad : psi.toAffineMap.linear ≠ 0 := by
    intro hzero
    have hh : psi.toAffineMap.linear u = 1 := hu
    rw [hzero, LinearMap.zero_apply] at hh
    exact zero_ne_one hh
  have cW := G.aN7 psi aad hGR
  have gXE : psi (G x) = 0 := (cW.apply_mem_iff hxG).mpr hx
  let J := K.f7b psi.toAffineMap
  have hJs : J.space = K.space ∩ {y | psi y = 0} :=
    K.gSh psi.toAffineMap aRQ
  have hJK : J ≤ K := fun _ hs => hs.1
  have hxJ : G x ∈ J.space := hJs.symm.subset ⟨interior_subset hxK, gXE⟩
  obtain ⟨ell, v, Q, b5D, iZu, hxQ, _, hQs, _, akn, ju, abUE, _⟩ :=
    K.iOP hK hw hxK hreg J hJK hxJ
      psi (fun y hy => ((hJs.subset hy).2).trans gXE.symm)
  let a := w (G x)
  let W := ell ⁻¹' Ioo (a - p / 2) (a + p / 2)
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let T := (G.trans Q).trans I
  let a0C := ell - ContinuousAffineMap.const ℝ V3 a
  have hp : 0 < p := Fact.out
  have hax : (a : AddCircle p) = q x := (hlift x hxG (interior_subset hxK)).symm
  have hxT : (x : X) ∈ T.source := by
    refine ⟨⟨hxG, hxQ⟩, ?_⟩
    change ell (Q (G x)) ∈ Ioo (a - p / 2) (a + p / 2)
    rw [ju _ hxQ]
    change a - p / 2 < a ∧ a < a + p / 2
    constructor <;> linarith
  have hI : I ∈ jz V3 :=
    ⟨adV (ContinuousAffineMap.id ℝ V3) hW,
      adV (ContinuousAffineMap.id ℝ V3) hW⟩
  have m7L (y : X) : psi (T y) = psi (G y) := abUE (G y)
  have zW (y : R) (hy : (y : X) ∈ T.source) :
      q y = (ell (T y) : AddCircle p) := by
    change q y = (ell (Q (G y)) : AddCircle p)
    rw [ju (G y) hy.1.2]
    exact hlift y hy.1.1 (interior_subset (hQs hy.1.2))
  refine ⟨a, a0C, v, T, hax, ?_, iZu, hxT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [a0C, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using b5D
  · change ell (Q (G x)) - a = 0
    rw [ju _ hxQ]; exact sub_self a
  · rw [m7L]; exact gXE
  · intro i
    simpa only [T, OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans
        ((jz V3).trans (hG i) akn) hI
  · intro y hy
    rw [m7L]; exact hGR y hy.1.1
  · intro y hy
    rw [m7L]; exact (cW.apply_mem_iff hy.1.1).symm
  · intro y hy
    change q y = ((ell (T y) - a + a : ℝ) : AddCircle p)
    simpa only [sub_add_cancel] using zW y hy
  · intro y hy
    have hyW : ell (T y) ∈ Ioo (a - p / 2) (a + p / 2) := hy.2
    have hyI : ell (T y) ∈ Ico (a - p / 2) (a - p / 2 + p) :=
      ⟨hyW.1.le, by linarith [hyW.2]⟩
    have haI : a ∈ Ico (a - p / 2) (a - p / 2 + p) := by
      constructor <;> linarith
    rw [zW y hy, ← hax, AddCircle.coe_eq_coe_iff_of_mem_Ico hyI haI]
    change ell (T y) = a ↔ ell (T y) - a = 0
    exact sub_eq_zero.symm
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abUx
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi)) :
    ∃ (s : Finset R) (i : s → α) (K : s → SimplicialComplex ℝ V3)
      (w : s → V3 → ℝ),
      (∀ j, (K j).faces.Finite) ∧ (∀ j, (K j).space ⊆ (e (i j)).target) ∧
      (∀ j, (K j).n9 (w j)) ∧
      (∀ j (y : R), (y : X) ∈ (e (i j)).source → e (i j) y ∈ (K j).space →
        aZi phi (aoO (Fin 1) (Fin 2) L y) =
          (w j (e (i j) y) : C)) ∧
      ∀ x ∈ R, ∃ j, x ∈ (e (i j)).source ∧ e (i j) x ∈ interior (K j).space := by
  classical
  have hlocal (x : R) : ∃ (i : α) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ (x : X) ∈ (e i).source ∧ e i x ∈ interior K.space ∧
      K.space ⊆ (e i).target ∧ K.n9 w ∧
      ∀ (y : R), (y : X) ∈ (e i).source → e i y ∈ K.space →
        aZi phi (aoO (Fin 1) (Fin 2) L y) =
          (w (e i y) : C) := by
    obtain ⟨i, hxi⟩ := jw.bh2.cover x
    obtain ⟨K, w, hK, hxK, hKt, hw, hlift⟩ :=
      koV e d hd phi jw x (e i)
        (fun j => jw.bh2.compatible j i) hxi
    exact ⟨i, K, w, hK, hxi, hxK, hKt, hw, hlift⟩
  choose i K w hK hxi hxK hKt hw hlift using hlocal
  let U : R → Set X := fun x => (e (i x)).source ∩ e (i x) ⁻¹' interior (K x).space
  have hU (x : R) : IsOpen (U x) :=
    (e (i x)).continuousOn.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  obtain ⟨s, hs⟩ := (bDR (Fin 1) (Fin 2) L).elim_finite_subcover
    U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxi ⟨x, hx⟩, hxK ⟨x, hx⟩⟩)
  refine ⟨s, (fun j => i j.val), (fun j => K j.val), (fun j => w j.val),
    (fun j => hK j.val), (fun j => hKt j.val), (fun j => hw j.val),
    (fun j => hlift j.val), ?_⟩
  intro x hx
  obtain ⟨y, hys, hy⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨y, hys⟩, hy⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem m9Z {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (_hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (_hphi : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty := by
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let q := rG phi
  have hq : Function.Surjective q := d0o phi F
  have hR := (AddCircle.br5 (4 * (16 : ℝ)) a b).isClosed.preimage q.continuous
  have he := he0
  have cW := boM
  have hcompact (c : C0) : IsCompact (q ⁻¹' {c}) :=
    (isClosed_singleton.preimage q.continuous).isCompact
  have hnonempty (c : C0) : (q ⁻¹' {c}).Nonempty := by
    obtain ⟨x, hx⟩ := hq c
    exact ⟨x, hx⟩
  have hdisjoint : Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) := by
    apply disjoint_left.mpr
    intro x hxa hxb
    have hqa : q x = (a : C0) := hxa
    have hqb : q x = (b : C0) := hxb
    have haP : a ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp (hqa.symm.trans hqb))
  refine ⟨hcompact _, hnonempty _,
    hcompact _, hnonempty _, hdisjoint, hR.isCompact, he, cW,
    isOpen_interior.isClosed_compl.isCompact, he.dHL,
    he.cLC.trans cW, ?_, ?_⟩
  · exact rwO (4 * (16 : ℝ)) q hq ha hab hb
  · exact rwP (4 * (16 : ℝ)) q hq ha hb
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Ann" => m9 8 1
theorem acz8
    {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
    (N : cqc E.hole)
    (hD : c8 P2 D (frontier D))
    {X : Type*} {f g : P2 → X} {τ : C3 → X}
    (hc : ∀ j, Qf (c j) source) (hci : ∀ j, InjOn (c j) source)
    (hcS : ∀ j, MapsTo (c j) source (T \ interior D))
    (hdis : Disjoint (c false '' source) (c true '' source)) (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior D) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) :
    ∃ (U V : Set P2) (H : U ≃ₜ V),
      U ⊆ N.aUK ∧ V ⊆ Ann ∧
      IsOpen ((Subtype.val : (T \ interior D : Set P2) → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : Ann → P2) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ N.aUK,
        (H x : P2) = N.bRs E.cW8 E.cW9
          E.cXa ⟨x, hx⟩) ∧
      (∀ x : U, g (H x) = f x) ∧
      (∀ x : N.aUK, (x : P2) ∈ aac f (T \ interior D) → (x : P2) ∈ U) ∧
      aac g Ann ⊆ V := by
  let j := N.bRs E.cW8 E.cW9 E.cXa
  let acz9 := c false '' source ∪ c true '' source
  let acAa := range (N.cM8 (.inr false)) ∪ range (N.cM8 (.inr true))
  have hs : Qd source := isCompact_Icc.prod isCompact_Icc
  have aFd : IsClosed acz9 :=
    (hs.image_of_continuousOn (hc false)).isClosed.union
      (hs.image_of_continuousOn (hc true)).isClosed
  have hNew : IsClosed acAa := by
    let : ∀ b : Bool, CompactSpace (E.hole.aqs (.inr b)) :=
      fun _ ↦ isCompact_iff_compactSpace.mp hs
    exact (isCompact_range (N.i2O (.inr false)).continuous).isClosed.union
      (isCompact_range (N.i2O (.inr true)).continuous).isClosed
  have hK : Qd N.aUK :=
    ((E.aP1.isCompact.diff isOpen_interior).union
      (E.gZu.isCompact.diff isOpen_interior)).union
        (E.gZv.isCompact.diff isOpen_interior)
  obtain ⟨j', hj', i2P⟩ := N.ngk E.cW8 E.cW9
    E.cXa E.i2N hD
  have hj : Qh j := hj'.continuousOn.domRestrict.congr i2P
  have ae5 : ∀ x, g (j x) = f x :=
    N.ksS E.cW8 E.cW9 E.cXa aas
  have hcover := N.ksT E.cW8 E.cW9 E.cXa
  have hτ' : InjOn (τ ∘ aBL E.s0 E.s1) iG := by
    intro x hx y hy heq
    exact iRG E.s0 E.s1
      (hτ ((brR E.s0 E.s1 x).mpr hx)
        ((brR E.s0 E.s1 y).mpr hy) heq)
  obtain ⟨cwX, c5n, cMp⟩ := E.ngl kL
  have aCa := E.ksR h0 h1
  have hnew := (N.ngm E.cW8 E.cW9
    E.cXa aas hτ' cwX c5n cMp (fun t ↦ (aCa t).1)
      (fun t ↦ (aCa t).2.1) (fun t ↦ (aCa t).2.2.1)
      (fun t ↦ (aCa t).2.2.2)).2
  apply Annuli.iSI E.gez hK aFd hNew j
    (N.i2Q E.cW8 E.cW9 E.cXa) hj
      (fun x ↦ hcover.subset (Or.inl ⟨x, rfl⟩)) ae5
  · intro x hx
    rcases E.cover.symm.subset hx.1 with (hh | hh) | hh
    · rcases hh with hh | hh
      · exact Or.inl (Or.inl (Or.inl ⟨hh, hx.2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hh, hx.2⟩))
    · exact Or.inl (Or.inr ⟨hh, hx.2⟩)
    · exact Or.inr hh
  · exact hcover.symm.subset
  · intro x hx
    have hex : ∃ (b : Bool) (y : source), N.cM8 (.inr b) y = j x := by
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩
    obtain ⟨b, y, hy⟩ := hex
    have hv : f x = (τ ∘ aBL E.s0 E.s1) (alternate (1 / 4) b y) := by
      rw [← ae5 x, ← hy]
      exact aas (.inr b) y
    apply kL.subset
    refine ⟨E.gez x.property, ?_⟩
    refine ⟨aBL E.s0 E.s1 (alternate (1 / 4) b y), ?_, hv.symm⟩
    exact (brR E.s0 E.s1 _).mpr
      ((b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2 y.property)
  · intro x hx hxB
    have aa9 (b : Bool) (hb : (x : P2) ∈ c b '' source) : False := by
      have hcenter := (ksQ c hcS hdis hτ h0 h1 kL b).subset ⟨hb, hx⟩
      exact disjoint_left.mp (E.rB4 hci b) hcenter x.property
    exact hxB.elim (aa9 false) (aa9 true)
  · exact hnew
end PoincareMT.aY.dO.bRr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bjV
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczr
    {X : Type*} {f : Fin 2 → P2 → X} {g old : P2 → X} {K : Set P2}
    (C : bjV f g) (H : Sq ≃ₜ K)
    (hval : ∀ z : Sq, f 0 z = old (H z))
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)}) :
    {v : P2 × P2 | v.1 ∈ m9 8 1 ∧ v.2 ∈ m9 8 1 ∧
      g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (C.cW7 H v.1, C.cW7 H v.2)) ''
        {v | old v.1 = old v.2 ∧ (v.1 : P2) ≠ v.2} := by
  have hnew := C.ksN H old aEM
  have aas (x : K) : g (C.cW7 H x) = old x := by
    change g (C.chart 0 (H.symm x)) = old x
    rw [C.val, hval, Homeomorph.apply_symm_apply]
  ext v
  constructor
  · rintro ⟨hx, hy, hxy, hne⟩
    obtain ⟨a, _, ha⟩ := hnew.subset ⟨hx, v.2, hy, hxy, hne⟩
    obtain ⟨b, _, hb⟩ := hnew.subset ⟨hy, v.1, hx, hxy.symm, hne.symm⟩
    refine ⟨(a, b), ⟨?_, ?_⟩, Prod.ext ha hb⟩
    · rw [← aas a, ← aas b, ha, hb]
      exact hxy
    · intro he
      exact hne (ha.symm.trans ((congrArg (C.cW7 H)
        (Subtype.ext he)).trans hb))
  · rintro ⟨⟨a, b⟩, ⟨hab, hne⟩, rfl⟩
    refine ⟨C.fk5 0 (H.symm a), C.fk5 0 (H.symm b), ?_, ?_⟩
    · rw [aas, aas]
      exact hab
    · intro he
      exact hne (congrArg Subtype.val (C.ksO H he))
theorem aczs
    {X : Type*} {f : Fin 2 → P2 → X} {g old : P2 → X} {K S : Set P2}
    (C : bjV f g) (H : Sq ≃ₜ K)
    (hKS : K ⊆ S) (hK : IsClosed K) (hG : Qd (aac old S))
    (p : aac old S → aac old S) (hp : Qh p)
    (hvalue : ∀ x, old (p x) = old x) (hfree : ∀ x, (p x : P2) ≠ x)
    (hunique : ∀ (x : aac old S) (y : P2), y ∈ S →
      old x = old y → (x : P2) ≠ y → y = (p x : P2))
    (hval : ∀ z : Sq, f 0 z = old (H z))
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)}) :
    Qd (aac g (m9 8 1)) ∧
      ∀ a ∈ m9 8 1, ∀ b ∈ m9 8 1, ∀ d ∈ m9 8 1,
        g a = g b → g a = g d → a ≠ b → a ≠ d → b = d := by
  refine ⟨Annuli.mTQ hKS hK hG p hp hvalue hfree
    hunique (C.cW7 H) (C.ngf H)
      (C.ksN H old aEM), ?_⟩
  intro a ha b hb d hd hab had hnab e2u
  apply Annuli.mTT hKS (C.cW7 H)
    (C.ksO H) (C.aczr H hval aEM)
    ?_ a b d ha hb hd hab had hnab e2u
  intro a ha b hb d hd hab had hnab e2u
  let x : aac old S := ⟨a, ha, b, hb, hab, hnab⟩
  exact (hunique x b hb hab hnab).trans (hunique x d hd had e2u).symm
end PoincareMT.aY.dO.bjV
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
private theorem ngh {K : Set P2} (H : Sq ≃ₜ K) : Qd K := by
  let : CompactSpace Sq := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hrange : range (fun z : Sq ↦ (H z : P2)) = K := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (H z).property
    · intro hx
      exact ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩
  rw [← hrange]
  exact isCompact_range (continuous_subtype_val.comp H.continuous)
theorem bjV.rB2
    {X : Type*} {f : Fin 2 → P2 → X} {g : P2 → X}
    (C : bjV f g) (i : Fin 2) : Qd (C.piece i) :=
  ngh (C.chart i)
theorem bjV.aczH
    {X : Type*} {f : Fin 2 → P2 → X} {g : P2 → X}
    (C : bjV f g) : Qd (m9 8 1) := by
  rw [← C.cover]
  exact (C.rB2 0).union (C.rB2 1)
theorem aczI
    {X : Type*} {S K L : Set P2} {old g : P2 → X} {τ : C3 → X}
    (c : Bool → P2 → P2)
    (hc : ∀ i, Qf (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hci : ∀ i, InjOn (c i) source)
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1))
    (kL : S ∩ old ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (H : Sq ≃ₜ K) (hL : IsClosed L) (hKS : K ⊆ S) (hKL : Disjoint K L)
    (hcover : (c false '' source ∪ c true '' source) ∪ (K ∪ L) = S)
    (sign : Bool → Bool)
    (kS : ∀ i, K ∩ (c i '' source) = c i '' arm (adl (sign i)))
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true)))
    {f : Fin 2 → P2 → X} (C : bjV f g)
    (hval : ∀ z : Sq, f 0 z = old (H z))
    (aEM : {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g y = g x} =
      (fun z : Sq ↦ (C.chart 0 z : P2)) ''
        {u : Sq | ∃ v : Sq, v ≠ u ∧ old (H v) = old (H u)}) :
    ∃ (U V : Set P2) (J : U ≃ₜ V),
      U ⊆ K ∧ V ⊆ m9 8 1 ∧
      IsOpen ((Subtype.val : S → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : m9 8 1 → P2) ⁻¹' V) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K,
        (J x : P2) = C.cW7 H ⟨x, hx⟩) ∧
      (∀ x : U, g (J x) = old x) ∧
      (∀ x : K, (x : P2) ∈ aac old S → (x : P2) ∈ U) ∧
      aac g (m9 8 1) ⊆ V := by
  let B := (c false '' source ∪ c true '' source) ∪ L
  have hB : IsClosed B := by
    have hs : Qd source := isCompact_Icc.prod isCompact_Icc
    exact ((hs.image_of_continuousOn (hc false)).isClosed.union
      (hs.image_of_continuousOn (hc true)).isClosed).union hL
  apply Annuli.iSI hKS (ngh H)
    hB (ngh (C.chart 1)).isClosed
    (C.cW7 H) (C.ksO H)
    (C.ngf H)
  · intro x
    exact C.fk5 0 (H.symm x)
  · intro x
    change g (C.chart 0 (H.symm x)) = old x
    rw [C.val, hval, Homeomorph.apply_symm_apply]
  · intro x hx
    rcases hcover.symm.subset hx with hx | hx | hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  · intro x hx
    rcases C.cover.symm.subset hx with hx | hx
    · let z := (C.chart 0).symm ⟨x, hx⟩
      refine Or.inl ⟨H z, ?_⟩
      simp only [bjV.cW7, Homeomorph.symm_apply_apply]
      exact congrArg Subtype.val ((C.chart 0).apply_symm_apply _)
    · exact Or.inr hx
  · intro x hx
    obtain ⟨v, hv⟩ := (C.chart 1).surjective ⟨C.cW7 H x, hx⟩
    have mD := (C.cross (H.symm x) v).mp (congrArg Subtype.val hv).symm
    let z := H.symm x
    have hHx : (H z : P2) = x := congrArg Subtype.val (H.apply_symm_apply x)
    have kH : ∃ i, (x : P2) ∈ c i '' source := by
      rcases mD.2 with hz | hz
      · have he : z = ⟨(0, z.val.2), by norm_num, z.property.2⟩ :=
          Subtype.ext                    (Prod.ext hz rfl)
        have hx' : (x : P2) = c false (z.val.2, adl (sign false)) := by
          exact hHx.symm.trans ((congrArg (fun w : Sq ↦ (H w : P2)) he).trans
            (hleft ⟨z.val.2, z.property.2⟩))
        exact ⟨false, ⟨_, ⟨z.property.2, by
          cases sign false <;> norm_num [adl]⟩, hx'.symm⟩⟩
      · have he : z = ⟨(1, z.val.2), by norm_num, z.property.2⟩ :=
          Subtype.ext                    (Prod.ext hz rfl)
        have hx' : (x : P2) = c true (z.val.2, adl (sign true)) := by
          exact hHx.symm.trans ((congrArg (fun w : Sq ↦ (H w : P2)) he).trans
            (hright ⟨z.val.2, z.property.2⟩))
        exact ⟨true, ⟨_, ⟨z.property.2, by
          cases sign true <;> norm_num [adl]⟩, hx'.symm⟩⟩
    obtain ⟨i, hi⟩ := kH
    cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
  · intro x hx hxB
    have aa9 (i : Bool) (hi : (x : P2) ∈ c i '' source) : False := by
      have hcenter := (ksQ c hcS hdis hτ h0 h1 kL i).subset
        ⟨hi, hx⟩
      exact disjoint_left.mp (eC6 (c i) (hci i) (sign i))
        hcenter ((kS i).subset ⟨x.property, hi⟩)
    rcases hxB with (hxB | hxB) | hxB
    · exact aa9 false hxB
    · exact aa9 true hxB
    · exact disjoint_left.mp hKL x.property hxB
  · exact C.ksN H old aEM
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
structure aLz {s t : Stage e S f r C} (step : Step s t)
    (K₀ A₀ : SimplicialComplex ℝ V) (j : V → t.Carrier) (R wS : Set M) where
  K : SimplicialComplex ℝ V
  A : SimplicialComplex ℝ V
  a9B : K.faces.Finite
  ayU : K.space = K₀.space
  fyN : ∀ a ∈ K.faces, a.card ≤ 3
  khm : A.faces.Finite
  iQ1 : A ≤ K
  bh4 : A.space = A₀.space
  nfT : ∀ a ∈ A.faces, a.card ≤ 2
  length : ℕ
  order : Fin length → K.faces
  previous : ℕ → SimplicialComplex ℝ V
  boundary : Fin length → Bool
  b3o : Fin length → Qa t.Carrier V3
  bYW : Fin length → Qa s.Carrier V3
  carrier : Fin length → SimplicialComplex ℝ V3
  window : K.faces → Set t.Carrier
  states : ℕ → c5B t K window R wS A₀.space
  initial : c5B t K window R wS A₀.space
  motions : ∀ i : Fin length, bjO step K (previous i.val)
    (previous (i.val + 1)) (states i.val).map (b3o i) (bYW i)
    (carrier i) window R wS (boundary i)
  khn : Function.Bijective order
  kho : ∀ i k, (order k).val ⊂ (order i).val → k < i
  mPt : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces
  eCL : ∀ k, previous k ≤ K ∧
    (previous k).faces = {a | ∃ i : Fin length, i.val < k ∧ (order i).val = a}
  gTG : ∀ i : Fin length, (previous (i.val + 1)).space =
    (previous i.val).space ∪ convexHull ℝ ((order i).val : Set V)
  gTH : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces
  fuQ : ∀ i k,
    (t.charts k).symm.trans (b3o i) ∈ jz V3
  gTI : ∀ i k,
    (s.charts k).symm.trans (bYW i) ∈ jz V3
  f8m : ∀ i z,
    b3o i z = bYW i (step.projection (step.inclusion z))
  gTJ : ∀ i, MapsTo (step.projection ∘ step.inclusion)
    (b3o i).source (bYW i).source
  bwm : ∀ i, window (order i) ⊆ (b3o i).source
  khp : (states 0).map = j
  dYI : initial.map = (states length).map
  transitions : ∀ i : Fin length,
    (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map
  stable : ∀ i k, i ≤ k → k ≤ length →
    EqOn (states k).map (states i).map (previous i).space
  khq : ∀ a : K.faces,
    InjOn ((step.projection ∘ step.inclusion) ∘ initial.map)
      (convexHull ℝ (a.val : Set V))
  relation : SimplicialComplex ℝ (V × V)
  locus : SimplicialComplex ℝ V
  first : relation.space ≃ₜ locus.space
  exceptional : Set (V × V)
  q0M : relation.faces.Finite
  q0N : locus.faces.Finite
  e2e : relation.space = {z | z.1 ∈ K₀.space ∧ z.2 ∈ K₀.space ∧
    step.projection (step.inclusion (initial.map z.1)) =
      step.projection (step.inclusion (initial.map z.2)) ∧ z.1 ≠ z.2}
  q0O : locus.space = {x | x ∈ K₀.space ∧ ∃ y ∈ K₀.space, x ≠ y ∧
    step.projection (step.inclusion (initial.map x)) =
      step.projection (step.inclusion (initial.map y))}
  q0P : ∀ a ∈ relation.faces, a.card ≤ 2
  q0Q : ∀ a ∈ locus.faces, a.card ≤ 2
  q0R : first.f8
  q0S : first.symm.f8
  e2i : ∀ z : relation.space, (first z : V) = z.val.1
  iQF : exceptional.Finite
  iQX : exceptional = {z | z ∈ relation.space ∧
    ∃ a ∈ K.faces, a.card ≤ 2 ∧
      (z.1 ∈ convexHull ℝ (a : Set V) ∨ z.2 ∈ convexHull ℝ (a : Set V))}
theorem Step.acw6
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (K₀ A₀ : SimplicialComplex ℝ V) (hK₀ : K₀.faces.Finite) (hA₀ : A₀.faces.Finite)
    (cwQ : ∀ a ∈ K₀.faces, a.card ≤ 3) (bXi : ∀ a ∈ A₀.faces, a.card ≤ 2)
    (e3m : A₀.space ⊆ K₀.space)
    (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : V → t.Carrier} (hj : e5 t.charts j K₀.space)
    (hji : IsEmbedding (fun x : K₀.space => j x))
    (hjR : MapsTo j K₀.space (t.projection ⁻¹' R))
    (kZ : ∀ x : K₀.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V) ∈ A₀.space)
    (hjF : ∀ x : A₀.space, t.projection (j x) ∈ wS) :
    Nonempty (aLz step K₀ A₀ j R wS) := by
  classical
  obtain ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL,
    n, order, horder, aeP, zW, P, hP, hP0, hPn, afBv,
    boundary, Q, B, J, U, fq, hsucc, gXF, abp, hU, eDA,
    states, oC, bPs, aBd, hcell⟩ :=
    step.q76 K₀ A₀ hK₀ hA₀ e3m
      he hF hopen hj hji hjR kZ hjF
  have ciH : ∀ a ∈ K.faces, a.card ≤ 3 := fun a ha =>
    K.dta K₀ hK₀ ha
      ((K.convexHull_subset_space ha).trans hKs.subset) cwQ
  have c7n : ∀ a ∈ A.faces, a.card ≤ 2 := fun a ha =>
    A.dta A₀ hA₀ ha
      ((A.convexHull_subset_space ha).trans hAs.subset) bXi
  choose motion aNA using fun i : Fin n => bPs i.val i.isLt
  obtain ⟨L, D, H, hL, hD, hLs, hDs, aIs, rgq, hH, hHi, hHv⟩ :=
    step.acw7 hK ciH A c7n
      order horder aeP zW P (fun k => ⟨(hP k).2.1, (hP k).2.2⟩)
      hsucc boundary fq Q B J
      (fun i => (abp i).2.1) (fun i => (abp i).2.2.1)
      (fun i => (abp i).2.2.2.2.1) (fun i => (abp i).2.2.2.2.2.1)
      U (fun i _ hx => (eDA i hx).1) states motion aNA aBd hcell
  have acw8 := step.acw9 hK ciH A c7n
    order horder aeP zW P (fun k => ⟨(hP k).2.1, (hP k).2.2⟩)
    hsucc boundary fq Q B J (fun i => (abp i).2.1)
    (fun i => (abp i).2.2.2.2.1) (fun i => (abp i).2.2.2.2.2.1)
    U (fun i _ hx => (eDA i hx).1) states motion aNA aBd hcell
  let E : Set (V × V) := {z | z ∈ L.space ∧
    ∃ a ∈ K.faces, a.card ≤ 2 ∧
      (z.1 ∈ convexHull ℝ (a : Set V) ∨ z.2 ∈ convexHull ℝ (a : Set V))}
  have hE : E.Finite := by
    apply acw8.subset
    intro z hz
    have hh := hLs.subset hz.1
    exact ⟨hh.1, hh.2.1, hh.2.2.2, hh.2.2.1, hz.2⟩
  refine ⟨{
    K := K, A := A, a9B := hK, ayU := hKs,
    fyN := ciH, khm := hA, iQ1 := hAK,
    bh4 := hAs, nfT := c7n,
    length := n, order := order, previous := P, boundary := boundary,
    b3o := Q, bYW := B, carrier := J, window := U,
    states := states, initial := states n, motions := motion,
    khn := horder, kho := aeP, mPt := zW,
    eCL := fun k => ⟨(hP k).2.1, (hP k).2.2⟩,
    gTG := hsucc, gTH := fq,
    fuQ := fun i => (abp i).2.1,
    gTI := fun i => (abp i).2.2.1,
    f8m := fun i => (abp i).2.2.2.2.1,
    gTJ := fun i => (abp i).2.2.2.2.2.1,
    bwm := fun i _ hx => (eDA i hx).1,
    khp := oC, dYI := rfl, transitions := aNA,
    stable := aBd, khq := hcell,
    relation := L, locus := D, first := H, exceptional := E,
    q0M := hL, q0N := hD,
    e2e := ?_, q0O := ?_,
    q0P := aIs, q0Q := rgq,
    q0R := hH, q0S := hHi, e2i := hHv,
    iQF := hE, iQX := rfl }⟩
  · simpa only [hKs] using hLs
  · simpa only [hKs] using hDs
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem aH5.mZv
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {aqs a3C : Set E} [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    (old : aH5 e f aqs a3C R) (hf : e5 e f aqs)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ a3C))
    (hin : MapsTo f aqs R) (cW : ∀ x ∈ aqs, f x ∈ frontier R ↔ x ∈ a3C) :
    ∃ D : eka old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i)
      (b : I01 ≃ₜ (D.marks (.inr 2)).space)
      (iG : ↥(oN ×ˢ I01) ≃ₜ
        ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space),
      a.f8 ∧ b.f8 ∧ iG.f8 ∧
      (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
      (∀ t : I01, (D.inverse (b t) : X) = f (a t)) ∧
      (∀ t : I01, (iG ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = b t) ∧
      (∀ j (x : ↥(oN ×ˢ I01)),
        (x : (ℝ × ℝ) × ℝ).1 ∈ alP j ↔
          (iG x : D.sample → ℝ × V3) ∈ (D.marks (.inr j.castSucc)).space) ∧
      ∀ x : ↥(oN ×ˢ I01),
        (iG x : D.sample → ℝ × V3) ∈ (D.marks (.inl true)).space ↔
          (x : (ℝ × ℝ) × ℝ).2 = 0 ∨ (x : (ℝ × ℝ) × ℝ).2 = 1 := by
  classical
  obtain ⟨D⟩ := old.mZw hf he i hball
  obtain ⟨a, b, ha, hb, atC, hgb, kS⟩ := D.mZx hball
  let _ : Fintype D.complex.faces := D.aJU.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.bh6 j).2.1.fintype
  have hAR : f '' old.pieces i ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hin (old.aDw i hx).1
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    obtain ⟨p, q, _, hpq⟩ := hball.brT
    have hfin : (old.pieces i ∩ a3C).Finite := hpq.symm ▸ (Set.toFinite {p, q})
    apply (hfin.image f).subset
    rintro y ⟨⟨x, hx, rfl⟩, hxf⟩
    exact ⟨x, ⟨hx, (cW x (old.aDw i hx).1).mp hxf⟩, rfl⟩
  have afn (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    have h := D.bRa (D.cWk 2) z hz
    simpa only [D.dJx] using h
  choose point hmap n8 using fun p : (D.marks (.inr 2)).vertices ↦
    D.dJc p p.property
  let B (p : (D.marks (.inr 2)).vertices) := D.charts (point p)
  have hB (p : (D.marks (.inr 2)).vertices) :
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space (B p).source ∧
      (D.complex.jZ p).n9 (fun z ↦ B p (D.inverse z)) ∧
      (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
        y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ j : Fin 2, ∀ y ∈ (B p).source,
        y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0 := by
    refine ⟨hmap p, n8 p, D.dJb (point p), ?_⟩
    intro j y hy
    fin_cases j
    · exact (D.gan (point p) y hy).trans and_comm
    · exact (D.gao (point p) y hy).trans and_comm
  obtain ⟨iG, ajU, mJ, aer, rP⟩ := mEd
    D.bEi hAR hAF (fun j : Fin 2 ↦ f '' (D.source j.castSucc).space)
    D.complex D.graph D.b7Y D.homeomorph D.bnB
    D.inverse D.aU4 D.bbs D.marks
    (fun j ↦ (D.bh6 j).1) (fun j ↦ (D.bh6 j).2.2)
    (.inl false) (.inl true) (.inr 2) (fun j : Fin 2 ↦ .inr j.castSucc)
    (D.bRa D.duF) (D.bRa D.dJy) afn
    (fun j ↦ D.bRa (D.cWk j.castSucc)) B (by
      convert hB using 1
      have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
    (fun p ↦ D.gaq (point p)) b hb kS
  exact ⟨D, a, b, iG, ha, hb, ajU, atC, hgb, mJ, aer, rP⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
open dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem j3.actG
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qd R) (hconn : IsConnected R)
    (S : Bool → Set X) (hS : ∀ b, S b ⊆ frontier R)
    (hdis : Disjoint (S false) (S true))
    (f : Bool → V1 × V2 → X)
    (hf : ∀ i, e5 e (f i) source)
    (hfi : ∀ i, InjOn (f i) source) (hfR : ∀ i, MapsTo (f i) source R)
    (aZ8 : ∀ i b, MapsTo (fun z => f i (endpoint b, z)) Q (S b))
    (amm : ∀ b x,
      x ∈ ((fun z => f false (endpoint b, z)) '' Q) ∩
        ((fun z => f true (endpoint b, z)) '' Q) →
      ∃ d : ℝ, 0 < d ∧ ∃ u : P2 → X,
        e5 e u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        InjOn u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        MapsTo u (Icc (-d) d ×ˢ Icc (-d) d) (S b) ∧ u 0 = x ∧
        (∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d,
          u z ∈ (fun w => f false (endpoint b, w)) '' Q ↔ z.2 = 0) ∧
        ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d,
          u z ∈ (fun w => f true (endpoint b, w)) '' Q ↔ z.1 = 0) :
    ∃ g : Bool → V1 × V2 → X,
      (∀ i, e5 e (g i) source ∧ InjOn (g i) source ∧
        MapsTo (g i) source R ∧
        (∀ z ∈ source, g i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        ∀ b z, z ∈ Q → g i (endpoint b, z) = f i (endpoint b, z)) ∧
      ∀ x ∈ g false '' source ∩ g true '' source, x ∈ frontier R →
        ∃ C : aes e (g false '' source) (g true '' source) x true,
          (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
            (C.coordinates z).1.2 = 0 := by
  obtain ⟨s, J, HB, c, a, rim, g, hJ, ha, ha1, hc, hci, hcR, hbase,
    bJs, _, hg⟩ := he.acuS hR hconn f hf hfi hfR
      (fun i b z hz => hS b (aZ8 i b hz))
  have abw (i : Bool) := (hg i).2.2.2.1
  have hgi (i : Bool) := (hg i).2.2.2.2.1
  have hgR (i : Bool) := (hg i).2.2.2.2.2.1
  have blU (i : Bool) := (hg i).2.2.2.2.2.2.1
  have erp (i : Bool) := (hg i).2.2.2.2.2.2.2.1
  have eCl (i : Bool) := (hg i).2.2.2.2.2.2.2.2
  have a5U (i b : Bool) : MapsTo (fun z => g i (endpoint b, z)) Q (S b) := by
    intro z hz
    change g i (endpoint b, z) ∈ S b
    rw [erp i b z hz]
    exact aZ8 i b hz
  have rAL (i b : Bool) : (fun z => g i (endpoint b, z)) '' Q =
      (fun z => f i (endpoint b, z)) '' Q := by
    apply image_congr
    intro z hz
    exact erp i b z hz
  obtain ⟨A, hA, hAs⟩ := J.bJ0 hJ ha
  have hsub : J.space ×ˢ Icc (0 : ℝ) a ⊆ J.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans ha1.le⟩
  have bAO : e5 e c (J.space ×ˢ Icc (0 : ℝ) a) :=
    hAs ▸ hc.restrict_finite A hA (hAs.subset.trans hsub)
  have erA : InjOn c (J.space ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hci.injective
      (a₁ := (⟨x, hx⟩ : J.space ×ˢ Icc (0 : ℝ) 1))
      (a₂ := (⟨y, hy⟩ : J.space ×ˢ Icc (0 : ℝ) 1)) heq)
  let D (i : Bool) := rim i false '' Q ∪ rim i true '' Q
  have hD (i : Bool) : D i ⊆ J.space := by
    rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (hg i).2.1 false hz
    · exact (hg i).2.1 true hz
  have rAM (i b : Bool) : (c '' (D i ×ˢ ({0} : Set ℝ))) ∩ S b =
      (fun z => f i (endpoint b, z)) '' Q :=
    acux S hdis c (rim i)
      (fun b z => f i (endpoint b, z)) ((hg i).2.2.1) (aZ8 i) b
  refine ⟨g, (fun i => ⟨abw i, hgi i, hgR i, blU i, erp i⟩), ?_⟩
  intro x hx hxR
  obtain ⟨b, hb⟩ := acuy S hdis g blU a5U hx hxR
  rw [rAL false b, rAL true b] at hb
  obtain ⟨d, hd, u, hu, hui, huS, hu0, gej, gek⟩ := amm b x hb
  obtain ⟨C, hCR, bao⟩ := he.acuz
    (image_subset_iff.mpr (hgR false)) (image_subset_iff.mpr (hgR true)) (hS b)
    hd u hu hui huS gej gek HB ha c bAO (erA.mono hsub) hbase
    (hcR.mono_left hsub) (fun z hz => bJs z (hsub hz)) (hD false) (hD true)
    (eCl false) (eCl true) (rAM false b) (rAM true b)
  exact hu0 ▸ ⟨C, hCR, bao⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "I" => unitInterval
theorem actO
    {E F : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (hL : L.faces.Finite)
    (B : K.space ≃ₜ L.space) (hB : B.f8)
    (G : I → K.space ≃ₜ K.space)
    (hG : Qh (fun z : I × K.space => G z.1 z.2))
    (hGi : Qh (fun z : I × K.space => (G z.1).symm z.2))
    (hG0 : G 0 = Homeomorph.refl K.space)
    (track : ℝ × E → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ K.space))
    (hvalue : ∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (G t x : E)) :
    ∃ (H : I → L.space ≃ₜ L.space) (ej5 : ℝ × F → F),
      Qh (fun z : I × L.space => H z.1 z.2) ∧
      Qh (fun z : I × L.space => (H z.1).symm z.2) ∧
      H 0 = Homeomorph.refl L.space ∧
      fF ej5 (Icc (0 : ℝ) 1 ×ˢ L.space) ∧
      (∀ t : I, ∀ x : L.space, ej5 ((t : ℝ), x) = (H t x : F)) ∧
      ∀ t : I, ∀ x : K.space, H t (B x) = B (G t x) := by
  let H (t : I) : L.space ≃ₜ L.space := (B.symm.trans (G t)).trans B
  have hH : Qh (fun z : I × L.space => H z.1 z.2) :=
    B.continuous.comp (hG.comp (continuous_fst.prodMk (B.symm.continuous.comp continuous_snd)))
  have hHi : Qh (fun z : I × L.space => (H z.1).symm z.2) :=
    B.continuous.comp (hGi.comp (continuous_fst.prodMk (B.symm.continuous.comp continuous_snd)))
  have hH0 : H 0 = Homeomorph.refl L.space := by
    apply Homeomorph.ext
    intro x
    change B (G 0 (B.symm x)) = x
    rw [hG0]
    exact B.apply_symm_apply x
  obtain ⟨r, hr, aDn⟩ := hB.symm
  obtain ⟨q, hq, abR⟩ := hB
  obtain ⟨J, hJ, hJs⟩ := gel L hL
    (show (0 : ℝ) < 1 by norm_num)
  have hfst : fF (fun z : ℝ × F => z.1) J.space :=
    (J.wY (ContinuousLinearMap.fst ℝ ℝ F).toContinuousAffineMap).afb hJ
  have hsnd : fF (fun z : ℝ × F => z.2) J.space :=
    (J.wY (ContinuousLinearMap.snd ℝ ℝ F).toContinuousAffineMap).afb hJ
  have eCr : fF (fun z : ℝ × F => r z.2) J.space :=
    hr.comp hsnd (fun z hz => (hJs.subset hz).2)
  have apA := hfst.prod_mk eCr
  have hmaps : MapsTo (fun z : ℝ × F => (z.1, r z.2)) J.space
      (Icc (0 : ℝ) 1 ×ˢ K.space) := by
    intro z hz
    have hzL := (hJs.subset hz).2
    refine ⟨(hJs.subset hz).1, ?_⟩
    change r z.2 ∈ K.space
    rw [← aDn ⟨z.2, hzL⟩]
    exact (B.symm ⟨z.2, hzL⟩).property
  have c31 : fF (fun z : ℝ × F => track (z.1, r z.2)) J.space :=
    bnK.comp apA hmaps
  have actP : MapsTo (fun z : ℝ × F => track (z.1, r z.2)) J.space K.space := by
    intro z hz
    have hz' := hJs.subset hz
    change track (z.1, r z.2) ∈ K.space
    rw [← aDn ⟨z.2, hz'.2⟩, hvalue ⟨z.1, hz'.1⟩]
    exact (G ⟨z.1, hz'.1⟩ (B.symm ⟨z.2, hz'.2⟩)).property
  refine ⟨H, (fun z => q (track (z.1, r z.2))), hH, hHi, hH0,
    hJs ▸ hq.comp c31 actP, ?_, ?_⟩
  · intro t x
    change q (track ((t : ℝ), r x)) = (H t x : F)
    rw [← aDn x, hvalue t, ← abR]
    rfl
  · intro t x
    change B (G t (B.symm (B x))) = B (G t x)
    rw [B.symm_apply_apply]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "E" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable def aes.kse
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b) (r c : ℝ) : Qa X E :=
  (C.chart.trans C.coordinates).transHomeomorph (bh9.d0I r c)
theorem aes.acs6
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b) (r c : ℝ) (i : ι) :
    k7 ((e i).symm.trans (C.kse r c))
      ((e i).symm.trans (C.kse r c)).source := by
  have h := ((aTW V3 _).mp (C.compatible i)).1
  have z8 := C.bwO.comp h
  have hflat := ((aTW E _).mp
    (bh9.acs7 r c)).1
  have hh := hflat.comp z8
  simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source] at hh
  simpa only [kse, OpenPartialHomeomorph.transHomeomorph_eq_trans,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
    preimage_inter, preimage_comp, inter_assoc, Function.comp_assoc] using hh
theorem acsY
    {D X ι : Type*} [Qc D] [Qe ℝ D] [Qg D]
    [Qb X] {e : ι → Qa X V3} {S T S' : Set X} {y : X}
    (C : aes e S T y false) (r c : ℝ)
    (hS : ∀ z ∈ (C.chart.trans C.coordinates).target,
      (C.chart.trans C.coordinates).symm z ∈ S' ↔
        (bh9.d0I r c z).2 = 0)
    (K : SimplicialComplex ℝ D) {g : D → X} {p q : D}
    (hpq : ({p, q} : Finset D) ∈ K.faces) (hp : g p ∉ S') (hq : g q ∉ S')
    (k9 : ∀ t ∈ K.faces, ({p, q} : Finset D) ⊆ t →
      MapsTo g (convexHull ℝ (t : Set D)) (C.chart.trans C.coordinates).source ∧
      ∃ A : D →ᴬ[ℝ] E,
        EqOn ((bh9.d0I r c) ∘ (C.chart.trans C.coordinates) ∘ g) A
          (convexHull ℝ (t : Set D))) :
    (S' ∩ (g '' convexHull ℝ ({p, q} : Set D))).Finite ∧
      apP e S' K g {p, q} := by
  apply acs8 K hpq (C.kse r c)
    (C.acs6 r c) ?_ hp hq k9
  intro z hz
  have hh := hS ((C.chart.trans C.coordinates) z)
    ((C.chart.trans C.coordinates).map_source hz)
  change z ∈ S' ↔
    (bh9.d0I r c ((C.chart.trans C.coordinates) z)).2 = 0
  simpa only [(C.chart.trans C.coordinates).left_inv hz] using hh
end PoincareMT.aY
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem acji {A : Type*} (S : Set A)
    {d : ℝ} (hd : 0 < d) (v : ℝ) :
    (fun z : A × ℝ => (z.1,d*z.2)) '' (S ×ˢ Ioo (-v) v) =
      S ×ˢ Ioo (-(d*v)) (d*v) := by
  apply Subset.antisymm
  · rintro _ ⟨z,⟨hz,ht⟩,rfl⟩
    exact ⟨hz,by nlinarith [mul_lt_mul_of_pos_left ht.1 hd],
      mul_lt_mul_of_pos_left ht.2 hd⟩
  · rintro ⟨z,t⟩ ⟨hz,ht⟩
    refine ⟨(z,t/d),⟨hz,?_,?_⟩,?_⟩
    · exact (lt_div_iff₀ hd).mpr (by nlinarith [ht.1])
    · exact (div_lt_iff₀ hd).mpr (by nlinarith [ht.2])
    · exact Prod.ext rfl (mul_div_cancel₀ _ hd.ne')
theorem rxk {X A : Type*} {f g : A × ℝ → X}
    {d : ℝ} (hd : 0 < d) (hmap : ∀ z, g z = f (z.1,d*z.2))
    (S : Set A) (v : ℝ) :
    g '' (S ×ˢ Ioo (-v) v) = f '' (S ×ˢ Ioo (-(d*v)) (d*v)) := by
  rw [show g = f ∘ (fun z => (z.1,d*z.2)) from funext hmap,
    image_comp,acji S hd v]
theorem acjj
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U : Set X} {j : V2 → X}
    (P : uY e R j) (F : V2 × ℝ → X)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a)
    (hPU : MapsTo P.map (Disk ×ˢ I) U)
    (hmark : ∀ z ∈ Rim, ∀ t ∈ I, P.map (z,t) = F (z,a*t))
    (hopen : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-v) v))) ∧
      IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-v) v)))) :
    ∃ Q : uY e R j,
      (∀ z, Q.map z = P.map (z.1,(d/a)*z.2)) ∧
      MapsTo Q.map (Disk ×ˢ I) U ∧
      Q.map '' (Disk ×ˢ I) ⊆ P.map '' (Disk ×ˢ I) ∧
      (∀ z ∈ Rim, ∀ t ∈ I, Q.map (z,t) = F (z,d*t)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (Q.map '' (Disk ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (Q.map '' (Rim ×ˢ Ioo (-v) v))) := by
  have hq : 0 < d/a := div_pos hd ha
  have hq1 : d/a ≤ 1 := (div_le_one ha).mpr hda
  have htime (t : ℝ) (ht : t ∈ I) : (d/a)*t ∈ I := by
    constructor <;> nlinarith [ht.1,ht.2]
  obtain ⟨Q,hQ⟩ := P.mKK hq hq1
  refine ⟨Q,hQ,?_,?_,?_,?_⟩
  · intro z hz
    rw [hQ z]
    exact hPU ⟨hz.1,htime z.2 hz.2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(z.1,(d/a)*z.2),⟨hz.1,htime z.2 hz.2⟩,(hQ z).symm⟩
  · intro z hz t ht
    rw [hQ (z,t),hmark z hz _ (htime t ht)]
    congr 2
    field_simp
  · intro v hv hv1
    have hqv : 0 < (d/a)*v := mul_pos hq hv
    have hqv1 : (d/a)*v ≤ 1 := by nlinarith
    obtain ⟨hR,hF⟩ := hopen _ hqv hqv1
    rw [rxk hq hQ Disk v,rxk hq hQ Rim v]
    exact ⟨hR,hF⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem rwG
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a : ℝ} (ha : 0 < a) (hap : a < p / 2) :
    e5 e aFE (Q ×ˢ Icc a (p - a)) := by
  obtain ⟨K, hK, hKS⟩ := dvh
    (a := a) (b := p - a) (by linarith)
  have hsub : K.space ⊆ Q ×ˢ Icc (0 : ℝ) p := by
    rw [hKS]
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h := (achX hd phi jw F).restrict_finite
    K hK hsub
  rwa [hKS] at h
end PoincareMT.aY
end
section
open Set Metric Geometry Filter
open scoped Topology
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem gWY (p : (T.marked 2).vertices)
    (ah0 : (T.inverse p : X) ∈ frontier R) :
    ∃ f : (T.index → ℝ × V3) → P2,
      ((T.marked 1).jZ p).n9 f ∧
      InjOn f ((T.marked 1).jZ p).space ∧
      f p ∈ interior (f '' ((T.marked 1).jZ p).space) ∧
      ∀ x, f x = ((T.chart (T.aS5 p) (T.inverse x)).1.2,
        (T.chart (T.aS5 p) (T.inverse x)).2) := by
  classical
  let H := T.chart (T.aS5 p)
  let S := (T.marked 1).jZ p
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.arG 2 p.property
  have nik := T.ambient.vertices_subset_space hpK
  have hpH : (T.inverse p : X) ∈ H.source := T.bKr p
    ((T.ambient.jZ p).vertices_subset_space
      ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        using (show {p.val} ∈ T.ambient.faces from hpK)⟩)
  have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
    rcases T.duS (T.aS5 p) with ⟨lU, _⟩ | ⟨kF, _⟩
    · exact False.elim (ah0.2 (lU hpH))
    · exact kF
  let ell : C3 →L[ℝ] ℝ :=
    { toFun := fun z => z.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let rho : C3 →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let a : P2 →L[ℝ] C3 :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have cW := H.aN7 ell.toContinuousAffineMap hell kF
  let x0 : frontier R := ⟨T.inverse p, ah0⟩
  obtain ⟨q, hqs, _, abR, _⟩ := H.ftk
    ell.toContinuousAffineMap cW a.toContinuousAffineMap rho.toContinuousAffineMap
    (fun _ => rfl) (by
      intro z hz
      change ((0, z.1.2), z.2) = z
      exact Prod.ext (Prod.ext hz.symm rfl) rfl)
    (fun _ => rfl) x0
  have ktT : S ≤ T.ambient.jZ p :=
    fun _ hs => ⟨T.arG 1 hs.1, T.arG 1 hs.2⟩
  have cYx : S ≤ T.marked 1 := fun _ hs => hs.1
  have hSK : S.space ⊆ T.ambient.space :=
    SimplicialComplex.zV (cYx.trans (T.arG 1))
  have hSS : MapsTo (fun x => (T.inverse x : X)) S.space H.source :=
    fun _ hx => T.bKr p (SimplicialComplex.zV ktT hx)
  have hSF : MapsTo (fun x => (T.inverse x : X)) S.space (frontier R) :=
    fun _ hx => (T.c50 (hSK hx)).mpr
      (SimplicialComplex.zV cYx hx)
  let f : (T.index → ℝ × V3) → P2 := fun x => rho (H (T.inverse x))
  have hf : S.n9 f :=
    (show S.n9 (fun x => H (T.inverse x)) from
      fun t ht => T.bBx p t (ktT ht)).postcomp rho.toContinuousAffineMap
  have hfi : InjOn f S.space := by
    intro x hx y hy hxy
    change ((H (T.inverse x)).1.2, (H (T.inverse x)).2) =
      ((H (T.inverse y)).1.2, (H (T.inverse y)).2) at hxy
    have amE := (cW.apply_mem_iff (hSS hx)).mpr (hSF hx)
    have hyzero := (cW.apply_mem_iff (hSS hy)).mpr (hSF hy)
    apply T.star_injective p (SimplicialComplex.zV ktT hx)
      (SimplicialComplex.zV ktT hy)
    exact Prod.ext (Prod.ext (amE.trans hyzero.symm)
      (congrArg (fun z : P2 => z.1) hxy)) (congrArg (fun z : P2 => z.2) hxy)
  have hpB : (p : T.index → ℝ × V3) ∈ (T.marked 1).vertices :=
    (SimplicialComplex.fux (T.arG 1) hpK).mp
      ((T.c50 nik).mp ah0)
  obtain ⟨r, hr, hrS⟩ := (T.marked 1).b3e
    (T.aDd 1) hpB
  have hFp : T.graph x0 = (p : T.index → ℝ × V3) := by
    change T.graph (T.inverse p) = _
    rw [T.inverse_eq ⟨p, nik⟩, ← T.dFC (T.model.symm ⟨p, nik⟩),
      T.model.apply_symm_apply]
  have hF : Qh (fun x : frontier R => T.graph x) :=
    T.b7Y.comp continuous_subtype_val
  have hN : (fun x : frontier R => T.graph x) ⁻¹' S.space ∈ 𝓝 x0 := by
    have hb : ball (p : T.index → ℝ × V3) r ∈ 𝓝 (T.graph x0) := by
      rw [hFp]
      exact ball_mem_nhds _ hr
    apply Filter.mem_of_superset (hF.continuousAt.preimage_mem_nhds hb)
    intro x hx
    exact hrS ⟨T.bh4.symm.subset ⟨x, x.property, rfl⟩, hx⟩
  have hpq : x0 ∈ q.source := by
    rw [hqs]
    exact hpH
  have aEo : q x0 ∈ interior (q '' ((fun x : frontier R => T.graph x) ⁻¹' S.space)) :=
    mem_interior_iff_mem_nhds.mpr (q.image_mem_nhds hpq hN)
  have himage : q '' ((fun x : frontier R => T.graph x) ⁻¹' S.space) ⊆ f '' S.space := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC : (x : X) ∈ T.neighborhood := T.rET x.property
    have hFx : (T.model ⟨x, hxC⟩ : T.index → ℝ × V3) = T.graph x :=
      T.dFC ⟨x, hxC⟩
    have hInv : (T.inverse (T.graph x) : X) = (x : X) := by
      rw [← hFx, T.inverse_eq (T.model ⟨x, hxC⟩), T.model.symm_apply_apply]
    refine ⟨T.graph x, hx, ?_⟩
    change rho (H (T.inverse (T.graph x))) = q x
    rw [hInv, abR]
    rfl
  refine ⟨f, hf, hfi, ?_, fun _ => rfl⟩
  have hint := interior_mono himage aEo
  simpa only [abR, ContinuousLinearMap.coe_toContinuousAffineMap, x0, f, S] using hint
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem acgP
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hsB : s ∉ (T.marked 1).faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    MapsTo (fun x => (T.inverse x : X))
      (T.ambient.m6 s).space (interior R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  let N := T.ambient.m6 s
  let c := s.centroid ℝ id
  have hNK : N.space ⊆ T.ambient.space :=
    (SimplicialComplex.zV (T.ambient.bbp s)).trans
      T.ambient.azA.aaN.subset
  have hcN : c ∈ N.space := N.vertices_subset_space
    (T.ambient.blJ (T.arG 2 hs))
  have oD : N.space ∩ (T.marked 1).space = ∅ := by
    calc
      N.space ∩ (T.marked 1).space = ((T.marked 1).m6 s).space :=
        T.ambient.aQO (T.marked 1) (T.arG 1) s
      _ = ∅ := (T.marked 1).bh1
        ((T.marked 2).nonempty_of_mem_faces hs) hsB
  have ab8 : N.jZ c = N :=
    T.ambient.bpt (T.arG 2 hs)
  have hcv : StarConvex ℝ c N.space := by
    have h := N.gWB {c} (p := c) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [N.bUL, ab8] using h
  have hgc : ContinuousOn (fun x => (T.inverse x : X)) N.space :=
    continuous_subtype_val.comp_continuousOn (T.b6b.mono hNK)
  have hconn := (hcv.isPathConnected hcN).isConnected.isPreconnected.image
    (fun x => (T.inverse x : X)) hgc
  have hcD : c ∈ (T.marked 2).space := (T.marked 2).convexHull_subset_space hs
    (s.centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces hs))
  obtain ⟨acgQ, hjc⟩ := T.i0m hcD
  have hcR : (T.inverse c : X) ∈ R := hjc ▸ T.dKe acgQ
  have ey5 : (T.inverse c : X) ∈ interior R := by
    apply (mem_interior_iff_notMem_frontier hcR).mpr
    intro hcB
    exact oD.subset ⟨hcN, (T.c50 (hNK hcN)).mp hcB⟩
  have hdisjoint : Disjoint (frontier (interior R))
      ((fun x => (T.inverse x : X)) '' N.space) := by
    apply disjoint_left.mpr
    rintro _ hxB ⟨x, hx, rfl⟩
    exact oD.subset ⟨hx, (T.c50 (hNK hx)).mp
      (frontier_interior_subset hxB)⟩
  have hsub := hconn.aTT isOpen_interior hdisjoint
    ⟨T.inverse c, ⟨c, hcN, rfl⟩, ey5⟩
  exact fun x hx => hsub ⟨x, hx, rfl⟩
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem acgK
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) : ∃ p ∈ s, (T.inverse p : X) ∈ interior R := by
  have hsK := T.arG 2 hs
  have fyx : s ∉ (T.marked 3).faces := by
    intro h
    have hbound := T.i0k h
    omega
  obtain ⟨p, hps, hpQ⟩ := SimplicialComplex.gRA
    (T.arG 3) (T.cWv 3) hsK fyx
  have hpD : p ∈ (T.marked 2).space := (T.marked 2).subset_space hs hps
  have hpK : p ∈ T.ambient.space := T.ambient.subset_space hsK hps
  have hpB : p ∉ (T.marked 1).space := by
    intro h
    exact hpQ (T.gX7 ▸ ⟨hpD, h⟩)
  obtain ⟨nbO, hjp⟩ := T.i0m hpD
  have hpR : (T.inverse p : X) ∈ R := hjp ▸ T.dKe nbO
  refine ⟨p, hps, (mem_interior_iff_notMem_frontier hpR).mpr ?_⟩
  intro ah0
  apply hpB
  rw [T.bh4]
  refine ⟨T.inverse p, ah0, ?_⟩
  rw [T.inverse_eq ⟨p, hpK⟩, ← T.dFC (T.model.symm ⟨p, hpK⟩),
    T.model.apply_symm_apply]
theorem acgL
    {t : Finset (T.index → ℝ × V3)} (ht : t ∈ T.ambient.faces)
    {x : T.index → ℝ × V3} (hx : x ∈ convexHull ℝ (t : Set _))
    (hxI : (T.inverse x : X) ∈ interior R) : t ∈ (T.marked 0).faces := by
  have hxK : x ∈ T.ambient.space := T.ambient.convexHull_subset_space ht hx
  have hg : Qf (fun y => (T.inverse y : X)) T.ambient.space :=
    continuous_subtype_val.comp_continuousOn T.b6b
  have hpre : (fun y => (T.inverse y : X)) ⁻¹' interior R ∈ 𝓝[T.ambient.space] x :=
    (hg x hxK).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hxI)
  apply SimplicialComplex.acbA (T.arG 0) ht hx
  filter_upwards [hpre, self_mem_nhdsWithin] with y hy hyK
  exact (T.ejJ hyK).mp (interior_subset hy)
theorem kpF
    {s t : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) (ht : t ∈ T.ambient.faces) (hst : s ⊆ t) :
    t ∈ (T.marked 0).faces := by
  obtain ⟨p, hps, hpI⟩ := T.acgK hs hscard
  exact T.acgL ht
    (subset_convexHull ℝ _ (hst hps)) hpI
open Classical in
theorem acgM
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    let : Fintype (T.marked 0).faces := (T.aDd 0).fintype
    (T.marked 0).m6 s = T.ambient.m6 s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 0).faces := (T.aDd 0).fintype
  exact T.ambient.kmq
    (T.marked 0) (T.arG 0) s
    (fun t ht hst => T.kpF hs hscard ht hst)
open Classical in
theorem rt8
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ (T.marked 0).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 0).faces := (T.aDd 0).fintype
  change (T.ambient.m6 s).space ⊆ (T.marked 0).space
  rw [← T.acgM hs hscard]
  exact (SimplicialComplex.zV ((T.marked 0).bbp s)).trans
    (T.marked 0).azA.aaN.subset
end PoincareMT.aY.aoJ
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
abbrev ayD (P : Qi K.vertices)
    (D : Qi (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex)) :=
  {s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet //
    s.val ∉ D.edgeSet}
theorem rDm
    [Fintype K.aaB.faces]
    (P : Qi K.vertices)
    (D : Qi (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    (⋃ s : ayD K P D,
      cNa K (aGU K P k9 s.val)) =
      K.aaB.aH1 (geM K P D k9) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨dKx K P k9 (Sum.inr s.val),
      ⟨s.val, s.property, rfl⟩, hs⟩
  · intro hx
    obtain ⟨z, ⟨s, hs, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
theorem ng0
    [Fintype K.aaB.faces]
    (P : Qi K.vertices)
    (D : Qi (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Pairwise (fun s t : ayD K P D ↦
      Disjoint (cNa K (aGU K P k9 s.val))
        (cNa K (aGU K P k9 t.val))) := by
  intro s t hst
  exact acC4 K P k9 s.val t.val
    (fun h ↦ hst (Subtype.ext h))
abbrev aDK (P : Qi K.vertices)
    (D : Qi (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex)) :=
  ayD K P D × Fin 2
section Construction
variable [Fintype K.aaB.faces]
  (P : Qi K.vertices)
  (D : Qi (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
noncomputable def bNO
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val))
    (h : aDK K P D → E → ℝ)
    [Fintype (ayD K P D)] : Set (E × (aDK K P D → ℝ)) :=
  cXf h
    (K.aaB.aH1 (b3T K P D hD k9))
    (fun i ↦ (B i.1).piece i.2) Finset.univ
noncomputable def c6c
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val))
    (h : aDK K P D → E → ℝ)
    [Fintype (ayD K P D)] : Set (E × (aDK K P D → ℝ)) :=
  d0Q h
    (K.aaB.bez (b3T K P D hD k9))
    (fun i ↦ (B i.1).rim i.2) (fun i ↦ (B i.1).aJb i.2)
    (fun i ↦ (B i.1).gZK i.2) (fun i ↦ (B i.1).gZL i.2) Finset.univ
theorem ng3
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val)) :
    Pairwise (fun i j : aDK K P D ↦
      Disjoint ((B i.1).aJb i.2) ((B j.1).aJb j.2)) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ hne
  by_cases hst : s = t
  · subst t
    apply (B s).acC5
    exact fun hij ↦ hne (Prod.ext rfl hij)
  · exact (ng0 K P D k9 hst).mono
      ((B s).gZB i |>.trans ((B s).d0O i))
      ((B t).gZB j |>.trans ((B t).d0O j))
theorem rDn
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val)) :
    (⋃ i : aDK K P D, (B i.1).piece i.2) =
      K.aaB.aH1 (geM K P D k9) := by
  rw [← rDm K P D k9]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨s, i⟩, hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨s, (B s).d0O i hx⟩
  · intro hx
    obtain ⟨s, hx⟩ := mem_iUnion.mp hx
    rw [← (B s).dQt] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨(s, 0), hx⟩
    · exact mem_iUnion.mpr ⟨(s, 1), hx⟩
theorem acC6
    [Fintype (ayD K P D)]
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (dhB : D.IsTree) :
    ∃ (B : ∀ s : ayD K P D,
        aQc K (aGU K P k9 s.val))
      (h : aDK K P D → E → ℝ),
      (∀ i, fF (h i) ((B i.1).piece i.2)) ∧
      (∀ i x, x ∈ (B i.1).piece i.2 →
        h i x ∈ Icc 0 1 ∧ (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) ∧
      c8 (ℝ × ℝ) (bNO K P D hD k9 B h)
        (c6c K P D hD k9 B h) ∧
      fF Prod.fst (bNO K P D hD k9 B h) ∧
      Prod.fst '' bNO K P D hD k9 B h =
        K.aaB.aH1 (b3T K P D hD k9) ∪
          K.aaB.aH1 (geM K P D k9) := by
  classical
  let B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val) :=
    fun s ↦ Classical.choice (acC7 K hpure k9 abz
      (aGU K P k9 s.val))
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, ht⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have hbase := acC8 K hpure k9 abz P D hD dhB
  have hdb : ∀ i : aDK K P D, (B i.1).aJb i.2 ⊆
      K.aaB.bez (b3T K P D hD k9) := by
    intro i
    exact rDo K P D hD k9 i.1.val i.1.property
      ((B i.1).coface i.2) ((B i.1).cdA i.2)
  obtain ⟨h, hh, hz, aj9, r8, himage⟩ := rDp hbase
    (fun i : aDK K P D ↦ (B i.1).disk i.2)
    (fun i ↦ (B i.1).rC2 hbound k9 i.2) hdb
    (fun i ↦ (B i.1).rDq i.2)
    (fun i ↦ (B i.1).acC9 hbound i.2)
    (ng3 K P D k9 B)
  refine ⟨B, h, hh, hz, aj9, r8, ?_⟩
  exact himage.trans (congrArg (_ ∪ ·) (rDn K P D k9 B))
theorem ktn
    [Fintype (ayD K P D)]
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val))
    (h : aDK K P D → E → ℝ) :
    Prod.fst '' bNO K P D hD k9 B h =
      K.aaB.aH1 (aT4 K P hP)ᶜ := by
  unfold bNO
  rw [nhu]
  simp only [Finset.mem_univ, iUnion_true]
  rw [rDn,
    acDa K P hP D hD hbound k9]
theorem rDb
    [Fintype (ayD K P D)]
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (B : ∀ s : ayD K P D,
      aQc K (aGU K P k9 s.val))
    (h : aDK K P D → E → ℝ)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 → (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    {p q : E × (aDK K P D → ℝ)}
    (hp : p ∈ bNO K P D hD k9 B h)
    (hq : q ∈ bNO K P D hD k9 B h) :
    p.1 = q.1 ↔ p = q ∨ ∃ s : ayD K P D, ∃ x,
      x ∈ buD K (aGU K P k9 s.val)
        ((B s).ends 0) ((B s).ends 1) ∧
      ((p = a1b h (s, 0) x ∧ q = a1b h (s, 1) x) ∨
        (p = a1b h (s, 1) x ∧ q = a1b h (s, 0) x)) := by
  constructor
  · intro hpq
    change p ∈ cXf h _ _ Finset.univ at hp
    change q ∈ cXf h _ _ Finset.univ at hq
    rcases hp with ⟨x, hx, rfl⟩ | hp
    · rcases hq with ⟨y, hy, rfl⟩ | hq
      · change x = y at hpq
        exact Or.inl (congrArg (aWP (ι := aDK K P D)) hpq)
      · obtain ⟨i, _, y, hy, rfl⟩ := mem_iUnion₂.mp hq
        change x = y at hpq
        subst y
        have ha := (aQc.kta K P D hD hbound
          k9 i.1.val i.1.property (B i.1) i.2).subset ⟨hy, hx⟩
        exact Or.inl ((dKw h i x x).mpr
          ⟨rfl, (hz i x hy).mpr ha⟩).symm
    · obtain ⟨i, _, x, hx, rfl⟩ := mem_iUnion₂.mp hp
      rcases hq with ⟨y, hy, rfl⟩ | hq
      · change x = y at hpq
        subst y
        have ha := (aQc.kta K P D hD hbound
          k9 i.1.val i.1.property (B i.1) i.2).subset ⟨hx, hy⟩
        exact Or.inl ((dKw h i x x).mpr
          ⟨rfl, (hz i x hx).mpr ha⟩)
      · obtain ⟨j, _, y, hy, rfl⟩ := mem_iUnion₂.mp hq
        change x = y at hpq
        subst y
        obtain ⟨s, i⟩ := i
        obtain ⟨t, j⟩ := j
        by_cases hst : s = t
        · subst t
          fin_cases i <;> fin_cases j
          · exact Or.inl rfl
          · exact Or.inr ⟨s, x, (B s).gZI.subset ⟨hx, hy⟩,
              Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨s, x, (B s).gZI.subset ⟨hy, hx⟩,
              Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl rfl
        · exact (Set.disjoint_left.mp
            (ng0 K P D k9 hst)
            ((B s).d0O i hx) ((B t).d0O j hy)).elim
  · rintro (rfl | ⟨s, x, _, h | h⟩)
    · rfl
    · rw [h.1, h.2]; rfl
    · rw [h.1, h.2]; rfl
end Construction
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qe ℝ E]
  [Qg E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem rCY
    (s : Finset E) {x : E} (hx : x ∈ (K.m6 s).space) :
    ∃ t ∈ K.faces, s ⊆ t ∧ x ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨q, hq, hxq⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha, q7, hchain, heq⟩ :=
    (K.bD8 q).mp hq.1
  obtain ⟨t, ht, hmax⟩ := a.exists_max_image Finset.card ha
  have hsub (u : Finset E) (hu : u ∈ a) : u ⊆ t := by
    rcases hchain u hu t ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax u hu)).symm.subset
  have hct : t.centroid ℝ id ∈ q := heq.symm ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩
  obtain ⟨v, hv, hsv, hvct⟩ := hq.2 _ hct
  have hvt : v = t := congrArg Subtype.val
    (K.aGt (show (⟨v, hv⟩ : K.faces).val.centroid ℝ id =
      (⟨t, q7 t ht⟩ : K.faces).val.centroid ℝ id from hvct))
  refine ⟨t, q7 t ht, hvt ▸ hsv, ?_⟩
  apply (convexHull_min ?_ (convex_convexHull ℝ _)) hxq
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
  exact convexHull_mono (hsub u hu)
    (u.centroid_mem_convexHull (K.nonempty_of_mem_faces (q7 u hu)))
theorem rCZ
    {s q : Finset E} (hs : s ∈ K.faces) (hq : q ∈ K.aaB.faces)
    (aWL : s.centroid ℝ id ∈ q) :
    ∃ t ∈ K.faces, s ⊆ t ∧ convexHull ℝ (q : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨a, ha, q7, hchain, heq⟩ :=
    (K.bD8 q).mp hq
  obtain ⟨t, ht, hmax⟩ := a.exists_max_image Finset.card ha
  have hsub (u : Finset E) (hu : u ∈ a) : u ⊆ t := by
    rcases hchain u hu t ht with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax u hu)).symm.subset
  obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp (heq ▸ aWL)
  have hvs : v = s := congrArg Subtype.val
    (K.aGt (show (⟨v, q7 v hv⟩ : K.faces).val.centroid ℝ id =
      (⟨s, hs⟩ : K.faces).val.centroid ℝ id from hvc))
  refine ⟨t, q7 t ht, hvs ▸ hsub v hv, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
  exact convexHull_mono (hsub u hu)
    (u.centroid_mem_convexHull (K.nonempty_of_mem_faces (q7 u hu)))
end Geometry.SimplicialComplex
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  [Fintype K.aaB.faces]
theorem acB5
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (B : aQc K e) :
    cNa K e ⊆ convexHull ℝ ((B.coface 0).val : Set E) ∪
      convexHull ℝ ((B.coface 1).val : Set E) := by
  intro x hx
  obtain ⟨q, hq, hcq, hxq⟩ :=
    K.aaB.rCY
      {(aRC K e).val} hx
  obtain ⟨t, ht, het, hqt⟩ := K.rCZ
    e.property.1 hq (hcq (Finset.mem_singleton_self _))
  obtain ⟨u, hu, htu, huc⟩ := hpure t ht
  have hxu := convexHull_mono htu (hqt hxq)
  have hset : {v : Finset E | v ∈ K.faces ∧ v.card = 3 ∧
      e.val.map (Function.Embedding.subtype _) ⊆ v} =
      {(B.coface 0).val, (B.coface 1).val} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · rintro v (rfl | rfl)
      · exact ⟨(B.coface 0).property.1, (B.coface 0).property.2, B.cdA 0⟩
      · exact ⟨(B.coface 1).property.1, (B.coface 1).property.2, B.cdA 1⟩
    · rw [Set.ncard_pair (fun h ↦ B.e5z (Subtype.ext h)),
        k9 _ e.property.1 (by simpa using e.property.2)]
    · exact Set.toFinite _
  have b0n := hset.subset ⟨hu, huc, het.trans htu⟩
  rcases b0n with h | h
  · exact Or.inl (h ▸ hxu)
  · exact Or.inr (h ▸ hxu)
theorem rC0
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    cNa K e ∩ segment ℝ a.val b.val = buD K e a b := by
  have hsplit : segment ℝ a.val b.val =
      segment ℝ (aRC K e).val a.val ∪
        segment ℝ (aRC K e).val b.val := by
    rw [gZz K e heq, segment_eq_image_lineMap,
      segment_symm ℝ (AffineMap.lineMap a.val b.val (1 / 2 : ℝ)) a.val]
    have hleft : segment ℝ a.val (AffineMap.lineMap a.val b.val (1 / 2 : ℝ)) =
        AffineMap.lineMap a.val b.val '' Icc (0 : ℝ) (1 / 2) := by
      rw [← segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2),
        image_segment, AffineMap.lineMap_apply_zero]
    have hright : segment ℝ (AffineMap.lineMap a.val b.val (1 / 2 : ℝ)) b.val =
        AffineMap.lineMap a.val b.val '' Icc (1 / 2 : ℝ) 1 := by
      rw [← segment_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1),
        image_segment, AffineMap.lineMap_apply_one]
    rw [hleft, hright, ← image_union]
    congr 1
    ext r
    simp only [mem_Icc, mem_union]
    constructor
    · intro h
      by_cases hr : r ≤ 1 / 2
      · exact Or.inl ⟨h.1, hr⟩
      · exact Or.inr ⟨le_of_not_ge hr, h.2⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  rw [hsplit, inter_union_distrib_left,
    (gZA K e a (by simp [heq])).1,
    (gZA K e b (by simp [heq])).1,
    ← ngR K e heq]
theorem aQc.rC1
    {e : Edge K.lJ.toPreAbstractSimplicialComplex}
    (B : aQc K e) :
    convexHull ℝ ((B.coface 0).val : Set E) ∩
        convexHull ℝ ((B.coface 1).val : Set E) =
      convexHull ℝ (e.val.map (Function.Embedding.subtype _) : Set E) := by
  have hne : (B.coface 0).val ≠ (B.coface 1).val :=
    fun h ↦ B.e5z (Subtype.ext h)
  have hi : (B.coface 0).val ∩ (B.coface 1).val ≠ (B.coface 0).val := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le
      (h ▸ Finset.inter_subset_right) (by rw [(B.coface 0).property.2,
        (B.coface 1).property.2]))
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hi⟩)
  have heq : e.val.map (Function.Embedding.subtype _) =
      (B.coface 0).val ∩ (B.coface 1).val := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.subset_inter (B.cdA 0) (B.cdA 1))
    rw [Finset.card_map, e.property.2]
    rw [(B.coface 0).property.2] at hlt
    omega
  rw [K.convexHull_inter_convexHull (B.coface 0).property.1 (B.coface 1).property.1,
    ← Finset.coe_inter, ← heq]
theorem acB6
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    bVo K e t ⊆ convexHull ℝ (t : Set E) := by
  intro x hx
  obtain ⟨q, hq, hcq, hxq⟩ :=
    K.aaB.rCY
      {(aRC K e).val, t.centroid ℝ id} hx
  obtain ⟨u, hu, htu, hqu⟩ := K.rCZ
    ht hq (hcq (by simp))
  have cL4 : t = u := Finset.eq_of_subset_of_card_le htu (by rw [htc]; exact hbound u hu)
  exact cL4.symm ▸ hqu hxq
theorem aQc.acB7
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {e : Edge K.lJ.toPreAbstractSimplicialComplex}
    (B : aQc K e) (i : Fin 2) :
    B.piece i ⊆ convexHull ℝ ((B.coface i).val : Set E) := by
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, htc⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq htc
  let bridge := buD K e (B.ends 0) (B.ends 1)
  have hc := (B.disk i).qWk
    (show bridge ⊆ B.outer i ∪ bridge from subset_union_right)
  have hclosure : closure (B.piece i \ bridge) = B.piece i :=
    (B.disk i).kfP subset_union_right
  have u6 : convexHull ℝ (e.val.map (Function.Embedding.subtype _) : Set E) =
      segment ℝ (B.ends 0).val (B.ends 1).val := by
    simp only [B.bEn, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  have hpair : Pairwise (fun j k : Fin 2 ↦
      convexHull ℝ ((B.coface j).val : Set E) ∩
        convexHull ℝ ((B.coface k).val : Set E) ⊆
          segment ℝ (B.ends 0).val (B.ends 1).val) := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact (B.rC1 K).trans u6 |>.subset
    · rw [inter_comm]
      exact (B.rC1 K).trans u6 |>.subset
    · exact (hjk rfl).elim
  have hcover : B.piece i \ bridge ⊆ ⋃ j : Fin 2,
      convexHull ℝ ((B.coface j).val : Set E) := by
    intro x hx
    rcases acB5 K hpure k9 e B
      (B.d0O i hx.1) with h | h
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩
  have kO : Disjoint (B.piece i \ bridge)
      (segment ℝ (B.ends 0).val (B.ends 1).val) := by
    apply disjoint_left.mpr
    intro x hx he
    exact hx.2 ((rC0 K e B.bEn).subset
      ⟨B.d0O i hx.1, he⟩)
  obtain ⟨j, hj⟩ := hc.eh6
    (fun j : Fin 2 ↦ convexHull ℝ ((B.coface j).val : Set E))
    (fun j ↦ ((B.coface j).val.finite_toSet.isCompact_convexHull ℝ).isClosed)
    hcover hpair kO
  rw [hclosure] at hj
  have hji : j = i := by
    by_contra hne
    obtain ⟨x, hx⟩ := (B.rC2 hbound k9 i).isConnected.nonempty
    have hxj := hj (B.gZB i hx)
    have hxi := acB6 K hbound e
      (B.coface i).property.1 (B.coface i).property.2 hx
    have hxe := hpair hne ⟨hxj, hxi⟩
    have hxb := (rC0 K e B.bEn).subset
      ⟨B.d0O i (B.gZB i hx), hxe⟩
    exact disjoint_left.mp (B.i3b hbound i) hxb hx
  exact hji ▸ hj
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY
theorem j3.acgH
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (hR : Qd R) (aec : Qd (interior R)ᶜ)
    (hne : (interior R).Nonempty) (bzw : (interior (interior R)ᶜ).Nonempty) :
    Nonempty (dvf R) := by
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen⟩ :=
    he.rwf
      hR aec hne bzw isOpen_univ (subset_univ _)
  exact rnO he.closed
    (L.adC hL) HB c hc.continuousOn hi hbase hmarks
    hdelta (by linarith) hopen
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem acfH
    {f : ℝ → ℝ} {x c a b m : ℝ}
    (ha : 0 ≤ a) (hax : a < x) (hxb : x < b) (hb : b ≤ 1) (hm : m ≠ 0)
    (oA : ∀ y ∈ Icc a b, f y - c = m * (y - x)) :
    (∃ u ∈ Icc (0 : ℝ) 1, f u < c) ∧
      (∃ v ∈ Icc (0 : ℝ) 1, c < f v) := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, (hax.trans hxb).le.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (hax.trans hxb).le, hb⟩
  have hfa := oA a ⟨le_rfl, (hax.trans hxb).le⟩
  have hfb := oA b ⟨(hax.trans hxb).le, le_rfl⟩
  rcases lt_or_gt_of_ne hm with hm | hm
  · have hp := mul_pos_of_neg_of_neg hm (sub_neg.mpr hax)
    have hn := mul_neg_of_neg_of_pos hm (sub_pos.mpr hxb)
    exact ⟨⟨b, hbI, by linarith⟩, ⟨a, haI, by linarith⟩⟩
  · have hn := mul_neg_of_pos_of_neg hm (sub_neg.mpr hax)
    have hp := mul_pos hm (sub_pos.mpr hxb)
    exact ⟨⟨a, haI, by linarith⟩, ⟨b, hbI, by linarith⟩⟩
theorem acfI
    {f : ℝ → ℝ} {c : ℝ}
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → f x = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, f y - (c + 32 * (k : ℝ)) = m * (y - x))
    (kS : ∃ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, f x = c + 32 * (k : ℝ)) :
    (∃ t ∈ Icc (0 : ℝ) 1, c < f t) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, f t < c - 32) := by
  obtain ⟨x, hx, k, hk⟩ := kS
  obtain ⟨a, b, m, ha, hax, hxb, hb, hm, oA⟩ := hreg x k hx hk
  obtain ⟨⟨u, hu, nW⟩, ⟨v, hv, tW⟩⟩ :=
    acfH ha hax hxb hb hm oA
  by_cases hk0 : 0 ≤ k
  · have k0z : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    exact Or.inl ⟨v, hv, by linarith⟩
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact Or.inr ⟨u, hu, by linarith⟩
def dvu (r : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ :=
  fun t => (-(r t).1, (r t).2)
@[simp] theorem ncV (r : ℝ → ℝ × ℝ) (t : ℝ) :
    dvu r t = (-(r t).1, (r t).2) := rfl
@[simp] theorem afA2 (r : ℝ → ℝ × ℝ) :
    dvu (dvu r) = r := by
  funext t
  simp only [ncV, neg_neg, Prod.eta]
theorem acfJ {r : ℝ → ℝ × ℝ}
    (hr : fF r (Icc 0 1)) :
    fF (dvu r) (Icc 0 1) :=
  hr.postcomp ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap
theorem acfK {r : ℝ → ℝ × ℝ} (hi : InjOn r (Icc 0 1)) :
    InjOn (dvu r) (Icc 0 1) := by
  intro s hs t ht heq
  apply hi hs ht
  apply Prod.ext
  · exact neg_injective (congrArg Prod.fst heq)
  · simpa only [ncV] using congrArg Prod.snd heq
theorem ncW {r : ℝ → ℝ × ℝ}
    (c t : ℝ) (k : ℤ) :
    (dvu r t).1 = (32 - c) + 32 * (k : ℝ) ↔
      (r t).1 = c + 32 * ((-k - 1 : ℤ) : ℝ) := by
  simp only [ncV, Int.cast_sub, Int.cast_neg, Int.cast_one]
  constructor <;> intro h <;> linarith
theorem rvR (r : ℝ → ℝ × ℝ) (c : ℝ) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (dvu r t).1 = (32 - c) + 32 * (k : ℝ)} =
      {t ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r t).1 = c + 32 * (k : ℝ)} := by
  ext t
  constructor
  · rintro ⟨ht, k, hk⟩
    exact ⟨ht, -k - 1, (ncW c t k).mp hk⟩
  · rintro ⟨ht, k, hk⟩
    refine ⟨ht, -k - 1, (ncW c t (-k - 1)).mpr ?_⟩
    have hi : -(-k - 1) - 1 = k := by omega
    rwa [hi]
theorem acfL {r : ℝ → ℝ × ℝ} {c : ℝ}
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x)) :
    ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 →
      (dvu r x).1 = (32 - c) + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b,
          (dvu r y).1 - ((32 - c) + 32 * (k : ℝ)) = m * (y - x) := by
  intro x k hx hk
  obtain ⟨a, b, m, ha, hax, hxb, hb, hm, oA⟩ :=
    hreg x (-k - 1) hx ((ncW c x k).mp hk)
  refine ⟨a, b, -m, ha, hax, hxb, hb, neg_ne_zero.mpr hm, ?_⟩
  intro y hy
  have h := oA y hy
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_one] at h
  change -(r y).1 - ((32 - c) + 32 * (k : ℝ)) = -m * (y - x)
  nlinarith
theorem acfM {r : ℝ → ℝ × ℝ}
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0) :
    ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, dvu r s = dvu r t + (32 * (k : ℝ), 0) →
        s = t ∧ k = 0 := by
  intro s t hs ht k heq
  have hangle := congrArg Prod.fst heq
  have ju := congrArg Prod.snd heq
  have hrev : r s = r t + (32 * ((-k : ℤ) : ℝ), 0) := by
    apply Prod.ext
    · change (r s).1 = (r t).1 + 32 * ((-k : ℤ) : ℝ)
      rw [Int.cast_neg]
      change -(r s).1 = -(r t).1 + 32 * (k : ℝ) at hangle
      linarith
    · exact ju
  obtain ⟨hst, hk⟩ := aXZ s t hs ht (-k) hrev
  exact ⟨hst, neg_eq_zero.mp hk⟩
theorem acfN {r : ℝ → ℝ × ℝ} {c : ℝ}
    (hfinite : {t ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r t).1 = c + 32 * (k : ℝ)}.Finite) :
    {t ∈ Icc (0 : ℝ) 1 |
      ∃ k : ℤ, (dvu r t).1 = (32 - c) + 32 * (k : ℝ)}.Finite := by
  rw [rvR]
  exact hfinite
theorem acfO {r : ℝ → ℝ × ℝ} {c : ℝ}
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x))
    (kS : ∃ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)) :
    (∃ t ∈ Icc (0 : ℝ) 1, c < (r t).1) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, 32 - c < (dvu r t).1) := by
  rcases acfI hreg kS with h | ⟨t, ht, hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, ht, by change 32 - c < -(r t).1; linarith⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ))
theorem rvT {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c d : ℝ} (hd : d < 32)
    (hreg : ∀ (x : ℝ) (j : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (j : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (j : ℝ)) = m * (y - x))
    (k : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {u v : P2} {B : Set P2}
    (aqI : ({u, v} : Set P2) = {aEi r (c + 32 * (k : ℝ)) a,
      aEi r (c + 32 * (k : ℝ)) b})
    (hball : c8 P2 B
      ((aEi r (c + 32 * (k : ℝ)) '' Icc a b) ∪ segment ℝ u v))
    (sW : B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d)
    (cpN : B ∩ Z = segment ℝ u v)
    (oL : B ∩ (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) =
      aEi r (c + 32 * (k : ℝ)) '' Icc a b)
    (hbase : (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
      segment ℝ u v = {u, v}) :
    let q := aEi r (c + 32 * (k : ℝ))
    ∃ (ε l t : ℝ) (T : SimplicialComplex ℝ P2) (E : Set P2),
      0 < ε ∧ d + 2 * ε < 32 ∧
      B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε) ∧
      0 < l ∧ l < a ∧ b < t ∧ t < 1 ∧ T.faces.Finite ∧
      T.space = q '' Icc l a ∪ q '' Icc b t ∧
      (∀ x ∈ T.space, x.2 ≤ 0) ∧
      (∀ x ∈ T.space, x.2 = 0 → x = q a ∨ x = q b) ∧
      (∃ m n : ℝ, 0 < m ∧ n < 0 ∧
        (∀ s ∈ Icc l a, (q s).2 = m * (s - a)) ∧
        (∀ s ∈ Icc b t, (q s).2 = n * (s - b))) ∧
      IsCompact E ∧ Disjoint B E ∧
      E ⊆ (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) \
        (q '' Ioo a b) ∧
      (∀ s ∈ Icc (0 : ℝ) 1 \ Ioo l t, q s ∈ E) ∧
      (((⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
        (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε))) \ (q '' Ioo a b)) ⊆ T.space ∪ E := by
  let Q (j : ℤ) := aEi r (c + 32 * (j : ℝ))
  have hqi := ncX hi (c + 32 * (k : ℝ))
  obtain ⟨hqa, hqb, mo⟩ := rvU hqi ha hab hb aqI
    (fun _ hx => hball.1 (Or.inl hx)) (fun _ hx => (sW hx).2.1) cpN
    (fun _ hx => mem_iUnion.mpr ⟨k, hx⟩) hbase
  have j6 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hz : (Q k x).2 = 0) :
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (Q k y).2 - 0 = m * (y - x) := by
    have he : (r x).1 = c + 32 * (k : ℝ) := sub_eq_zero.mp hz
    obtain ⟨a, b, m, ha, hax, hxb, hb, hm, oA⟩ := hreg x k hx he
    refine ⟨a, b, m, ha, hax, hxb, hb, hm, ?_⟩
    intro y hy
    simpa only [Q, aEi, sub_zero] using oA y hy
  obtain ⟨ε, K, hε, oT, hBU, w7⟩ := acfZ (c := c) hr hd sW
  obtain ⟨l, t, T, E, hl, hla, hbt, ht, hT, hTs, jG, mJ, eI5,
    hE, hBE, hEs, m5D, hcover⟩ := acf0 Q
      (fun j => ncY hr _) (fun i j hij =>
        ncZ aXZ c hij) k hqi hab mo
      (j6 a ⟨ha, hab.le.trans hb⟩ hqa) (j6 b ⟨ha.trans hab.le, hb⟩ hqb)
      oL K w7
  refine ⟨ε, l, t, T, E, hε, oT, hBU, hl, hla, hbt, ht, hT, hTs,
    jG, mJ, eI5, hE, hBE, m5D, ?_, hcover⟩
  intro s hs
  rw [hEs]
  apply Or.inl
  by_cases hsl : s ≤ l
  · exact Or.inl (mem_image_of_mem (Q k) ⟨hs.1.1, hsl⟩)
  · exact Or.inr (mem_image_of_mem (Q k)
      ⟨le_of_not_gt (fun hst => hs.2 ⟨lt_of_not_ge hsl, hst⟩), hs.1.2⟩)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab0s
    (P : uY e R j) (F : E → X) (k : X → E) {a : ℝ}
    (hleft : ∀ z ∈ D ×ˢ I, k (P.map z) = z)
    (wL : ∀ z ∈ Q ×ˢ Icc (-a) a, P.map (k (F z)) = F z)
    (jU : MapsTo (k ∘ F) (Q ×ˢ Icc (-a) a)
      (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Q ×ˢ Ioo (-a) a)))) :
    IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
      ((k ∘ F) '' (Q ×ˢ Ioo (-a) a))) := by
  let L : Set (Q × ℝ) := {z | z.2 ∈ I}
  let T : Set (Q × ℝ) := (fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
    ((k ∘ F) '' (Q ×ˢ Ioo (-a) a))
  let W : Set (Q × ℝ) := {z | z.2 ∈ Ioo (-1 : ℝ) 1}
  have hLI (z : L) : (((z : Q × ℝ).1 : V2), (z : Q × ℝ).2) ∈ D ×ˢ I :=
    ⟨sphere_subset_closedBall z.val.1.property, z.property⟩
  let f : L → frontier R := fun z =>
    ⟨P.map (((z : Q × ℝ).1 : V2), (z : Q × ℝ).2),
      (P.proper _ (hLI z)).mpr z.val.1.property⟩
  have hf : Qh f := by
    apply Continuous.subtype_mk
    exact P.polyhedral.continuousOn.comp_continuous
      (by fun_prop) hLI
  have heq : f ⁻¹' ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Q ×ˢ Ioo (-a) a))) = (Subtype.val : L → Q × ℝ) ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      refine ⟨w, hw, ?_⟩
      change k (F w) = (((z : Q × ℝ).1 : V2), (z : Q × ℝ).2)
      change F w = P.map (((z : Q × ℝ).1 : V2), (z : Q × ℝ).2) at hwz
      rw [hwz, hleft _ (hLI z)]
    · rintro ⟨w, hw, hwz⟩
      refine ⟨w, hw, ?_⟩
      change F w = P.map (((z : Q × ℝ).1 : V2), (z : Q × ℝ).2)
      exact (wL w ⟨hw.1, Ioo_subset_Icc_self hw.2⟩).symm.trans
        (congrArg P.map hwz)
  have hpre : IsOpen ((Subtype.val : L → Q × ℝ) ⁻¹' T) :=
    heq ▸ hopen.preimage hf
  have hTW : T ⊆ W := by
    rintro z ⟨w, hw, hwz⟩
    have hc := jU ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
    rw [hwz] at hc
    exact ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
  have hWL : W ⊆ L := fun _ hz => Ioo_subset_Icc_self hz
  have himage : (Subtype.val : L → Q × ℝ) ''
      ((Subtype.val : L → Q × ℝ) ⁻¹' T) = T := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro z hz
      exact ⟨⟨z, hWL (hTW hz)⟩, hz, rfl⟩
  have hW : IsOpen W := isOpen_Ioo.preimage continuous_snd
  have acbi : (Subtype.val : L → Q × ℝ) ''
      ((Subtype.val : L → Q × ℝ) ⁻¹' T) ⊆ W := himage.subset.trans hTW
  have b7D : W ⊆ range (Subtype.val : L → Q × ℝ) :=
    fun z hz => ⟨⟨z, hWL hz⟩, rfl⟩
  have hT := Topology.IsEmbedding.subtypeVal.isInducing.df1
    hpre hW acbi b7D
  change IsOpen T
  rw [← himage]
  exact hT
end PoincareMT.aY
end
section
open Set Metric Topology
open scoped OnePoint
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
local notation "X3" => OnePoint V3
local notation "T2" => sphere (0 : V3) 1
theorem abrb {S : Set V3} (hS : bh0 S) :
    ∃ D : Set V3, Qd D ∧ frontier D = S ∧ S ⊆ D ∧
      ∃ U V : Set X3, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        U ∪ V = (((↑) : V3 → X3) '' S)ᶜ ∧
        U ⊆ ((↑) : V3 → X3) '' D ∧ V = (((↑) : V3 → X3) '' D)ᶜ ∧
        ∃ e : Qa (T2 × Ioo (-1 : ℝ) 1) X3,
          e.source = univ ∧ cxa.c5I e = ((↑) : V3 → X3) '' S ∧
          (∀ z, (z.2 : ℝ) < 0 → e z ∈ U) ∧
          (∀ z, 0 < (z.2 : ℝ) → e z ∈ V) ∧
          (∀ z, e z ∈ ((↑) : V3 → X3) '' D ↔ (z.2 : ℝ) ≤ 0) := by
  classical
  obtain ⟨U, V, O, hU, hV, hdis, hunion, a6F, _, hcompact,
    cW, hO, _, H, hbase, hneg, hpos⟩ := hS.abrc
  have hD : closure U = Vᶜ := amA.mZZ hdis hunion a6F
  have hSD : S ⊆ closure U := by
    rw [← a6F]
    exact frontier_subset_closure
  let J : (T2 × Ioo (-1 : ℝ) 1) ≃ₜ O :=
    (hS.parametrization.prodCongr (Homeomorph.refl _)).trans H
  let f : (T2 × Ioo (-1 : ℝ) 1) → X3 :=
    fun z => ((J z : V3) : X3)
  have hf : IsOpenEmbedding f := OnePoint.isOpenEmbedding_coe.comp
    (hO.isOpenEmbedding_subtypeVal.comp J.isOpenEmbedding)
  have hT : (sphere (0 : V3) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let : Nonempty T2 := hT.to_subtype
  let : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  let e := hf.toOpenPartialHomeomorph f
  have hes : e.source = univ := rfl
  have he (z : T2 × Ioo (-1 : ℝ) 1) :
      e z = ((H (hS.parametrization z.1, z.2) : V3) : X3) := rfl
  have c3E (u : T2) :
      e (amA.aT1 u) = ((hS.parametrization u : V3) : X3) := by
    rw [he]
    exact congrArg ((↑) : V3 → X3) (hbase (hS.parametrization u))
  have f6o : cxa.c5I e = ((↑) : V3 → X3) '' S := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨hS.parametrization u, (hS.parametrization u).property, (c3E u).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, hu⟩ := hS.parametrization.surjective ⟨s, hs⟩
      exact ⟨u, (c3E u).trans (congrArg (fun z : S => ((z : V3) : X3)) hu)⟩
  have ju (z : T2 × Ioo (-1 : ℝ) 1) :
      e z ∈ ((↑) : V3 → X3) '' closure U ↔ (z.2 : ℝ) ≤ 0 := by
    rw [he, OnePoint.coe_injective.mem_set_image, hD]
    change (H (hS.parametrization z.1, z.2) : V3) ∉ V ↔ _
    constructor
    · intro hz
      exact le_of_not_gt (fun h => hz (hpos _ h))
    · intro hz
      rcases lt_or_eq_of_le hz with hlt | heq
      · exact fun hx => Set.disjoint_left.mp hdis (hneg _ hlt) hx
      · have cbq : (hS.parametrization z.1, z.2) =
            amA.aT1 (hS.parametrization z.1) :=
          Prod.ext rfl (Subtype.ext heq)
        rw [cbq, hbase]
        exact fun hx => (hunion.subset (Or.inr hx)) (hS.parametrization z.1).property
  let U' : Set X3 := ((↑) : V3 → X3) '' U
  let V' : Set X3 := (((↑) : V3 → X3) '' closure U)ᶜ
  have rcP : U' ⊆ ((↑) : V3 → X3) '' closure U := image_mono subset_closure
  have aKY : Disjoint U' V' := Set.disjoint_left.mpr fun _ hu hv => hv (rcP hu)
  have gV8 : U' ∪ V' = (((↑) : V3 → X3) '' S)ᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [U', V']
    | coe x =>
        change ((x : X3) ∈ ((↑) : V3 → X3) '' U ∨
          (x : X3) ∉ ((↑) : V3 → X3) '' closure U) ↔
          (x : X3) ∉ ((↑) : V3 → X3) '' S
        simp only [OnePoint.coe_injective.mem_set_image, hD, mem_compl_iff, not_not]
        exact Set.ext_iff.mp hunion x
  refine ⟨closure U, hcompact, cW, hSD, U', V',
    OnePoint.isOpen_image_coe.mpr hU,
    OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closure, hcompact⟩,
    aKY, gV8, rcP, rfl, e, hes, f6o, ?_, ?_, ju⟩
  · intro z hz
    exact ⟨H (hS.parametrization z.1, z.2), hneg _ hz, (he z).symm⟩
  · intro z hz
    exact fun hx => not_le_of_gt hz ((ju z).mp hx)
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem f8.egB
    {S : Set E} {D : Set F} {e : S ≃ₜ frontier D} (he : e.f8)
    (hD : Qd D) (brQ : Convex ℝ D) (a90 : (interior D).Nonempty)
    (cMd : Module.finrank ℝ F = 3) (hdim : Module.finrank ℝ E = 3)
    {C : Set E} (hC : Qd C) (a3t : Convex ℝ C)
    (hne : (interior C).Nonempty) (hSC : S ⊆ interior C)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJC : J.space = C) :
    bY7 S C := by
  exact he.kn6 hD brQ a90 cMd hdim
    hC a3t hne hSC J hJ hJC
    (PoincareMT.aY.rk9 hdim C hC a3t hne J hJ hJC)
end Homeomorph
namespace PoincareMT.aY
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abMe
    (hdim : Module.finrank ℝ E = 3)
    (gck : bwH E ∅)
    (gcl : ∀ J : Finset (Fin 3), J.card = 1 → bwH E J)
    (gcm : ∀ J : Finset (Fin 3), J.card = 2 → bwH E J) :
    ∀ J : Finset (Fin 3), bwH E J :=
  abL7 hdim
    (rk9 hdim) gck gcl gcm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem abMV {k : ℕ}
    (J : Finset (Fin 3)) (hJ : J.card = k) :
    ∃ a : ((Fin k ⊕ Fin (3 - k)) → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ),
      (∀ x, ‖a x‖ = ‖x‖) ∧
        ∀ x, x ∈ ap1 (Finset.univ.map
          (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin (3 - k))) ↔
          a x ∈ ap1 J := by
  classical
  let e : Fin k ≃ J := (Finset.equivFinOfCardEq hJ).symm
  have hfree : Fintype.card {i : Fin 3 // i ∉ J} = 3 - k := by
    change Fintype.card ↥((J : Set (Fin 3))ᶜ) = 3 - k
    rw [Fintype.card_compl_set, Fintype.card_fin]
    change 3 - Fintype.card J = 3 - k
    rw [Fintype.card_coe, hJ]
  let f : Fin (3 - k) ≃ {i : Fin 3 // i ∉ J} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hfree])
  let sigma := (Equiv.sumCongr e f).trans (Equiv.sumCompl (fun i : Fin 3 => i ∈ J))
  let a : ((Fin k ⊕ Fin (3 - k)) → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin k ⊕ Fin (3 - k) => ℝ)
      sigma).toAffineEquiv.toContinuousAffineEquiv
  have hnorm (x : (Fin k ⊕ Fin (3 - k)) → ℝ) : ‖a x‖ = ‖x‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro i
      exact norm_le_pi_norm x (sigma.symm i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (a x))).mpr
      intro i
      have hi := norm_le_pi_norm (a x) (sigma i)
      change ‖x (sigma.symm (sigma i))‖ ≤ ‖a x‖ at hi
      simpa only [sigma.symm_apply_apply] using hi
  refine ⟨a, hnorm, ?_⟩
  intro x
  constructor
  · intro hx i hi
    let j := e.symm ⟨i, hi⟩
    have oO : sigma (Sum.inl j) = i := by
      change (e (e.symm ⟨i, hi⟩) : Fin 3) = i
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    change |x (sigma.symm i)| ≤ 1
    rw [← oO, sigma.symm_apply_apply]
    exact hx _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  · intro hx i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    have hj : sigma (Sum.inl j) ∈ J := (e j).property
    have hh := hx _ hj
    change |x (sigma.symm (sigma (Sum.inl j)))| ≤ 1 at hh
    change |x (Sum.inl j)| ≤ 1
    simpa only [sigma.symm_apply_apply] using hh
theorem rkd
    {E : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {k : ℕ} (hk : 0 < k) (J : Finset (Fin 3)) (hJ : J.card = k)
    (hcase : ∀ h : Qa
        ((Fin k → ℝ) × (Fin (3 - k) → ℝ)) (Fin 3 → ℝ),
      closedBall (0 : Fin k → ℝ) 1 ×ˢ (univ : Set (Fin (3 - k) → ℝ)) ⊆ h.source →
      ∀ N : Set ((Fin k → ℝ) × (Fin (3 - k) → ℝ)), IsOpen N →
        sphere (0 : Fin k → ℝ) 1 ×ˢ (univ : Set (Fin (3 - k) → ℝ)) ⊆ N →
        k7 h (h.source ∩ N) →
        ∃ B : ((Fin k ⊕ Fin (3 - k)) → ℝ) ≃ₜ ((Fin k ⊕ Fin (3 - k)) → ℝ),
          fF
            ((h ∘ (fun y => (fun i => y (Sum.inl i), fun j => y (Sum.inr j)))) ∘ B)
            (closedBall (0 : (Fin k ⊕ Fin (3 - k)) → ℝ) 1) ∧
          Nonempty (ContinuousMap.HomotopyWith
            (ContinuousMap.id ((Fin k ⊕ Fin (3 - k)) → ℝ)) ⟨B, B.continuous⟩
            (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
              ∀ x ∈ (ap1 (Finset.univ.map
                (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin (3 - k))))ᶜ ∪
                frontier (ap1 (Finset.univ.map
                  (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin (3 - k)))), f x = x))) :
    bwH E J := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro e hsource N hN cW hPL
  obtain ⟨a, hnorm, aAA⟩ := abMV J hJ
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin k) (Fin (3 - k))
    (fun _ => ℝ)).toContinuousAffineEquiv
  let b := c.symm.trans a
  let t : E ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)).toContinuousAffineEquiv
  let h := (b.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph t.toHomeomorph
  let U := b ⁻¹' N
  have hbC : b ⁻¹' ap1 J =
      closedBall (0 : Fin k → ℝ) 1 ×ˢ (univ : Set (Fin (3 - k) → ℝ)) := by
    ext y
    change a (c.symm y) ∈ ap1 J ↔ _
    rw [← aAA (c.symm y)]
    constructor
    · intro hy
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      exact hy _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro hy i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact (norm_le_pi_norm y.1 j).trans (mem_closedBall_zero_iff.mp hy.1)
  have abMW : closedBall (0 : Fin k → ℝ) 1 ×ˢ
      (univ : Set (Fin (3 - k) → ℝ)) ⊆ h.source := by
    intro y hy
    have hy' : y ∈ b ⁻¹' ap1 J := hbC.symm ▸ hy
    exact hsource hy'
  have hU : IsOpen U := hN.preimage b.continuous
  have cLr : sphere (0 : Fin k → ℝ) 1 ×ˢ
      (univ : Set (Fin (3 - k) → ℝ)) ⊆ U := by
    have heq : b.toHomeomorph ⁻¹' frontier (ap1 J) =
        sphere (0 : Fin k → ℝ) 1 ×ˢ (univ : Set (Fin (3 - k) → ℝ)) := by
      rw [b.toHomeomorph.preimage_frontier]
      change frontier (b ⁻¹' ap1 J) = _
      rw [hbC, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    intro y hy
    have hy' : y ∈ b.toHomeomorph ⁻¹' frontier (ap1 J) := heq.symm ▸ hy
    exact cW hy'
  have hpre : k7 (e ∘ b) (h.source ∩ U) :=
    (hPL.comp (adV b.toContinuousAffineMap isOpen_univ)).mono
      (h.open_source.inter hU) (fun y hy => ⟨mem_univ _, hy.1, hy.2⟩)
  have dZO : k7 h (h.source ∩ U) :=
    ((adV t.toContinuousAffineMap isOpen_univ).comp hpre).mono
      (h.open_source.inter hU) (fun y hy => ⟨hy, mem_univ _⟩)
  obtain ⟨B, aXD, ⟨HB⟩⟩ := hcase h abMW U hU cLr dZO
  have adD (x : (Fin k ⊕ Fin (3 - k)) → ℝ) : h (c x) = t (e (a x)) := by
    change t (e (a (c.symm (c x)))) = _
    rw [c.symm_apply_apply]
  have htarget : fF (fun x => e (a (B x)))
      (closedBall (0 : (Fin k ⊕ Fin (3 - k)) → ℝ) 1) := by
    apply (aXD.postcomp t.symm.toContinuousAffineMap).congr
    intro x _
    change t.symm (h (c (B x))) = e (a (B x))
    rw [adD, t.symm_apply_apply]
  let C := a.symm.toHomeomorph.trans (B.trans a.toHomeomorph)
  have rk7 (x : Fin 3 → ℝ) : ‖a.symm x‖ = ‖x‖ := by
    have hh := hnorm (a.symm x)
    rw [a.apply_symm_apply] at hh
    exact hh.symm
  have hball : a '' closedBall (0 : (Fin k ⊕ Fin (3 - k)) → ℝ) 1 =
      closedBall (0 : Fin 3 → ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((hnorm y).symm ▸ mem_closedBall_zero_iff.mp hy)
    · intro hx
      exact ⟨a.symm x, by simpa only [mem_closedBall_zero_iff, rk7] using hx,
        a.apply_symm_apply x⟩
  have aXy : fF (e ∘ C) (closedBall (0 : Fin 3 → ℝ) 1) := by
    have hh := htarget.b72 a.symm
    change fF (e ∘ C)
      (a '' closedBall (0 : (Fin k ⊕ Fin (3 - k)) → ℝ) 1) at hh
    rwa [hball] at hh
  have iPH (x : Fin 3 → ℝ) (hx : 2 ≤ ‖x‖) : C x = x := by
    have hfix := (HB.prop 1).2.1 (a.symm x) (by rwa [rk7])
    change HB (1, a.symm x) = a.symm x at hfix
    rw [HB.apply_one] at hfix
    change B (a.symm x) = a.symm x at hfix
    change a (B (a.symm x)) = x
    rw [hfix, a.apply_symm_apply]
  have m1O (x : Fin 3 → ℝ) (hx : x ∉ ap1 J) : C x = x := by
    have hnot : a.symm x ∉ ap1 (Finset.univ.map
        (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Fin (3 - k))) := by
      intro hy
      have hh := (aAA (a.symm x)).mp hy
      rw [a.apply_symm_apply] at hh
      exact hx hh
    have hfix := (HB.prop 1).2.2 (a.symm x) (Or.inl hnot)
    change HB (1, a.symm x) = a.symm x at hfix
    rw [HB.apply_one] at hfix
    change B (a.symm x) = a.symm x at hfix
    change a (B (a.symm x)) = x
    rw [hfix, a.apply_symm_apply]
  have ab8 : StarConvex ℝ (0 : Fin 3 → ℝ) (ap1 J) :=
    (gXl J).starConvex (by intro i _; simp)
  exact ⟨C, aXy,
    ⟨C.iYY (by norm_num) iPH ab8 m1O⟩⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (ℝ × V2)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))
local notation "Param" => Set.prod J Q
noncomputable def bVe (x : V2) : W :=
  (x 0, (-((x 1 + 7) / 4), -((x 1 + 7) / 4)))
private theorem koc (x : Q) (i : Fin 2) : (x : V2) i ∈ J := by
  have h := (norm_le_pi_norm (x : V2) i).trans
    (mem_sphere_zero_iff_norm.mp x.property).le
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
private theorem m6c (x : Q) :
    ‖(bVe (x : V2)).2‖ = ((x : V2) 1 + 7) / 4 := by
  have hx := koc x 1
  have hr : 0 ≤ ((x : V2) 1 + 7) / 4 := by linarith [hx.1]
  change max ‖-(((x : V2) 1 + 7) / 4)‖ ‖-(((x : V2) 1 + 7) / 4)‖ = _
  simp only [max_self, norm_neg, Real.norm_eq_abs, abs_of_nonneg hr]
theorem abGU
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (hAf : EqOn A id (frontier aoP)) {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (unit : Param ≃ₜ T) (gW4 : unit.f8)
    (hunit : ∀ x : Param, ∀ hx : cp0 x ∈ aNn,
      (tau ⟨cp0 x, hx⟩ : W) = unit x)
    (hKB : A '' bVd ⊆ B) (hKT : Disjoint (A '' bVd) T) :
    ∃ (marked : aNn ≃ₜ T)
      (e : frontier atW ≃ₜ frontier (aCJ B))
      (S : Set W) (gamma : Q ≃ₜ S)
      (F : C(closedBall (0 : V2) 1, aCJ B)),
      marked.f8 ∧
      (∀ x : aNn, (x : W) ∈ bc7 → (marked x : W) = x) ∧
      e.f8 ∧
      (∀ (x : aNn) (hx : (x : W) ∈ frontier atW),
        (e ⟨x, hx⟩ : W) = marked x) ∧
      (∀ (x : cE4) (hx : (x : W) ∈ frontier atW),
        (e ⟨x, hx⟩ : W) = x) ∧
      gamma.f8 ∧ S ⊆ frontier (aCJ B) ∧
      (∀ x : Q, bVe x ∈ frontier atW) ∧
      (∀ (x : Q) (hx : bVe x ∈ frontier atW),
        (gamma x : W) = e ⟨bVe x, hx⟩) ∧
      ∀ x : Q, (F ⟨x, sphere_subset_closedBall x.property⟩ : W) = gamma x := by
  have bGO := hB.isCompact.isClosed
  have bLL := hB.bJ9 rfl
  have aCk := hB.aGR rfl
  have hTL : T ⊆ aoP := by
    intro x hx
    apply hBL
    exact bGO.frontier_subset (aCk.symm ▸ Or.inl hx)
  obtain ⟨_, _, fwN⟩ := iYM
    bGO bLL hBL hT aCk kS apy
  obtain ⟨marked, f, e4y, gXj, fxC, asx, hfinj, hfT, abNc,
    hfm, hfp, abNd, abNe, e3Q, iYU, help, glz⟩ :=
    abJ6 A hAL hAf hTL apy
      tau kB hfix unit gW4 hunit hKT
  let a := rke
  let fV : ℝ → V := fun s => a.symm (f s)
  have hfV : fF fV J := asx.postcomp a.symm.toContinuousAffineMap
  have abNf : InjOn fV J := by
    intro s hs t ht heq
    exact hfinj hs ht (a.symm.injective heq)
  let u0 : Q := av8 (0 : C8)
  have hfmV : fV (-1) = (-1, (3 / 2 : ℝ) • (u0 : V2)) := by
    change a.symm (f (-1)) = _
    rw [hfm]
    change (-1, ![-(3 / 2 : ℝ), -(3 / 2 : ℝ)]) =
      (-1, (3 / 2 : ℝ) • (av8 (0 : C8) : V2))
    rw [gch]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hfpV : fV 1 = (1, (3 / 2 : ℝ) • (u0 : V2)) := by
    change a.symm (f 1) = _
    rw [hfp]
    change (1, ![-(3 / 2 : ℝ), -(3 / 2 : ℝ)]) =
      (1, (3 / 2 : ℝ) • (av8 (0 : C8) : V2))
    rw [gch]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have lT6 (s : ℝ) (hs : s ∈ J) : ‖(fV s).2‖ < 2 := by
    have hn := ei4 (fV s).2
    change ‖(f s).2‖ = ‖(fV s).2‖ at hn
    rw [← hn]
    exact e3Q s hs
  obtain ⟨SV, m6d, ell, d8U, acR, abZ, abNi, abNj⟩ :=
    abL1 u0 fV hfV abNf hfmV hfpV abNd abNe
      lT6 e4y iYU help
  let S : Set W := a '' SV
  let gamma : Q ≃ₜ S := m6d.trans (a.toHomeomorph.image SV)
  have kN : gamma.f8 := by
    obtain ⟨g, hg, hgeq⟩ := d8U
    exact ⟨fun x => a (g x), hg.postcomp a.toContinuousAffineMap,
      fun x => congrArg a (hgeq x)⟩
  obtain ⟨e0, he0, fe7, gW5⟩ :=
    rjR marked gXj apy fxC
  let e := e0.trans (Homeomorph.setCongr fwN.symm)
  have he : e.f8 := by
    obtain ⟨g, hg, hgeq⟩ := he0
    exact ⟨g, hg, hgeq⟩
  obtain ⟨rE, _, _, sW, abNk, _⟩ := abNl
  have aPF (x : Q) : bVe x ∈ frontier atW := by
    have h := sW (show ((x : V2), (0 : ℝ)) ∈
      Q ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4) from ⟨x.property, by norm_num⟩)
    rw [abNk x] at h
    exact h
  have abNm (x : Q) (hx : (x : V2) 1 = -1) :
      bVe x ∈ aNn := by
    refine ⟨koc x 0, mem_sphere_zero_iff_norm.mpr ?_⟩
    rw [m6c, hx]
    norm_num
  have rlf (x : Q) (hx : (x : V2) 1 ≠ -1) :
      bVe x ∈ cE4 := by
    have h := gcc ▸ aPF x
    apply h.resolve_left
    intro hi
    have hn := mem_sphere_zero_iff_norm.mp hi.2
    rw [m6c] at hn
    exact hx (by linarith)
  have rlg (x : Q) (hx : (x : V2) 1 = -1) :
      (gamma x : W) = f ((x : V2) 0) := by
    change a (m6d x : V) = _
    rw [acR x hx]
    exact a.apply_symm_apply _
  have rlh (x : Q) (hx : (x : V2) 1 ≠ -1) :
      (gamma x : W) = bVe x := by
    change a (m6d x : V) = _
    rw [abZ x hx]
    change ((x : V2) 0,
      ((1 / 4 : ℝ) * ((x : V2) 1 + 7)) •
        ((av8 (0 : C8) : V2) 0, (av8 (0 : C8) : V2) 1)) = _
    rw [gch]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;>
        change ((1 / 4 : ℝ) * ((x : V2) 1 + 7)) * (-1) =
          -(((x : V2) 1 + 7) / 4) <;> ring
  have hmarked (x : Q) (hx : bVe x ∈ frontier atW) :
      (gamma x : W) = e ⟨bVe x, hx⟩ := by
    by_cases hxb : (x : V2) 1 = -1
    · rw [rlg x hxb]
      let s : J := ⟨(x : V2) 0, koc x 0⟩
      have hv : cp0 ((s : ℝ), (av8 (0 : C8) : V2)) =
          bVe x := by
        rw [abNn, gch]
        change ((x : V2) 0, (3 / 2 : ℝ) • (-1, -1)) =
          ((x : V2) 0, (-(((x : V2) 1 + 7) / 4), -(((x : V2) 1 + 7) / 4)))
        rw [hxb]
        norm_num
      have hi := abNm x hxb
      have hf := abNc s (hv.symm ▸ hi)
      have hsub : (⟨cp0 ((s : ℝ),
          (av8 (0 : C8) : V2)), hv.symm ▸ hi⟩ : aNn) =
          ⟨bVe x, hi⟩ := Subtype.ext hv
      rw [hsub] at hf
      exact hf.trans (fe7 ⟨bVe x, hi⟩ hx).symm
    · rw [rlh x hxb]
      exact (gW5 ⟨bVe x, rlf x hxb⟩ hx).symm
  have hS : S ⊆ frontier (aCJ B) := by
    intro y hy
    obtain ⟨x, hx⟩ := gamma.surjective ⟨y, hy⟩
    have h := (e ⟨bVe x, aPF x⟩).property
    rw [← hmarked x (aPF x)] at h
    have hg : (gamma x : W) = y := congrArg Subtype.val hx
    rwa [hg] at h
  let m6e : C(Q, aCJ B) :=
    ⟨fun x => ⟨gamma x, (isClosed_closure : IsClosed (aCJ B)).frontier_subset
      (hS (gamma x).property)⟩,
      (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  have hangle (x : Q) : (A.symm (m6e x : W)).2 =
      ‖(A.symm (m6e x : W)).2‖ •
        ((av8 ((ell x : ℝ) : C8) : V2) 0,
          (av8 ((ell x : ℝ) : C8) : V2) 1) := by
    change (A.symm (gamma x : W)).2 = ‖(A.symm (gamma x : W)).2‖ • _
    by_cases hxb : (x : V2) 1 = -1
    · let s : J := ⟨(x : V2) 0, koc x 0⟩
      rw [rlg x hxb, abNi x s rfl hxb]
      exact glz s
    · rw [rlh x hxb, abNj x hxb, AddCircle.coe_zero, gch]
      have hAi : A.symm (bVe x) = bVe x := by
        apply A.injective
        rw [A.apply_symm_apply]
        exact (hAf (rlf x hxb).1).symm
      rw [hAi, m6c]
      change (-(((x : V2) 1 + 7) / 4), -(((x : V2) 1 + 7) / 4)) =
        (((x : V2) 1 + 7) / 4) • (-1, -1)
      apply Prod.ext <;> simp
  obtain ⟨gSK, r, hr⟩ := abMI A hAL hAf hB hBL hT
    kS apy tau kB hfix hKB hKT
  obtain ⟨F, hF⟩ := abKh A hAL
    (aCJ B) gSK r hr m6e ell hangle
  refine ⟨marked, e, S, gamma, F, gXj, fxC, he, fe7, gW5,
    kN, hS, aPF, hmarked, ?_⟩
  intro x
  exact congrArg Subtype.val (hF x)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
instance afAg (ι κ : Type*) [Finite κ] :
    T2Space (lY ι κ (afI κ)) := by
  let : Fintype κ := Fintype.ofFinite κ
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  exact ((Homeomorph.refl (ι → ℝ)).prodCongr
    (aHc κ)).isEmbedding.t2Space
instance afAh (ι κ : Type*) [Finite ι] [Finite κ]
    (U : TopologicalSpace.Opens
      (lY ι κ (afI κ))) :
    ParacompactSpace U := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let q := (Homeomorph.refl (ι → ℝ)).prodCongr (aHc κ)
  exact (q.image (U : Set _)).isClosedEmbedding.paracompactSpace
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ (afI κ)
local notation "V3" => (Fin 3 → ℝ)
theorem dJR.abOn
    (I : dJR κ)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (h : OpenPartialHomeomorph V V3)
    (hsource : closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ h.source)
    {N : Set V} (hN : IsOpen N)
    (fq : sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (wall : ∀ (U : TopologicalSpace.Opens W)
      (charts : Set (OpenPartialHomeomorph U V3)),
      b2X (fun c : charts => (c : OpenPartialHomeomorph U V3))) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∃ U : TopologicalSpace.Opens W,
        (U : Set W) =
          (ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ) ∪
            ({x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ) ∧
        ∃ (hU : Nonempty U)
          (d : V → OpenPartialHomeomorph W V3)
          (charts : Set (OpenPartialHomeomorph U V3))
          (c : OpenPartialHomeomorph U V3) (K S : Set U),
          let e := fun j : charts => (j : OpenPartialHomeomorph U V3)
          let R := (Subtype.val : U → W) ⁻¹'
            p7 ι κ (afI κ)
          aex ι κ (afI κ) d ∧
          j3 e R ∧ c ∈ charts ∧ IsCompact K ∧ K ⊆ R ∧ j3 e K ∧
          S ⊆ interior R ∧ Nonempty (oG e S) ∧
          Disjoint (frontier R) S ∧ frontier K = frontier R ∪ S ∧
          frontier ((Subtype.val : R → U) ⁻¹' K) = (Subtype.val : R → U) ⁻¹' S ∧
          (Subtype.val : R → U) ⁻¹' frontier R ⊆
            interior ((Subtype.val : R → U) ⁻¹' K) ∧
          (∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
            ∃ (z : U) (hzR : z ∈ R), (z : W) = (x.1, QuotientAddGroup.mk x.2) ∧
              z ∈ c.source ∧ c z = h x ∧
                (⟨z, hzR⟩ : R) ∈ interior ((Subtype.val : R → U) ⁻¹' K)) ∧
          (∀ (j : charts) i,
            (((d i).subtypeRestr hU).restr
              {z : U | a < ‖(z : W).1‖ ∧ ‖(z : W).1‖ < b}).symm.trans (e j) ∈
                jz V3) ∧
          ∃ c0 : OpenPartialHomeomorph W V3,
            (∀ x : ι → ℝ, (x, bKt κ) ∈ c0.source) ∧
            p7 ι κ (afI κ) \
                ((Subtype.val : U → W) '' ((Subtype.val : R → U) ''
                  interior ((Subtype.val : R → U) ⁻¹' K))) ⊆ c0.source := by
  classical
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let : DiscreteTopology (afI κ) := inferInstance
  let T := ((κ → ℝ) ⧸ (afI κ).toAddSubgroup)
  let : CompactSpace T := (aHc κ).symm.compactSpace
  have b8K : IsLocalHomeomorph (QuotientAddGroup.mk : (κ → ℝ) → T) :=
    ((afI κ).toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph
  obtain ⟨q0, hq0, abR⟩ := b8K (fun _ : κ => (256 : ℝ))
  let linear : V ≃ᴬ[ℝ] V3 :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simpa only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Fintype.card_fin] using hdim)).toContinuousLinearEquiv.toContinuousAffineEquiv
  let c0 := ((OpenPartialHomeomorph.refl (ι → ℝ)).prod q0.symm).transHomeomorph
    linear.toHomeomorph
  have hc0 (x : ι → ℝ) : (x, bKt κ) ∈ c0.source := by
    change x ∈ univ ∧ bKt κ ∈ q0.target
    refine ⟨mem_univ _, ?_⟩
    have hval : q0 (fun _ : κ => (256 : ℝ)) = bKt κ :=
      congrFun abR.symm _
    rw [← hval]
    exact q0.map_source hq0
  obtain ⟨a, b, ha, ha1, hb, U, hUeq, hU, d, charts, c, hd, he, hc,
    _, lP, ad6⟩ := I.abOu hdim h hsource hN fq hPL
  let R : Set U := (Subtype.val : U → W) ⁻¹'
    p7 ι κ (afI κ)
  let C2 : Set V := closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2
  have hC2 : IsCompact C2 :=
    (isCompact_closedBall (0 : ι → ℝ) 1).prod (isCompact_closedBall (0 : κ → ℝ) 2)
  let : CompactSpace C2 := isCompact_iff_compactSpace.mp hC2
  have hquot (x : C2) : (x.val.1, QuotientAddGroup.mk x.val.2) ∈ (U : Set W) := by
    obtain ⟨z, hz, _, _⟩ := lP x x.property
    rw [← hz]
    exact z.property
  let q : C2 → U := fun x => ⟨(x.val.1, QuotientAddGroup.mk x.val.2), hquot x⟩
  have hq : Continuous q := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x : C2 => (x.val.1, QuotientAddGroup.mk x.val.2))
    exact continuous_subtype_val.fst.prodMk
      (QuotientAddGroup.continuous_mk.comp continuous_subtype_val.snd)
  let A : Set U := range q
  have hA : IsCompact A := isCompact_range hq
  have hAR : A ⊆ R := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.property.1, mem_univ _⟩
  let A0W : Set W := p7 ι κ (afI κ) ∩ c0.sourceᶜ
  have hA0W : IsCompact A0W :=
    ((isCompact_closedBall (0 : ι → ℝ) 1).prod isCompact_univ).inter_right
      c0.open_source.isClosed_compl
  have aSt : A0W ⊆ (U : Set W) := by
    intro x hx
    have hxp : x.2 ≠ bKt κ := by
      intro hxp
      apply hx.2
      change (x.1, x.2) ∈ c0.source
      rw [hxp]
      exact hc0 x.1
    rw [hUeq]
    exact Or.inl ⟨closedBall_subset_ball hb hx.1.1, hxp⟩
  let A0 : Set U := (Subtype.val : U → W) ⁻¹' A0W
  have hA0 : IsCompact A0 :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hA0W
      (fun x hx => ⟨⟨x, aSt hx⟩, rfl⟩)
  have fxT : A0 ⊆ R := fun _ hx => hx.1
  have hconn : IsConnected R := abMa hb U hUeq
  obtain ⟨j6, cW⟩ := abLr
    hdim ha.le ha1 hb U hUeq
  obtain ⟨K, S, hK, hKR, heK, aVG, hS, hdis, aHS, alI, bkK⟩ :=
    wall U charts R he hconn cW j6 (A ∪ A0) (hA.union hA0) (union_subset hAR fxT)
  refine ⟨a, b, ha, ha1, hb, U, hUeq, hU, d, charts, c, K, S,
    hd, he, hc, hK, hKR, heK, aVG, hS, hdis, aHS, bkK,
    fun _ hz => alI (Or.inr hz), ?_, ad6, c0, hc0, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hzc, hzh⟩ := lP x hx
    have hzR : z ∈ R := by
      change (z : W) ∈ p7 ι κ (afI κ)
      rw [hz]
      exact ⟨hx.1, mem_univ _⟩
    refine ⟨z, hzR, hz, hzc, hzh, alI (Or.inl (Or.inl ?_))⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hz.symm⟩
  · intro x hx
    by_contra hxc
    have bjT : x ∈ A0W := ⟨hx.1, hxc⟩
    let z : U := ⟨x, aSt bjT⟩
    have hzR : z ∈ R := fxT bjT
    have hzK : (⟨z, hzR⟩ : R) ∈ interior ((Subtype.val : R → U) ⁻¹' K) :=
      alI (Or.inl (Or.inr bjT))
    exact hx.2 ⟨z, ⟨⟨z, hzR⟩, hzK, rfl⟩, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abLl
    {X E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E]
    (J : Finset (Fin 3)) (e4w : bwH E J)
    (p : Qa (Fin 3 → ℝ) X) (d : Qa X E)
    (hp : ap1 J ⊆ p.source) (hpd : p.target ⊆ d.source)
    {N : Set (Fin 3 → ℝ)} (hN : IsOpen N)
    (cW : frontier (ap1 J) ⊆ N)
    (hPL : k7 (p.trans d) ((p.trans d).source ∩ N)) :
    ∃ F : X ≃ₜ X,
      Qd (p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2)) ∧
      p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2) ⊆ p.target ∧
      EqOn F id (p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2))ᶜ ∧
      fF (d ∘ F ∘ p) (closedBall (0 : Fin 3 → ℝ) 1) ∧
      k7 (d ∘ F ∘ p)
        (((p.trans d).source ∩ N) ∩ e4x J) := by
  let e := p.trans d
  have aMX : ap1 J ⊆ e.source := by
    intro x hx
    exact ⟨hp hx, hpd (p.mapsTo (hp hx))⟩
  obtain ⟨A, hA, ⟨H⟩⟩ := e4w e aMX N hN cW hPL
  have abNa (x : Fin 3 → ℝ) (hx : 2 ≤ ‖x‖) : A x = x := by
    have h := (H.prop 1).2.1 x hx
    simpa using h
  have rld : EqOn A id ((ap1 J)ᶜ ∪ frontier (ap1 J)) := by
    intro x hx
    have h := (H.prop 1).2.2 x hx
    simpa using h
  let K := ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2
  have hK : Qd K :=
    (isCompact_closedBall (0 : Fin 3 → ℝ) 2).inter_left (fxK J)
  have hKp : K ⊆ p.source := fun _ hx => hp hx.1
  have hAK : EqOn A id Kᶜ := by
    intro x hx
    by_cases ejc : x ∈ ap1 J
    · apply abNa
      have hn : x ∉ closedBall (0 : Fin 3 → ℝ) 2 := fun h => hx ⟨ejc, h⟩
      exact (lt_of_not_ge (by simpa only [mem_closedBall_zero_iff] using hn)).le
    · exact rld (Or.inl ejc)
  obtain ⟨F, hFp, ayo⟩ := p.efT A hK hKp hAK
  have oA : EqOn (d ∘ F ∘ p) (e ∘ A) p.source := by
    intro x hx
    have h := hFp (p.mapsTo hx)
    change F (p x) = p (A (p.symm (p x))) at h
    rw [p.left_inv hx] at h
    exact congrArg d h
  have lP : closedBall (0 : Fin 3 → ℝ) 1 ⊆ p.source := by
    intro x hx
    apply hp
    intro i _
    have hi := (pi_norm_le_iff_of_nonneg zero_le_one).mp
      (mem_closedBall_zero_iff.mp hx) i
    simpa only [Real.norm_eq_abs] using hi
  have bwL : k7 (e ∘ A)
      ((e.source ∩ N) ∩ e4x J) :=
    abNb J hPL hA
      (fun x hx => congrArg e (rld hx))
  refine ⟨F, hK.image_of_continuousOn (p.continuousOn_toFun.mono hKp),
    ?_, ayo, hA.congr (fun x hx => (oA (lP hx)).symm), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact p.mapsTo (hKp hx)
  · exact bwL.congr (fun x hx => (oA hx.1.1.1).symm)
end PoincareMT.aY
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qIC
    (B : ahm aTR.{u}) :
    ∃ q : e8 → aTR.{u}.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q ∧
      (∀ x y, q x = q y ↔ x = y ∨ x = (-y.1, -y.2)) ∧
      (∀ p, q p ∈ B.closedBall ↔ 1 ≤ |p.2|) ∧
      q '' (univ ×ˢ Ioo (-1 : ℝ) 1) = B.closedBallᶜ ∧
      ∀ (z : aZ) (s : ℝ), |s| ≤ 1 / 16 →
        q (z, 1 - s / 2) = B.map ((1 + s) • z.val) := by
  obtain ⟨q, hq, hfibers, _, hball, himage, ads⟩ :=
    aaeo B
  obtain ⟨f, hmono, hodd, hone, oA⟩ := aaep
  let D := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr f
  have hD (p : e8) : D p = (p.1, f p.2) := rfl
  have aaeq (p : e8) : D (-p.1, -p.2) = (-(D p).1, -(D p).2) := by
    change (-p.1, f (-p.2)) = (-p.1, -f p.2)
    rw [hodd]
  have aec : f (-1) = -1 := by rw [hodd, hone]
  have habs (t : ℝ) : |f t| < 1 ↔ |t| < 1 := by
    calc
      |f t| < 1 ↔ f (-1) < f t ∧ f t < f 1 := by rw [abs_lt, aec, hone]
      _ ↔ -1 < t ∧ t < 1 := and_congr hmono.lt_iff_lt hmono.lt_iff_lt
      _ ↔ |t| < 1 := abs_lt.symm
  have aa9 (p : e8) :
      D p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 ↔ p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [hD]
    simpa only [mem_prod, mem_univ, true_and, mem_Ioo, ← abs_lt] using habs p.2
  refine ⟨q ∘ D, fun p => (D.isLocalDiffeomorph p).comp (𝓡 3)
    aTR.carrier (hq _), ?_, ?_, ?_, ?_⟩
  · intro x y
    change q (D x) = q (D y) ↔ _
    rw [hfibers, ← aaeq]
    exact or_congr D.injective.eq_iff D.injective.eq_iff
  · intro p
    change q (D p) ∈ B.closedBall ↔ _
    rw [hball]
    exact not_lt.symm.trans ((not_congr (habs p.2)).trans not_lt)
  · rw [image_comp]
    have lgT : D '' (univ ×ˢ Ioo (-1 : ℝ) 1) = univ ×ˢ Ioo (-1 : ℝ) 1 := by
      apply subset_antisymm
      · rintro _ ⟨p, hp, rfl⟩
        exact (aa9 p).mpr hp
      · intro p hp
        refine ⟨D.symm p, ?_, D.apply_symm_apply p⟩
        apply (aa9 _).mp
        rwa [D.apply_symm_apply]
    rw [lgT, himage]
  · intro z s hs
    change q (z, f (1 - s / 2)) = _
    rw [oA s hs]
    have hb := abs_le.mp hs
    exact ads z (1 + s) (by linarith) (by linarith)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
local notation "A" => aN5 F T hT P (insert i S)
local notation "X" => aN5 F T hT P S
local notation "B₀" => aMa F T hT P S i false
local notation "B₁" => aMa F T hT P S i true
local notation "E" => cDS F T hT P S i
variable (C : ahm (aN5 F T hT P (insert i S)))
include hi in
theorem gQt :
    efO C B₀ B₁ ⊆
      bM9 F T hT P S (insert i S) (Set.subset_insert i S) := by
  rw [eZZ F T hT P S i hi]
  exact fun _ hx => hx.2
def eZU : Set (X).carrier := (E).map '' efO C B₀ B₁
include hi in
theorem aajP : IsOpen (eZU F T hT P S i C) := by
  let e := bM7 E
    (bM9 F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
    (dfQ F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
  exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (aagX C B₀ B₁)
    (gQt F T hT P S i hi C)
theorem aajQ :
    Disjoint (eZU F T hT P S i C)
      (brF (bQF F T hT P S i hi)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, rfl⟩ hx
  have h := (E).aoi.subset ⟨y,
    gQt F T hT P S i hi C hy, rfl⟩
  exact ((gQu F T hT P S i hi).subset h) hx
variable (p : aqG.{u}.carrier) {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
  (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
local notation "D₀" => bNa B₀ C p ha ha8 hB₀
local notation "D₁" => bNa B₁ C p ha ha8 hB₁
local notation "W" => efO C B₀ B₁
local notation "WS" => efN C p ha ha8 B₀ B₁ hB₀ hB₁
variable (H : @ae2 (aqG.{u}).carrier
    (aqG.{u}).topologicalSpace (aqG.{u}).chartedSpace
      ((bNa (aMa F T hT P S i false) C p ha ha8 hB₀).closedBall ∪
        (bNa (aMa F T hT P S i true) C p ha ha8 hB₁).closedBall)ᶜ)
  (beta : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
def kbC : Set (bwE.{u} beta).carrier :=
  (cDP.{u} D₀ D₁ H beta).map '' WS
theorem aajR :
    IsOpen (kbC F T hT P S i C p ha ha8 hB₀ hB₁ H beta) := by
  let e := bM7 (cDP.{u} D₀ D₁ H beta)
    (mBT C p ha ha8 B₀ B₁ hB₀ hB₁)
    (mBU beta)
  exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (aagY C p ha ha8 B₀ B₁ hB₀ hB₁)
    (fun _ hy => hy.2)
theorem aajS :
    Disjoint (kbC F T hT P S i C p ha ha8 hB₀ hB₁ H beta)
      (cUS beta) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, rfl⟩ hx
  exact ((cDP.{u} D₀ D₁ H beta).aoi.subset
    ⟨y, hy.2, rfl⟩) hx
noncomputable def kbD :
    ak4 X (bwE.{u} beta)
      (eZU F T hT P S i C)
      (kbC F T hT P S i C p ha ha8 hB₀ hB₁ H beta) :=
  cDF (bYu (eA3 E W
    (gQt F T hT P S i hi C)))
    (cDF (aagZ C p ha ha8 B₀ B₁ hB₀ hB₁)
      (eA3 (cDP.{u} D₀ D₁ H beta)
        WS (fun _ hy => hy.2)))
theorem aajT (x : (X).carrier) :
    (kbD F T hT P S i hi C p ha ha8 hB₀ hB₁ H beta).map x =
      (cDP.{u} D₀ D₁ H beta).map
        ((coI C p).map ((E).inverse x)) := rfl
theorem aajU (y : (bwE.{u} beta).carrier) :
    (kbD F T hT P S i hi C p ha ha8 hB₀ hB₁ H beta).inverse y =
      (E).map ((coI C p).inverse
        ((cDP.{u} D₀ D₁ H beta).inverse y)) := rfl
theorem aajV {y : aqG.{u}.carrier} (hy : y ∈ WS) :
    (kbD F T hT P S i hi C p ha ha8 hB₀ hB₁ H beta).inverse
        ((cDP.{u} D₀ D₁ H beta).map y) =
      (E).map ((coI C p).inverse y) := by
  rw [aajU,
    (cDP.{u} D₀ D₁ H beta).tA hy.2]
end PoincareMT.M38
end
